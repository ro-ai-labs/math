#!/usr/bin/env python3
"""Compact quintic quotient DAG for a five-point decomposition condition.

This constructs and evaluates a circuit, including one planted full-field
control. It does not solve the unknown circuit inputs or recover scalars.
Only degree-four residue arrays are used after forming the monic quintic.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from secp256k1_mapping_lab import Curve
from new_research.orbit_relation_experiment import object_graph_bytes, verify_relation
from five_point_research.baseline.five_sum_baseline import FiveBase, dickson, load_fixtures


class QuadraticDAG:
    """Scalar Fp straight-line graph, with linear and product gates.

    Every nonconstant/noninput node can be assigned an auxiliary variable.
    Its defining equation then has total degree at most two. This degree
    claim is in all circuit wires, not in the four original parameters.
    """
    def __init__(self, p):
        self.p = int(p)
        self.nodes = []
        self.cache = {}
        self.input_names = []
        self.zero = self.constant(0)
        self.one = self.constant(1)

    def _intern(self, node):
        if node in self.cache:
            return self.cache[node]
        index = len(self.nodes)
        self.nodes.append(node)
        self.cache[node] = index
        return index

    def _signed(self, value):
        value %= self.p
        return value-self.p if value > self.p//2 else value

    def constant(self, value):
        return self._intern(('constant', int(value) % self.p))

    def input(self, name):
        index = len(self.input_names)
        self.input_names.append(name)
        return self._intern(('input', index, name))

    def linear(self, terms=(), constant=0):
        """terms=(wire, fixed coefficient); constant-fold, no parameter expansion."""
        merged = {}
        for wire, coefficient in terms:
            coefficient %= self.p
            if not coefficient:
                continue
            node = self.nodes[wire]
            if node[0] == 'constant':
                constant += coefficient*node[1]
            else:
                merged[wire] = (merged.get(wire, 0)+coefficient) % self.p
        packed = tuple((wire, self._signed(coefficient))
                       for wire, coefficient in sorted(merged.items()) if coefficient)
        constant = self._signed(constant)
        if not packed:
            return self.constant(constant)
        if len(packed) == 1 and packed[0][1] == 1 and constant == 0:
            return packed[0][0]
        return self._intern(('linear', constant, packed))

    def multiply(self, left, right):
        ln, rn = self.nodes[left], self.nodes[right]
        if ln[0] == 'constant':
            return self.linear(((right, ln[1]),))
        if rn[0] == 'constant':
            return self.linear(((left, rn[1]),))
        if right < left:
            left, right = right, left
        return self._intern(('multiply', left, right))

    def evaluate(self, parameters):
        assert len(parameters) == len(self.input_names)
        p = self.p
        values = []
        for node in self.nodes:
            kind = node[0]
            if kind == 'constant':
                value = node[1]
            elif kind == 'input':
                value = int(parameters[node[1]]) % p
            elif kind == 'multiply':
                value = values[node[1]]*values[node[2]] % p
            elif kind == 'linear':
                value = (node[1]+sum(coefficient*values[wire]
                                    for wire, coefficient in node[2])) % p
            else:
                raise AssertionError(kind)
            values.append(value)
        return values

    def stats(self, equation_outputs=5):
        counts = Counter(node[0] for node in self.nodes)
        linear_terms = sum(len(node[2]) for node in self.nodes if node[0] == 'linear')
        scaled_terms = sum(abs(coefficient) != 1 for node in self.nodes if node[0] == 'linear'
                           for _wire, coefficient in node[2])
        negative_terms = sum(coefficient == -1 for node in self.nodes if node[0] == 'linear'
                             for _wire, coefficient in node[2])
        auxiliary = counts['linear']+counts['multiply']
        return {'nodes': len(self.nodes), 'node_types': dict(counts),
                'original_parameter_variables': counts['input'],
                'auxiliary_variables_if_each_gate_is_named': auxiliary,
                'variables_including_parameters': auxiliary+counts['input'],
                'quadratic_gate_equations': counts['multiply'],
                'linear_gate_equations': counts['linear'],
                'output_zero_equations': equation_outputs,
                'total_equations_with_all_gates_named': auxiliary+equation_outputs,
                'max_degree_of_a_gate_equation_in_all_wires': 2,
                'nonlinear_field_multiplications_per_full_graph_evaluation': counts['multiply'],
                'fixed_scalar_multiplications_per_full_graph_evaluation': scaled_terms,
                'linear_terms_accumulated_per_full_graph_evaluation': linear_terms,
                'negated_linear_terms': negative_terms,
                'python_graph_nodes_object_bytes': object_graph_bytes(self.nodes),
                'python_graph_and_intern_cache_object_bytes': object_graph_bytes((self.nodes,self.cache))}


class QuinticResidueRing:
    """Five coefficient wires modulo X^5+c4 X^4+...+c0."""
    def __init__(self, dag, coefficients):
        assert len(coefficients) == 5
        self.dag = dag
        self.c = list(coefficients)
        self.multiplication_requests = 0
        self.squaring_requests = 0
        self.max_residue_length = 5
        self.max_unreduced_length = 9

    def constant(self, value):
        return [self.dag.constant(value)]+[self.dag.zero]*4

    def subtract(self, left, right):
        return [self.dag.linear(((a,1),(b,-1))) for a,b in zip(left,right)]

    def subtract_constant(self, values, constant):
        return [self.dag.linear(((values[0],1),),-constant)]+values[1:]

    def multiply(self, left, right, square=False):
        self.multiplication_requests += 1
        self.squaring_requests += bool(square)
        dag = self.dag
        terms = [[] for _ in range(9)]
        if square:
            assert left == right
            for i in range(5):
                for j in range(i,5):
                    terms[i+j].append((dag.multiply(left[i],left[j]),1 if i==j else 2))
        else:
            for i in range(5):
                for j in range(5):
                    terms[i+j].append((dag.multiply(left[i],right[j]),1))
        product = [dag.linear(row) for row in terms]
        for degree in range(8,4,-1):
            lead = product[degree]
            for j in range(5):
                correction = dag.multiply(lead,self.c[j])
                index = degree-5+j
                product[index] = dag.linear(((product[index],1),(correction,-1)))
            product[degree] = dag.zero
        return product[:5]

    def dickson(self, d):
        assert d >= 1
        x = [self.dag.zero,self.dag.one]+[self.dag.zero]*3
        # The leading binary 1 is represented directly by (D1,D2).
        a = x
        b = [self.dag.constant(-2),self.dag.zero,self.dag.one,self.dag.zero,self.dag.zero]
        for bit in bin(d)[3:]:
            cross = self.subtract(self.multiply(a,b),x)
            if bit == '0':
                a,b = self.subtract_constant(self.multiply(a,a,square=True),2),cross
            else:
                a,b = cross,self.subtract_constant(self.multiply(b,b,square=True),2)
        return a


def build_quintic_circuit(p, target, d, constants):
    """Return a quadratic DAG with input order [a2,a1,s,t].

    f=a(x)+(s*x+t)*y, a=x³+a2*x²+a1*x+a0. Through -target fixes
    a0=target_y*(s*target_x+t)-target_x³-a2*target_x²-a1*target_x.
    The output condition is five coefficients of L mod C equal to zero.
    """
    assert target is not None and d >= 1 and constants
    r,y = target
    assert (y*y-r*r*r-7) % p == 0 and y % p != 0
    dag = QuadraticDAG(p)
    a2,a1,s,t = [dag.input(name) for name in ('a2','a1','s','t')]
    a0 = dag.linear(((a2,-r*r),(a1,-r),(s,r*y),(t,y)),-r*r*r)
    squares = {name:dag.multiply(wire,wire)
               for name,wire in (('a2',a2),('a1',a1),('a0',a0),('s',s),('t',t))}
    st = dag.multiply(s,t)
    n = [None]*7
    n[6] = dag.one
    n[5] = dag.linear(((a2,2),(squares['s'],-1)))
    n[4] = dag.linear(((squares['a2'],1),(a1,2),(st,-2)))
    n[3] = dag.linear(((a0,2),(dag.multiply(a2,a1),2),(squares['t'],-1)))
    n[2] = dag.linear(((squares['a1'],1),(dag.multiply(a2,a0),2),(squares['s'],-7)))
    n[1] = dag.linear(((dag.multiply(a1,a0),2),(st,-14)))
    n[0] = dag.linear(((squares['a0'],1),(squares['t'],-7)))
    c = [dag.zero]*6
    c[5] = dag.one
    for j in range(5,0,-1):
        c[j-1] = dag.linear(((n[j],1),(c[j],r)))
    norm_remainder = dag.linear(((n[0],1),(c[0],r)))
    ring = QuinticResidueRing(dag,c[:5])
    value = ring.dickson(d)
    factors = [ring.subtract_constant(value,constant) for constant in constants]
    while len(factors)>1:
        factors = [ring.multiply(factors[i],factors[i+1]) if i+1<len(factors) else factors[i]
                   for i in range(0,len(factors),2)]
    outputs = {'a0':a0,'quintic':c,'norm_coefficients':n,
               'norm_linear_division_remainder':norm_remainder,
               'membership_remainder':factors[0]}
    return {'dag':dag,'outputs':outputs,'p':int(p),'target':tuple(target),'d':int(d),
            'fiber_constants':list(constants),
            'ring_stats':{'quotient_degree':5,'residue_coefficient_array_length':5,
                          'largest_transient_convolution_array_length':9,
                          'residue_multiplication_requests':ring.multiplication_requests,
                          'residue_squaring_requests':ring.squaring_requests}}


def evaluate_circuit(circuit, parameters):
    values = circuit['dag'].evaluate(parameters)
    out = {}
    for name,wires in circuit['outputs'].items():
        out[name] = [values[wire] for wire in wires] if isinstance(wires,list) else values[wires]
    return out,values


def scalar_poly(roots,p):
    coefficients = [1]
    for root in roots:
        out = [0]*(len(coefficients)+1)
        for i,value in enumerate(coefficients):
            out[i] = (out[i]-root*value) % p
            out[i+1] = (out[i+1]+value) % p
        coefficients = out
    return coefficients


def eval_poly(coefficients,x,p):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value*x+coefficient) % p
    return value


def solve_linear(matrix, rhs, p):
    size = len(rhs)
    rows = [[v%p for v in row]+[value%p] for row,value in zip(matrix,rhs)]
    for column in range(size):
        pivot = next((i for i in range(column,size) if rows[i][column]),None)
        if pivot is None:
            raise ValueError('Singular monic-cubic interpolation chart')
        rows[column],rows[pivot] = rows[pivot],rows[column]
        inverse = pow(rows[column][column],-1,p)
        rows[column] = [value*inverse%p for value in rows[column]]
        for i in range(size):
            if i == column:
                continue
            factor = rows[i][column]
            rows[i] = [(a-factor*b)%p for a,b in zip(rows[i],rows[column])]
    return [rows[i][-1] for i in range(size)]


def interpolate_known_points(points,p):
    """Plant the conic coefficients by solving only a 5x5 linear system."""
    assert len(points)==5 and len({P[0] for P in points})==5
    matrix = [[x*x%p,x,1,x*y%p,y] for x,y in points]
    rhs = [-x*x*x%p for x,y in points]
    a2,a1,a0,s,t = solve_linear(matrix,rhs,p)
    return [a2,a1,s,t],a0


def known_relation_control(p,d,constants,points,source,expected_parameters=None):
    points = [tuple(P) for P in points]
    curve = Curve(p)
    target = None
    for point in points:
        assert (point[1]*point[1]-point[0]**3-7)%p==0
        target = curve.add(target,point)
    assert target is not None and target[0] not in {P[0] for P in points}
    assert verify_relation(points,target,p)
    parameters,interpolated_a0 = interpolate_known_points(points,p)
    if expected_parameters is not None:
        assert parameters == list(expected_parameters)
    a2,a1,s,t = parameters
    r,y = target
    a0 = (y*(s*r+t)-r**3-a2*r*r-a1*r)%p
    assert a0==interpolated_a0
    a = [a0,a1,a2,1]
    assert (eval_poly(a,r,p)-(s*r+t)*y)%p==0
    for x,yy in points:
        assert (eval_poly(a,x,p)+(s*x+t)*yy)%p==0
        assert (s*x+t)%p!=0
    build_start = perf_counter()
    circuit = build_quintic_circuit(p,target,d,constants)
    build_time = perf_counter()-build_start
    eval_start = perf_counter()
    evaluated,values = evaluate_circuit(circuit,parameters)
    eval_time = perf_counter()-eval_start
    expected_c = scalar_poly([P[0] for P in points],p)
    assert evaluated['quintic']==expected_c
    expected_norm = scalar_poly([P[0] for P in points]+[r],p)
    assert evaluated['norm_coefficients']==expected_norm
    assert evaluated['norm_linear_division_remainder']==0
    assert evaluated['membership_remainder']==[0]*5
    memberships = [dickson(x,d,p) for x,_ in points]
    assert all(value in constants for value in memberships)
    lifted = [(x,-eval_poly(a,x,p)*pow((s*x+t)%p,-1,p)%p) for x,_y in points]
    assert lifted==points
    # Keep a concrete non-solution of the same four-parameter chart.
    for delta in range(1,33):
        invalid = list(parameters)
        invalid[0] = (invalid[0]+delta)%p
        invalid_evaluated,_ = evaluate_circuit(circuit,invalid)
        assert invalid_evaluated['norm_linear_division_remainder']==0
        if any(invalid_evaluated['membership_remainder']):
            break
    else:
        raise AssertionError('No negative control found among 32 perturbations')
    stats = circuit['dag'].stats()
    stats.update(circuit['ring_stats'])
    stats['numeric_evaluation_value_array_object_bytes'] = object_graph_bytes(values)
    result = {'source':source,'role':'known-witness circuit evaluation, not unknown-input solving',
              'p':p,'field_bits':p.bit_length(),'d':d,'fiber_count':len(constants),
              'implicit_membership_polynomial_degree':d*len(constants),
              'fiber_constants':list(constants),'points':points,'target_sum':target,
              'parameter_order':['a2','a1','s','t'],'parameters':parameters,'a0':a0,
              'quintic_coefficients_ascending':expected_c,
              'generic_chart':{'required_guard':'C(target_x) != 0',
                  'quintic_at_target_x':eval_poly(expected_c,r,p),
                  'target_x_outside_all_selected_raw_fibers':dickson(r,d,p) not in constants,
                  'stronger_target_precheck':'L(target_x) != 0 implies the guard for every C dividing L'},
              'point_membership_Dickson_values':memberships,
              'membership_remainder':evaluated['membership_remainder'],
              'known_witness_verification':{'five_distinct_x':True,'target_x_is_distinct':True,
                  'interpolation_nonsingular':True,'conic_through_minus_target':True,
                  'norm_equals_product_of_six_linear_factors':True,
                  'quintic_equals_product_of_five_linear_factors':True,
                  'all_five_points_lift_from_conic':True,'independent_sum_check':True},
              'negative_control':{'parameter_perturbation_a2':delta,'parameters':invalid,
                  'norm_division_still_exact':True,
                  'quintic_coefficients_ascending':invalid_evaluated['quintic'],
                  'membership_remainder_nonzero':invalid_evaluated['membership_remainder']},
              'graph_stats':stats,'build_seconds':build_time,'evaluation_seconds':eval_time}
    return result,circuit


def pick_toy_points(base,seed):
    rng = random.Random(seed)
    rejected = Counter()
    for attempt in range(1,129):
        points = rng.sample(base.reps,5)
        points = [base.curve.neg(P) if rng.getrandbits(1) else P for P in points]
        target = None
        for P in points:
            target = base.curve.add(target,P)
        if target is None:
            rejected['identity_target'] += 1
            continue
        if target[0] in {P[0] for P in points}:
            rejected['target_x_overlap'] += 1
            continue
        try:
            interpolate_known_points(points,base.p)
        except ValueError:
            rejected['singular_interpolation'] += 1
            continue
        return points,{'attempts':attempt,'rejections':dict(rejected)}
    raise AssertionError('No generic planted toy witness')


def export_graph(circuit,path):
    payload = {'kind':'scalar quadratic straight-line DAG',
               'claim':'compact representation and evaluation only; unknown inputs not solved',
               'p':circuit['p'],'target':circuit['target'],'d':circuit['d'],
               'fiber_constants':circuit['fiber_constants'],
               'input_order':circuit['dag'].input_names,'outputs':circuit['outputs'],
               'nodes':circuit['dag'].nodes,
               'generic_chart_guard':{'condition':'C(target_x) != 0',
                   'quintic_coefficient_wires':circuit['outputs']['quintic'],
                   'argument':circuit['target'][0],
                   'target_outside_raw_fibers':dickson(circuit['target'][0],circuit['d'],circuit['p']) not in circuit['fiber_constants'],
                   'target_precheck_implication':'If target_outside_raw_fibers, the guard follows from the five remainder equations.',
                   'optional_inverse_encoding':'Otherwise require one extra variable w with w*C(target_x)-1=0.'},
               'equation_semantics':{'multiply':'z_i-z_left*z_right=0',
                   'linear':'z_i-constant-sum(coefficient*z_wire)=0',
                   'membership_remainder':'each of the five output wires equals zero'}}
    path.write_text(json.dumps(payload,separators=(',',':'))+'\n')
    return path.stat().st_size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',default='quintic_circuit_results.json')
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    overall_start = perf_counter()
    results = {'status':'compact whole-decomposition representation evaluated; no unknown-input solution or scalar recovery',
               'cases':[],'scope':'simple five-distinct-x generic conic chart; repetitions/degenerate charts excluded'}
    # This first tuple was recovered independently by the sibling's toy solver.
    toy_points = [(676,493),(495,416),(243,275),(163,197),(147,446)]
    result,_ = known_relation_control(823,4,[687,60],toy_points,
        'Independently recovered toy conic tuple supplied by new_direction',
        expected_parameters=[529,204,534,129])
    assert result['target_sum']==(85,175)
    results['cases'].append(result)
    fixtures = load_fixtures()
    for bits in (14,18,24,28):
        base = FiveBase.auto(fixtures[bits])
        points,selection = pick_toy_points(base,base.p+20261204)
        result,_ = known_relation_control(base.p,base.d,base.constants,points,
            'Planted five distinct-x points from shared Dickson factor base')
        result['planted_point_selection'] = selection
        results['cases'].append(result)
    torus_path = ROOT/'four_point_research/torus/torus_parameter_results.json'
    torus = json.loads(torus_path.read_text())
    samples = torus['full_size_samples']
    p = torus['factorization']['p']
    constants = [fiber['c'] for fiber in samples['fibers']]
    points = [tuple(fiber['example_curve_point']) for fiber in samples['fibers'][:5]]
    result,circuit = known_relation_control(p,samples['M'],constants,points,
        'Planted five previously sampled full-field secp256k1 points, first point from each of first five torus fibers')
    result['input_artifact'] = str(torus_path.relative_to(ROOT))
    result['source_fiber_parameters'] = [fiber['parameter_s'] for fiber in samples['fibers'][:5]]
    graph_path = here/'quintic_fullsize_dag.json'
    result['graph_stats']['exported_full_graph_json_bytes'] = export_graph(circuit,graph_path)
    result['graph_artifact'] = graph_path.name
    results['cases'].append(result)
    results['elapsed_seconds'] = perf_counter()-overall_start
    destination = here/args.output
    destination.write_text(json.dumps(results,indent=2)+'\n')
    for case in results['cases']:
        print(json.dumps({key:case[key] for key in ('field_bits','d','fiber_count',
             'implicit_membership_polynomial_degree','graph_stats','build_seconds','evaluation_seconds')}),flush=True)
    print('Saved '+str(destination),flush=True)


if __name__=='__main__':
    main()
