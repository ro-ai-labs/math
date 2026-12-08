#!/usr/bin/env python3
"""Sort recorded occurrences of each repeat by scalar and compute adjacent gaps.

This groups endpoints of pairwise-maximal >=71-bit records. The companion
substring-closure audit verifies these particular patterns have exactly two
occurrences, conditional on the exhaustive original maximal-pair search.
Null scalar values are positional labels, not EC private scalars.
"""
import argparse
from collections import Counter, defaultdict
import csv
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path

ROOT=Path(__file__).resolve().parent
N=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def load(path):
    groups=defaultdict(dict)
    with gzip.open(path,'rt') as f:
        for line in f:
            row=json.loads(line); pattern=row['pattern_bits']
            for side in ('left','right'):
                x=row[side]; k=int(x['abs_scalar_hex'],16)
                if not 1<=k<N or k != (int(x['start_scalar_hex'],16)+int(x['bit_offset']))%N:
                    raise ValueError('invalid occurrence scalar')
                endpoint={'scalar_hex':f'{k:064x}','walk_id':x['walk_id'],
                          'component_id':x['component_id'],'offset':int(x['bit_offset'])}
                if k in groups[pattern] and groups[pattern][k]!=endpoint:
                    raise ValueError('same scalar represented by multiple components')
                groups[pattern][k]=endpoint
    return groups

def run(path,dest,kind):
    groups=load(path)
    mult=Counter(map(len,groups.values())); linear=[]; wrap=[]; same=[]; cross=[]
    names=['pattern_bits','from_component','from_scalar_hex','to_component','to_scalar_hex',
           'wraparound','forward_gap_decimal','forward_gap_hex']
    with gzip.open(dest,'wt',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=names,delimiter='\t',lineterminator='\n'); writer.writeheader()
        for pattern,ends in sorted(groups.items()):
            scalars=sorted(ends)
            if len(scalars)<2: raise ValueError('single recorded occurrence')
            gaps=[]
            for i,k in enumerate(scalars):
                knext=scalars[(i+1)%len(scalars)];w=i+1==len(scalars);gap=(knext-k)%N
                if gap==0:raise ValueError('zero gap')
                gaps.append(gap); (wrap if w else linear).append(gap)
                if not w:
                    (same if ends[k]['component_id']==ends[knext]['component_id'] else cross).append(gap)
                writer.writerow(dict(pattern_bits=pattern,from_component=ends[k]['component_id'],
                                     from_scalar_hex=f'{k:064x}',to_component=ends[knext]['component_id'],
                                     to_scalar_hex=f'{knext:064x}',wraparound=int(w),
                                     forward_gap_decimal=gap,forward_gap_hex=f'{gap:064x}'))
            if sum(gaps)!=N:raise ValueError('cycle gaps do not sum to n')
    def stats(x):
        c=Counter(x); ordered=sorted(x)
        return {'count':len(x),'distinct':len(c),'repeated_values':sum(v>1 for v in c.values()),
                'minimum_decimal':str(ordered[0]) if ordered else None,
                'maximum_decimal':str(ordered[-1]) if ordered else None,
                'median_upper_decimal':str(ordered[len(ordered)//2]) if ordered else None,
                'minimum_bits':min((v.bit_length() for v in x),default=None),
                'maximum_bits':max((v.bit_length() for v in x),default=None),
                'gcd_decimal':str(gcd(*x)) if x else '0',
                'count_at_most_2_to_128':sum(v <= 2**128 for v in x)}
    return {'kind':kind,'source':str(path),'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
            'patterns':len(groups),'recorded_occurrences_per_pattern':dict(sorted(mult.items())),
            'nonwrap_gaps':stats(linear),'wrap_gaps':stats(wrap),
            'nonwrap_same_component':stats(same),'nonwrap_cross_component':stats(cross),
            'caveat':'These are endpoints from maximal-pair records. Verify against the separate substring-closure audit before asserting they are all occurrences.'}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--real',type=Path,default=ROOT/'results/comparison_standard_pairs_ge71.jsonl.gz')
    ap.add_argument('--null',type=Path,default=ROOT/'results/null_exact/comparison_standard_pairs_ge71.jsonl.gz')
    ap.add_argument('--output-dir',type=Path,default=ROOT/'results')
    args=ap.parse_args(); args.output_dir.mkdir(parents=True,exist_ok=True)
    result={'definition':'For each pattern, sort recorded absolute scalar values; report consecutive forward gaps and n - last + first.',
            'warning':'The same-component and cross-component selection and walk lengths make gaps dependent. Null scalars are copied labels, not logarithms of synthetic points. Separate substring-closure reports verify all occurrences for this ≥71 dataset, conditional on exhaustive prior pair search.',
            'real':run(args.real,args.output_dir/'pattern_scalar_gaps_real.tsv.gz','real'),
            'null':run(args.null,args.output_dir/'pattern_scalar_gaps_null.tsv.gz','null')}
    triple=json.loads((ROOT/'results/cluster_triple70.json').read_text())
    points=sorted((int(x['abs_scalar_hex'],16),x['component_id']) for x in triple['occurrences'])
    gap_items=[]
    for i,(k,name) in enumerate(points):
        t,tname=points[(i+1)%len(points)]; gap=(t-k)%N
        gap_items.append({'from':name,'to':tname,'wraparound':i+1==len(points),
                          'gap_decimal':str(gap),'gap_hex':f'{gap:064x}','fraction_of_n':float(gap/N)})
    assert sum(int(x['gap_decimal']) for x in gap_items)==N
    result['triple70']={'pattern_bits':triple['shared_pattern'],'gaps':gap_items,
                        'caveat':'Post-hoc example; no exhaustive 70-bit or triple census.'}
    (args.output_dir/'pattern_scalar_gap_summary.json').write_text(json.dumps(result,indent=2)+'\n')
    print('recorded patterns:',len(load(args.real)),'real,',len(load(args.null)),'null')
if __name__=='__main__':main()
