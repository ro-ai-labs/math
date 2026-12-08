#!/usr/bin/env python3
"""Describe distances between occurrences of one pattern, separately by walk.

Input: JSON object mapping unique walk IDs to lists of zero-based occurrence
starts. Gaps connect adjacent starts within the same walk, including overlapping
occurrences. FFT counts all ordered-forward pairs at each lag, not just gaps.
No cross-walk distance, statistical significance, or causation is implied.
"""
import argparse
from collections import Counter
from functools import reduce
import json
import math
import sqlite3
import sys
from pathlib import Path


def diagnose(walks, fft_limit=1 << 20, max_lag=1024, max_sparse_pairs=1000000):
    if fft_limit < 1 or max_lag < 1 or max_sparse_pairs < 0:
        raise ValueError('fft_limit and max_lag must be positive, max_sparse_pairs nonnegative')
    ordered = {}
    for name, positions in walks.items():
        if any(isinstance(x, bool) or not isinstance(x, int) or x < 0 for x in positions):
            raise ValueError(f'{name}: offsets must be nonnegative integers')
        xs = sorted(positions)
        if len(set(xs)) != len(xs):
            raise ValueError(f'{name}: duplicate occurrence offset')
        ordered[name] = xs
    gap_lists = [[b-a for a, b in zip(xs, xs[1:])] for xs in ordered.values()]
    gaps = [g for gs in gap_lists for g in gs]
    hist = Counter(gaps)
    ratio_bins = Counter()
    for gs in gap_lists:
        for a, b in zip(gs, gs[1:]):
            # b/a in [2^j, 2^(j+1)); compare integer ratios exactly.
            j = b.bit_length() - a.bit_length()
            if (b < (a << j)) if j >= 0 else ((b << -j) < a):
                j -= 1
            ratio_bins[j] += 1
    spans = [xs[-1] - xs[0] + 1 for xs in ordered.values() if xs]
    autocorr = {'status': 'span_exceeds_limit', 'fft_limit': fft_limit}
    if max(spans, default=0) <= fft_limit:
        try:
            import numpy as np
        except ImportError:
            autocorr = {'status': 'numpy_unavailable'}
        else:
            counts = np.zeros(min(max_lag, max(spans, default=0)), dtype=np.int64)
            for xs in ordered.values():
                if not xs:
                    continue
                size = xs[-1] - xs[0] + 1
                nfft = 1 << (2*size-1).bit_length()
                values = np.zeros(nfft, dtype=np.float64)
                values[np.asarray(xs, dtype=np.int64) - xs[0]] = 1
                f = np.fft.rfft(values)
                cor = np.fft.irfft(f * f.conj(), n=nfft)
                count = min(max_lag, size)
                counts[:count] += np.rint(cor[:count]).astype(np.int64)
            autocorr = {'status': 'ok', 'lag_start': 0, 'pair_counts': counts.tolist(),
                        'meaning': 'within-walk pairs at each nonnegative lag; lag 0 counts occurrences',
                        'requested_lag_max_exclusive': max_lag,
                        'stored_lag_max_exclusive': len(counts),
                        'omitted_lags_are_zero': len(counts) < max_lag}
    if autocorr['status'] != 'ok':
        candidate_pairs = sum(len(xs)*(len(xs)-1)//2 for xs in ordered.values())
        if candidate_pairs > max_sparse_pairs:
            autocorr = {'status': 'sparse_pair_limit_exceeded', 'candidate_pairs': candidate_pairs,
                        'max_sparse_pairs': max_sparse_pairs, 'fft_limit': fft_limit}
        else:
            pairs = Counter()
            for xs in ordered.values():
                for i, x in enumerate(xs):
                    for y in xs[i+1:]:
                        lag = y-x
                        if lag >= max_lag: break
                        pairs[lag] += 1
            peaks = [{'lag': lag, 'pair_count': count} for lag, count in
                     sorted(pairs.items(), key=lambda t: (-t[1],t[0]))[:20]]
            autocorr = {'status': 'ok_sparse', 'candidate_pairs': candidate_pairs,
                        'max_sparse_pairs': max_sparse_pairs, 'lag_max_exclusive': max_lag,
                        'lag_zero_count': sum(map(len, ordered.values())), 'peaks': peaks,
                        'peak_limit': 20, 'peaks_truncated': len(pairs) > 20,
                        'meaning': 'exact same-component positive-lag pairs; peaks within the stated lag bound'}
    return {
        'walk_count': len(ordered), 'occurrence_count': sum(map(len, ordered.values())),
        'gap_count': len(gaps), 'gap_histogram': {str(k): hist[k] for k in sorted(hist)},
        'gcd': reduce(math.gcd, gaps, 0),
        'residues': {str(m): [sum(n for g, n in hist.items() if g % m == r) for r in range(m)] for m in range(2, 65)},
        'adjacent_gap_ratio_log2_bins': {str(k): ratio_bins[k] for k in sorted(ratio_bins)},
        'ratio_bin_definition': 'successive gap ratio b/a lies in [2^j, 2^(j+1))',
        'autocorrelation': autocorr,
    }


N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def _distance_summary(values, key):
    h = Counter(values)
    ordered = sorted(abs(x) for x in values if x != 0)
    ratios = Counter()
    for a, b in zip(ordered, ordered[1:]):
        g = math.gcd(a, b)
        ratios[f'{b//g}/{a//g}'] += 1
    nearest = {'definition': 'ratios of adjacent nonzero absolute distances in sorted order; not all pairs',
               'distance_count': len(ordered), 'pair_count': max(0, len(ordered)-1),
               'ratios': dict(ratios.most_common(20)), 'other_pairs': sum(n for _, n in ratios.most_common()[20:])}
    return {'count': len(values), 'nearest_ratio_clustering': nearest, key: {str(k): h[k] for k in sorted(h)},
            'gcd': reduce(math.gcd, values, 0),
            'residues': {str(m): [sum(n for v, n in h.items() if v % m == r)
                                  for r in range(m)] for m in range(2, 65)}}

def diagnose_pairs(records, modulus=N, fft_limit=1 << 20, max_lag=1024, max_sparse_pairs=1000000):
    """Records must refer to one pattern; cross deltas follow supplied left-right order."""
    if modulus < 2: raise ValueError('invalid modulus')
    seen, patterns, same, cross, occurrences = set(), set(), [], [], {}
    missing = 0
    for r in records:
        pattern = r['pattern_bits']
        if not isinstance(pattern, str) or not pattern or any(c not in '01' for c in pattern) or len(pattern) != r['length_bits']:
            raise ValueError('invalid pattern_bits or length_bits')
        patterns.add(pattern)
        a, b = r['left'], r['right']
        def identity(x): return (str(x['walk_id']), str(x['component_id']), int(x['bit_offset']))
        ia, ib = identity(a), identity(b)
        if min(ia[2], ib[2]) < 0 or ia == ib: raise ValueError('invalid pair')
        pair = tuple(sorted((ia, ib)))
        if pair in seen: raise ValueError('duplicate unordered pair')
        seen.add(pair)
        for x in (ia, ib): occurrences.setdefault(x[:2], set()).add(x[2])
        if ia[:2] == ib[:2]: same.append(ib[2]-ia[2])
        else:
            sa, sb = a.get('abs_scalar_hex'), b.get('abs_scalar_hex')
            if sa is None or sb is None:
                missing += 1
            else:
                xa, xb = int(sa, 16), int(sb, 16)
                if not 0 <= xa < modulus or not 0 <= xb < modulus: raise ValueError('scalar out of range')
                cross.append((xb - xa) % modulus)
    if len(patterns) > 1: raise ValueError('records must have identical pattern_bits')
    result = {'within_component': _distance_summary(same, 'distance_histogram'),
              'cross_component': _distance_summary(cross, 'delta_histogram'),
              'cross_delta_definition': '(right abs_scalar - left abs_scalar) mod group order',
              'within_distance_definition': 'right bit offset - left bit offset (signed)',
              'pair_count': len(seen)}
    result['cross_component']['missing_scalar_pairs'] = missing
    result['occurrence_diagnostics'] = diagnose({repr(k): sorted(v) for k,v in occurrences.items()}, fft_limit, max_lag, max_sparse_pairs)
    autocorr = result['occurrence_diagnostics']['autocorrelation']
    if autocorr['status'] == 'ok':
        counts = autocorr['pair_counts']
        autocorr['peaks'] = [{'lag': i, 'pair_count': v} for i, v in
                             sorted(enumerate(counts[1:], 1), key=lambda t: (-t[1], t[0]))[:20] if v]
        autocorr['peak_limit'] = 20
        autocorr['peaks_truncated'] = sum(v > 0 for v in counts[1:]) > 20
    return result

def diagnose_grouped(records, modulus=N, fft_limit=1 << 20, max_lag=1024, max_records=100000, max_patterns=1000, max_sparse_pairs=1000000):
    if max_records < 1 or max_patterns < 1: raise ValueError('limits must be positive')
    groups = {}
    count = 0
    for r in records:
        count += 1
        if count > max_records: raise ValueError(f'input exceeds max_records={max_records}')
        pattern = r['pattern_bits']
        if not isinstance(pattern, str) or not pattern or any(c not in '01' for c in pattern) or len(pattern) != r['length_bits']:
            raise ValueError('invalid pattern_bits or length_bits')
        if pattern not in groups and len(groups) >= max_patterns:
            raise ValueError(f'input exceeds max_patterns={max_patterns}')
        groups.setdefault(pattern, []).append(r)
    results, within, cross, missing = {}, [], [], 0
    for pattern, rows in groups.items():
        item = results[pattern] = diagnose_pairs(rows, modulus, fft_limit, max_lag, max_sparse_pairs)
        for value, n in item['within_component']['distance_histogram'].items():
            within.extend([int(value)]*n)
        for value, n in item['cross_component']['delta_histogram'].items():
            cross.extend([int(value)]*n)
        missing += item['cross_component']['missing_scalar_pairs']
    aggregate = {'within_component': _distance_summary(within, 'distance_histogram'),
                 'cross_component': _distance_summary(cross, 'delta_histogram')}
    aggregate['cross_component']['missing_scalar_pairs'] = missing
    return {'input_record_count': count, 'pattern_count': len(groups),
            'max_records': max_records, 'max_patterns': max_patterns,
            'all_patterns': aggregate, 'patterns': results}


class StreamSummary:
    """One-pass record accounting with exact, disk-backed histograms."""
    def __init__(self, modulus=N):
        if modulus < 2: raise ValueError('invalid modulus')
        self.modulus = modulus
        # Empty SQLite path requests a temporary on-disk database, removed on close.
        self.db = sqlite3.connect('')
        self.db.execute('CREATE TABLE counts (kind TEXT, value TEXT, n INTEGER, PRIMARY KEY(kind,value)) WITHOUT ROWID')
        self.db.execute('CREATE TABLE absolute_counts (kind TEXT, value TEXT, n INTEGER, PRIMARY KEY(kind,value)) WITHOUT ROWID')
        self.db.execute('CREATE TABLE ratios (kind TEXT, ratio TEXT, n INTEGER, PRIMARY KEY(kind,ratio)) WITHOUT ROWID')
        self.data = {'input_record_count': 0, 'within_component': self._empty(),
                     'cross_component': self._empty()}
        self.data['cross_component']['missing_scalar_pairs'] = 0

    @staticmethod
    def _empty():
        return {'count': 0, 'gcd': 0, 'residues': {str(m): [0]*m for m in range(2,65)}}

    def close(self): self.db.close()

    def add(self, r):
        pattern = r['pattern_bits']
        if not isinstance(pattern, str) or not pattern or any(c not in '01' for c in pattern) or len(pattern) != r['length_bits']:
            raise ValueError('invalid pattern_bits or length_bits')
        a, b = r['left'], r['right']
        def identity(x): return (str(x['walk_id']), str(x['component_id']), int(x['bit_offset']))
        ia, ib = identity(a), identity(b)
        if min(ia[2], ib[2]) < 0 or ia == ib: raise ValueError('invalid pair')
        self.data['input_record_count'] += 1
        if ia[:2] == ib[:2]:
            kind, value = 'within_component', ib[2]-ia[2]
        else:
            kind = 'cross_component'
            sa, sb = a.get('abs_scalar_hex'), b.get('abs_scalar_hex')
            if sa is None or sb is None:
                self.data[kind]['missing_scalar_pairs'] += 1
                return
            xa, xb = int(sa,16), int(sb,16)
            if not 0 <= xa < self.modulus or not 0 <= xb < self.modulus: raise ValueError('scalar out of range')
            value = (xb-xa) % self.modulus
        section = self.data[kind]
        section['count'] += 1
        section['gcd'] = math.gcd(section['gcd'], value)
        for m in range(2,65): section['residues'][str(m)][value % m] += 1
        self.db.execute('INSERT INTO counts VALUES(?,?,1) ON CONFLICT(kind,value) DO UPDATE SET n=n+1', (kind,str(value)))
        if value:
            self.db.execute('INSERT INTO absolute_counts VALUES(?,?,1) ON CONFLICT(kind,value) DO UPDATE SET n=n+1', (kind,str(abs(value))))

    def ratio_summary(self, kind):
        self.db.execute('DELETE FROM ratios WHERE kind=?', (kind,))
        prev = None
        distance_count = pair_count = 0
        for value, n in self.db.execute('SELECT value,n FROM absolute_counts WHERE kind=? ORDER BY length(value),value', (kind,)):
            current = int(value)
            if prev is not None:
                g = math.gcd(prev,current)
                fraction = f'{current//g}/{prev//g}'
                self.db.execute('INSERT INTO ratios VALUES(?,?,1) ON CONFLICT(kind,ratio) DO UPDATE SET n=n+1', (kind, fraction))
                pair_count += 1
            if n > 1:
                self.db.execute('INSERT INTO ratios VALUES(?,?,?) ON CONFLICT(kind,ratio) DO UPDATE SET n=n+excluded.n', (kind, '1/1', n-1))
                pair_count += n-1
            prev = current
            distance_count += n
        top = self.db.execute('SELECT ratio,n FROM ratios WHERE kind=? ORDER BY n DESC,ratio LIMIT 20', (kind,)).fetchall()
        return {'definition': 'ratios of adjacent nonzero absolute distances in sorted order; not all pairs',
                'distance_count': distance_count, 'pair_count': pair_count, 'ratios': dict(top),
                'other_pairs': pair_count-sum(n for _,n in top)}

    def write_json(self, out):
        # Emit histogram rows directly from SQLite: do not assemble a large dict.
        out.write('{"input_record_count":' + str(self.data['input_record_count']))
        out.write(',"scope":"all input records; no duplicate suppression; ratios use sorted adjacent distances; no FFT"')
        for kind, field in [('within_component','distance_histogram'),('cross_component','delta_histogram')]:
            out.write(',' + json.dumps(kind) + ':{')
            sections = self.data[kind]
            out.write(json.dumps('nearest_ratio_clustering')+':'+json.dumps(self.ratio_summary(kind))+',')
            for k, v in sections.items(): out.write(json.dumps(k)+':'+json.dumps(v)+',')
            out.write(json.dumps(field)+':{')
            first = True
            for value, n in self.db.execute('SELECT value,n FROM counts WHERE kind=?', (kind,)):
                if not first: out.write(',')
                out.write(json.dumps(value)+':'+str(n)); first = False
            out.write('}}')
        out.write('}\n')


def summarize_stream(records, modulus=N):
    """Convenience helper for small inputs; CLI streams JSON without materializing histograms."""
    import io
    summary = StreamSummary(modulus)
    try:
        for record in records: summary.add(record)
        out = io.StringIO(); summary.write_json(out)
        return json.loads(out.getvalue())
    finally: summary.close()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('positions_json', type=Path)
    ap.add_argument('--pairs-jsonl', action='store_true', help='input is JSONL match pairs; group by exact pattern_bits')
    ap.add_argument('--summary-only', action='store_true', help='stream global counts and adjacent ratios with disk-backed histograms; no FFT')
    ap.add_argument('--max-records', type=int, default=100000, help='maximum input records retained')
    ap.add_argument('--max-patterns', type=int, default=1000, help='maximum pattern groups retained')
    ap.add_argument('--max-input-bytes', type=int, default=128*1024*1024, help='maximum JSONL bytes read')
    ap.add_argument('--fft-limit', type=int, default=1 << 20, help='maximum individual walk span in bits')
    ap.add_argument('--max-lag', type=int, default=1024)
    ap.add_argument('--max-sparse-pairs', type=int, default=1000000, help='maximum occurrence pairs for sparse autocorrelation fallback')
    args = ap.parse_args()
    if args.summary_only:
        if not args.pairs_jsonl: ap.error('--summary-only requires --pairs-jsonl')
        summary = StreamSummary()
        try:
            with args.positions_json.open() as f:
                for line in f:
                    if line.strip(): summary.add(json.loads(line))
            summary.write_json(sys.stdout)
        finally: summary.close()
        return
    if args.pairs_jsonl:
        if args.positions_json.stat().st_size > args.max_input_bytes:
            raise ValueError(f'input exceeds max_input_bytes={args.max_input_bytes}')
        with args.positions_json.open() as f:
            records = (json.loads(line) for line in f if line.strip())
            result = diagnose_grouped(records, fft_limit=args.fft_limit, max_lag=args.max_lag,
                                      max_records=args.max_records, max_patterns=args.max_patterns, max_sparse_pairs=args.max_sparse_pairs)
    else:
        result = diagnose(json.loads(args.positions_json.read_text()), args.fft_limit, args.max_lag, args.max_sparse_pairs)
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
