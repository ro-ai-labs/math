#!/usr/bin/env python3
"""Write a human-readable report for a completed fixed-x(G) bitstream analysis."""
import argparse
import hashlib
import json
from pathlib import Path
from summarize_fixed_reference_patterns import Q, summary, null_word_moments


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('bitstream',type=Path)
    p.add_argument('analysis',type=Path)
    p.add_argument('report',type=Path)
    args=p.parse_args()
    r=summary(json.loads(args.analysis.read_text()))
    n=r['nbits']
    if args.bitstream.stat().st_size != (n+7)//8:
        raise ValueError('bitstream byte size does not match the number of bits')
    h=hashlib.sha256()
    with args.bitstream.open('rb') as f:
        while block:=f.read(4*1024*1024): h.update(block)
    lines=['# Fixed x(G) comparison experiment', '',
      f'- Bitstream: `{args.bitstream.name}`, {n:,} bits, {args.bitstream.stat().st_size:,} bytes.',
      f'- SHA-256: `{h.hexdigest()}`.',
      '- Bit offset i corresponds to scalar k = i + 1 and equals 1 iff x(kG) > x(G); bits are packed most-significant-bit first.',
      f'- Ones: {r["ones"]:,} ({100*r["one_fraction"]:.8f}%); zeros: {n-r["ones"]:,}.',
      f'- Independent uniform-field threshold baseline for ones: {100*Q:.8f}%. Actual curve-point x values have quadratic-character weighting, and independence is an unproved comparison model.', '',
      '## Longest constant runs', '', '| Bit | Length | First bit offset | First scalar |', '|---:|---:|---:|---:|']
    for bit in '01':
        x=r['runs'][bit];lines.append(f'| {bit} | {x["maximum"]:,} | {x["maximum_offset"]:,} | {x["maximum_offset"]+1:,} |')
    lines+=['', '## Most frequent overlapping words', '', '| Length | Pattern | Count | IID field-null expected count |', '|---:|:---|---:|---:|']
    for width in ('8','16','24'):
        for item in r['words'][width]['top'][:5]:
            expected,_=null_word_moments(item['pattern'],n,Q)
            lines.append(f'| {width} | `{item["pattern"]}` | {item["count"]:,} | {expected:,.1f} |')
    lines+=['', '## Lag comparisons', '',f'Under the independent-field null, equal-bit frequency is {r["iid_field_null_lag_match_probability"]:.9f}.', '', '| Lag | Equal-bit frequency | Pairs |', '|---:|---:|---:|']
    for lag,x in r['lags'].items(): lines.append(f'| {lag} | {1-x["mismatches"]/x["pairs"]:.9f} | {x["pairs"]:,} |')
    lines+=['', '## Exploratory deviations among all 256 eight-bit words', '', 'The following standardized deviations include exact overlap covariance under the independent-field null. They are selected maxima across 256 correlated patterns, not corrected significance tests.', '', '| Pattern | Observed | Null expected | Standard deviations |', '|:---|---:|---:|---:|']
    for x in r['eight_bit_deviations'][:10]: lines.append(f'| `{x["pattern"]}` | {x["observed"]:,} | {x["expected"]:,.1f} | {x["z"]:.3f} |')
    lines+=['', 'These observations describe this finite prefix; they do not prove randomness, periodicity, or a method for recovering a scalar.', '']
    args.report.write_text('\n'.join(lines))

if __name__ == '__main__': main()
