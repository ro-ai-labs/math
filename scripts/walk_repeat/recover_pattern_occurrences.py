#!/usr/bin/env python3
"""Recover all occurrences of every listed repeat from exhaustive maximal pairs.

For every word P in the supplied exhaustive pairwise-maximal records, any
other occurrence paired with a known occurrence extends to some recorded
maximal common match. P occurs at equal shifts within both endpoints of that
record. Enumerating its substrings therefore recovers every occurrence of P,
including those participating in a longer maximal pair.
"""
import argparse
import bisect
import csv
import gzip
import hashlib
import json
import mmap
from contextlib import ExitStack
from pathlib import Path

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def recover(records, minimum=71):
    dictionary = {x['pattern_bits'] for x in records}
    lengths = sorted(set(map(len, dictionary)))
    if not dictionary or min(lengths) < minimum:
        raise ValueError('empty dictionary or pattern below exhaustive threshold')
    words = {length: set() for length in lengths}
    for pattern in dictionary:
        if set(pattern) - {'0','1'}:
            raise ValueError('non-binary pattern')
        words[len(pattern)].add(pattern)
    occurrences = {x: {} for x in dictionary}
    for row in records:
        full = row['pattern_bits']
        if len(full) != row['length_bits']:
            raise ValueError('record length mismatch')
        for size in lengths:
            if size > len(full):
                break
            for shift in range(len(full)-size+1):
                word = full[shift:shift+size]
                if word not in words[size]:
                    continue
                for side in ('left','right'):
                    endpoint = row[side]
                    offset = endpoint['bit_offset'] + shift
                    scalar = (int(endpoint['start_scalar_hex'],16) + offset) % N
                    key = (endpoint['component_id'], offset)
                    entry = {'walk_id': str(endpoint['walk_id']), 'component_id': key[0],
                             'bit_offset': offset, 'abs_scalar_hex': f'{scalar:064x}'}
                    prior = occurrences[word].setdefault(key, entry)
                    if prior != entry:
                        raise ValueError('conflicting metadata for occurrence')
    return occurrences


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--records',type=Path,required=True)
    ap.add_argument('--manifest',type=Path,required=True)
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--min-length',type=int,default=71)
    args=ap.parse_args()
    with gzip.open(args.records,'rt') as f:
        records=[json.loads(line) for line in f if line.strip()]
    with args.manifest.open(newline='') as f:
        entries=list(csv.DictReader(f,delimiter='\t'))
    by_component={x['component_id']:x for x in entries}
    if len(by_component)!=len(entries):
        raise ValueError('duplicate manifest component')
    occurrences = recover(records,args.min_length)
    output=[]; extras=[]
    with ExitStack() as stack:
        mappings={}
        def mapping(name):
            if name not in mappings:
                spec=by_component[name]
                src=stack.enter_context(open(spec['path'],'rb'))
                mm=stack.enter_context(mmap.mmap(src.fileno(),0,access=mmap.ACCESS_READ))
                mappings[name]=mm
            return mappings[name]
        for word, vals in sorted(occurrences.items(), key=lambda item:(-len(item[0]),item[0])):
            ordered=sorted(vals.values(),key=lambda x:(int(x['abs_scalar_hex'],16),x['component_id'],x['bit_offset']))
            if len(ordered)<2:
                raise ValueError('a repeat must have at least two occurrences')
            for v in ordered:
                spec=by_component[v['component_id']]
                i=v['bit_offset']; size=len(word)
                if i < 0 or i+size>int(spec['bit_length']):
                    raise ValueError('occurrence crosses component boundary')
                if int(v['abs_scalar_hex'],16)!=(int(spec['start_scalar_hex'],16)+i)%N:
                    raise ValueError('scalar position inconsistent')
                if v['walk_id'] != str(spec['walk_id']):
                    raise ValueError('walk identity inconsistent')
                absolute=int(spec['bit_offset'])+i
                first,bit=divmod(absolute,8)
                num=(bit+size+7)//8
                value=int.from_bytes(mapping(v['component_id'])[first:first+num],'big')
                observed=(value>>(num*8-bit-size))&((1<<size)-1)
                if observed != int(word,2):
                    raise ValueError('mismatch with packed source')
            values=[int(v['abs_scalar_hex'],16) for v in ordered]
            item={'pattern_bits':word,'length_bits':len(word),'occurrence_count':len(ordered),
                  'occurrences':ordered,'gaps_ascending_decimal':[str(b-a) for a,b in zip(values,values[1:])],
                  'wrap_gap_decimal':str((values[0]-values[-1])%N)}
            output.append(item)
            if len(ordered)>2: extras.append(item)
    summary={'complete_if_input_exhaustive':True,'minimum_exhaustive_bits':args.min_length,
             'source_records_sha256':hashlib.sha256(args.records.read_bytes()).hexdigest(),
             'manifest_sha256':hashlib.sha256(args.manifest.read_bytes()).hexdigest(),
             'dictionary_patterns':len(output),'occurrence_count':sum(x['occurrence_count'] for x in output),
             'patterns_with_more_than_two_occurrences':len(extras),
             'extra_occurrence_examples':extras[:20], 'patterns':output,
             'method':'Every occurrence pairs with a known occurrence and extends to a recorded maximal pair; enumerate all dictionary substrings at the same shift of that pair.'}
    args.output.write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps({k:v for k,v in summary.items() if k not in ('patterns','extra_occurrence_examples')},indent=2))

if __name__=='__main__':
    main()
