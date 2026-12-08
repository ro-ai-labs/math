#!/usr/bin/env python3
"""Validate complete comparison matches and export the shared JSONL schema."""
import argparse
from collections import Counter
from contextlib import ExitStack
import gzip
import hashlib
import io
import json
import mmap
from pathlib import Path

from distance_diagnostics import N, diagnose_grouped, summarize_stream


def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()

def write_gzip(path, records):
    with path.open('xb') as f, gzip.GzipFile(filename='', mode='wb', fileobj=f, mtime=0) as g, io.TextIOWrapper(g, encoding='utf8') as out:
        for r in records: out.write(json.dumps(r,separators=(',',':'))+'\n')

def write_json(path, data):
    with path.open('x') as out: json.dump(data,out,indent=2);out.write('\n')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--matches',type=Path,required=True)
    ap.add_argument('--components',type=Path,required=True)
    ap.add_argument('--output-dir',type=Path,required=True)
    args=ap.parse_args()
    r=json.loads(args.matches.read_text()); components=json.loads(args.components.read_text())
    if not r['complete'] or r['minimum_length'] != 71: raise ValueError('input is not a complete >=71-bit search')
    c={x['component_id']:x for x in components}
    if len(c)!=len(components): raise ValueError('duplicate component id')
    records=[];seen=set()
    with ExitStack() as stack:
        mapped={}
        def read(id,offset,width):
            spec=c[id]; start=int(spec['bit_offset'])+offset; total=int(spec['bit_length'])
            if offset<0 or width<0 or offset+width>total: raise ValueError('out-of-range occurrence')
            if id not in mapped:
                fd=stack.enter_context(open(spec['path'],'rb'))
                mapped[id]=stack.enter_context(mmap.mmap(fd.fileno(),0,access=mmap.ACCESS_READ))
            if not width:return 0
            i=start//8; shift=start%8; n=(shift+width+7)//8
            return (int.from_bytes(mapped[id][i:i+n],'big')>>(n*8-shift-width))&((1<<width)-1)
        for group in r['groups']:
            pattern=group['pattern']; length=group['length']
            if len(pattern)!=length or set(pattern)-{'0','1'} or length<71: raise ValueError('bad pattern')
            for pair in group['pairs']:
                if pair['length']!=length: raise ValueError('inconsistent length')
                sides=[]
                for name in ('left','right'):
                    inp=pair[name]; id=inp['component']; off=int(inp['offset']); spec=c[id]
                    if read(id,off,length)!=int(pattern,2): raise ValueError('input pattern mismatch')
                    scalar=spec.get('start_scalar_hex'); scalar=None if not scalar else (int(scalar,16)+off)%N
                    recorded=inp.get('first_step_start_scalar_hex')
                    if (None if recorded is None else int(recorded,16))!=scalar: raise ValueError('scalar label mismatch')
                    sides.append({'walk_id':spec['walk_id'],'component_id':id,'start_scalar_hex':spec.get('start_scalar_hex') or None,
                                  'bit_offset':off,'abs_scalar_hex':None if scalar is None else f'{scalar:064x}'})
                a,b=sides; ai,bi=a['component_id'],b['component_id'];ao,bo=a['bit_offset'],b['bit_offset']
                key=tuple(sorted(((ai,ao),(bi,bo))))
                if key in seen or key[0]==key[1]: raise ValueError('duplicate occurrence pair')
                seen.add(key)
                if ao>0 and bo>0 and read(ai,ao-1,1)==read(bi,bo-1,1): raise ValueError('not left maximal')
                if ao+length<int(c[ai]['bit_length']) and bo+length<int(c[bi]['bit_length']) and read(ai,ao+length,1)==read(bi,bo+length,1): raise ValueError('not right maximal')
                same=ai==bi; overlap=same and abs(bo-ao)<length
                if overlap!=pair['overlap']: raise ValueError('overlap mismatch')
                delta=None if a['abs_scalar_hex'] is None or b['abs_scalar_hex'] is None or same else (int(b['abs_scalar_hex'],16)-int(a['abs_scalar_hex'],16))%N
                records.append({'length_bits':length,'pattern_bits':pattern,'pattern_prefix':pattern[:64],
                                'ones_fraction':pattern.count('1')/length,
                                'alternating_fraction':sum(x!=y for x,y in zip(pattern,pattern[1:]))/(length-1),
                                'left':a,'right':b,'overlap':overlap,'distance_bits':bo-ao if same else None,
                                'delta_mod_n_hex':None if delta is None else f'{delta:064x}'})
    records.sort(key=lambda x:(-x['length_bits'],x['pattern_bits'],x['left']['component_id'],x['left']['bit_offset'],x['right']['component_id'],x['right']['bit_offset']))
    if len(records)!=r['canonical_pairs'] or len(set(x['pattern_bits'] for x in records))!=r['unique_patterns']:
        raise ValueError('pair or pattern total differs from source')
    hist=Counter(str(x['length_bits']) for x in records)
    if dict(hist)!=r['length_histogram']: raise ValueError('length histogram differs from source')
    threshold=r['top_200_nonoverlap'][-1]['length']
    top=[x for x in records if not x['overlap'] and x['length_bits']>=threshold]
    allsummary=summarize_stream(records); topsummary=summarize_stream(top)
    grouped=diagnose_grouped(top,fft_limit=4096,max_lag=1+max(int(v['bit_length']) for v in components))
    peaks=[]
    for pat,g in grouped['patterns'].items():
        a=g['occurrence_diagnostics']['autocorrelation']
        peaks.append({'pattern_bits':pat,'length_bits':len(pat),'pair_count':g['pair_count'],
                      'autocorrelation_status':a['status'],'peaks':a.get('peaks',[]),
                      'peaks_truncated':a.get('peaks_truncated',False)})
    args.output_dir.mkdir(parents=True,exist_ok=True)
    full=args.output_dir/'comparison_standard_pairs_ge71.jsonl.gz'
    top_path=args.output_dir/'comparison_standard_pairs_top200_threshold.jsonl.gz'
    write_gzip(full,records);write_gzip(top_path,top)
    meta={'source_matches_sha256':sha(args.matches),'source_components_sha256':sha(args.components),
          'validated_pairs':len(records),'unique_patterns':len(grouped['patterns']),
          'full_unique_patterns':r['unique_patterns'],'length_histogram':dict(hist),
          'top_200_threshold_bits':threshold,'pairs_at_or_above_threshold_including_ties':len(top),
          'matching_bits_checked_on_both_sources':True,'pair_maximality_checked':True,'scalar_labels_checked':True,
          'source_scope':r['coverage_condition'],'full_pairs_sha256':sha(full),'top_pairs_sha256':sha(top_path)}
    write_json(args.output_dir/'comparison_standard_diagnostics_all.json',allsummary)
    write_json(args.output_dir/'comparison_standard_diagnostics_top_threshold.json',{'metadata':meta,'distance_summary':topsummary,'pattern_peaks':peaks})
    print(json.dumps(meta,indent=2))

if __name__=='__main__':main()
