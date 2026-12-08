#!/usr/bin/env python3
"""Validate complete GPU selected-pattern scan and produce scalar-sorted gaps."""
import argparse
import csv
import gzip
import hashlib
import json
import mmap
import re
from collections import Counter
from contextlib import ExitStack
from pathlib import Path

N=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--dictionary',type=Path,required=True)
ap.add_argument('--manifest',type=Path,required=True)
ap.add_argument('--hits',type=Path,required=True)
ap.add_argument('--log',type=Path,required=True)
ap.add_argument('--output',type=Path,required=True)
ap.add_argument('--kind',choices=['real','null'],required=True)
a=ap.parse_args()
words=[]
for line in a.dictionary.read_text().splitlines():
 i,word=line.split('\t')
 if int(i)!=len(words) or not word or set(word)-{'0','1'}:raise ValueError('invalid dictionary')
 words.append(word)
if len(words)!=len(set(words)):raise ValueError('duplicate dictionary pattern')
with a.manifest.open(newline='') as f: rows=list(csv.DictReader(f,delimiter='\t'))
components={x['component_id']:x for x in rows}
if len(components)!=len(rows):raise ValueError('duplicate component id')
expected_bits=sum(int(x['bit_length']) for x in rows)
text=a.log.read_text()
completions=re.findall(r'^completed (\S+) bits (\d+) total_hits (\d+)$',text,re.M)
final=re.findall(r'^COMPLETE components (\d+) bits (\d+) matches (\d+)$',text,re.M)
if len(final)!=1 or int(final[0][0])!=len(rows) or int(final[0][1])!=expected_bits or len(completions)!=len(rows):raise ValueError('incomplete scan log')
if [x[0] for x in completions]!=[x['component_id'] for x in rows] or [int(x[1]) for x in completions]!=[int(x['bit_length']) for x in rows]:raise ValueError('wrong scanned components')
found=[[] for _ in words];seen=set();total=0
with ExitStack() as stack:
 mappings={}
 def mapping(name):
  if name not in mappings:
   h=stack.enter_context(Path(components[name]['path']).open('rb'))
   mappings[name]=stack.enter_context(mmap.mmap(h.fileno(),0,access=mmap.ACCESS_READ))
  return mappings[name]
 with a.hits.open(newline='') as f:
  for hit in csv.DictReader(f,delimiter='\t'):
   ident=int(hit['pattern_id']);name=hit['component_id'];offset=int(hit['bit_offset'])
   if not 0<=ident<len(words) or name not in components:raise ValueError('bad hit')
   key=(ident,name,offset)
   if key in seen:raise ValueError('duplicate occurrence')
   seen.add(key); word=words[ident]; c=components[name]
   if offset<0 or offset+len(word)>int(c['bit_length']):raise ValueError('boundary-crossing hit')
   absolute=int(c['bit_offset'])+offset;first,shift=divmod(absolute,8); count=(shift+len(word)+7)//8
   value=int.from_bytes(mapping(name)[first:first+count],'big')
   observed=(value>>(count*8-shift-len(word)))&((1<<len(word))-1)
   if observed!=int(word,2):raise ValueError('source bit verification failed')
   scalar=(int(c['start_scalar_hex'],16)+offset)%N
   found[ident].append({'walk_id':str(c['walk_id']),'component_id':name,'bit_offset':offset,'abs_scalar_hex':f'{scalar:064x}'})
   total+=1
if total!=int(final[0][2]):raise ValueError('hit count differs from completion log')
patterns=[]
for ident,word in enumerate(words):
 occur=sorted(found[ident],key=lambda x:(int(x['abs_scalar_hex'],16),x['component_id'],x['bit_offset']))
 scalars=[int(x['abs_scalar_hex'],16) for x in occur]
 patterns.append({'pattern_id':ident,'pattern_bits':word,'occurrence_count':len(occur),'occurrences':occur,
                  'gaps_ascending_decimal':[str(b-a) for a,b in zip(scalars,scalars[1:])],
                  'wrap_gap_decimal':str((scalars[0]-scalars[-1])%N) if len(scalars)>1 else None})
result={'kind':a.kind,'dictionary_sha256':hashlib.sha256(a.dictionary.read_bytes()).hexdigest(),
        'manifest_sha256':hashlib.sha256(a.manifest.read_bytes()).hexdigest(),
        'components':len(rows),'bits_scanned':expected_bits,'hit_count':total,
        'counts_by_pattern_multiplicity':dict(sorted(Counter(str(len(x)) for x in found).items(),key=lambda z:int(z[0]))),
        'note':('Null scalar values are positional labels, not ECDLP scalars for the synthetic data.' if a.kind=='null' else 'Actual secp256k1 scalar positions.'),
        'patterns':patterns}
with gzip.open(a.output,'wt') as f:json.dump(result,f,separators=(',',':'))
print(json.dumps({k:v for k,v in result.items() if k!='patterns'},indent=2))
