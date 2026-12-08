#!/usr/bin/env python3
import argparse,collections,csv,hashlib,json,mmap
from contextlib import ExitStack
from pathlib import Path

ap=argparse.ArgumentParser();ap.add_argument('--manifest',required=True);ap.add_argument('--components',required=True);ap.add_argument('--minimum',type=int,default=71);ap.add_argument('--allow-incomplete',action='store_true');ap.add_argument('batches',nargs='+',type=Path);args=ap.parse_args()
shards=[]
for line in Path(args.manifest).read_text().splitlines():
 p,o,n,i=line.split();shards.append((p,int(o),int(n),int(i)))
components=json.loads(Path(args.components).read_text());count=(len(shards)+3)//4;processed=set();matches=set();checked=0
with ExitStack() as stack:
 streams=[]
 for r in components:
  f=stack.enter_context(open(r['path'],'rb'));d=stack.enter_context(mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)); streams.append((d,int(r['bit_offset']),int(r['bit_length'])))
 def read(c,p,n):
  d,base,length=streams[c];assert 0<=p<=length-n and 0<=n<=64
  byte,shift=divmod(base+p,8);v=int.from_bytes(d[byte:byte+(shift+n+7)//8],'big');return (v>>((-shift-n)%8))&((1<<n)-1)
 def extend(a,p,b,q):
  assert (a,p)!=(b,q) and read(a,p,64)==read(b,q,64)
  left=0
  while left<min(p,q):
   take=min(64,p-left,q-left);z=read(a,p-left-take,take)^read(b,q-left-take,take)
   if z:left+=(z&-z).bit_length()-1;break
   left+=take
  right=64;limit=min(streams[a][2]-p,streams[b][2]-q)
  while right<limit:
   take=min(64,limit-right);z=read(a,p+right,take)^read(b,q+right,take)
   if z:right+=take-z.bit_length();break
   right+=take
  return p-left,q-left,left+right
 for path in args.batches:
  assert path.name.startswith('batch') and path.suffix=='.tsv';num=int(path.stem[5:]);assert 0<=num<count and num not in processed;processed.add(num);begin=num*4;end=min(begin+4,len(shards))
  with path.open() as f:
   assert f.readline().strip()=='anchor_file\tanchor_offset\tquery_file\tquery_offset'
   for line in f:
    ai,ao,bi,bo=map(int,line.split());assert begin<=ai<end and begin<=bi<len(shards) and ao%8==0
    af,ab,al,a=shards[ai];bf,bb,bl,b=shards[bi]; assert 0<=ao<=al-64 and 0<=bo<=bl-64
    assert af==components[a]['path'] and bf==components[b]['path']
    p=ab*8+ao-int(components[a]['bit_offset']);q=bb*8+bo-int(components[b]['bit_offset'])
    x,y,n=extend(a,p,b,q);checked+=1
    if n>=args.minimum:matches.add((n,*sorted(((a,x),(b,y)))))
 complete=processed==set(range(count))
 if not complete and not args.allow_incomplete:raise ValueError('missing batches')
 by_pattern=collections.defaultdict(list);hist=collections.Counter();disjoint=0;ranked=[]
 N=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
 def occurrence(c,off):
  r=components[c];return {'component':r['component_id'],'offset':off,'first_step_start_scalar_hex':f"{(int(r['start_scalar_hex'],16)+off)%N:064x}"}
 for n,(a,x),(b,y) in sorted(matches,key=lambda z:(-z[0],z[1],z[2])):
  pattern=''.join(f'{read(a,x+i,min(64,n-i)):0{min(64,n-i)}b}' for i in range(0,n,64))
  if a==b and x+n>y:overlap=True
  else:overlap=False;disjoint+=1
  row={'length':n,'left':occurrence(a,x),'right':occurrence(b,y),'overlap':overlap}
  by_pattern[pattern].append(row);ranked.append(dict(pattern=pattern,**row));hist[n]+=1
 groups=sorted(({'pattern':k,'length':len(k),'pairs':v} for k,v in by_pattern.items()),key=lambda z:(-z['length'],z['pattern']))
 nonoverlap_patterns=[g for g in groups if any(not p['overlap'] for p in g['pairs'])]
 result={'complete':complete,'processed_batches':sorted(processed),'expected_batches':count,'shard_count':len(shards),'unordered_shard_pairs_including_self':len(shards)*(len(shards)+1)//2,'checked_candidates':checked,'minimum_length':args.minimum,'canonical_pairs':len(matches),'nonoverlap_pairs':disjoint,'unique_patterns':len(groups),'unique_nonoverlap_patterns':len(nonoverlap_patterns),'top_200_unique_nonoverlap_patterns_certified':complete and args.minimum<=71 and sum(1 for g in nonoverlap_patterns if g['length']>=71)>=200,'top_200_nonoverlap':[x for x in ranked if not x['overlap']][:200], 'top_200_overlap':[x for x in ranked if x['overlap']][:200], 'length_histogram':dict(sorted(hist.items(),reverse=True)),'top_200_nonoverlap_certified':complete and args.minimum<=71 and sum(1 for x in ranked if not x['overlap'] and x['length']>=71)>=200,'groups':groups,'manifest_sha256':hashlib.sha256(Path(args.manifest).read_bytes()).hexdigest(),'coverage_condition':'Complete output assumes each batch ran to completion with full triangular query limits; TSV rows alone do not prove this. Source streams must remain unchanged.'}
 print(json.dumps(result,indent=2))
