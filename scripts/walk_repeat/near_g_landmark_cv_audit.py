#!/usr/bin/env python3
"""Exploratory component-held-out gap regularity for 32 patterns near G.

Training winner minimizes pooled within-component coefficient of variation.
The fixed SHA-256 split excludes both reflection-related G components. The
same selected pattern is evaluated against the matched null. Finite walk ends
censor gaps, so numbers are descriptive, not proofs or p-values.
"""
import collections
import gzip
import hashlib
import json
from pathlib import Path
import statistics

ROOT=Path(__file__).resolve().parent
R=ROOT/'results'/'selected_exact'
def split(name):
 return 'holdout' if hashlib.sha256(('g-landmarks-split-v1:'+name).encode()).digest()[0]&1 else 'train'
def read(name):
 with gzip.open(R/name,'rt') as f:return json.load(f)
def metrics(pattern,which,excluded=None):
 groups=collections.defaultdict(list)
 for o in pattern['occurrences']:
  name=o['component_id']
  if name in ('G-positive','G-negative') or name==excluded or split(name)!=which:continue
  groups[name].append(int(o['bit_offset']))
 gaps=[]
 for arr in groups.values():
  arr.sort();gaps.extend(y-x for x,y in zip(arr,arr[1:]))
 if not gaps:return None
 mean=statistics.mean(gaps);sd=statistics.pstdev(gaps)
 return {'gaps':len(gaps),'nonempty_components':len(groups),'mean':mean,'std':sd,'cv':sd/mean}
real=read('g-near32-real-summary.json.gz');null=read('g-near32-null-summary.json.gz')
if len(real['patterns'])!=32 or len(null['patterns'])!=32:raise ValueError('bad dictionary')
rows=[]
for a,b in zip(real['patterns'],null['patterns']):
 if a['pattern_id']!=b['pattern_id'] or a['pattern_bits']!=b['pattern_bits']:raise ValueError('dictionary mismatch')
 rows.append({'G_offset':a['pattern_id'],'pattern':a['pattern_bits'],
              'real_train':metrics(a,'train'),'real_holdout':metrics(a,'holdout'),
              'null_train':metrics(b,'train'),'null_holdout':metrics(b,'holdout')})
eligible=[r for r in rows if r['real_train'] and r['real_train']['gaps']>=100 and r['real_holdout'] and r['null_holdout']]
best=min(eligible,key=lambda r:r['real_train']['cv'])
gpositions=sorted(o['bit_offset'] for o in real['patterns'][best['G_offset']]['occurrences'] if o['component_id']=='G-positive')
ggaps=[b-a for a,b in zip(gpositions,gpositions[1:])]
ginfo={'occurrences':len(gpositions),'offsets':gpositions,'scalars':[o+1 for o in gpositions],'gaps':ggaps,'mean_gap':statistics.mean(ggaps) if ggaps else None,'std_gap':statistics.pstdev(ggaps) if ggaps else None}
def heldout_gaps(pattern):
 groups=collections.defaultdict(list)
 for o in pattern['occurrences']:
  name=o['component_id']
  if name in ('G-positive','G-negative') or split(name)!='holdout':continue
  groups[name].append(int(o['bit_offset']))
 result=[]
 for arr in groups.values():
  arr.sort();result.extend(y-x for x,y in zip(arr,arr[1:]))
 return result
jump=round(best['real_train']['mean']);window=50000000
def jump_check(pattern):
 gaps=heldout_gaps(pattern)
 return {'complete_gaps':len(gaps),'fixed_jump':jump,'window_each_side':window,
         'jump_window_low':jump-window,'jump_window_high':jump+window,
         'next_gap_in_jump_window':sum(abs(g-jump)<=window for g in gaps),
         'next_gap_in_first_100m':sum(g<=100000000 for g in gaps),
         'warning':'Only complete observed gaps; finite-walk truncation/censoring applies. The winner was selected from 32 overlapping candidates on real training walks.'}
jump_audit={'real_holdout':jump_check(real['patterns'][best['G_offset']]),
            'null_holdout':jump_check(null['patterns'][best['G_offset']])}

robust={'real_holdout_excluding_seed121':metrics(real['patterns'][best['G_offset']],'holdout','seed-121'),
        'null_holdout_excluding_seed121':metrics(null['patterns'][best['G_offset']],'holdout','seed-121'),
        'real_holdout_excluding_seed122':metrics(real['patterns'][best['G_offset']],'holdout','seed-122'),
        'null_holdout_excluding_seed122':metrics(null['patterns'][best['G_offset']],'holdout','seed-122')}
output={'status':'exploratory','pattern_selection':'Minimum pooled training CV among 32 overlapping near-G patterns, >=100 training gaps.',
        'split':'SHA-256 of g-landmarks-split-v1:<component>, low bit of first byte; 1=holdout, 0=train; G-positive and G-negative excluded.',
        'warning':'The anchor dictionary was chosen from G. Walk gaps are right-censored at finite component boundaries; selection and correlated patterns are not a calibrated statistical test. This does not recover a scalar.',
        'best':best,'best_G_positive':ginfo,'best_holdout_sensitivity':robust,'fixed_jump_check':jump_audit,'all_patterns':rows}
(R/'g-near32-cv-audit.json').write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps(best,indent=2))
