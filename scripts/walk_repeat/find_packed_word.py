#!/usr/bin/env python3
"""Find every occurrence of a selected MSB-first pattern in packed data.

For length >= 16, an 8-bit-aligned internal anchor finds candidates for each
of the 8 start alignments; full bits are verified before positions are saved.
"""
import argparse
import csv
import json
import mmap
from pathlib import Path

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--bits',type=Path,required=True)
ap.add_argument('--bit-length',type=int,required=True)
ap.add_argument('--start-offset',type=int,default=0)
ap.add_argument('--pattern-length',type=int,default=32)
ap.add_argument('--output-csv',type=Path,required=True)
ap.add_argument('--summary',type=Path,required=True)
a=ap.parse_args()
if a.pattern_length<16 or a.start_offset<0 or a.start_offset+a.pattern_length>a.bit_length:ap.error('invalid pattern length or offset')

def getbits(mm, start, width):
 byte, shift=divmod(start,8); count=(shift+width+7)//8
 x=int.from_bytes(mm[byte:byte+count],'big')
 return (x>>(count*8-shift-width))&((1<<width)-1)

with a.bits.open('rb') as f,mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as mm:
 if len(mm)*8<a.bit_length:raise ValueError('bit length exceeds file')
 target=getbits(mm,a.start_offset,a.pattern_length)
 pattern=f'{target:0{a.pattern_length}b}'
 anchors=[];hits=[]
 anchor_width=((a.pattern_length-7)//8)*8
 if anchor_width<8:raise ValueError('pattern too short')
 for shift in range(8):
  # shift is the number of bits from the pattern start to its first byte boundary.
  anchor=int(pattern[shift:shift+anchor_width],2).to_bytes(anchor_width//8,'big')
  cursor=0
  while True:
   cursor=mm.find(anchor,cursor)
   if cursor<0:break
   start=8*cursor-shift
   if start>=0 and start+a.pattern_length<=a.bit_length and getbits(mm,start,a.pattern_length)==target:
    hits.append(start)
   cursor+=1
 hits.sort()
 if len(hits)!=len(set(hits)):raise AssertionError('duplicate start')
 if a.start_offset not in hits:raise AssertionError('anchor not found')
with a.output_csv.open('w',newline='') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow(['occurrence','bit_offset','starting_scalar','gap_from_previous'])
 for i,off in enumerate(hits):w.writerow([i,off,off+1,'' if i==0 else off-hits[i-1]])
summary={'pattern_bits':pattern,'start_bit_offset':a.start_offset,'first_scalar':a.start_offset+1,
 'n_bits':a.bit_length,'total_occurrences':len(hits), 'first_occurrences':[{'bit_offset':x,'scalar':x+1} for x in hits[:10]],
 'next_three_gaps':[hits[i+1]-hits[i] for i in range(min(3,len(hits)-1))],
 'note':'All occurrences include overlaps. Scalar k equals bit_offset+1 in this G-based stream.'}
a.summary.write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
