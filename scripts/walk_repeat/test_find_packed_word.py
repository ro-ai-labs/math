#!/usr/bin/env python3
import csv
import json
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

class FindPackedWord(unittest.TestCase):
 def test_all_alignments_boundaries_and_partial_bytes(self):
  rng=random.Random(137)
  with tempfile.TemporaryDirectory() as d:
   root=Path(d)
   for width in (16,24,32,41):
    for offset in range(8):
     bits=''.join(str(rng.randrange(2)) for _ in range(403))
     anchor=bits[offset:offset+width]
     bits=bits[:160]+anchor+bits[160+width:]
     # Store nonzero unused padding bits; they must never be reported.
     raw=bits+'1'*((-len(bits))%8)
     source=root/'in.bin';source.write_bytes(bytes(int(raw[i:i+8],2) for i in range(0,len(raw),8)))
     out=root/'hits.csv';summary=root/'summary.json'
     subprocess.run(['python3',str(Path(__file__).with_name('find_packed_word.py')),'--bits',str(source),
      '--bit-length',str(len(bits)),'--start-offset',str(offset),'--pattern-length',str(width),
      '--output-csv',str(out),'--summary',str(summary)],check=True,stdout=subprocess.DEVNULL)
     with out.open(newline='') as f:hits=[int(x['bit_offset']) for x in csv.DictReader(f)]
     expected=[i for i in range(len(bits)-width+1) if bits[i:i+width]==anchor]
     self.assertEqual(hits,expected)

if __name__=='__main__':unittest.main()
