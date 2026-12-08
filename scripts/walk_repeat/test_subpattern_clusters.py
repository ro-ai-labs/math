#!/usr/bin/env python3
import gzip,json,random,subprocess,tempfile,unittest
from pathlib import Path
from test_pattern_occurrence_closure import maximal_rows
HERE=Path(__file__).resolve().parent
class SubpatternTest(unittest.TestCase):
 def run_case(self,strings,threshold):
  rows=maximal_rows(strings,threshold)
  with tempfile.TemporaryDirectory() as d:
   root=Path(d);src=root/'in.gz';out=root/'out.json'
   with gzip.open(src,'wt') as f:
    for r in rows:f.write(json.dumps(r)+'\n')
   subprocess.run(['python3',str(HERE/'subpattern_clusters.py'),'--input',str(src),
    '--source-threshold',str(threshold),'--minimum',str(threshold),'--maximum','16',
    '--min-occurrences','2','--output',str(out)],check=True,capture_output=True)
   result=json.loads(out.read_text());got={x['pattern_bits']:x for x in result['clusters']}
   expected={}
   for i,s in enumerate(strings):
    for x in range(len(s)):
     for length in range(threshold,min(16,len(s)-x)+1):
      expected.setdefault(s[x:x+length],set()).add((str(i),x))
   expected={p:v for p,v in expected.items() if len(v)>=2}
   self.assertEqual(set(got),set(expected))
   for p,item in got.items():
    occ={(x['component_id'],x['bit_offset']) for x in item['occurrences']}
    self.assertEqual(occ,expected[p])
 def test_random(self):
  r=random.Random(938)
  for _ in range(20):self.run_case([''.join(r.choice('01') for _ in range(12)) for _ in range(3)],5)
 def test_three(self):
  p='0101101'; self.run_case(['0'+p+'0','1'+p+'1','0'+p+'1'],7)
if __name__=='__main__':unittest.main()
