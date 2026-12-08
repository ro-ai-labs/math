import csv,gzip,json,subprocess,tempfile,unittest
from pathlib import Path
HERE=Path(__file__).parent
class LandmarkTest(unittest.TestCase):
 def test_hits_skips_multiple_and_censor(self):
  with tempfile.TemporaryDirectory() as t:
   p=Path(t); mf=p/'m.tsv'; inp=p/'x.json.gz'; out=p/'o.json'
   with mf.open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=['component_id','bit_length','start_scalar_hex'],delimiter='\t');w.writeheader();w.writerow(dict(component_id='x',bit_length=100,start_scalar_hex='01'))
   positions=[0,3,8,10,40,90]
   with gzip.open(inp,'wt') as f:json.dump({'kind':'real','patterns':[{'pattern_id':0,'pattern_bits':'1010','occurrences':[{'component_id':'x','bit_offset':z,'abs_scalar_hex':f'{z+1:064x}'} for z in positions]}]},f)
   subprocess.run(['python3',str(HERE/'landmark_jump_experiment.py'),'--input',str(inp),'--manifest',str(mf),'--jump','10','--half-width','2','--output',str(out)],check=True,stdout=subprocess.DEVNULL)
   c=json.loads(out.read_text())['counts'];self.assertEqual(c['eligible'],5);self.assertEqual(c['any_hit'],1);self.assertEqual(c['immediate_next_hit'],0);self.assertEqual(c['hit_after_skipping'],1);self.assertEqual(c['multiple_hits'],1);self.assertEqual(c['right_censored'],1)
if __name__=='__main__':unittest.main()
