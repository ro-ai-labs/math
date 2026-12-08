import csv,json,random,subprocess,tempfile,unittest
from pathlib import Path
D=Path(__file__).resolve().parent
BIN=D/'repeat_sa'

def oracle(strings):
 out=[]
 for a,s in enumerate(strings):
  for i in range(len(s)):
   for b in range(a,len(strings)):
    t=strings[b]
    for j in range(i+1 if a==b else 0,len(t)):
     n=0
     while i+n<len(s) and j+n<len(t) and s[i+n]==t[j+n]:n+=1
     if n and (i==0 or j==0 or s[i-1]!=t[j-1]):
      overlap=a==b and max(i,j)<min(i+n,j+n)
      out.append((n,a,i,b,j,overlap))
 return sorted(out,reverse=True)

def run(strings,top=200,threshold=1):
 with tempfile.TemporaryDirectory() as tmp:
  d=Path(tmp);manifest=d/'manifest.tsv'
  with manifest.open('w') as f:
   w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['walk_id','component_id','path','bit_offset','bit_length','start_scalar_hex'])
   for i,s in enumerate(strings):
    p=d/f'{i}.bin'; bits=s+'0'*((-len(s))%8);p.write_bytes(bytes(int(bits[k:k+8],2) for k in range(0,len(bits),8)))
    w.writerow([f'w{i}',f'c{i}',str(p),0,len(s),f'{i+1:x}'])
  output=d/'result.json';alloutput=d/'all.jsonl'
  subprocess.run([str(BIN),'--manifest',str(manifest),'--output',str(output),'--top',str(top),'--min-length',str(threshold),'--all-output',str(alloutput)],check=True)
  r=json.loads(output.read_text());allrecs=[json.loads(line) for line in alloutput.read_text().splitlines()]
  for x in allrecs:
   a,b=x['left'],x['right'];ai=int(a['component_id'][1:]);bi=int(b['component_id'][1:]);p=a['bit_offset'];q=b['bit_offset'];n=x['length_bits'];bits=strings[ai][p:p+n]
   assert x['pattern_bits']==bits and x['ones_fraction']==bits.count('1')/n
   assert x['alternating_fraction']==(sum(a!=b for a,b in zip(bits,bits[1:]))/(n-1) if n>1 else None)
   assert x['distance_bits']==(q-p if ai==bi else None)
   modulus=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
   assert int(a['start_scalar_hex'],16)==ai+1 and int(b['start_scalar_hex'],16)==bi+1
   assert int(x['delta_mod_n_hex'],16)==((bi+1+q)-(ai+1+p))%modulus
  def convert(x):
   a,b=x['left'],x['right'];return(x['length_bits'],int(a['component_id'][1:]),a['bit_offset'],int(b['component_id'][1:]),b['bit_offset'],x['overlap'])
  return r,[convert(x) for x in allrecs]

class RepeatTests(unittest.TestCase):
 def test_single_and_multiple(self):
  for strings in [['0101010'],['1111111'],['01001','00101'],['0','0'],['01','10'],['1010','1010']]:
   with self.subTest(strings=strings):
    _,actual=run(strings);self.assertEqual(sorted(actual,reverse=True),oracle(strings))
 def test_random(self):
  rng=random.Random(44)
  for _ in range(100):
   strings=[''.join(rng.choice('01') for _ in range(rng.randrange(1,13))) for _ in range(rng.randrange(1,4))]
   _,actual=run(strings);self.assertEqual(sorted(actual,reverse=True),oracle(strings),strings)
 def test_file_bit_offsets_and_invalid_ranges(self):
  with tempfile.TemporaryDirectory() as tmp:
   d=Path(tmp);(d/'b.bin').write_bytes(bytes([0b11010110,0b11010000]));manifest=d/'m.tsv'
   manifest.write_text('walk_id\tcomponent_id\tpath\tbit_offset\tbit_length\tstart_scalar_hex\nW\tC\t'+str(d/'b.bin')+'\t2\t10\t1\n')
   out=d/'out.json';allout=d/'all.jsonl'
   subprocess.run([str(BIN),'--manifest',str(manifest),'--output',str(out),'--min-length','1','--all-output',str(allout)],check=True)
   actual=[(x['length_bits'],0,x['left']['bit_offset'],0,x['right']['bit_offset'],x['overlap']) for x in map(json.loads,allout.read_text().splitlines())]
   self.assertEqual(sorted(actual,reverse=True),oracle(['0101101101']))
   manifest.write_text(manifest.read_text().replace('\t2\t10\t','\t10\t10\t'))
   self.assertNotEqual(subprocess.run([str(BIN),'--manifest',str(manifest),'--output',str(out)],stderr=subprocess.DEVNULL).returncode,0)
 def test_crlf_and_empty_scalar(self):
  with tempfile.TemporaryDirectory() as tmp:
   d=Path(tmp);(d/'b.bin').write_bytes(bytes([0b01010101]));manifest=d/'m.tsv'
   with manifest.open('w',newline='') as f:
    w=csv.writer(f,delimiter='\t');w.writerow(['walk_id','component_id','path','bit_offset','bit_length','start_scalar_hex']);w.writerow(['w','c',str(d/'b.bin'),0,8,''])
   out=d/'out.json';subprocess.run([str(BIN),'--manifest',str(manifest),'--output',str(out)],check=True)
   result=json.loads(out.read_text());self.assertIsNone(result['top_overlapping'][0]['left']['abs_scalar_hex']);self.assertIsNone(result['top_overlapping'][0]['delta_mod_n_hex'])
 def test_no_length_cap(self):
  strings=['01'*100+'001','01'*100+'111']
  result,_=run(strings,top=2,threshold=190)
  self.assertGreaterEqual(result['top_disjoint'][0]['length_bits'],200)
 def test_threshold_top(self):
  strings=['01010101011','01010110101'];result,actual=run(strings,top=2,threshold=3)
  expected=oracle(strings);self.assertEqual(sorted(actual,reverse=True),[x for x in expected if x[0]>=3]);
  for cat,flag in [('top_overlapping',True),('top_disjoint',False)]:
   got=result[cat]; e=[x[0] for x in expected if x[-1]==flag][:2];self.assertEqual([x['length_bits'] for x in got],e)

if __name__=='__main__':unittest.main()
