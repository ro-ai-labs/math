import hashlib,json,random,subprocess,sys,tempfile,unittest
from pathlib import Path
SCRIPT=Path(__file__).resolve().with_name('watch_after_g_32.py')
PATTERN='11101001101101110000001101010010'
def pack(bits): return bytes(int(bits[i:i+8],2) for i in range(0,len(bits),8))
class WatchTest(unittest.TestCase):
 def test_boundaries_resume_and_gaps(self):
  rng=random.Random(93811); bits=list(''.join(str(rng.randrange(2)) for _ in range(192)))
  for off in (1,50,125,160):bits[off:off+32]=PATTERN
  bits=''.join(bits)
  with tempfile.TemporaryDirectory() as td:
   d=Path(td); (d/'blocks').mkdir(); prefix=d/'prefix.bits'; prefix.write_bytes(pack(bits[:64]))
   metadata={'prefix':str(prefix),'prefix_bits':64,'prefix_sha256':hashlib.sha256(prefix.read_bytes()).hexdigest(),'chunk_bits':64,'total_bits':192}
   (d/'metadata.json').write_text(json.dumps(metadata)); state=d/'watch.json'
   def run():
    p=subprocess.run([sys.executable,str(SCRIPT),'--metadata',str(d/'metadata.json'),'--state',str(state)],capture_output=True,text=True)
    self.assertEqual(p.returncode,0,p.stderr); return json.loads(state.read_text())
   def block(i):
    data=pack(bits[64+i*64:128+i*64]); (d/'blocks'/f'{i:06}.bin').write_bytes(data); (d/'blocks'/f'{i:06}.sha256').write_text(hashlib.sha256(data).hexdigest()+'\n')
   block(1)
   a=run(); self.assertEqual(a['processed_bits'],64)
   block(0)
   b=run(); expected=[i for i in range(len(bits)-31) if bits[i:i+32]==PATTERN]
   self.assertEqual(b['hit_offsets'],expected); self.assertEqual(b['processed_bits'],192)
   self.assertEqual(b['scalar_positions'],[i+1 for i in expected]); self.assertEqual(b['gaps'],[y-x for x,y in zip(expected,expected[1:])])
   self.assertEqual(run()['hit_offsets'],expected)
 def test_hash_failure_stops_before_chunk(self):
  with tempfile.TemporaryDirectory() as td:
   d=Path(td); (d/'blocks').mkdir(); prefix=d/'prefix'; prefix.write_bytes(b'\x11'*8)
   (d/'metadata.json').write_text(json.dumps({'prefix':str(prefix),'prefix_bits':64,'prefix_sha256':hashlib.sha256(prefix.read_bytes()).hexdigest(),'chunk_bits':64,'total_bits':128}))
   (d/'blocks'/'000000.bin').write_bytes(b'\xff'*8); (d/'blocks'/'000000.sha256').write_text('0'*64+'\n')
   p=subprocess.run([sys.executable,str(SCRIPT),'--metadata',str(d/'metadata.json'),'--state',str(d/'watch.json')],capture_output=True,text=True)
   self.assertNotEqual(p.returncode,0); self.assertEqual(json.loads((d/'watch.json').read_text())['processed_bits'],64)
if __name__=='__main__':unittest.main()
