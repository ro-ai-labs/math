#!/usr/bin/env python3
"""Independent arithmetic regression for the fixed-G comparison generator."""
import pathlib, subprocess, tempfile, unittest

p = 2**256 - 2**32 - 977
gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def add(a,b):
    if a is None: return b
    if b is None: return a
    x,y=a; u,v=b
    if x==u and (y+v)%p==0: return None
    m=((v-y)*pow(u-x,-1,p) if a!=b else 3*x*x*pow(2*y,-1,p))%p
    z=(m*m-x-u)%p
    return z,(m*(x-z)-y)%p

def expected(start,count):
    q=None; a=(gx,gy); n=start
    while n:
        if n&1: q=add(q,a)
        a=add(a,a); n//=2
    bits=[]
    for _ in range(count):
        bits.append(int(q[0]>gx)); q=add(q,(gx,gy))
    return bytes(sum(bits[i+j] << (7-j) for j in range(8)) for i in range(0,count,8))

class ReferenceWalkTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.exe = pathlib.Path(cls.tmp.name) / 'reference_walk'
        source = pathlib.Path(__file__).with_name('reference_walk.cpp')
        subprocess.run(['g++', '-O3', '-std=c++17', '-Wno-deprecated-declarations',
                        str(source), '-lcrypto', '-o', str(cls.exe)], check=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_independent_curve_arithmetic(self):
        for start,count in [(1,1032),(999993,1032),(9999999993,1032)]:
            with self.subTest(start=start):
                out=pathlib.Path(self.tmp.name)/f'{start}.bin'
                subprocess.run([str(self.exe),str(start),str(count),str(out)],check=True)
                self.assertEqual(out.read_bytes(), expected(start,count))

if __name__ == '__main__':
    unittest.main()
