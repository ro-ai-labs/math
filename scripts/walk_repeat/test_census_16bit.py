import collections, csv, os, pathlib, random, subprocess, tempfile, unittest

class CensusTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.build_dir = tempfile.TemporaryDirectory()
        cls.binary = os.path.join(cls.build_dir.name, 'census16')
        source = pathlib.Path(__file__).with_name('census_16bit.cpp')
        subprocess.run(['g++', '-std=c++17', '-O3', str(source), '-o', cls.binary], check=True)

    @classmethod
    def tearDownClass(cls):
        cls.build_dir.cleanup()

    def test_packed_overlap_and_tail(self):
        rng = random.Random(37647)
        for n in (16, 17, 23, 24, 25, 129, 1000):
            bits = ''.join(str(rng.randrange(2)) for _ in range(n))
            padded = bits + '1' * ((-n) % 8)
            with tempfile.TemporaryDirectory() as d:
                src = os.path.join(d, 'bits')
                out = os.path.join(d, 'counts.csv')
                with open(src, 'wb') as f:
                    f.write(bytes(int(padded[i:i+8],2) for i in range(0,len(padded),8)))
                subprocess.run([self.binary,src,str(n),out], check=True, stdout=subprocess.DEVNULL)
                with open(out) as f:
                    found = {row['pattern']:int(row['count']) for row in csv.DictReader(f) if int(row['count'])}
                expected = dict(collections.Counter(bits[i:i+16] for i in range(n-15)))
                self.assertEqual(found, expected, n)

if __name__ == '__main__': unittest.main()
