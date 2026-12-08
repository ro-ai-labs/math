import json
import hashlib
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).parent

class NullGeneratorTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.exe = Path(cls.tmp.name) / 'null_generator'
        subprocess.run(['c++', '-O2', '-std=c++17', str(HERE/'null_generator.cpp'), '-lcrypto', '-o', str(cls.exe)], check=True)

    @classmethod
    def tearDownClass(cls): cls.tmp.cleanup()

    def run_gen(self, name, seed=None, stream='walk-1', bits=10003):
        p = Path(self.tmp.name)/name
        cmd = [str(self.exe), '--bits', str(bits), '--output', str(p), '--stream', stream]
        if seed is not None: cmd += ['--seed', seed]
        run = subprocess.run(cmd, check=True, capture_output=True, text=True)
        return p.read_bytes(), json.loads(run.stdout)

    def test_seeded_reproduces_and_streams_differ(self):
        a, meta = self.run_gen('a', '11'*32)
        b, _ = self.run_gen('b', '11'*32)
        c, _ = self.run_gen('c', '11'*32, stream='walk-2')
        self.assertEqual(a, b)
        self.assertNotEqual(a, c)
        self.assertEqual(meta['mode'], 'aes256ctr_pseudorandom')
        self.assertEqual(len(a), 1251)
        self.assertEqual(a[-1]&31, 0)

    def test_seeded_output_matches_independent_field_comparisons(self):
        from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
        seed = '42' * 32
        stream = 'independent'
        got, meta = self.run_gen('independent', seed, stream=stream, bits=1000)
        key = hashlib.sha256(b'secp256k1-null-comparison-v1' + bytes.fromhex(seed) + stream.encode()).digest()
        enc = Cipher(algorithms.AES(key), modes.CTR(bytes(16))).encryptor()
        raw = enc.update(bytes(32 * 1001))
        p = 2**256 - 2**32 - 977
        values = [int.from_bytes(raw[i:i+32], 'big') for i in range(0, len(raw), 32)]
        self.assertTrue(all(x < p for x in values))
        bits = [int(b > a) for a, b in zip(values, values[1:])]
        expected = bytes(sum(bits[i+j] << (7-j) for j in range(8)) for i in range(0,1000,8))
        self.assertEqual(got, expected)
        self.assertEqual(meta['sha256'], hashlib.sha256(got).hexdigest())

    def test_os_random_and_comparison_bit_balance(self):
        bits, meta = self.run_gen('d', bits=1000000)
        self.assertEqual(meta['mode'], 'os_random')
        self.assertEqual(meta['values_accepted'], 1000001)
        self.assertLess(abs(sum(x.bit_count() for x in bits)-500000), 4000)

if __name__ == '__main__': unittest.main()
