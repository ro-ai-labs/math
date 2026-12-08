#!/usr/bin/env python3
import hashlib
import pathlib
import subprocess
import tempfile
import unittest

HERE = pathlib.Path(__file__).parent
DRIVER = HERE / 'extend_reference_walk.py'
EXE = '/tmp/reference_walk'

class ExtendWalkTest(unittest.TestCase):
    def test_extension_is_identical_to_direct_generation_and_resumable(self):
        with tempfile.TemporaryDirectory() as temp:
            root = pathlib.Path(temp)
            prefix, expected = root / 'prefix', root / 'expected'
            subprocess.run([EXE, '1', '16', str(prefix)], check=True)
            subprocess.run([EXE, '1', '56', str(expected)], check=True)
            command = ['python3', str(DRIVER), '--exe', EXE, '--prefix', str(prefix),
                       '--prefix-sha256', hashlib.sha256(prefix.read_bytes()).hexdigest(),
                       '--prefix-bits', '16', '--bits', '56', '--chunk', '16',
                       '--workers', '2', '--directory', str(root / 'extension')]
            subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
            output = root / 'extension' / 'g-reference.bits'
            self.assertEqual(output.read_bytes(), expected.read_bytes())
            subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
            self.assertEqual(output.read_bytes(), expected.read_bytes())

    def test_resume_rejects_corrupted_completed_chunk(self):
        with tempfile.TemporaryDirectory() as temp:
            root = pathlib.Path(temp)
            prefix = root / 'prefix'
            subprocess.run([EXE, '1', '16', str(prefix)], check=True)
            command = ['python3', str(DRIVER), '--exe', EXE, '--prefix', str(prefix),
                       '--prefix-sha256', hashlib.sha256(prefix.read_bytes()).hexdigest(),
                       '--prefix-bits', '16', '--bits', '32', '--chunk', '16',
                       '--workers', '1', '--directory', str(root / 'extension')]
            subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
            chunk = root / 'extension' / 'blocks' / '000000.bin'
            data = bytearray(chunk.read_bytes())
            data[0] ^= 1
            chunk.write_bytes(data)
            result = subprocess.run(command, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('corrupt completed chunk', result.stderr)

if __name__ == '__main__':
    unittest.main()
