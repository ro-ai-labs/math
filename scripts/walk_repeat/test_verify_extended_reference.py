#!/usr/bin/env python3
import hashlib
import pathlib
import subprocess
import tempfile
import unittest

HERE = pathlib.Path(__file__).parent
DRIVER = HERE / 'extend_reference_walk.py'
CHECKER = HERE / 'verify_extended_reference.py'
EXE = '/tmp/reference_walk'

class VerifyExtendedTest(unittest.TestCase):
    def test_detects_altered_assembled_segment(self):
        with tempfile.TemporaryDirectory() as temp:
            root = pathlib.Path(temp)
            prefix = root / 'prefix'
            subprocess.run([EXE, '1', '16', str(prefix)], check=True)
            run = root / 'walk'
            subprocess.run(['python3', str(DRIVER), '--exe', EXE,
                            '--prefix', str(prefix), '--prefix-sha256', hashlib.sha256(prefix.read_bytes()).hexdigest(),
                            '--prefix-bits', '16', '--bits', '56', '--chunk', '16',
                            '--workers', '2', '--directory', str(run)], check=True, stdout=subprocess.DEVNULL)
            command = ['python3', str(CHECKER), '--directory', str(run)]
            subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
            self.assertTrue((run / 'independent-verification.json').exists())
            (run / 'independent-verification.json').unlink()
            output = run / 'g-reference.bits'
            data = bytearray(output.read_bytes())
            data[3] ^= 1
            output.write_bytes(data)
            result = subprocess.run(command, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse((run / 'independent-verification.json').exists())

    def test_rejects_missing_completion(self):
        with tempfile.TemporaryDirectory() as temp:
            result = subprocess.run(['python3', str(CHECKER), '--directory', temp],
                                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse((pathlib.Path(temp) / 'independent-verification.json').exists())

if __name__ == '__main__':
    unittest.main()
