#!/usr/bin/env python3
import random
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import convert_changes


class ConvertTest(unittest.TestCase):
    def test_unaligned_and_partial(self):
        rng = random.Random(93)
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for _ in range(600):
                length = rng.randrange(1, 500)
                start = rng.randrange(8)
                first = rng.randrange(2)
                raw = bytes(rng.randrange(256) for _ in range((length+start+7)//8))
                (root/'in').write_bytes(raw)
                spec = {'segments': [{'path': str(root/'in'), 'start_bit': start, 'bit_length': length}]}
                with patch.object(convert_changes, 'first_comparison', return_value=first):
                    convert_changes.convert(spec, 1, root/'out', chunk_bytes=7)
                source = ''.join(f'{v:08b}' for v in raw)[start:start+length]
                expected = str(first)
                current = first
                for bit in source:
                    current ^= int(bit)
                    expected += str(current)
                actual = ''.join(f'{v:08b}' for v in (root/'out').read_bytes())[:len(expected)]
                self.assertEqual(actual, expected)

    def test_join_and_initial_comparison(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root/'a').write_bytes(bytes([0b11010010]))
            (root/'b').write_bytes(bytes([0b00101101, 0]))
            spec = {'segments': [{'path': str(root/'a'), 'start_bit': 0, 'bit_length': 8},
                                 {'path': str(root/'b'), 'start_bit': 2, 'bit_length': 6}]}
            with patch.object(convert_changes, 'first_comparison', return_value=1):
                convert_changes.convert(spec, 1, root/'out')
            src = '11010010' + '101101'
            expected = '1'
            for c in src:
                expected += str(int(expected[-1]) ^ int(c))
            actual = ''.join(f'{v:08b}' for v in (root/'out').read_bytes())[:len(expected)]
            self.assertEqual(actual, expected)

if __name__ == '__main__':
    unittest.main()
