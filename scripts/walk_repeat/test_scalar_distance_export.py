import csv
import gzip
import json
from pathlib import Path
import tempfile
import unittest
import scalar_distance_export as module


class ExportTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.manifest = self.root/'walks.tsv'
        self.input = self.root/'pairs.jsonl.gz'
        self.output = self.root/'out.tsv.gz'
        with self.manifest.open('w', newline='') as f:
            w = csv.writer(f, delimiter='\t')
            w.writerow(['walk_id', 'component_id', 'path', 'bit_offset', 'bit_length', 'start_scalar_hex'])
            w.writerow(['a', 'A', 'a.bin', '0', '100', f'{module.N-5:064x}'])
            w.writerow(['b', 'B', 'b.bin', '0', '100', f'{1:064x}'])
        self.record = {'length_bits': 2, 'pattern_bits': '01', 'alternating_fraction': 1.0,
            'left': {'walk_id':'a', 'component_id':'A', 'start_scalar_hex':f'{module.N-5:064x}', 'bit_offset':4, 'abs_scalar_hex':f'{module.N-1:064x}'},
            'right': {'walk_id':'b', 'component_id':'B', 'start_scalar_hex':f'{1:064x}', 'bit_offset':0, 'abs_scalar_hex':f'{1:064x}'},
            'delta_mod_n_hex':f'{2:064x}'}
    def tearDown(self):
        self.temp.cleanup()
    def write(self):
        with gzip.open(self.input, 'wt') as f:
            f.write(json.dumps(self.record)+'\n')
    def test_modular_wrap_and_labels(self):
        self.write()
        result = module.run(self.input, self.output, 'real', self.manifest)
        self.assertEqual(result['counts'], {'cross_component':1})
        with gzip.open(self.output, 'rt', newline='') as f:
            row = next(csv.DictReader(f, delimiter='\t'))
        self.assertEqual(int(row['integer_difference_right_minus_left_decimal']), 2-module.N)
        self.assertEqual(int(row['integer_absolute_distance_decimal']), module.N-2)
        self.assertEqual(int(row['directed_delta_mod_n_hex'],16), 2)
        self.assertEqual(int(row['shortest_signed_cyclic_displacement_decimal']), 2)
        self.assertEqual(int(row['shortest_cyclic_distance_decimal']), 2)
    def test_rejects_bad_scalar_or_out_of_bounds(self):
        for field,value in [('start_scalar_hex',f'{3:064x}'),('abs_scalar_hex',f'{3:064x}'),('bit_offset',99),('component_id','MISSING')]:
            original = self.record['left'][field]
            self.record['left'][field] = value
            self.write()
            with self.assertRaises((ValueError, KeyError)):
                module.run(self.input,self.output,'real',self.manifest)
            self.record['left'][field] = original

if __name__ == '__main__':
    unittest.main()
