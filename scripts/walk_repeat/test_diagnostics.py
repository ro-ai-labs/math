import importlib.util
import pathlib
import unittest

P = pathlib.Path(__file__).with_name('distance_diagnostics.py')
spec = importlib.util.spec_from_file_location('distance_diagnostics', P)
module = importlib.util.module_from_spec(spec)
if P.exists():
    spec.loader.exec_module(module)


class DistanceDiagnosticsTest(unittest.TestCase):
    def test_adjacent_gaps_are_per_walk_and_not_cross_walk(self):
        result = module.diagnose({'a': [20, 1, 5, 11], 'b': [2, 8, 14]})
        self.assertEqual(result['gap_count'], 5)
        self.assertEqual(result['gap_histogram'], {'4': 1, '6': 3, '9': 1})
        self.assertEqual(result['gcd'], 1)
        self.assertEqual(result['residues']['3'], [4, 1, 0])

    def test_fft_counts_exact_unnormalized_pairs(self):
        result = module.diagnose({'a': [0, 2, 5, 7], 'b': [50, 52]}, fft_limit=64, max_lag=8)
        self.assertEqual(result['autocorrelation']['pair_counts'], [6, 0, 3, 1, 0, 2, 0, 1])

    def test_large_span_does_not_attempt_an_unbounded_fft(self):
        result = module.diagnose({'a': [0, 1000000000]}, fft_limit=1024, max_sparse_pairs=0)
        self.assertEqual(result['autocorrelation']['status'], 'sparse_pair_limit_exceeded')

    def test_duplicates_rejected(self):
        with self.assertRaises(ValueError):
            module.diagnose({'a': [0, 0]})


class PairDiagnosticsTest(unittest.TestCase):
    def test_separates_same_walk_d_and_cross_walk_delta(self):
        def side(w, c, off, scalar):
            return {'walk_id': w, 'component_id': c, 'bit_offset': off, 'abs_scalar_hex': f'{scalar:x}'}
        records = [
            {'length_bits': 9, 'pattern_bits': '101010101', 'left': side('a', 'one', 5, 15), 'right': side('a', 'one', 17, 27), 'overlap': False},
            {'length_bits': 9, 'pattern_bits': '101010101', 'left': side('a', 'one', 5, 15), 'right': side('b', 'two', 2, 4), 'overlap': False},
        ]
        result = module.diagnose_pairs(records, modulus=31)
        self.assertEqual(result['within_component']['distance_histogram'], {'12': 1})
        self.assertEqual(result['cross_component']['delta_histogram'], {'20': 1})
        self.assertEqual(result['cross_component']['residues']['3'], [0, 0, 1])

class GroupedDiagnosticsTest(unittest.TestCase):
    @staticmethod
    def pair(pattern, walk1, pos1, scalar1, walk2, pos2, scalar2):
        def side(w, pos, s):
            return {'walk_id': w, 'component_id': w, 'bit_offset': pos, 'abs_scalar_hex': s}
        return {'pattern_bits': pattern, 'length_bits': len(pattern), 'left': side(walk1,pos1,scalar1),
                'right': side(walk2,pos2,scalar2), 'overlap': False}

    def test_exact_pattern_grouping_and_missing_scalars(self):
        records = [self.pair('101', 'a', 1, '1', 'a', 7, '7'),
                   self.pair('100', 'a', 0, None, 'b', 2, '2'),
                   self.pair('101', 'a', 1, '1', 'a', 13, 'd')]
        got = module.diagnose_grouped(iter(records))
        self.assertEqual(set(got['patterns']), {'101', '100'})
        self.assertEqual(got['patterns']['101']['within_component']['distance_histogram'], {'6': 1, '12': 1})
        self.assertEqual(got['patterns']['101']['within_component']['nearest_ratio_clustering']['ratios'], {'2/1': 1})
        self.assertEqual(got['patterns']['100']['cross_component']['missing_scalar_pairs'], 1)
        self.assertEqual(got['patterns']['100']['cross_component']['count'], 0)
        self.assertEqual(got['all_patterns']['within_component']['distance_histogram'], {'6': 1, '12': 1})
        self.assertEqual(got['all_patterns']['cross_component']['missing_scalar_pairs'], 1)

    def test_rejects_bad_pattern_and_bounded_record_count(self):
        bad = self.pair('101', 'a', 1, '1', 'a', 2, '2')
        bad['length_bits'] = 2
        with self.assertRaises(ValueError): module.diagnose_grouped(iter([bad]))
        record = self.pair('101', 'a', 1, '1', 'a', 2, '2')
        with self.assertRaises(ValueError): module.diagnose_grouped(iter([record, record]), max_records=1)

    def test_single_group_rejects_different_same_length_patterns(self):
        records = [self.pair('101', 'a', 1, '1', 'b', 2, '2'),
                   self.pair('100', 'c', 1, '1', 'd', 2, '2')]
        with self.assertRaises(ValueError): module.diagnose_pairs(records)

class StreamingSummaryTest(unittest.TestCase):
    def test_summarizes_mixed_patterns_and_missing_scalars(self):
        pair = GroupedDiagnosticsTest.pair
        records = [pair('101','a',1,'1','a',7,'7'),
                   pair('100','b',3,None,'c',2,'2'),
                   pair('111','d',9,'1e','e',4,'5')]
        got = module.summarize_stream(iter(records), modulus=31)
        self.assertEqual(got['input_record_count'], 3)
        self.assertEqual(got['within_component']['distance_histogram'], {'6': 1})
        self.assertEqual(got['cross_component']['delta_histogram'], {'6': 1})
        self.assertEqual(got['cross_component']['missing_scalar_pairs'], 1)
        self.assertEqual(got['cross_component']['residues']['3'], [1, 0, 0])

    def test_stream_summary_validates_pattern(self):
        record = GroupedDiagnosticsTest.pair('101','a',1,'1','a',7,'7')
        record['pattern_bits'] = '10z'
        with self.assertRaises(ValueError): module.summarize_stream(iter([record]))

class SparseAndStreamingRatioTest(unittest.TestCase):
    def test_summary_nearest_ratios_include_multiplicity(self):
        pair = GroupedDiagnosticsTest.pair
        records = [pair('101','a',0,'0','a',2,'2'), pair('101','a',5,'5','a',11,'b'),
                   pair('100','b',0,'0','b',6,'6')]
        got = module.summarize_stream(records)['within_component']['nearest_ratio_clustering']
        self.assertEqual(got['pair_count'], 2)
        self.assertEqual(got['ratios'], {'3/1': 1, '1/1': 1})

    def test_sparse_peaks_when_fft_span_is_large(self):
        got = module.diagnose({'a':[0,100,103], 'b':[300,303]}, fft_limit=10, max_lag=105, max_sparse_pairs=10)
        auto = got['autocorrelation']
        self.assertEqual(auto['status'], 'ok_sparse')
        self.assertEqual(auto['peaks'], [{'lag':3,'pair_count':2}, {'lag':100,'pair_count':1}, {'lag':103,'pair_count':1}])

    def test_sparse_skips_when_pair_count_exceeds_limit(self):
        got = module.diagnose({'a':[0,100,103]}, fft_limit=10, max_sparse_pairs=2)
        self.assertEqual(got['autocorrelation']['status'], 'sparse_pair_limit_exceeded')
        self.assertEqual(got['autocorrelation']['candidate_pairs'], 3)

class BoundedFftTest(unittest.TestCase):
    def test_fft_output_does_not_allocate_requested_max_lag_when_span_is_small(self):
        import numpy as np
        from unittest.mock import patch
        zeros = np.zeros
        def bounded_zeros(size, *args, **kwargs):
            if size > 10000:
                raise AssertionError('attempted unnecessarily large allocation')
            return zeros(size, *args, **kwargs)
        with patch.object(np, 'zeros', side_effect=bounded_zeros):
            got = module.diagnose({'a': [0, 2]}, fft_limit=4096, max_lag=100000001)
        self.assertEqual(got['autocorrelation']['pair_counts'], [2,0,1])

if __name__ == '__main__':
    unittest.main()
