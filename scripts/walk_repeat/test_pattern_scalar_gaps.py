import gzip
import json
from pathlib import Path
import tempfile
import unittest
import analyze_all_substring_gaps as substrings
import analyze_pattern_scalar_gaps as gaps

class PatternScalarGapTests(unittest.TestCase):
    def test_linear_wrap_and_substrings(self):
        pattern='0'*70+'10110'
        def side(component,start,offset):
            return {'walk_id':component,'component_id':component,'start_scalar_hex':f'{start:x}',
                    'bit_offset':offset,'abs_scalar_hex':f'{start+offset:x}'}
        row={'pattern_bits':pattern,'length_bits':len(pattern),
             'left':side('a',100,3),'right':side('b',900,7)}
        with tempfile.TemporaryDirectory() as d:
            root=Path(d); source=root/'in.jsonl.gz'; result=root/'gaps.tsv.gz'
            with gzip.open(source,'wt') as f:f.write(json.dumps(row)+'\n')
            summary=gaps.run(source,result,'real')
            self.assertEqual(summary['nonwrap_gaps']['minimum_decimal'],'804')
            self.assertEqual(summary['wrap_gaps']['minimum_decimal'],str(gaps.N-804))
            summary2=substrings.analyze(source)
            self.assertEqual(summary2['distinct_repeated_strings_at_least_71'],15)
            self.assertEqual(summary2['distinct_nonwrap_scalar_gaps'],1)
            self.assertEqual(summary2['largest_gap_multiplicity'],15)
    def test_rejects_bad_scalar(self):
        row={'pattern_bits':'0'*71,'left':{'start_scalar_hex':'01','bit_offset':1,'abs_scalar_hex':'03','component_id':'a','walk_id':'a'}}
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/'in.gz'
            with gzip.open(path,'wt') as f:f.write(json.dumps(row)+'\n')
            with self.assertRaises(ValueError):gaps.load(path)
if __name__=='__main__':unittest.main()
