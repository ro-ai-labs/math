#!/usr/bin/env python3
import gzip
import json
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

HERE=Path(__file__).resolve().parent


def maximal_rows(strings,threshold):
    out=[]
    for i,a in enumerate(strings):
        for j in range(i,len(strings)):
            b=strings[j]
            for x in range(len(a)):
                for y in range(x+1 if i==j else 0,len(b)):
                    if x and y and a[x-1]==b[y-1]:continue
                    length=0
                    while x+length<len(a) and y+length<len(b) and a[x+length]==b[y+length]:length+=1
                    if length>=threshold:
                        def side(c,offset):
                            return {'walk_id':str(c),'component_id':str(c), 'bit_offset':offset,
                                    'abs_scalar_hex':f'{1000*(c+1)+offset:064x}'}
                        out.append({'pattern_bits':a[x:x+length],'length_bits':length,
                                    'left':side(i,x),'right':side(j,y)})
    return out


class OccurrenceClosureTest(unittest.TestCase):
    def run_case(self,strings,threshold):
        rows=maximal_rows(strings,threshold)
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);source=root/'in.gz';dest=root/'out.gz';summary=root/'summary.json'
            with gzip.open(source,'wt') as f:
                for row in rows:f.write(json.dumps(row)+'\n')
            subprocess.run(['python3',str(HERE/'pattern_occurrence_closure.py'),'--input',str(source),
                            '--output',str(dest),'--summary',str(summary),'--threshold',str(threshold)],
                           check=True,capture_output=True)
            with gzip.open(dest,'rt') as f:actual={x['pattern_bits']:x for x in map(json.loads,f)}
            for pattern,record in actual.items():
                brute={(str(i),pos) for i,s in enumerate(strings)
                       for pos in range(len(s)-len(pattern)+1) if s[pos:pos+len(pattern)]==pattern}
                found={(x['component_id'],x['bit_offset']) for x in record['occurrences']}
                self.assertEqual(found,brute)
            return actual

    def test_hidden_third_occurrence(self):
        pattern='0101101'
        actual=self.run_case(['0'+pattern+'0','1'+pattern+'1','0'+pattern+'1'],len(pattern))
        self.assertIn(pattern,actual)
        self.assertEqual(len(actual[pattern]['occurrences']),3)

    def test_random_small(self):
        r=random.Random(347)
        for _ in range(20):
            strings=[''.join(r.choice('01') for _ in range(14)) for _ in range(3)]
            self.run_case(strings,5)

if __name__=='__main__':unittest.main()
