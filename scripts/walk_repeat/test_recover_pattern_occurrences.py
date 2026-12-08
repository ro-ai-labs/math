#!/usr/bin/env python3
import random
import unittest
from recover_pattern_occurrences import recover


def records_for(walks, threshold):
    out=[]
    for i,a in enumerate(walks):
        for j in range(i,len(walks)):
            b=walks[j]
            for x in range(len(a)):
                for y in range(x+1 if i==j else 0,len(b)):
                    if x and y and a[x-1]==b[y-1]:
                        continue
                    k=0
                    while x+k<len(a) and y+k<len(b) and a[x+k]==b[y+k]:
                        k+=1
                    if k>=threshold:
                        def endpoint(index,pos):
                            return {'walk_id':str(index),'component_id':str(index),
                                    'bit_offset':pos,'start_scalar_hex':f'{index+1:064x}'}
                        out.append({'pattern_bits':a[x:x+k],'length_bits':k,
                                    'left':endpoint(i,x),'right':endpoint(j,y)})
    return out


class RecoverTest(unittest.TestCase):
    def test_exhaustive(self):
        rng=random.Random(18)
        suites=[['001010101001','010101101010'],['0'*18,'0'*17,'0'*16]]
        suites.extend([[''.join(rng.choice('01') for _ in range(18)) for j in range(3)] for i in range(40)])
        for walks in suites:
            records=records_for(walks,3)
            if not records: continue
            got=recover(records,3)
            for pattern,observed in got.items():
                brute={(str(i),j) for i,s in enumerate(walks) for j in range(len(s)-len(pattern)+1)
                       if s[j:j+len(pattern)]==pattern}
                self.assertEqual(set(observed),brute,(walks,pattern))

if __name__=='__main__':
    unittest.main()
