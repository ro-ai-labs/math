#!/usr/bin/env python3
"""IID return-gap moments for binary words; recurrence positions include overlaps."""
import argparse
import math

P = 2**256 - 2**32 - 977
GX = int('79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798', 16)
Q = (P - 1 - GX) / P

def moments(word, q=Q):
    m = len(word)
    if not m or set(word) - set('01'):
        raise ValueError('word must be a nonempty binary string')
    def prob(s):
        return math.prod(q if b == '1' else 1-q for b in s)
    pi = prob(word)
    overlaps = [(t, prob(word[-t:])) for t in range(1, m) if word[t:] == word[:-t]]
    cv = math.sqrt(1 + 2 * sum(value for _, value in overlaps) - (2*m-1)*pi)
    return 1/pi, cv/pi, cv, overlaps

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('words', nargs='*')
    args = parser.parse_args()
    print('P(bit=1) =', Q)
    for word in args.words:
        mu, sd, cv, overlaps = moments(word)
        print(f'{word}  mean={mu:.6f}  SD={sd:.6f}  CV={cv:.9f}  overlap_shifts={[x[0] for x in overlaps]}')
