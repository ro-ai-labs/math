import hashlib, json, os, time
import numpy as np

P = 2**256 - 2**32 - 977
GX = int('79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798', 16)
N = 10_000_000_000
SEED = 20261207
THRESHOLD = (P - 1 - GX) * 2**64 // P
CHUNK = 16_000_000
OUT = '/tmp/ecc-g16-null/control.bits'
PART = OUT + '.partial'
meta = {'n_bits': N, 'seed': SEED, 'numpy_version': np.__version__, 'generator': 'numpy.random.PCG64.random_raw', 'threshold_u64': str(THRESHOLD), 'probability_as_fraction': f'{THRESHOLD}/18446744073709551616', 'bit_order': 'big', 'word': 'one iff raw uint64 < threshold', 'true_q_rational_numerator': str(P - 1 - GX), 'true_q_rational_denominator': str(P), 'note': 'Pseudorandom iid Bernoulli approximation; effective one probability differs from exact rational by less than 2^-64.'}
rng = np.random.Generator(np.random.PCG64(SEED))
start = time.monotonic()
ones = 0
with open(PART, 'xb', buffering=4*1024*1024) as f:
    for i in range(0, N, CHUNK):
        n = min(CHUNK, N-i)
        mask = rng.bit_generator.random_raw(n) < np.uint64(THRESHOLD)
        ones += int(np.count_nonzero(mask))
        f.write(np.packbits(mask, bitorder='big').tobytes())
        if (i // CHUNK + 1) % 100 == 0:
            print(f'generated {i+n:,} bits in {time.monotonic()-start:.1f}s', flush=True)
    f.flush()
    os.fsync(f.fileno())
os.replace(PART, OUT)
meta['generation_seconds'] = time.monotonic()-start
meta['ones_generation'] = ones
h=hashlib.sha256()
lut=np.unpackbits(np.arange(256,dtype=np.uint8)[:,None],axis=1).sum(axis=1).astype(np.uint8)
read_ones=0
size=0
with open(OUT,'rb', buffering=4*1024*1024) as f:
    while True:
        chunk=f.read(16*1024*1024)
        if not chunk: break
        h.update(chunk)
        size += len(chunk)
        read_ones += int(lut[np.frombuffer(chunk,dtype=np.uint8)].sum(dtype=np.uint64))
assert size == N//8 and read_ones == ones
meta.update({'bytes_verified':size, 'ones_verified':read_ones, 'sha256':h.hexdigest(), 'elapsed_seconds_including_readback':time.monotonic()-start})
with open('/tmp/ecc-g16-null/metadata.json','x') as f: json.dump(meta,f,indent=2)
print(json.dumps(meta,indent=2),flush=True)
