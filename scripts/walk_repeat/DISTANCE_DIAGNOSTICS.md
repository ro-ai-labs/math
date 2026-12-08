# Distance diagnostics

`distance_diagnostics.py` accepts matched-pair JSONL as emitted by the repeat search:

```
python3 scripts/walk_repeat/distance_diagnostics.py all.jsonl --pairs-jsonl > diagnostics.json
```

To summarize an entire JSONL file without grouping, use:

```
python3 scripts/walk_repeat/distance_diagnostics.py all.jsonl --pairs-jsonl --summary-only > summary.json
```

This mode reads records once, stores exact histograms in a temporary SQLite database, and streams JSON output. It does not impose record-count, input-byte or pattern-count limits. Disk and output space scale with the number of distinct distances. It does not suppress duplicate records. It computes nearest-sorted distance ratio clusters from exact disk-backed multiplicities, including 1/1 from repeated distances; it does not calculate FFTs. Use grouped mode on selected records for pattern-specific details.

In grouped mode records are grouped by their **exact `pattern_bits`**, which must be a nonempty binary string with length matching `length_bits`. Each group and the combined collection have separate histograms, gcd and residue counts for moduli 2 through 64 for:

* signed within-component distance: right bit offset minus left bit offset;
* cross-component delta: (right absolute scalar minus left absolute scalar) modulo secp256k1's group order.

The order of the two occurrences matters. Cross-component pairs with a missing scalar are counted explicitly as `missing_scalar_pairs` and do not enter delta histograms. Duplicate unordered occurrence pairs for a given pattern are rejected. No overlap filter is applied. These distributions represent the pair records supplied, so any cutoff or top-list selection must be considered when interpreting them.

Nearest-ratio clustering uses the ratios of consecutive sorted nonzero absolute distances; it reports the 20 most common exact reduced fractions and an `other_pairs` count. This bounded alternative is **not** the complete set of pairwise ratios. Each pattern also reports occurrence-position diagnostics based on unique pair endpoints: adjacent gaps within a component, successive-gap ratio bins, and FFT autocorrelation peaks. Lag zero counts occurrences; positive lags count all same-component occurrence pairs, not just adjacent gaps. The FFT uses zero padding to compute linear correlation. If an occurrence span exceeds `--fft-limit` (default 1,048,576 positions), or NumPy is unavailable, an exact sparse fallback enumerates all within-component occurrence pairs when their total number does not exceed `--max-sparse-pairs` (default one million). Otherwise it reports `sparse_pair_limit_exceeded`. Correlation peaks are limited to 20 with truncation reported; lags at or above `--max-lag` are excluded. FFT count arrays stop at the shorter of the maximum requested lag and the largest observed component span; all omitted larger lags are zero. Occurrence diagnostics can only cover endpoints present in the input records.

The grouped input uses bounded memory and fails explicitly if it exceeds `--max-records` (100,000), `--max-patterns` (1,000), or `--max-input-bytes` (128 MiB). These limits and `--max-lag` (1,024) can be adjusted. NumPy's FFT is floating point; counts are rounded to the nearest integer. As an alternative, pass a JSON object mapping components to complete lists of occurrence offsets and omit `--pairs-jsonl`.

# Synthetic null

Build with `c++ -O3 -std=c++17 scripts/walk_repeat/null_generator.cpp -lcrypto -o /tmp/walk-repeat-null`. For every real component of `B` comparison bits, run:

```
/tmp/walk-repeat-null --bits B --stream unique-component-id --output /some/new/file.bin > /some/new/file.metadata.json
```

The generator independently samples `B+1` integers uniformly in `[0,p-1]`, where `p=2^256-2^32-977`, using Linux `getrandom` and exact rejection sampling. Output bit `i` is `1` exactly when `u[i+1] > u[i]`; equality produces `0`. Bits are packed most-significant first, with zero padding in the last byte. Each output file is created exclusively and existing files are never overwritten. JSON metadata records the stream label, exact bit length, accepted/rejected draws, ties, and output SHA-256. OS-random bytes are not reproducible from a seed, so preserve the file and metadata.

For reproducible **pseudorandom** comparisons, add `--seed` followed by 64 hex digits. AES-256-CTR uses a SHA-256 key derived from the domain tag, the seed and stream ID. Unique stream IDs separate streams; the metadata records the seed and mode. This mode is not raw OS randomness. Use the same length and the same downstream matching/diagnostics pipeline for each paired real and null component. Output is comparison bits, not direction-change bits.

Focused tests: `python3 -m unittest scripts.walk_repeat.test_null_generator scripts.walk_repeat.test_diagnostics`.

# Post-hoc triple and query-model check

`verify_triple_cluster.py` reproduces a 70-bit substring observed at three positions after inspecting the ≥71-bit results. It checks both original pair records, reads all three packed sources, recomputes 71 OpenSSL points for each, verifies the pairwise maximal boundaries, and checks for negation or standard order-three GLV relations. Its retained output is `results/cluster_triple70.json`. The ≥71-bit search is not an exhaustive 70-bit or triple census; the example is post-hoc and has no calibrated significance.

`comparison_pattern_probability.py` computes exact rational probabilities for a fixed dictionary under an **independent continuous-uniform comparison null** by counting compatible permutations of coordinate ranks. It also provides a finite-field tie bound. The recorded real-dictionary and null-dictionary results are `results/comparison_dictionary_null_probability.json` and `results/null_dictionary_null_probability.json`. They are probabilities for fresh independent null queries, not proven probabilities for secp256k1 targets, and a pattern hit does not establish scalar identity. The dedicated `test_pattern_probability.py` compares the dynamic program with exhaustive permutations at pattern lengths one through seven.
