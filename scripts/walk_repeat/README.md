> **Current experiment:** Earlier walk datasets and derived results were deleted at the user's request. References below to the earlier files describe historical tooling; those input and result files are no longer retained. The current experiment generates `1[x(kG) > x(G)]` for `k = 1, …, 10,000,000,000` into `local_data/reference_g_10b/`.

# Exact pairwise maximal repeats

Build with `make -C scripts/walk_repeat` and test with `make -C scripts/walk_repeat test`.
The executable takes a tab-separated manifest with exactly this header:

```
walk_id\tcomponent_id\tpath\tbit_offset\tbit_length\tstart_scalar_hex
```

Replace `\t` with actual tabs. Every row specifies a nonempty contiguous bit stream in a packed file, most significant bit first. `bit_offset` and `bit_length` select its valid bits; the offset may be non-byte-aligned. Component IDs must be unique. Treat different components as physically disjoint streams; if two components represent overlapping coordinates of one walk, join/deduplicate them first. `start_scalar_hex` may be empty; if set, it is the scalar of the first point in the first step underlying bit zero. Result `abs_scalar_hex` adds the logical offset modulo the secp256k1 group order. The program does not validate that the bits or scalar describe any curve.

```
scripts/walk_repeat/repeat_sa --manifest INPUT.tsv --output top.json --top 200
scripts/walk_repeat/repeat_sa --manifest INPUT.tsv --output top.json --top 200 \
  --min-length 40 --all-output all.jsonl
```

`top_disjoint` and `top_overlapping` each contain up to `--top` pairwise maximal repeats ordered by descending bit length (ties use deterministic implementation order). Each record supplies length, full pattern bits, a 64-bit prefix, the fraction of ones, the fraction of adjacent bit transitions (null for a one-bit pattern), two walk/component IDs and **zero-based offsets within their components**, optional scalar labels, same-component bit distance, modular scalar delta, and the overlap flag. A pair is overlapping only when both positions lie in the same component and their intervals intersect. For repeated components of a walk, the manifest's disjointness condition matters.

A pairwise maximal match is the full common prefix of the two bit suffixes; it is included when it cannot also extend one bit left on both streams. All pairs, including those in the same component and overlapping ones, are eligible. Multiple pairs of the same pattern remain distinct records. The stream boundaries, including the final padding bits of each file, cannot be crossed. `--min-length N --all-output FILE` additionally writes **every** maximal pair of length at least N as JSON lines; its output can be very large. Without that option the search stops as soon as both independent top lists are complete, or after all pairs have been considered.

The implementation assigns a distinct sentinel symbol to every component and builds a prefix-doubling suffix array. It also bounds LCP values at component ends, then processes LCP edges in descending order. Union-find groups suffixes sharing each prefix. Separate predecessor-bit lists ensure that only left-maximal pairs are emitted; each eligible pair appears when its suffix-array components first merge. No maximum repeat length or fixed-size matching window is imposed. Time and output size can grow quadratically on inputs having quadratically many maximal pairs, especially with `--all-output`; the program does not promise a fixed completion time for arbitrary 100-million-bit inputs. Memory is linear in total input bits, with 32-bit indices and an upper limit below 2^32 bits including boundaries. Performance depends on available RAM and data structure.

# Large inputs: exact minimizer index

Build `c++ -O3 -std=c++17 scripts/walk_repeat/minimizer.cpp -o /tmp/walk-repeat-minimizer`, then run:

```
/tmp/walk-repeat-minimizer input.tsv 40 repeats.jsonl 4
python3 scripts/walk_repeat/summarize.py repeats.jsonl --min-length 40 --top 200 --output top.json
```

The index uses 32-bit k-mers and leftmost minimizers of windows containing `L_min - 32 + 1` k-mers. Any pair of equal substrings of length at least `L_min` contains such a window, whose minimizer is selected in both occurrences. The program extends candidates in packed 64-bit chunks, including across 64-bit word boundaries but never across components. It emits each maximal **pair** exactly once, using its leftmost global minimum k-mer as the canonical anchor; overlapping and disjoint pairs are both included. `L_min` must be at least 32. The output contains full patterns and per-occurrence starting and absolute scalar labels; absent scalar labels are null.

The optional fourth argument is the number of hash-partition passes. Each pass scans all input components and sorts its own in-memory index, trading extra scans for less RAM. Every key and its candidates belong to exactly one pass. A run must finish all passes for its output to be complete; error or interrupted output is partial. There is no cap on a common key's candidate pairs and no hidden cutoff. Very common minimizers can cause quadratic work and pairwise-maximal output can itself be quadratic. A 40-bit threshold on hundreds of billions of input bits may require far more disk and time than the input files; choose and document a higher threshold if necessary. A top-200 list derived from the threshold file is certified only when it contains 200 entries in the respective category: otherwise lower the threshold or use the suffix-array path.

# Conversion and matched nulls

`convert_changes.py` converts the archived direction-change bits to comparison bits. Each stream has its own initial comparison recomputed from actual curve points; prefix XOR is reset at every component. If there are `m` valid change bits, the resulting component has `m+1` valid comparison bits. Identity-crossing segments must remain separate, as in the supplied virtual-stream manifest. The converter requires NumPy and Python `cryptography` with OpenSSL secp256k1 support.

```
python3 scripts/walk_repeat/convert_changes.py --virtual virtual.json --anchors anchors.tsv \
  --output-dir comparison-bits --manifest comparison.tsv
c++ -O3 -std=c++17 scripts/walk_repeat/null_generator.cpp -lcrypto -o /tmp/walk-repeat-null
python3 scripts/walk_repeat/make_null_dataset.py --manifest comparison.tsv \
  --output-dir null-bits --output-manifest null.tsv --generator /tmp/walk-repeat-null --workers 4
```

The converter's virtual JSON and anchors TSV correspond to the existing workspace dataset layout; custom datasets should provide a normal input manifest directly. The null runner creates one independent OS-random comparison stream of exactly the same length for each component. Scalar labels copied into a full null manifest are identifiers for matched positions only: the random numbers are not curve coordinates. The actual generated data, together with the per-stream SHA-256 metadata, must be saved for reproducibility. See [distance diagnostics](DISTANCE_DIAGNOSTICS.md) for histogram, ratio and autocorrelation options, and [the matched pilot](results/pilot_100m/README.md) for a reproducible 100-million-bit comparison.

The full run's retained local input manifests are `scripts/walk_repeat/local_data/real.tsv` and `scripts/walk_repeat/local_data/null.tsv` on this machine. Their bit files are gitignored and occupy approximately 53 GiB together; result summaries and digests are under `results/`. Verify retained input bytes with:

```
python3 scripts/walk_repeat/verify_inputs.py scripts/walk_repeat/local_data/real.tsv scripts/walk_repeat/results/real_comparison_input_hashes.json
python3 scripts/walk_repeat/verify_inputs.py scripts/walk_repeat/local_data/null.tsv scripts/walk_repeat/results/null_comparison_input_hashes.json
```

`scalar_distance_export.py` exports actual scalar differences for every pair in the complete ≥71-bit repeat lists. It validates each component identity, manifest start, bounds, absolute scalar, and directed modular difference. Each row gives both absolute scalars, `B-A` as an ordinary signed integer, its absolute magnitude, `(B-A) mod n`, and the shortest signed displacement and its magnitude in the scalar cycle. The null corpus uses copied positional scalar labels for comparison; they are not discrete logarithms of synthetic coordinates.

```
python3 scripts/walk_repeat/scalar_distance_export.py --kind real --manifest scripts/walk_repeat/local_data/real.tsv --input scripts/walk_repeat/results/comparison_standard_pairs_ge71.jsonl.gz --output scripts/walk_repeat/results/scalar_distances_real.tsv.gz --summary scripts/walk_repeat/results/scalar_distances_real_summary.json
python3 scripts/walk_repeat/scalar_distance_export.py --kind null --manifest scripts/walk_repeat/local_data/null.tsv --input scripts/walk_repeat/results/null_exact/comparison_standard_pairs_ge71.jsonl.gz --output scripts/walk_repeat/results/scalar_distances_null.tsv.gz --summary scripts/walk_repeat/results/scalar_distances_null_summary.json
```
