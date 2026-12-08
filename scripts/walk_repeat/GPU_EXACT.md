# Exact GPU repeat search

This standalone CUDA search compares every pair of listed bitstream components,
including positions within the same component and overlapping matches. It skips
only comparisons of the same logical bit position within the same component.
Bits are MSB first. Each output match is extended in both directions and pairs
found through multiple anchors or overlapping shards are deduplicated.

The manifest builder consumes the walk table used by the rest of this directory:
a tab-separated file with `component_id`, `path`, `bit_offset`, `bit_length`,
and `start_scalar_hex` columns. Each row must name one distinct component, and
its initial bit offset must be divisible by 16. The scalar is only a coordinate
label for synthetic data; it does not assert that a synthetic stream is an ECC
walk. Input files must remain unchanged throughout the run.

The matcher indexes a 64-bit window every 8 bits of each shard and queries every
bit position in all later shards. Shards overlap by 128 bits. Thus every match
of length **at least 71 bits** contains an indexed window, including matches
crossing shard boundaries. A complete run finds all maximal pairs of length at
least 71. It does not certify shorter repeats. The top 200 are certified only
when their cutoff is at least 71 bits. The 200 pairs need not use globally
distinct occurrences; the nonoverlap list requires the two intervals in each
pair to be disjoint when they lie in the same component.

This implementation allocates roughly 15 GiB of GPU memory and can emit many
candidate pairs. It aborts on output-buffer overflow; an aborted or missing
batch is not a complete search. It writes each completed batch atomically.

Run the independent synthetic test first (requires `nvcc` and a CUDA device):

```sh
python3 scripts/walk_repeat/gpu_exact_test.py
```

Prepare and run from the repository root, replacing the example paths:

```sh
python3 scripts/walk_repeat/gpu_exact_manifest.py walks.tsv /tmp/walk-repeat-data
nvcc -O3 -std=c++17 -o /tmp/walk-repeat-data/matcher scripts/walk_repeat/gpu_exact.cu
mkdir /tmp/walk-repeat-data/output
cd /tmp/walk-repeat-data/output
sha256sum ../files.txt > manifest.sha256
sha256sum -c manifest.sha256
# Substitute the number of shards and ceil(shards / 4) reported by the builder.
../matcher 0 BATCH_COUNT SHARD_COUNT ../files.txt > matcher.log 2>&1
sha256sum -c manifest.sha256
python3 /absolute/path/to/repo/scripts/walk_repeat/gpu_exact_aggregate.py \
  --manifest ../files.txt --components ../components.json batch*.tsv > results.json
```

Retain the source table, input files, manifest, executable or its source hash,
command, log, checksum and all batch files. The manifest checksum covers the
manifest text, not the contents of the bitstream files. The aggregator checks
batch numbering and every reported candidate; a completed-looking set of TSV
files alone does not prove that the configured full-query commands ran.

For real secp256k1 walks, the first reported nonoverlapping pairs can be checked
independently against freshly computed curve points (requires `cryptography`):

```sh
python3 scripts/walk_repeat/gpu_exact_verify_ec.py results.json --top 3
```

This ECC check does not apply to synthetic null streams.

A staged run can start when a prefix of shards is ready, provided the full
manifest is fixed first and its short-shard count `S` is a multiple of four.
With `B=S/4`, `M` total shards and `T=ceil(M/4)`, run in **three different
output directories** using the same immutable manifest:

```text
phase1: matcher 0 B S manifest 0
phase2: matcher 0 B M manifest S
phase3: matcher B T M manifest 0
```

Phase 1 covers short–short pairs, phase 2 covers short–long pairs, and phase 3
covers long–long pairs. After all phases succeed, store each command's
`matcher.log`, `manifest.sha256`, and a `run.json` object containing
`first_batch`, `end_batch_exclusive`, `query_start`, `query_end_exclusive`,
`manifest_sha256`, and `successful_completion: true`. Then call
`gpu_exact_merge_phases.py --manifest ... --short-shards S --phase1 ... --phase2 ... --phase3 ... --output ...`
with an empty output directory. Aggregate the merged batch files normally.
The included synthetic test compares this staged schedule and merge against a
single uninterrupted search. Metadata and logs are records of invocation;
they do not by themselves prove input files remained unchanged.

`gpu_exact_stage_manifest.py` builds the fixed staged manifest from a TSV whose
paths name the eventual output files. Supply `--defer COMPONENT` for every
unfinished component. It checks lengths for completed components, places
deferred ones last, and rejects a prefix that does not end at a four-shard
boundary. For null-generator outputs, `--verify-null-sha` additionally hashes
each completed file and checks its metadata. Deferred files must be validated
separately before phase 2; creating the plan does not validate them.
