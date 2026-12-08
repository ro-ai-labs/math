# Single-target benchmark accounting

Source: `ecdlp_40bit_vs_rho_results.json`. These are stored cubic-extension runs, one target per size. The descent used 14 workers and the C rho baseline used one core. Times are wall-clock seconds; these are neither equal-resource benchmarks nor estimates of expected runtime.

| Group size (bits) | Base build | Collect | Linear algebra | Target extraction | Descent total | C rho | Ratio, descent/rho |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 31 | 0.0841 | 2.0159 | 0.0018 | 0.0353 | 2.1371 | 0.0254 | 84.25 |
| 40 | 1.1020 | 24.3610 | 0.1815 | 0.0389 | 25.6835 | 0.4058 | 63.30 |

The recorded descent total excludes curve search. A single relation solve or target extraction on an already built table measures a different workload. The 90-bit relation-solve timing in `WEIL_DESCENT_RESULTS.md` does not report a 90-bit end-to-end recovery.

## 40-bit break-even test

On the supplied curve, the observed one-core rho time was 0.405753 s. Setting only relation collection to zero leaves 1.322418 s (base build, linear algebra, and extraction), or 3.26 times the recorded rho time. This counterfactual is an accounting test, not a new timed run. Even the base build alone exceeded the rho time. The observed descent total would need a speedup strictly greater than 63.298 times to finish sooner on this target. Including the separately timed curve search raises the descent total to 38.916859 s; a comparison starting before curve selection must apply that setup convention to both methods.

## Throughput and latency in the 40-bit record

The collection phase completed 40,320 calls in 24.3610 s across 14 workers. The reciprocal aggregate throughput is 0.6042 ms per completion. Individual call latency and CPU time are not recorded in this JSON. The rho wrapper reports three EC additions per step, or 4.87 million reported additions per wall-clock second here. At that rate a hypothetical 3.7 ms interval corresponds to about 18,016 reported additions. This is a unit conversion, not an isolated group-addition benchmark. At p=10039 the exponent-only factor p^(1/6) is 4.64; it does not determine a crossover size.

## Same-target rate audit

The collection workers sample scalars from 2 through n−2 inclusive. Each accepted decomposition has three distinct lifting abscissae and is checked by summing the points. With B such abscissae, at most 8 binom(B,3) distinct targets can admit such a decomposition. Dividing by n−3 gives a population ceiling for the worker sampling domain. The observed find rate uses collection calls; it is not an observation of the true population rate or a target-extraction statistic.

| Group bits | Collection calls | Verified finds | Observed find rate | Population ceiling on existence | Target-phase calls through first success |
|---:|---:|---:|---:|---:|---:|
| 31 | 2,800 | 384 | 13.71% | 15.41% | 8 |
| 40 | 40,320 | 6,125 | 15.19% | 16.33% | 9 |

Target extraction runs on shifted points until recovery. The JSON retains the attempt count and final match, and drops the outcomes distinguishing no decomposition from a decomposition with unresolved logs. Among the nine counted 40-bit attempts, at least one relation existed and was found, and exactly one attempt completed extraction. Both the existence count and the find count are only bounded between one and nine, with finds at most existences. These are attempts on shifted points for one original target; nine is not an independent-target sample. The 197 merged preprocessing relations are equations, not recovered targets.

The recorded descent phase total excludes curve search, target generation, the resolved-orbit census between timers, and the final correctness assertions. It should not be labeled all-in elapsed time. The collection fraction of the four reported phases is descriptive only.
