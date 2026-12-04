# Lean environment

The project pins Lean 4.36.0 in [lean-toolchain](lean-toolchain) and mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lakefile.toml](lakefile.toml).
This is the mathlib v4.36.0 release. Its upstream toolchain pin specifies the
same Lean release. The transitive revisions in [lake-manifest.json](lake-manifest.json)
come from that mathlib revision's manifest. Lake loaded the workspace lockfile
assembled from those pins.
[Release commit](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) ·
[Upstream manifest](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/lake-manifest.json)

The workspace contained `CODEX_PROMPT.md`, `THEOREMS.md`, and `NOVELTY.md`.
The referenced handoff directory, blueprint, acceptance file, and original Lean
templates were unavailable. The target and audit files are new and follow the
available mathematical specification. There is no original Lean target file
from which to produce a compatibility diff.

The relation-soundness round uses the local `CODEX_NEXT_STEPS.md` and
`norm_residual_group_sum_lemma.md` specifications. The workspace has no Git
revision. [SOURCE_MANIFEST.sha256](SOURCE_MANIFEST.sha256) identifies the
delivered source snapshot and its verification records by hash.

## Local verification

Verification runs on Apple Silicon macOS with the official Lean 4.36.0 binary
release, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and Lake
`5.0.0-src+611c117`. The archive's SHA-256 matched the published digest
`49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd`.
[Official release asset](https://github.com/leanprover/lean4/releases/tag/v4.36.0)

The terminal could not resolve the release, GitHub, or mathlib cache hosts.
The browser downloaded the official toolchain and the dependency archives at
the revisions in the lockfile. Local path overrides in
`.lake/package-overrides.json` let Lake use those sources. The browser also
downloaded the 2,129 published mathlib cache artifacts for the project's imports.
Lake unpacked those artifacts locally. The unqualified `lake exe cache get`
attempt failed at DNS while fetching the full mathlib cache. The same command
restricted to the project's mathlib imports completed successfully from the
local cache. The relation-soundness round added 530 published cache artifacts
for the elliptic-curve imports at the same revision. The source archive
contains the pins, source files, and audit records. It excludes the toolchain
and dependency caches.
[BUILD_LOG.txt](BUILD_LOG.txt) records the commands, statuses, and audit output.

The installed binaries for this workspace are under
`/private/tmp/ecc-lean-toolchain/bin`. The downloaded mathlib artifacts are
under `/private/tmp/ecc-mathlib-cache`. Local verification used these settings.

```sh
export PATH="/private/tmp/ecc-lean-toolchain/bin:$PATH"
export MATHLIB_CACHE_DIR="/private/tmp/ecc-mathlib-cache"
```

With elan available and the initial dependencies downloaded, the following
commands run from the project directory. The clean command targets the root
package and retains the mathlib cache.
[Official Lean installation](https://lean-lang.org/install/manual/) ·
[Mathlib project setup](https://leanprover-community.github.io/install/project)

```sh
lake env lean --version
lake --version
lake exe cache get
lake env lean TraceCriterion/Targets.lean
lake clean traceCriterion
lake build
lake env lean AuditCore.lean
lake env lean AuditConic.lean
lake env lean AuditNewton.lean
lake env lean AuditDescent.lean
lake env lean AuditNormDescent.lean
lake env lean AuditRelation.lean
lake env lean AuditResidue.lean
lake env lean AuditConverse.lean
```
