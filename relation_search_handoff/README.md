# Codex handoff: the next relation-search experiment

Prepared 4 December 2026.

Read `CODEX_RELATION_SEARCH_NEXT.md` first and execute its bounded task in the existing projects.

The main deliverable is a matched A/B/C experiment: the current compact solver, the solver with the quadratic-character trace equation, and the solver with the equivalent quotient-residue identity. Prove the short trace/residue equivalence in the existing Lean project. Preserve candidate existence, chart completeness and end-to-end cryptanalytic cost as separate claims.

The actual group-soundness theorem is already present in the supplied Lean source. The optional converse in the task file is a new formalization target, not a result claimed to have been compiled.

## Files

- `CODEX_RELATION_SEARCH_NEXT.md`: complete task, mathematical targets, frozen protocol, acceptance criteria and optional converse.
- `secp256k1_research_context.md`: current research checkpoint.
- `relation_soundness_review.md`: exact source-level scope of the completed soundness theorem.
- `inputs/tracecriterion-relation-source.zip`: original Lean source snapshot, dependency pins, claim map and build/audit evidence.
- `inputs/ecc_compact_solver_research.zip`: previous solver source, fixed 22-target corpus, raw results, requirements and reproduction files.
- `HANDOFF_MANIFEST.json`: byte lengths and SHA-256 hashes of all files in this handoff except the manifest itself.

Extract the two input archives into separate directories. Preserve their original files and manifests. Continue in an existing successful Lean project rather than overwriting it with the reference archive. The older solver archive's notes predate the Lean completion; use the updated context for current proof status. Historical reports may contain links to their original workspace; the corresponding source projects are included here.

No new solver experiment or Lean compilation was performed when preparing this handoff. Historical benchmark and verification claims retain the scope stated in their source documents.
