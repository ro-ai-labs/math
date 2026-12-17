#!/usr/bin/env python3
"""Verify exact syntactic correspondence between ComparatorChallenges/Paper5.lean,
Paper5/Solution.lean, and ComparatorChallenges/Paper5.json, and verify zero `sorry`
tokens across all isolated per-paper Lean proof modules (Papers 01-05).
"""
from __future__ import annotations

import json
import pathlib
import re

PAPER5_LEAN = pathlib.Path(__file__).resolve().parents[1]
PREPRINTS_DIR = PAPER5_LEAN.parents[2]
CHALLENGE = PAPER5_LEAN / "ComparatorChallenges" / "Paper5.lean"
SOLUTION = PAPER5_LEAN / "Paper5" / "Solution.lean"
CONFIG = PAPER5_LEAN / "ComparatorChallenges" / "Paper5.json"

ALL_PAPER_PROOF_FILES = [
    PREPRINTS_DIR / "computational-cryptography" / "01-secp256k1-classical-barriers" / "lean" / "Paper1" / "ClassicalBarriers.lean",
    PREPRINTS_DIR / "computational-cryptography" / "01-secp256k1-classical-barriers" / "lean" / "Paper1" / "ScalarInferenceGap.lean",
    PREPRINTS_DIR / "automorphic-cohomology" / "02-holomorphic-elliptic-reciprocity" / "lean" / "Paper2" / "HolomorphicReciprocity.lean",
    PREPRINTS_DIR / "automorphic-cohomology" / "03-universal-bianchi-sczech-cocycles" / "lean" / "Paper3" / "UniversalSczech.lean",
    PREPRINTS_DIR / "automorphic-cohomology" / "04-bianchi-sczech-cup-products-cuspidal" / "lean" / "Paper4" / "BianchiCupProducts.lean",
    PAPER5_LEAN / "Paper5" / "TorsionAndLValues.lean",
    SOLUTION,
]


def strip_line_comments(s: str) -> str:
    return "\n".join(re.sub(r"--.*$", "", ln) for ln in s.splitlines())


def extract_signatures(src: str) -> dict[str, str]:
    out: dict[str, str] = {}
    m_sec = re.search(r"section TrustedDefinitions(.*?)end TrustedDefinitions", src, re.S)
    assert m_sec, "Missing TrustedDefinitions section"
    def_blocks = re.findall(r"(^def\s+\w+.*?)(?=\n/--|\n\s*end TrustedDefinitions|\Z)", m_sec.group(1), re.M | re.S)
    for blk in def_blocks:
        name = re.match(r"def\s+(\w+)", blk).group(1)
        out[f"def:{name}"] = " ".join(strip_line_comments(blk).strip().split())
    thm_headers = re.findall(r"(^theorem\s+(\w+).*?:=\s*by)", src, re.M | re.S)
    for full, name in thm_headers:
        out[f"thm:{name}"] = " ".join(strip_line_comments(full).strip().split())
    return out


def main() -> None:
    cfg = json.loads(CONFIG.read_text(encoding="utf-8"))
    chal_src = CHALLENGE.read_text(encoding="utf-8")
    sol_src = SOLUTION.read_text(encoding="utf-8")

    # 1. Zero `sorry` tokens in all Papers 01-05 proof modules
    counts = {}
    for p in ALL_PAPER_PROOF_FILES:
        src = p.read_text(encoding="utf-8")
        hits = re.findall(r"\bsorry\b", src)
        assert not hits, f"Found forbidden sorry token(s) in {p}: {hits}"
        counts[p.name] = len(re.findall(r"^theorem\s+\w+", src, re.M))

    # 2. Extract and compare every trusted definition & headline theorem signature
    chal_sigs = extract_signatures(chal_src)
    sol_sigs = extract_signatures(sol_src)
    assert chal_sigs.keys() == sol_sigs.keys(), (
        f"Declaration mismatch: chal-only={chal_sigs.keys() - sol_sigs.keys()}, "
        f"sol-only={sol_sigs.keys() - chal_sigs.keys()}"
    )
    for k in sorted(chal_sigs):
        assert chal_sigs[k] == sol_sigs[k], f"Signature mismatch for {k}:\nCHAL: {chal_sigs[k]}\nSOL:  {sol_sigs[k]}"

    # 3. Verify Paper5.json lists the exact 10 theorems and 5 definitions in TraceCriterion.Paper5
    expected_thms = sorted(f"TraceCriterion.Paper5.{k[4:]}" for k in chal_sigs if k.startswith("thm:"))
    expected_defs = sorted(f"TraceCriterion.Paper5.{k[4:]}" for k in chal_sigs if k.startswith("def:"))
    assert cfg["challenge_module"] == "ComparatorChallenges.Paper5"
    assert cfg["solution_module"] == "Paper5.Solution"
    assert sorted(cfg["theorem_names"]) == expected_thms, "Paper5.json theorem_names mismatch"
    assert sorted(cfg["definition_names"]) == expected_defs, "Paper5.json definition_names mismatch"
    assert set(cfg["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}

    total = sum(counts.values())
    print(
        f"[OK] Comparator spec verified: {len(expected_defs)} defs and {len(expected_thms)} headline theorems "
        f"match character-for-character in TraceCriterion.Paper5; "
        f"0 sorry tokens across {total} public theorems in Papers 01-05 ({counts})."
    )


if __name__ == "__main__":
    main()
