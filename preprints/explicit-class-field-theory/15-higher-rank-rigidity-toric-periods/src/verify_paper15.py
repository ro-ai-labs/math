"""Master end-to-end verification suite for Paper 15:
  'Higher-Rank Congruence Rigidity, Rigid Divisor Vanishing, and
   Frobenius-Normalized Toric Periods for Complex Cubic Stark Units'

Modes:
  --fast (default): runs verify_rigidity_tower.py (exhaustive finite-instance subgroup & primitive-generator
                    tower identities across 43,430 torsion points, character-sensitive distribution &
                    Bernoulli cusp-period checks, cyclotomic unit norms, and the non-product level-12
                    counterexample), followed by verify_exceptional_family.py (base cubic maximality &
                    fundamental units for D=-23,-31,-44,-59, complete q > 11 primitivity classification,
                    unique nonprimitive control D=-31/q=11/j=7, infinitude family, all 27 family members,
                    all 17 algebraic class-number-1 certificates, first-layer tower obstruction, split-prime
                    S-unit factorizations), verify_toric_periods.py (mod 3^100 & multi-prime p=5,7,13
                    Frobenius periods + FE, p=3 & p=5 cross-conductor local isometry, left-action SL_3(O_K)
                    cocycle & cup-product pairing), and certified analytic class-number + 260-bit
                    Miller-ODE Hecke checks across the 17 h_H = 1 fields.
  --full:           additionally runs the certified analytic class-number prover & 260-bit Miller-ODE
                    Hecke checks across all 10 higher conductors up to q = 6679 (certifying 26 ones
                    and h_H = 3 at D=-31, j=19, q=6679).
  --check:          (with --full) validates the recomputed 27-field Hecke-family JSON payload against
                    results/paper15_summary.json.
  --write-results:  (with --full) writes results/paper15_summary.json.

Dependency resolution:
  Uses the active Python environment by default (clean virtualenv with requirements.txt).
  Set PAPER15_USE_REPO_PYLIBS=1 (or pass --use-repo-pylibs) to fall back to the parent
  repository's local .pylibs directory if python-flint is not installed in site-packages.
"""
import argparse
import importlib.util
import os
import subprocess
import sys
import time

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")


def run_step(script_name, extra_args=None, use_repo_pylibs=False):
    src_dir = os.path.dirname(os.path.abspath(__file__))
    cmd = [sys.executable, "-B", os.path.join(src_dir, script_name)] + (extra_args or [])
    env = os.environ.copy()
    paths = [src_dir]
    if env.get("PYTHONPATH"):
        paths.append(env["PYTHONPATH"])
    if use_repo_pylibs:
        cur = src_dir
        for _ in range(8):
            pylibs = os.path.join(cur, ".pylibs")
            if os.path.isdir(pylibs):
                paths.append(pylibs)
                break
            nxt = os.path.dirname(cur)
            if nxt == cur:
                break
            cur = nxt
    env["PYTHONPATH"] = os.pathsep.join(paths)
    print(f"\n{'='*72}\nRUNNING: {script_name} {' '.join(extra_args or [])}\n{'='*72}", flush=True)
    t0 = time.monotonic()
    subprocess.run(cmd, env=env, check=True)
    print(f"--- {script_name} PASSED in {time.monotonic()-t0:.2f}s ---", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fast", action="store_true", help="Run default fast verification (17 h_H=1 fields)")
    mode.add_argument("--full", action="store_true", help="Run full verification (27 fields up to q=6679, h_H=3)")
    res_mode = parser.add_mutually_exclusive_group()
    res_mode.add_argument("--check", action="store_true", help="Validate against results/paper15_summary.json (requires --full)")
    res_mode.add_argument("--write-results", action="store_true", help="Regenerate results/paper15_summary.json (requires --full)")
    parser.add_argument("--use-repo-pylibs", action="store_true", help="Opt-in fallback to parent repo .pylibs")
    args = parser.parse_args()
    if (args.check or args.write_results) and not args.full:
        parser.error("--check and --write-results require --full")

    use_pylibs = args.use_repo_pylibs or os.environ.get("PAPER15_USE_REPO_PYLIBS") == "1"
    if not use_pylibs and importlib.util.find_spec("flint") is None:
        # Helpful error pointing users to requirements.txt or opt-in repo fallback
        cur = os.path.dirname(os.path.abspath(__file__))
        has_pylibs = False
        for _ in range(8):
            if os.path.isdir(os.path.join(cur, ".pylibs")):
                has_pylibs = True
                break
            nxt = os.path.dirname(cur)
            if nxt == cur:
                break
            cur = nxt
        if has_pylibs:
            raise SystemExit(
                "python-flint not found in active Python environment. Install via `pip install -r requirements.txt` "
                "or pass --use-repo-pylibs (or set PAPER15_USE_REPO_PYLIBS=1)."
            )

    t_all = time.monotonic()
    run_step("verify_rigidity_tower.py", use_repo_pylibs=use_pylibs)
    run_step("verify_exceptional_family.py", use_repo_pylibs=use_pylibs)
    run_step("verify_toric_periods.py", use_repo_pylibs=use_pylibs)
    hecke_args = []
    if args.full:
        hecke_args.append("--full")
    if args.check:
        hecke_args.append("--check")
    elif args.write_results:
        hecke_args.append("--write-results")
    run_step("verify_hecke_family.py", hecke_args, use_repo_pylibs=use_pylibs)
    print(f"\n{'='*72}\nPAPER 15 MASTER VERIFICATION: ALL CHECKS PASSED in {time.monotonic()-t_all:.2f}s!\n{'='*72}")


if __name__ == "__main__":
    main()
