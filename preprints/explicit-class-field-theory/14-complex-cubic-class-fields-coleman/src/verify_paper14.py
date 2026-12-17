"""Master end-to-end verification suite for Paper 14:
  'Phase-Free Reconstruction, Elliptic Gamma Reciprocity, and Norm-Compatible Units
   over Noncyclotomic Complex Cubic Fields'

Modes:
  default (--fast): verifies exact degree-162 certificate, lower-layer Pell/norm/split-prime
                    certificates (D=-31 and D=-23), 41-term Coleman interpolation, exact
                    two-prime Bezout identity, height reduction (65 -> 16 cosine digits),
                    direct 180-digit interval BCG complex-phase products through R=27
                    (degree 54), inert-at-3 base L-values & local Coleman integrality,
                    and the four biquadratic real twists D' in {5, 8, 12, 13}.
  --full:           additionally recomputes all 3,149,280 180-digit interval BCG elliptic
                    gamma factors at R=81 (degree 162) across worker processes, verifies
                    all 27 complex phases to <= 1.03e-152, reconstructs (T_27, b_27) from
                    pure BCG real metrics without accessing the reference table or invoking
                    its decompressor, cross-checks 9 representatives (mod conjugation) of primitive conductor-81 Hecke
                    L'(0, chi*psi_27^k) with an independent third split t=0.97, and checks
                    D=-23 signed Fourier discrepancies through R=27 (degree 54) at 660 bits.
"""
import argparse
import os
import subprocess
import sys
import time


def run_step(script_name, extra_args=None):
    src_dir = os.path.dirname(os.path.abspath(__file__))
    cmd = [sys.executable, "-B", os.path.join(src_dir, script_name)] + (extra_args or [])
    env = os.environ.copy()
    paths = [src_dir]
    if env.get("PYTHONPATH"):
        paths.append(env["PYTHONPATH"])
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
    t0 = time.time()
    subprocess.run(cmd, env=env, check=True)
    print(f"--- {script_name} PASSED in {time.time()-t0:.2f}s ---", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fast", action="store_true", help="Run the default checks")
    mode.add_argument("--full", action="store_true", help="Include full 180-digit R=81 BCG & Hecke recomputation")
    parser.add_argument("--workers", type=int, default=15)
    args = parser.parse_args()
    if args.workers < 1: parser.error("workers must be positive")

    t_all = time.time()
    run_step("verify_deg162_and_coleman41.py")
    run_step("verify_inert3_and_twists.py")
    run_step("verify_supplement.py", ["--full"] if args.full else [])
    if args.full:
        run_step("verify_bcg_elliptic_gamma.py", ["--max-R", "81", "--workers", str(args.workers)])
    else:
        run_step("verify_bcg_elliptic_gamma.py", ["--max-R", "27", "--workers", str(args.workers)])
    print(f"\n{'='*72}\nPAPER 14 MASTER VERIFICATION: ALL CHECKS PASSED in {time.time()-t_all:.2f}s!\n{'='*72}")


if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

if __name__ == "__main__":
    main()
