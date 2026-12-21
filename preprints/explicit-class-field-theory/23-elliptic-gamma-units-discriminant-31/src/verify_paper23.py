#!/usr/bin/env python3
"""Master verification suite for Paper 23 (discriminant -31 elliptic gamma unit & BCG reciprocity)."""

import os
import subprocess
import sys
import time


SCRIPTS = (
    ("verify_third_edge.py", True),
    ("verify_sqpoly.py", True),
    ("verify_short_bridge.py", True),
    ("verify_square_loc.py", False),
    ("verify_auxiliary_signs.py", False),
    ("verify_theorem4_matrix.py", False),
)


def main():
    src_dir = os.path.dirname(os.path.abspath(__file__))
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

    t0 = time.time()
    for name, isolated in SCRIPTS:
        flags = ["-IB"] if isolated else ["-B"]
        cmd = [sys.executable] + flags + [os.path.join(src_dir, name)]
        print(f"=== Running {name} ===", flush=True)
        subprocess.run(cmd, env=env, check=True)
    print(f"PAPER 23 PASS: all 6 checks verified in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
