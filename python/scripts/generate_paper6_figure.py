"""Draw the single-orbit Shintani errors and logarithmic unit lattice for Paper 06."""
from __future__ import annotations

import json
import os
import sys
from itertools import product
from pathlib import Path

os.environ.setdefault("MPLCONFIGDIR", "/tmp/matplotlib_paper6")
import matplotlib
import mpmath as mp

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))
from ecdlp_barriers.higher_rank_sczech import EllipticSL3Cocycle

AUDIT = ROOT / "python" / "results" / "higher_rank_sczech_audit.json"
FIGURES = (ROOT / "preprints" / "automorphic-cohomology"
           / "06-higher-rank-elliptic-sczech-cocycles" / "figures")
NAME = "fig8_higher_rank_sl3_shintani"
INK, TEAL, RUST, BLUE = "#172326", "#006B69", "#A44221", "#285078"
RULE, DOT = "#647779", "#66777D"
AXIS = "doubly_singular_(0,0,1)"
R = 9


def load_shintani_series():
    audit = json.loads(AUDIT.read_text(encoding="utf-8"))
    return audit["numerical_diagnostics"]["shintani_telescoping"]


def unit_lattice():
    """Map all vertices of Q_R, and test the third entry of each first column exactly."""
    engine = EllipticSL3Cocycle("zw", dps=30)
    z, o, q = engine.qf.ZERO, engine.qf.ONE, engine.qf.el
    C = [[z, z, o], [o, z, q(2, 1)], [z, o, q(0, -2)]]
    U = [[C[i][j] + (q(-1, 1) if i == j else z) for j in range(3)] for i in range(3)]

    w = mp.conj(engine.tau)
    roots = sorted(mp.polyroots([1, 2*w, -2-w, -1]), key=abs)
    # Choose the middle and smallest root moduli as coordinates, in that order.
    logs = [(mp.log(abs(r)), mp.log(abs(r-1+w))) for r in (roots[1], roots[0])]
    if mp.det(mp.matrix(logs)) <= 0:
        raise ValueError("The indicated counterclockwise orientation requires positive regulator.")

    indices = range(-R, R + 2)
    A = {a: engine.mat_pow3(C, a) for a in indices}
    B = {b: engine.mat_pow3(U, b) for b in indices}
    points, singular = {}, []
    for a, b in product(indices, repeat=2):
        points[a, b] = tuple(float(a*x + b*y) for x, y in logs)
        if not engine.mat_mul3(A[a], B[b])[2][0]:
            singular.append(points[a, b])
    return points, singular


def error_plot(ax, data):
    # Outlined symbols keep both observations visible where the curves coincide.
    styles = [
        ("generic_(1,0,0)", r"$(1,0,0)$", BLUE, "s", 5.0, "-", "white"),
        (AXIS, r"$(0,0,1)$", RUST, "o", 5.2, "-", "white"),
        ("singular_(0,1,0)", r"$(0,1,0)$", TEAL, "D", 2.4, "--", TEAL),
        ("skew_singular_(0,1,w)", r"$(0,1,\omega)$", INK, "^", 2.5, ":", INK),
    ]
    for key, label, color, marker, size, style, fill in styles:
        series = data[key]
        radii = [p["R"] for p in series]
        values = [p["error"] for p in series]
        if radii != list(range(1, R + 1)) or min(values) <= 0:
            raise ValueError(f"Unexpected Shintani series for {key}")
        ax.plot(radii, values, label=label, color=color, marker=marker, markersize=size,
                markerfacecolor=fill, markeredgewidth=0.9, linestyle=style, linewidth=1.05)
    ax.set_yscale("log")
    ax.set_xlim(0.65, R + 0.35)
    ax.set_ylim(1e-5, 1.65)
    ax.set_xticks(range(1, R + 1))
    ax.set_yticks([10**(-k) for k in range(6)])
    ax.minorticks_off()
    ax.set_xlabel(r"Box radius $R$")
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#C9D1D1", linewidth=0.55)
    ax.spines["right"].set_visible(False)
    ax.spines["top"].set_visible(False)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.22), frameon=False, ncol=2,
              fontsize=10, columnspacing=1.35, labelspacing=0.15, handletextpad=0.4,
              handlelength=1.8, borderaxespad=0)


def lattice_plot(ax, expected_hits):
    points, singular = unit_lattice()
    if len(singular) != expected_hits:
        raise ValueError("The vertices of Q_9 disagree with the recorded singular count.")

    # For |x|, |y| <= L the three sectors maximize x, y and -x-y respectively.
    # Clip each ray to the square, including the corners between consecutive rays.
    L = 17.5
    origin, r01, r12, r20 = (0, 0), (L, L), (-L, L/2), (L/2, -L)
    for polygon, color in [
        ([origin, r20, (L, -L), r01], "#E0EEFA"),
        ([origin, r01, (-L, L), r12], "#DDF2EC"),
        ([origin, r12, (-L, -L), r20], "#F6EDE0"),
    ]:
        ax.fill(*zip(*polygon), color=color, linewidth=0)
    for ray in (r01, r12, r20):
        ax.plot(*zip(origin, ray), color=RULE, linewidth=0.8, dashes=(3, 2))

    # Traverse the actual quadrilateral. Its contributing arc starts and ends
    # at the lattice vertices nearest the positive x and y axes.
    corners = [(-R, -R), (R+1, -R), (R+1, R+1), (-R, R+1), (-R, -R)]
    ax.plot(*zip(*(points[c] for c in corners)), color=INK, linewidth=0.85)
    ax.scatter(*zip(*points.values()), color=DOT, s=1.5, linewidths=0)
    path = [points[a, R+1] for a in range(R+1, -R-1, -1)]
    path.extend(points[-R, b] for b in range(R, -R-1, -1))
    start = min((i for i, (x, y) in enumerate(path) if x > 0), key=lambda i: abs(path[i][1]))
    end = min((i for i, (x, y) in enumerate(path) if y > 0), key=lambda i: abs(path[i][0]))
    arc = path[start:end+1]
    ax.plot(*zip(*arc), color=TEAL, linewidth=2.1, zorder=3)
    for i in (4, len(arc)-3):
        ax.annotate("", xy=arc[i+1], xytext=arc[i-1],
                    arrowprops=dict(arrowstyle="-|>", color=TEAL, mutation_scale=11,
                                    shrinkA=0, shrinkB=0), zorder=4)
    ax.scatter(*zip(arc[0], arc[-1]), s=15, color=TEAL, linewidths=0, zorder=4)
    ax.scatter(*zip(*singular), color=RUST, s=14, edgecolors="white", linewidths=0.45, zorder=5)

    for x, y, label in [(-8, 13, r"$\Sigma_1$"), (13.5, -4.5, r"$\Sigma_0$"),
                        (-11.5, -9, r"$\Sigma_2$")]:
        ax.text(x, y, label, ha="center", va="center", color=INK, fontsize=12)
    for x, y, label in [(-14, 9.1, r"$R_{12}$"), (14, 11.6, r"$R_{01}$"),
                        (9.6, -13.6, r"$R_{20}$")]:
        ax.text(x, y, label, ha="center", va="center", color=RULE, fontsize=9.5)
    for point, label, offset in [(arc[0], r"$p_0$", (4, -2)), (arc[-1], r"$p_1$", (-12, 3))]:
        ax.annotate(label, point, xytext=offset, textcoords="offset points", color=TEAL, fontsize=10)
    ax.set(xlim=(-L, L), ylim=(-L, L), xticks=[-15, -10, -5, 0, 5, 10, 15],
           yticks=[-15, -10, -5, 0, 5, 10, 15], xlabel=r"$x_0=\log|u_0|$",
           ylabel=r"$x_1=\log|u_1|$")
    ax.set_aspect("equal")
    handles = [
        Line2D([], [], color=TEAL, linewidth=2.1, label=r"Contributing arc $\mathcal{A}_{01}$"),
        Line2D([], [], color=RUST, linestyle="none", marker="o", markersize=4,
               label=r"$D(u)=0$ for $(0,0,1)$"),
    ]
    ax.legend(handles=handles, loc="upper center", bbox_to_anchor=(0.5, -0.225), frameon=False,
              fontsize=8.6, labelspacing=0.4, handletextpad=0.55, handlelength=1.6, borderaxespad=0)


@plt.rc_context({
    "font.family": "DejaVu Serif", "font.size": 9, "mathtext.fontset": "stix",
    "pdf.fonttype": 42, "text.color": INK, "axes.labelcolor": INK, "axes.labelsize": 10,
    "xtick.labelsize": 8, "ytick.labelsize": 8, "xtick.color": INK, "ytick.color": INK,
    "axes.edgecolor": RULE, "axes.linewidth": 0.6, "xtick.major.width": 0.6, "ytick.major.width": 0.6,
})
def main() -> None:
    data = load_shintani_series()
    width, height, bottom, side = 450, 278, 76, 178
    fig = plt.figure(figsize=(width/72, height/72))
    axes = [fig.add_axes((left/width, bottom/height, side/width, side/height))
            for left in (29, 268)]
    error_plot(axes[0], data)
    lattice_plot(axes[1], data[AXIS][-1]["singular_hits"])
    for ax, title in zip(axes, ("Normalized error", "Logarithmic unit lattice")):
        ax.set_title(title, fontsize=10, weight="bold", pad=8)
    FIGURES.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIGURES / f"{NAME}.pdf", metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(FIGURES / f"{NAME}.png", dpi=300)
    plt.close(fig)
    print(f"Wrote {NAME}.pdf and {NAME}.png in {FIGURES}")


if __name__ == "__main__":
    main()
