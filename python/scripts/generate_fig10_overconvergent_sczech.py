"""Figure 10. The collinear cubic and the six Frobenius differences."""
from pathlib import Path
import math
import os

os.environ.setdefault("MPLCONFIGDIR", "/tmp/matplotlib_paper8")
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OUT = (ROOT / "preprints" / "explicit-class-field-theory" /
       "08-overconvergent-sczech-stark-heegner" / "figures" /
       "fig10_overconvergent_stark_heegner.pdf")


def main():
    plt.rcParams.update({"font.family": "serif", "font.size": 10, "mathtext.fontset": "dejavuserif"})
    ink, sea, rust = "#21354b", "#006e70", "#a53d26"
    fig, (left, right) = plt.subplots(1, 2, figsize=(9.4, 3.65), gridspec_kw={"width_ratios": [1.1, 1]})
    left.set_title(r"The cubic at $D=321$", color=ink, pad=12)
    root = max(r.real for r in np.roots([-4, 4, 40, 79]) if abs(r.imag) < 1e-10)
    x = root - np.linspace(0, math.sqrt(root+7.8), 900)**2
    y = np.sqrt(np.maximum(0, (-4*x**3+4*x**2+40*x+79)/3))
    left.plot(np.r_[x[::-1], x], np.r_[y[::-1], -y], color=ink, lw=1.6)
    left.plot(x, (7-8*x)/3, color=rust, lw=1.3, ls="--")
    roots = np.sort(np.roots([3, 13, -58, -47]))
    assert np.isreal(roots).all() and len(roots) == 3
    for a, offset in zip(roots, [(7, 5), (6, 12), (-38, -20)], strict=True):
        b = (7-8*a)/3
        assert abs(3*b**2+4*a**3-4*a**2-40*a-79) < 1e-9
        left.scatter(a, b, color=sea, s=44, edgecolor="white", lw=.9, zorder=5)
        left.annotate(f"${a:.2f}$", (a, b), xytext=offset,
                      textcoords="offset points", color=sea, fontsize=9.5)
    left.set_xlim(-7.65, 5.2)
    left.set_ylim(-22, 27)
    left.set_xlabel(r"$x$")
    left.set_ylabel(r"$Y$")
    left.spines[["right", "top"]].set_visible(False)
    left.set_xticks(range(-6, 5, 2))
    left.grid(alpha=.22)
    left.set_axisbelow(True)
    left.tick_params(length=2.5)
    left.text(-2, 20, r"$Y=(7-8x)/3$", fontsize=10, color=rust)

    right.set_title(r"The six values of $(1-\rho)g^jR$", color=ink, pad=12)
    right.axis("off")
    right.set_aspect("equal")
    angle = np.pi/2 - np.arange(6)*np.pi/3
    points = np.column_stack((np.cos(angle), np.sin(angle)))
    for i, (a, b) in enumerate(points):
        color = [ink, sea, sea, ink, rust, rust][i]
        label = ["O", "P", "P", "O", "-P", "-P"][i]
        right.annotate("", points[(i+1) % 6], points[i],
                       arrowprops=dict(arrowstyle="->", shrinkA=19, shrinkB=19,
                                       color="#7f93a0", lw=1.2))
        right.add_patch(plt.Circle((a, b), .206, facecolor=color, edgecolor="none"))
        right.text(a, b, "$"+label+"$", ha="center", va="center", color="white", fontsize=11)
        right.text(1.49*a, 1.38*b, f"$j={i}$", color=ink, ha="center", va="center", fontsize=9)
    right.text(0, .09, r"$g^6=1$", color=ink, ha="center", fontsize=10)
    right.text(0, -.16, r"$\rho g \rho=g^{-1}$", color=ink, ha="center", fontsize=10)
    right.set(xlim=(-1.62, 1.62), ylim=(-1.51, 1.51))
    fig.subplots_adjust(left=.085, bottom=.14, right=.985, top=.87, wspace=.16)
    fig.savefig(OUT, bbox_inches="tight", metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
