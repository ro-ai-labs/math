import Mathlib.Tactic

/-!
# Paper 07, Module 1c: Exact Box-Certified 4-Quadrant Covering of the Gaussian Voronoi Square

Proves unconditionally over `ℚ` (and hence for every ratio `a / c ∈ ℚ(i)` in `V(2(1+i))`)
that every point `(x, y)` in the Voronoi diamond `|x| + |y| ≤ 2` is covered by at least one
of the 45 disks formed by the `D_4` dihedral orbits of the 9 octant disks:
  - 5 zero-error disks (`D1`, `D_odd`, `D5`, `D9ax`, `D8_0`), covering unconditionally for all `|c| > 0`;
  - 2 norm-8/9 `|C|=1` disks (`D9dg`, `D8_1`) and 2 even-cusp disks (`De_d`, `De_a`),
    covering for all `|c| ≥ 10` (`N(c) ≥ 100`).

The fundamental octant `T = {0 ≤ y ≤ x, x + y ≤ 2}` is partitioned by an exact 30-leaf
axis/diagonal binary split tree where every leaf lies inside an explicit XY or UV bounding box
certified by `nlinarith` — zero grid approximation, zero floating point.
-/

namespace Paper7

/-- The 9 octant disk classes covering `T = {0 ≤ y ≤ x, x + y ≤ 2}`. -/
inductive OctDisk where
  | D1    -- (0, 0),     R^2 = 99/100      (N=1, C=0)
  | D_odd -- (1, 0),     R^2 = 24/100      (odd cusp, slope 0)
  | D5    -- (6/5, 2/5), R^2 = 199/1000    (N=5, C=0)
  | D9ax  -- (4/3, 0),   R^2 = 11/100      (N=9, C=0)
  | D8_0  -- (5/4, 3/4), R^2 = 124/1000    (N=8, C=0)
  | D9dg  -- (2/3, 2/3), R^2 = 16/225      (N=9, |C|=1)
  | D8_1  -- (7/4, 1/4), R^2 = 2/25        (N=8, |C|=1)
  | De_d  -- (1, 1),     R^2 = 1/16        (even cusp, |lam|=1)
  | De_a  -- (2, 0),     R^2 = 289/10000   (even cusp, |lam|=sqrt 2)
  deriving DecidableEq, Repr

def OctDisk.center : OctDisk → ℚ × ℚ
  | .D1    => (0, 0)
  | .D_odd => (1, 0)
  | .D5    => (6/5, 2/5)
  | .D9ax  => (4/3, 0)
  | .D8_0  => (5/4, 3/4)
  | .D9dg  => (2/3, 2/3)
  | .D8_1  => (7/4, 1/4)
  | .De_d  => (1, 1)
  | .De_a  => (2, 0)

def OctDisk.r2 : OctDisk → ℚ
  | .D1    => 99/100
  | .D_odd => 24/100
  | .D5    => 199/1000
  | .D9ax  => 11/100
  | .D8_0  => 124/1000
  | .D9dg  => 16/225
  | .D8_1  => 2/25
  | .De_d  => 1/16
  | .De_a  => 289/10000

def inOctDisk (d : OctDisk) (x y : ℚ) : Prop :=
  (x - d.center.1) ^ 2 + (y - d.center.2) ^ 2 ≤ d.r2

private lemma sq_le_max_sq (a b c x : ℚ) (ha : a ≤ x) (hb : x ≤ b) :
    (x - c) ^ 2 ≤ max ((a - c) ^ 2) ((b - c) ^ 2) := by
  by_cases h : x - c ≤ 0
  · exact le_trans (by nlinarith) (le_max_left _ _)
  · exact le_trans (by nlinarith) (le_max_right _ _)

/-- Convexity helper for an axis-aligned box `[x0, x1] × [y0, y1]`: if all 4 corners lie in `d`,
then EVERY point `(x, y)` in the box lies in `d`. -/
private lemma inOctDisk_of_boxXY (d : OctDisk) (x y x0 x1 y0 y1 : ℚ)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h00 : (x0 - d.center.1) ^ 2 + (y0 - d.center.2) ^ 2 ≤ d.r2)
    (h01 : (x0 - d.center.1) ^ 2 + (y1 - d.center.2) ^ 2 ≤ d.r2)
    (h10 : (x1 - d.center.1) ^ 2 + (y0 - d.center.2) ^ 2 ≤ d.r2)
    (h11 : (x1 - d.center.1) ^ 2 + (y1 - d.center.2) ^ 2 ≤ d.r2) :
    inOctDisk d x y := by
  unfold inOctDisk
  have hx := sq_le_max_sq x0 x1 d.center.1 x hx0 hx1
  have hy := sq_le_max_sq y0 y1 d.center.2 y hy0 hy1
  rcases le_total ((x0 - d.center.1) ^ 2) ((x1 - d.center.1) ^ 2) with h1 | h1 <;>
    rcases le_total ((y0 - d.center.2) ^ 2) ((y1 - d.center.2) ^ 2) with h2 | h2 <;>
    simp only [max_eq_right, max_eq_left, h1, h2] at hx hy <;> linarith

/-- Convexity helper for a 45-degree rotated box `u = x + y ∈ [u0, u1], v = x - y ∈ [v0, v1]`. -/
private lemma inOctDisk_of_boxUV (d : OctDisk) (x y u0 u1 v0 v1 : ℚ)
    (hu0 : u0 ≤ x + y) (hu1 : x + y ≤ u1) (hv0 : v0 ≤ x - y) (hv1 : x - y ≤ v1)
    (h00 : ((u0 + v0) / 2 - d.center.1) ^ 2 + ((u0 - v0) / 2 - d.center.2) ^ 2 ≤ d.r2)
    (h01 : ((u0 + v1) / 2 - d.center.1) ^ 2 + ((u0 - v1) / 2 - d.center.2) ^ 2 ≤ d.r2)
    (h10 : ((u1 + v0) / 2 - d.center.1) ^ 2 + ((u1 - v0) / 2 - d.center.2) ^ 2 ≤ d.r2)
    (h11 : ((u1 + v1) / 2 - d.center.1) ^ 2 + ((u1 - v1) / 2 - d.center.2) ^ 2 ≤ d.r2) :
    inOctDisk d x y := by
  unfold inOctDisk
  set cu := d.center.1 + d.center.2
  set cv := d.center.1 - d.center.2
  have hsq : 2 * ((x - d.center.1) ^ 2 + (y - d.center.2) ^ 2) =
      (x + y - cu) ^ 2 + (x - y - cv) ^ 2 := by unfold cu cv; ring
  have c00 : (u0 - cu) ^ 2 + (v0 - cv) ^ 2 ≤ 2 * d.r2 := by unfold cu cv; linarith [show (u0 - (d.center.1 + d.center.2)) ^ 2 + (v0 - (d.center.1 - d.center.2)) ^ 2 = 2 * (((u0 + v0) / 2 - d.center.1) ^ 2 + ((u0 - v0) / 2 - d.center.2) ^ 2) by ring]
  have c01 : (u0 - cu) ^ 2 + (v1 - cv) ^ 2 ≤ 2 * d.r2 := by unfold cu cv; linarith [show (u0 - (d.center.1 + d.center.2)) ^ 2 + (v1 - (d.center.1 - d.center.2)) ^ 2 = 2 * (((u0 + v1) / 2 - d.center.1) ^ 2 + ((u0 - v1) / 2 - d.center.2) ^ 2) by ring]
  have c10 : (u1 - cu) ^ 2 + (v0 - cv) ^ 2 ≤ 2 * d.r2 := by unfold cu cv; linarith [show (u1 - (d.center.1 + d.center.2)) ^ 2 + (v0 - (d.center.1 - d.center.2)) ^ 2 = 2 * (((u1 + v0) / 2 - d.center.1) ^ 2 + ((u1 - v0) / 2 - d.center.2) ^ 2) by ring]
  have c11 : (u1 - cu) ^ 2 + (v1 - cv) ^ 2 ≤ 2 * d.r2 := by unfold cu cv; linarith [show (u1 - (d.center.1 + d.center.2)) ^ 2 + (v1 - (d.center.1 - d.center.2)) ^ 2 = 2 * (((u1 + v1) / 2 - d.center.1) ^ 2 + ((u1 - v1) / 2 - d.center.2) ^ 2) by ring]
  have hu := sq_le_max_sq u0 u1 cu (x + y) hu0 hu1
  have hv := sq_le_max_sq v0 v1 cv (x - y) hv0 hv1
  rcases le_total ((u0 - cu) ^ 2) ((u1 - cu) ^ 2) with h1 | h1 <;>
    rcases le_total ((v0 - cv) ^ 2) ((v1 - cv) ^ 2) with h2 | h2 <;>
    simp only [max_eq_right, max_eq_left, h1, h2] at hu hv <;> linarith

/-- **THEOREM (Exact Octant Covering of `T = {0 ≤ y ≤ x, x + y ≤ 2}`).**
Every rational point `(x, y)` in the fundamental octant `T` lies inside one of the 9 octant disks. -/
theorem octant_covered (x y : ℚ) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hxy : x + y ≤ 2) :
    ∃ d : OctDisk, inOctDisk d x y := by
  by_cases h1 : x ≤ (7 / 10 : ℚ)
  ·
    exact ⟨.D1, inOctDisk_of_boxXY .D1 x y (0 : ℚ) (7 / 10 : ℚ) (0 : ℚ) (7 / 10 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
  ·
    by_cases h2 : x + y ≤ (21 / 20 : ℚ)
    ·
      exact ⟨.D_odd, inOctDisk_of_boxXY .D_odd x y (7 / 10 : ℚ) (21 / 20 : ℚ) (0 : ℚ) (7 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
    ·
      by_cases h3 : y ≤ (17 / 20 : ℚ)
      ·
        by_cases h4 : x - y ≤ (37 / 20 : ℚ)
        ·
          by_cases h5 : x ≤ (37 / 20 : ℚ)
          ·
            by_cases h6 : x ≤ (33 / 20 : ℚ)
            ·
              by_cases h7 : x - y ≤ (8 / 5 : ℚ)
              ·
                by_cases h8 : x ≤ (47 / 40 : ℚ)
                ·
                  by_cases h9 : y ≤ (7 / 20 : ℚ)
                  ·
                    exact ⟨.D_odd, inOctDisk_of_boxXY .D_odd x y (7 / 10 : ℚ) (47 / 40 : ℚ) (0 : ℚ) (7 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                  ·
                    by_cases h10 : x - y ≤ (9 / 20 : ℚ)
                    ·
                      by_cases h11 : x ≤ (1 : ℚ)
                      ·
                        by_cases h12 : x + y ≤ (13 / 10 : ℚ)
                        ·
                          exact ⟨.D1, inOctDisk_of_boxUV .D1 x y (21 / 20 : ℚ) (13 / 10 : ℚ) (1 / 10 : ℚ) (9 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                        ·
                          by_cases h13 : x - y ≤ (1 / 4 : ℚ)
                          ·
                            by_cases h14 : x + y ≤ (8 / 5 : ℚ)
                            ·
                              exact ⟨.D9dg, inOctDisk_of_boxUV .D9dg x y (13 / 10 : ℚ) (8 / 5 : ℚ) (0 : ℚ) (1 / 4 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                            ·
                              by_cases h15 : x ≤ (19 / 20 : ℚ)
                              ·
                                by_cases h16 : x ≤ (17 / 20 : ℚ)
                                ·
                                  exact ⟨.D9dg, inOctDisk_of_boxXY .D9dg x y (4 / 5 : ℚ) (17 / 20 : ℚ) (3 / 4 : ℚ) (17 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                ·
                                  by_cases h17 : y ≤ (4 / 5 : ℚ)
                                  ·
                                    by_cases h18 : x - y ≤ (1 / 5 : ℚ)
                                    ·
                                      by_cases h19 : x + y ≤ (33 / 20 : ℚ)
                                      ·
                                        exact ⟨.D9dg, inOctDisk_of_boxUV .D9dg x y (8 / 5 : ℚ) (33 / 20 : ℚ) (1 / 20 : ℚ) (1 / 5 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                      ·
                                        by_cases h20 : x - y ≤ (3 / 20 : ℚ)
                                        ·
                                          by_cases h21 : x + y ≤ (17 / 10 : ℚ)
                                          ·
                                            by_cases h22 : x ≤ (71 / 80 : ℚ)
                                            ·
                                              exact ⟨.D9dg, inOctDisk_of_boxXY .D9dg x y (17 / 20 : ℚ) (71 / 80 : ℚ) (61 / 80 : ℚ) (4 / 5 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                            ·
                                              by_cases h23 : x - y ≤ (1 / 10 : ℚ)
                                              ·
                                                exact ⟨.De_d, inOctDisk_of_boxXY .De_d x y (71 / 80 : ℚ) (9 / 10 : ℚ) (63 / 80 : ℚ) (4 / 5 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                              ·
                                                by_cases h24 : y ≤ (31 / 40 : ℚ)
                                                ·
                                                  by_cases h25 : x ≤ (9 / 10 : ℚ)
                                                  ·
                                                    exact ⟨.D9dg, inOctDisk_of_boxXY .D9dg x y (71 / 80 : ℚ) (9 / 10 : ℚ) (3 / 4 : ℚ) (31 / 40 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                                  ·
                                                    exact ⟨.D8_0, inOctDisk_of_boxXY .D8_0 x y (9 / 10 : ℚ) (37 / 40 : ℚ) (3 / 4 : ℚ) (31 / 40 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                                ·
                                                  by_cases h25 : x ≤ (9 / 10 : ℚ)
                                                  ·
                                                    by_cases h26 : y ≤ (63 / 80 : ℚ)
                                                    ·
                                                      exact ⟨.D9dg, inOctDisk_of_boxXY .D9dg x y (71 / 80 : ℚ) (9 / 10 : ℚ) (31 / 40 : ℚ) (63 / 80 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                                    ·
                                                      exact ⟨.De_d, inOctDisk_of_boxXY .De_d x y (71 / 80 : ℚ) (9 / 10 : ℚ) (63 / 80 : ℚ) (4 / 5 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                                  ·
                                                    exact ⟨.De_d, inOctDisk_of_boxXY .De_d x y (9 / 10 : ℚ) (37 / 40 : ℚ) (31 / 40 : ℚ) (4 / 5 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                          ·
                                            exact ⟨.De_d, inOctDisk_of_boxXY .De_d x y (9 / 10 : ℚ) (19 / 20 : ℚ) (31 / 40 : ℚ) (4 / 5 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                        ·
                                          exact ⟨.D8_0, inOctDisk_of_boxUV .D8_0 x y (33 / 20 : ℚ) (7 / 4 : ℚ) (3 / 20 : ℚ) (1 / 5 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                    ·
                                      exact ⟨.D5, inOctDisk_of_boxUV .D5 x y (8 / 5 : ℚ) (17 / 10 : ℚ) (1 / 5 : ℚ) (1 / 4 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                                  ·
                                    exact ⟨.De_d, inOctDisk_of_boxXY .De_d x y (17 / 20 : ℚ) (19 / 20 : ℚ) (4 / 5 : ℚ) (17 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                              ·
                                exact ⟨.D8_0, inOctDisk_of_boxXY .D8_0 x y (19 / 20 : ℚ) (1 : ℚ) (7 / 10 : ℚ) (17 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                          ·
                            exact ⟨.D5, inOctDisk_of_boxUV .D5 x y (13 / 10 : ℚ) (7 / 4 : ℚ) (1 / 4 : ℚ) (9 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                      ·
                        exact ⟨.D8_0, inOctDisk_of_boxXY .D8_0 x y (1 : ℚ) (47 / 40 : ℚ) (11 / 20 : ℚ) (17 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                    ·
                      exact ⟨.D5, inOctDisk_of_boxUV .D5 x y (23 / 20 : ℚ) (19 / 10 : ℚ) (9 / 20 : ℚ) (33 / 40 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                ·
                  by_cases h9 : x - y ≤ (5 / 4 : ℚ)
                  ·
                    exact ⟨.D5, inOctDisk_of_boxUV .D5 x y (47 / 40 : ℚ) (2 : ℚ) (7 / 20 : ℚ) (5 / 4 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                  ·
                    by_cases h10 : x + y ≤ (17 / 10 : ℚ)
                    ·
                      exact ⟨.D9ax, inOctDisk_of_boxUV .D9ax x y (5 / 4 : ℚ) (17 / 10 : ℚ) (5 / 4 : ℚ) (8 / 5 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
                    ·
                      exact ⟨.D8_1, inOctDisk_of_boxUV .D8_1 x y (17 / 10 : ℚ) (2 : ℚ) (5 / 4 : ℚ) (8 / 5 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
              ·
                exact ⟨.D9ax, inOctDisk_of_boxXY .D9ax x y (8 / 5 : ℚ) (33 / 20 : ℚ) (0 : ℚ) (1 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
            ·
              exact ⟨.D8_1, inOctDisk_of_boxXY .D8_1 x y (33 / 20 : ℚ) (37 / 20 : ℚ) (0 : ℚ) (7 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
          ·
            exact ⟨.D8_1, inOctDisk_of_boxUV .D8_1 x y (37 / 20 : ℚ) (2 : ℚ) (17 / 10 : ℚ) (37 / 20 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
        ·
          exact ⟨.De_a, inOctDisk_of_boxXY .De_a x y (37 / 20 : ℚ) (2 : ℚ) (0 : ℚ) (3 / 40 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩
      ·
        exact ⟨.De_d, inOctDisk_of_boxXY .De_d x y (17 / 20 : ℚ) (23 / 20 : ℚ) (17 / 20 : ℚ) (1 : ℚ) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2]) (by norm_num [OctDisk.center, OctDisk.r2])⟩

/-- Exact `D_4` dihedral folding of ANY point `(x, y)` in the full Voronoi diamond `|x| + |y| ≤ 2`
into one of the 8 octant orientations, returning `(sx, sy, swap)` with `sx, sy ∈ {-1, 1}`. -/
theorem voronoi_covered_4quad (x y : ℚ) (hV : |x| + |y| ≤ 2) :
    ∃ (d : OctDisk) (sx sy : ℚ) (sw : Bool),
      (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧
      inOctDisk d (if sw then sy * y else sx * x) (if sw then sx * x else sy * y) := by
  have hx : |x| = x ∨ |x| = -x := abs_choice x
  have hy : |y| = y ∨ |y| = -y := abs_choice y
  have hax0 : 0 ≤ |x| := abs_nonneg x
  have hay0 : 0 ≤ |y| := abs_nonneg y
  rcases le_total |y| |x| with hle | hle
  · obtain ⟨d, hd⟩ := octant_covered |x| |y| hay0 hle hV
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · refine ⟨d, 1, 1, false, Or.inl rfl, Or.inl rfl, ?_⟩; simpa [hx, hy] using hd
    · refine ⟨d, 1, -1, false, Or.inl rfl, Or.inr rfl, ?_⟩; simpa [hx, hy] using hd
    · refine ⟨d, -1, 1, false, Or.inr rfl, Or.inl rfl, ?_⟩; simpa [hx, hy] using hd
    · refine ⟨d, -1, -1, false, Or.inr rfl, Or.inr rfl, ?_⟩; simpa [hx, hy] using hd
  · obtain ⟨d, hd⟩ := octant_covered |y| |x| hax0 hle (by linarith)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · refine ⟨d, 1, 1, true, Or.inl rfl, Or.inl rfl, ?_⟩; simpa [hx, hy] using hd
    · refine ⟨d, 1, -1, true, Or.inl rfl, Or.inr rfl, ?_⟩; simpa [hx, hy] using hd
    · refine ⟨d, -1, 1, true, Or.inr rfl, Or.inl rfl, ?_⟩; simpa [hx, hy] using hd
    · refine ⟨d, -1, -1, true, Or.inr rfl, Or.inr rfl, ?_⟩; simpa [hx, hy] using hd

end Paper7
