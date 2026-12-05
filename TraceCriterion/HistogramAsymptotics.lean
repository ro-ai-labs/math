import TraceCriterion.UnsignedTriples
import TraceCriterion.SixSubsetCounts
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Basic.Real.Basic

/-! Uniform support-sampling estimates in §4.1. -/

namespace TraceCriterion.HistogramAsymptotics

open Finset SupportHistogram SectionCounts

variable (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Unsigned triple supports, disjoint pairs, and signed six-subsets, respectively. -/
noncomputable def L : ℝ := (unsignedTriples G).card
noncomputable def D : ℝ := (disjointPairs univ (unsignedTriples G)).card
noncomputable def Z : ℝ := (configurations 6 (0:G)).card

private theorem abs_err {u v w E F : ℝ} (h : |u-v| ≤ E) (i : |v-w| ≤ F) :
    |u-w| ≤ E+F := by
  rw [show u-w=(u-v)+(v-w) by ring]
  exact (abs_add_le ..).trans (add_le_add h i)

private theorem abs_product {u v x y e f : ℝ} (hu : |u-x| ≤ e) (hv : |v-y| ≤ f) :
    |u*v-x*y| ≤ e*|v| + |x| * f := by
  rw [show u*v-x*y=(u-x)*v+x*(v-y) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  gcongr

private theorem choose_bounds {k n : ℕ} (h : k ≤ n) : (k.choose 2 : ℝ) ≤ (n:ℝ)^2 := by
  rw [Nat.cast_choose_two]
  have h' : (k:ℝ) ≤ n := by exact_mod_cast h
  nlinarith [sq_nonneg (k:ℝ),sq_le_sq' (show -(n:ℝ) ≤ k by linarith [(show 0≤(n:ℝ) by positivity),(show 0≤(k:ℝ) by positivity)]) h',
    (show 0≤(k:ℝ) by positivity)]

/-- Uniform group-level bounds. The estimates use only that a torsion subgroup
has at most as many points as the group itself. -/
theorem group_errors (ho : Odd (Fintype.card G)) (hs : 6 ≤ Fintype.card G) :
    let h : ℝ := Fintype.card G
    |L G-h^2/12| ≤ h ∧ |D G-h^4/288| ≤ 8*h^3 ∧ |720*Z G-h^5| ≤ 8640*h^4 := by
  let n := Fintype.card G
  let h : ℝ := n
  let t (j : ℕ) := (univ.filter fun x : G => j • x=0).card
  let v := (n-1)/2
  let f := (t 3-1)/2
  let b := (n-5)/2
  let m := (t 5-1)/4
  let l := (unsignedTriples G).card
  have hn : 6 ≤ n := hs
  have hh : 6 ≤ h := by dsimp only [h]; exact_mod_cast hn
  have h1 : 1 ≤ h := by linarith
  have h0 : 0 ≤ h := by linarith
  have h2 : h ≤ h^2 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have h3 : h^2 ≤ h^3 := by nlinarith [mul_le_mul_of_nonneg_left h2 h0]
  have ht (j) : t j ≤ n := card_le_univ _
  have hodd (x : G) (hx : 2 • x=0) : x=0 := by
    obtain ⟨k,hk⟩ := ho
    have H : Fintype.card G • x=0 := card_nsmul_eq_zero
    rwa [hk,add_nsmul,mul_nsmul,hx,smul_zero,one_nsmul,zero_add] at H
  have leq : l=(n^2+3+2*t 3-6*n)/12 := unsigned_triple_count hodd (by omega)
  have hlo : n^2 ≤ 12*l+12*n := by have := ht 3; omega
  have hhi : 12*l ≤ n^2+12*n := by have := ht 3; omega
  have hlo' : h^2 ≤ 12*L G+12*h := by dsimp only [h,L]; exact_mod_cast hlo
  have hhi' : 12*L G ≤ h^2+12*h := by dsimp only [h,L]; exact_mod_cast hhi
  have le : |L G-h^2/12| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
  have l0 : 0 ≤ L G := by unfold L; positivity
  have lmax : L G ≤ 2*h^2 := by linarith
  have H := unsigned_disjoint_pair_count hodd (show 5 ≤ Fintype.card G by omega)
  change _ + f*((b+1).choose 2)+(v-f)*(b.choose 2)+(v-f) = l.choose 2 + v.choose 2 + m at H
  have H' : D G + f*((b+1).choose 2 : ℝ)+(v-f:ℕ)*(b.choose 2 : ℝ)+(v-f:ℕ) =
      (l.choose 2 : ℝ)+(v.choose 2 : ℝ)+m := by dsimp only [D]; exact_mod_cast H
  have s (j : ℕ) (hj : j ≤ n) : (j:ℝ) ≤ h := by dsimp only [h]; exact_mod_cast hj
  have fv : f ≤ n := by dsimp [f]; have := ht 3; omega
  have vv : v ≤ n := by dsimp [v]; omega
  have bv : b+1 ≤ n := by dsimp [b]; omega
  have mv : m ≤ n := by dsimp [m]; have := ht 5; omega
  have hb₁ := choose_bounds bv
  have hb₂ := choose_bounds (show b ≤ n by omega)
  have hf₁ := mul_le_mul (s f fv) hb₁ (by positivity) h0
  have hf₂ := mul_le_mul (s (v-f) (by omega)) hb₂ (by positivity) h0
  have hv := choose_bounds vv
  change _ ≤ h^2 at hv
  change _ ≤ h*h^2 at hf₁ hf₂
  rw [Nat.cast_choose_two ℝ l] at H'
  change _ = L G*(L G-1)/2+_+_ at H'
  have c1 : 0 ≤ (f:ℝ)*((b+1).choose 2 : ℝ) := by positivity
  have c2 : 0 ≤ ((v-f:ℕ):ℝ)*(b.choose 2 : ℝ) := by positivity
  have c3 : 0 ≤ (v.choose 2 : ℝ) := by positivity
  have c4 : 0 ≤ ((v-f:ℕ):ℝ) := by positivity
  have c5 : 0 ≤ (m:ℝ) := by positivity
  have de : |D G-(L G)^2/2| ≤ 5*h^3 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [H',hf₁,hf₂,hv,c1,c2,c3,c4,c5,l0,lmax,s m mv,s (v-f) (by omega),h2,h3]
  have pp := abs_product le le
  rw [abs_of_nonneg l0,abs_of_nonneg (by positivity : 0 ≤ h^2/12)] at pp
  have de' : |(L G)^2/2-h^4/288| ≤ 3*h^3 := by
    rw [show (L G)^2/2-h^4/288=(L G*L G-h^2/12*(h^2/12))/2 by ring,abs_div]
    norm_num
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    nlinarith only [pp,mul_le_mul_of_nonneg_left lmax h0,pow_nonneg h0 3]
  have z : |720*Z G-h^5| ≤ 8640*h^4 := by
    have he := SixSubsetCounts.six_count_error ho
    dsimp only at he
    have H := (Int.cast_le (R:=ℝ)).2 he
    push_cast at H
    exact H
  exact ⟨le,(abs_err de de').trans (by ring_nf; rfl),z⟩

variable {G}
variable (T : Type*) [AddCommGroup T] [Fintype T] [DecidableEq T]

/-- Counts of supports with two and four lifts, as given by the histogram identities. -/
noncomputable def H₂ := (Z G+Z T)/2 - 2*(D G+D T)
noncomputable def H₄ := D G+D T+L G*L T

private theorem powers_five {q a : ℝ} (hq : 1 ≤ q) (ha : a^2 ≤ 4*q) :
    |(q+1-a)^5+(q+1+a)^5-2*q^5| ≤ 2000*q^4 := by
  have pq (i : ℕ) (hi : i ≤ 4) : q^i ≤ q^4 := pow_le_pow_right₀ hq hi
  have hq0 : 0 ≤ q := by linarith
  have h1 : 0 ≤ q+1 := by linarith
  have hs : q+1 ≤ 2*q := by linarith
  have A := mul_le_mul (pow_le_pow_left₀ h1 hs 3) ha (sq_nonneg _) (by positivity)
  have B := mul_le_mul hs (pow_le_pow_left₀ (sq_nonneg a) ha 2) (sq_nonneg _) (by positivity)
  rw [show (q+1-a)^5+(q+1+a)^5-2*q^5 =
    (10*q^4+20*q^3+20*q^2+10*q+2) + 20*((q+1)^3*a^2)+10*((q+1)*(a^2)^2) by ring,
    abs_of_nonneg (by positivity)]
  nlinarith only [A,B,pq 0 (by decide),pq 1 (by decide),pq 2 (by decide),pq 3 (by decide)]

private theorem side (ho : Odd (Fintype.card G)) {q h : ℝ}
    (hh : (Fintype.card G:ℝ)=h) (hs : 6 ≤ h) (hq : 1 ≤ q) (hu : h ≤ 2*q) :
    |720*Z G-h^5| ≤ 138240*q^4 ∧ |D G-h^4/288| ≤ 64*q^3 ∧
    |L G-h^2/12| ≤ 2*q ∧ D G ≤ 144*q^4 ∧ |L G| ≤ 8*q^2 := by
  have hs' : 6 ≤ Fintype.card G := by exact_mod_cast (show (6:ℝ) ≤ (Fintype.card G:ℝ) by linarith)
  obtain ⟨hl,hd,hz⟩ := group_errors G ho hs'
  rw [hh] at hl hd hz
  have h0 : 0 ≤ h := by linarith
  have h3 := pow_le_pow_left₀ h0 hu 3
  have h4 := pow_le_pow_left₀ h0 hu 4
  have h2 := pow_le_pow_left₀ h0 hu 2
  have pq : q^3 ≤ q^4 := pow_le_pow_right₀ hq (by decide)
  have pq' : q^1 ≤ q^2 := pow_le_pow_right₀ hq (by decide)
  refine ⟨by linarith only [hz,show 8640*h^4≤138240*q^4 by nlinarith only [h4]],
    by nlinarith only [hd,h3],hl.trans hu,?_,?_⟩
  · nlinarith only [(abs_le.mp hd).2,h3,h4,pq,pow_nonneg (show 0≤q by linarith) 4]
  · rw [abs_of_nonneg (show 0 ≤ L G by unfold L; positivity)]
    nlinarith only [(abs_le.mp hl).2,hu,h2,pq']

/-- Numerator estimates after pairing the curve and twist orders. -/
theorem histogram_count_error (ho : Odd (Fintype.card G)) (ht : Odd (Fintype.card T))
    {q a : ℝ} (hq : 64 ≤ q) (hp : (Fintype.card G:ℝ)=q+1-a)
    (hm : (Fintype.card T:ℝ)=q+1+a) (ha : a^2 ≤ 4*q) :
    |720*H₂ (G:=G) T-q^5| ≤ 600000*q^4 ∧ |720*H₄ (G:=G) T-10*q^4| ≤ 120000*q^3 := by
  let x := q+1-a
  let y := q+1+a
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hab : |a| ≤ q/2 := by
    by_contra! h
    nlinarith only [ha,mul_nonneg (sub_nonneg.mpr hq) hq0,
      mul_self_lt_mul_self (show 0 ≤ q/2 by linarith) h,sq_abs a,hq0]
  have hr := abs_le.mp hab
  have hx : 6 ≤ x := by dsimp [x]; linarith [hr.2]
  have hy : 6 ≤ y := by dsimp [y]; linarith [hr.1]
  have xu : x ≤ 2*q := by dsimp [x]; linarith [hr.1]
  have yu : y ≤ 2*q := by dsimp [y]; linarith [hr.2]
  obtain ⟨zx,dx,lx,dux,_⟩ := side ho (h:=x) hp hx hq1 xu
  obtain ⟨zy,dy,ly,duy,luy⟩ := side ht (h:=y) hm hy hq1 yu
  have pe := powers_five hq1 ha
  change |x^5+y^5-2*q^5| ≤ _ at pe
  have d0 : 0 ≤ D G := by unfold D; positivity
  have d1 : 0 ≤ D T := by unfold D; positivity
  have p := abs_product lx ly
  have xu₂ := pow_le_pow_left₀ (show 0 ≤ x by linarith) xu 2
  have yu₂ := pow_le_pow_left₀ (show 0 ≤ y by linarith) yu 2
  rw [abs_of_nonneg (by positivity : 0 ≤ x^2/12)] at p
  have lprod : |L G*L T-(x^2/12)*(y^2/12)| ≤ 17*q^3 := by
    nlinarith only [p,mul_le_mul_of_nonneg_left luy (show 0≤2*q by linarith),
      mul_le_mul_of_nonneg_right xu₂ hq0,pow_nonneg hq0 3]
  have sqe : x^2+y^2-2*q^2 = 4*q+2+2*a^2 := by dsimp [x,y]; ring
  have sz : 0 ≤ x^2+y^2-2*q^2 := by rw [sqe]; positivity
  have su : x^2+y^2-2*q^2 ≤ 14*q := by linarith only [sqe,ha,hq1]
  have pu : x^2+y^2+2*q^2 ≤ 10*q^2 := by nlinarith only [xu₂,yu₂]
  have sf := mul_le_mul su pu (by positivity) (show 0 ≤ 14*q by linarith)
  have s0 := mul_nonneg sz (show 0 ≤ x^2+y^2+2*q^2 by positivity)
  obtain ⟨zx₁,zx₂⟩ := abs_le.mp zx
  obtain ⟨zy₁,zy₂⟩ := abs_le.mp zy
  obtain ⟨pe₁,pe₂⟩ := abs_le.mp pe
  obtain ⟨dx₁,dx₂⟩ := abs_le.mp dx
  obtain ⟨dy₁,dy₂⟩ := abs_le.mp dy
  obtain ⟨pp₁,pp₂⟩ := abs_le.mp lprod
  constructor
  · unfold H₂
    apply abs_le.mpr
    constructor <;> linarith only [zx₁,zx₂,zy₁,zy₂,pe₁,pe₂,d0,d1,dux,duy,pow_nonneg hq0 4]
  · unfold H₄
    apply abs_le.mpr
    constructor <;> nlinarith only [dx₁,dx₂,dy₁,dy₂,pp₁,pp₂,sf,s0,pow_nonneg hq0 3]

private theorem denominator {n : ℕ} (hn : 2000 ≤ n) :
    let q : ℝ := n
    let B : ℝ := n.choose 6
    |720*B-q^6| ≤ 720*q^5 ∧ q^6/2 ≤ 720*B := by
  let q : ℝ := n
  let B : ℝ := n.choose 6
  have hn' : 2000 ≤ q := by dsimp [q]; exact_mod_cast hn
  have p (i : ℕ) (hi : i ≤ 5) : q^i ≤ q^5 := pow_le_pow_right₀ (by linarith) hi
  have hcast (i : ℕ) (hi : i ≤ n) : ((n-i:ℕ):ℝ)=q-i := Nat.cast_sub hi
  have H := Nat.descFactorial_eq_factorial_mul_choose n 6
  have H' : (n.descFactorial 6:ℝ)=720*B := by
    rw [show Nat.factorial 6=720 by decide] at H
    dsimp only [B]
    exact_mod_cast H
  have castprod : 720*B = (q-5)*(q-4)*(q-3)*(q-2)*(q-1)*q := by
    rw [← H']
    norm_num [Nat.descFactorial,Nat.cast_mul,hcast _ (show 5≤n by omega),
      hcast _ (show 4≤n by omega),hcast _ (show 3≤n by omega),
      hcast _ (show 2≤n by omega),hcast _ (show 1≤n by omega),q]
    ring
  have hq0 : 0 ≤ q := by positivity
  have he : |720*B-q^6| ≤ 720*q^5 := by
    rw [castprod]
    apply abs_le.mpr
    constructor <;> nlinarith only [p 1 (by decide),p 2 (by decide),p 3 (by decide),p 4 (by decide),
      pow_nonneg hq0 5,pow_nonneg hq0 4,pow_nonneg hq0 3,pow_nonneg hq0 2,hq0]
  refine ⟨he,?_⟩
  change q^6/2 ≤ 720*B
  nlinarith only [(abs_le.mp he).1,mul_nonneg (sub_nonneg.mpr hn') (pow_nonneg hq0 5),pow_nonneg hq0 5]

/-- Uniform probability errors when sampling an unordered six-subset of the
field. The two displayed bounds give the O(q⁻²) and O(q⁻³) terms in §4.1. -/
theorem sampling_errors (ho : Odd (Fintype.card G)) (ht : Odd (Fintype.card T)) {n : ℕ}
    (hn : 2000 ≤ n) {a : ℝ} (hp : (Fintype.card G:ℝ)=(n:ℝ)+1-a)
    (hm : (Fintype.card T:ℝ)=(n:ℝ)+1+a) (ha : a^2 ≤ 4*(n:ℝ)) :
    let q : ℝ := n
    let B : ℝ := n.choose 6
    |H₂ (G:=G) T/B-1/q| ≤ 1201440/q^2 ∧
    |H₄ (G:=G) T/B-10/q^2| ≤ 254400/q^3 := by
  let q : ℝ := n
  let B : ℝ := n.choose 6
  have hq : 2000 ≤ q := by dsimp [q]; exact_mod_cast hn
  have qpos : 0 < q := by linarith
  obtain ⟨e₂,e₄⟩ := histogram_count_error (T:=T) ho ht (show 64≤q by linarith) hp hm ha
  obtain ⟨ed,dl⟩ := denominator hn
  change |720*B-q^6| ≤ 720*q^5 at ed
  change q^6/2 ≤ 720*B at dl
  have bpos : 0 < B := by nlinarith only [dl,pow_pos qpos 6]
  have E₂ : |q*(720*H₂ (G:=G) T)-720*B| ≤ 600720*q^5 := by
    rw [show q*(720*H₂ (G:=G) T)-720*B=q*(720*H₂ (G:=G) T-q^5)-(720*B-q^6) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos qpos]
    nlinarith only [mul_le_mul_of_nonneg_left e₂ qpos.le,ed]
  have E₄ : |q^2*(720*H₄ (G:=G) T)-10*(720*B)| ≤ 127200*q^5 := by
    rw [show q^2*(720*H₄ (G:=G) T)-10*(720*B)=q^2*(720*H₄ (G:=G) T-10*q^4)-10*(720*B-q^6) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<10)]
    nlinarith only [mul_le_mul_of_nonneg_left e₄ (sq_nonneg q),ed]
  change |H₂ (G:=G) T/B-1/q| ≤ _ ∧ |H₄ (G:=G) T/B-10/q^2| ≤ _
  constructor
  · rw [show H₂ (G:=G) T/B-1/q=(q*(720*H₂ (G:=G) T)-720*B)/(720*B*q) by field_simp,
      abs_div,abs_of_pos (by positivity : 0 < 720*B*q)]
    calc
      _ ≤ (600720*q^5)/((q^6/2)*q) := by gcongr
      _ = _ := by field_simp; ring
  · rw [show H₄ (G:=G) T/B-10/q^2=(q^2*(720*H₄ (G:=G) T)-10*(720*B))/(720*B*q^2) by field_simp,
      abs_div,abs_of_pos (by positivity : 0 < 720*B*q^2)]
    calc
      _ ≤ (127200*q^5)/((q^6/2)*q^2) := by gcongr
      _ = _ := by field_simp; ring

end TraceCriterion.HistogramAsymptotics
