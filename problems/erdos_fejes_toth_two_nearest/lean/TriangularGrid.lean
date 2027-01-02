module
public import problems.erdos_fejes_toth_two_nearest.lean.Boundary
@[expose] public section

namespace EFTNearest
open scoped BigOperators
open Finset

abbrev GridIndex := Σ _ : ℤ, ℤ

noncomputable def gridHeight (d : ℝ) : ℝ := d * Real.sqrt 3 / 2

noncomputable def gridPoint (d : ℝ) (p : GridIndex) : Point :=
  WithLp.toLp 2 ![d*((p.2 : ℝ)+(p.1 : ℝ)/2), gridHeight d * (p.1 : ℝ)]

lemma gridHeight_pos {d : ℝ} (hd : 0 < d) : 0 < gridHeight d := by
  unfold gridHeight
  positivity

lemma gridHeight_le {d : ℝ} (hd : 0 < d) : gridHeight d ≤ d := by
  have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have h : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sqrt_nonneg 3]
  unfold gridHeight
  nlinarith

theorem grid_separated {d : ℝ} (hd : 0 < d) (p q : GridIndex) (hpq : p ≠ q) :
    d ≤ dist (gridPoint d p) (gridPoint d q) := by
  let u : ℤ := p.2-q.2
  let v : ℤ := p.1-q.1
  have hn : u ≠ 0 ∨ v ≠ 0 := by
    by_contra H
    push Not at H
    apply hpq
    cases p; cases q
    simp_all [u,v,sub_eq_zero]
  have hQ : 1 ≤ u*u+u*v+v*v := by
    have H : 0 < (2*u+v)^2+3*v^2 := by
      rcases hn with h|h
      · by_cases hv : v=0
        · subst v; nlinarith [sq_pos_of_ne_zero h]
        · nlinarith [sq_pos_of_ne_zero hv, sq_nonneg (2*u+v)]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (2*u+v)]
    have H' : 0 < u*u+u*v+v*v := by nlinarith
    omega
  have hs : (dist (gridPoint d p) (gridPoint d q))^2 =
      d^2 * ((u:ℝ)*(u:ℝ)+(u:ℝ)*(v:ℝ)+(v:ℝ)*(v:ℝ)) := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [gridPoint, gridHeight, Real.dist_eq, sq_abs, u,v]
    have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    linear_combination ((d*((p.1:ℝ)-(q.1:ℝ))/2)^2) * H
  have hQR : (1:ℝ) ≤ (u:ℝ)*(u:ℝ)+(u:ℝ)*(v:ℝ)+(v:ℝ)*(v:ℝ) := by exact_mod_cast hQ
  have hle : d^2 ≤ (dist (gridPoint d p) (gridPoint d q))^2 := by
    rw [hs]
    nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hQR)]
  exact (sq_le_sq₀ hd.le dist_nonneg).mp hle

noncomputable def openInts (a b : ℝ) : Finset ℤ :=
  Icc (⌊a⌋+1) (⌈b⌉-1)

lemma mem_openInts {a b : ℝ} {i : ℤ} :
    i ∈ openInts a b ↔ a < (i:ℝ) ∧ (i:ℝ) < b := by
  simp only [openInts, mem_Icc]
  constructor
  · intro ⟨hl,hu⟩
    exact ⟨Int.floor_lt.mp (by omega), Int.lt_ceil.mp (by omega)⟩
  · intro ⟨hl,hu⟩
    have H := Int.floor_lt.mpr hl
    have K := Int.lt_ceil.mpr hu
    omega

lemma openInts_count (a b : ℝ) : b-a-1 ≤ ((openInts a b).card:ℝ) := by
  rw [openInts, Int.card_Icc]
  have H := Int.self_le_toNat (⌈b⌉-1+1-(⌊a⌋+1))
  have H' : ((⌈b⌉-1+1-(⌊a⌋+1) : ℤ):ℝ) ≤
      (((⌈b⌉-1+1-(⌊a⌋+1) : ℤ).toNat):ℝ) := by exact_mod_cast H
  push_cast at H'
  linarith [Int.floor_le a, Int.le_ceil b]

noncomputable def gridRows (d : ℝ) (Q : Square) : Finset ℤ :=
  openInts ((Q.center 1-Q.side/2)/gridHeight d)
    ((Q.center 1+Q.side/2)/gridHeight d)

noncomputable def gridCols (d : ℝ) (Q : Square) (j : ℤ) : Finset ℤ :=
  openInts ((Q.center 0-Q.side/2)/d-(j:ℝ)/2)
    ((Q.center 0+Q.side/2)/d-(j:ℝ)/2)

noncomputable def squareGrid (d : ℝ) (Q : Square) : Finset GridIndex :=
  (gridRows d Q).sigma (gridCols d Q)

theorem grid_mem_interior {d : ℝ} (hd : 0<d) (Q : Square) {p : GridIndex}
    (hp : p ∈ squareGrid d Q) : gridPoint d p ∈ Q.interior := by
  obtain ⟨hr,hc⟩ := Finset.mem_sigma.mp hp
  have HH := gridHeight_pos hd
  rw [gridRows, mem_openInts] at hr
  rw [gridCols, mem_openInts] at hc
  intro j
  fin_cases j
  · change |d*((p.2:ℝ)+(p.1:ℝ)/2)-Q.center 0|<Q.side/2
    rw [abs_lt]
    constructor <;> nlinarith [(div_lt_iff₀ hd).mp (show (Q.center 0-Q.side/2)/d < (p.2:ℝ)+(p.1:ℝ)/2 by linarith [hc.1]),
      (lt_div_iff₀ hd).mp (show (p.2:ℝ)+(p.1:ℝ)/2 < (Q.center 0+Q.side/2)/d by linarith [hc.2])]
  · change |gridHeight d*(p.1:ℝ)-Q.center 1|<Q.side/2
    rw [abs_lt]
    constructor <;> nlinarith [(div_lt_iff₀ HH).mp hr.1,(lt_div_iff₀ HH).mp hr.2]

theorem square_grid_count {d : ℝ} (hd : 0<d) (Q : Square) :
    Q.side^2-Q.side*(d+gridHeight d) ≤ d*gridHeight d*((squareGrid d Q).card:ℝ) := by
  let h := gridHeight d
  have hh : 0<h := gridHeight_pos hd
  have hhd : h≤d := gridHeight_le hd
  by_cases hs : d≤Q.side
  · have row : Q.side-h ≤ h*((gridRows d Q).card:ℝ) := by
      have H := openInts_count ((Q.center 1-Q.side/2)/h) ((Q.center 1+Q.side/2)/h)
      change _ ≤ ((gridRows d Q).card:ℝ) at H
      have He : (Q.center 1+Q.side/2)/h-(Q.center 1-Q.side/2)/h-1 = (Q.side-h)/h := by field_simp; ring
      rw [He] at H
      have H := (div_le_iff₀ hh).mp H
      linarith
    have col (j : ℤ) : Q.side-d ≤ d*((gridCols d Q j).card:ℝ) := by
      have H := openInts_count ((Q.center 0-Q.side/2)/d-(j:ℝ)/2) ((Q.center 0+Q.side/2)/d-(j:ℝ)/2)
      change _ ≤ ((gridCols d Q j).card:ℝ) at H
      have He : (Q.center 0+Q.side/2)/d-(j:ℝ)/2-((Q.center 0-Q.side/2)/d-(j:ℝ)/2)-1 = (Q.side-d)/d := by field_simp; ring
      rw [He] at H
      have H := (div_le_iff₀ hd).mp H
      linarith
    have Hsum : ((gridRows d Q).card:ℝ)*(Q.side-d) ≤ d*((squareGrid d Q).card:ℝ) := by
      rw [squareGrid, Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
      calc
        _ = ∑ j ∈ gridRows d Q, (Q.side-d) := by simp [nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum (fun j _ => col j)
    have H1 := mul_le_mul_of_nonneg_right row (sub_nonneg.mpr hs)
    have H2 := mul_le_mul_of_nonneg_left Hsum hh.le
    change Q.side^2-Q.side*(d+h) ≤ d*h*((squareGrid d Q).card:ℝ)
    nlinarith [mul_pos hd hh]
  · have H : Q.side-d-h<0 := by linarith
    change Q.side^2-Q.side*(d+h) ≤ d*h*((squareGrid d Q).card:ℝ)
    nlinarith [mul_neg_of_pos_of_neg Q.side_pos H, mul_nonneg (mul_nonneg hd.le hh.le) (Nat.cast_nonneg ((squareGrid d Q).card))]

end EFTNearest
