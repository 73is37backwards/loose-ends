module
public import problems.klee_universal_simplex_sections.lean.Model
public import problems.klee_universal_simplex_sections.lean.Frame
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace KleeSimilarity
open Matrix
open scoped Matrix

/-- The sum of absolute matrix entries bounds each row of a matrix-vector
product on a coordinate-bounded set. -/
theorem row_bound {κ τ : Type*} [Fintype κ] [Fintype τ]
    (Q : Matrix τ κ ℝ) (x : κ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hx : ∀ j, |x j| ≤ R) (i : τ) :
    |(Q *ᵥ x) i| ≤ R * (∑ i' : τ, ∑ j : κ, |Q i' j|) := by
  classical
  calc
    |(Q *ᵥ x) i| = |∑ j : κ, Q i j * x j| := rfl
    _ ≤ ∑ j : κ, |Q i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : κ, R * |Q i j| := Finset.sum_le_sum fun j _ => by
      rw [abs_mul,mul_comm (|Q i j|) (|x j|)]
      exact mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)
    _ = R * ∑ j : κ, |Q i j| := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j _ => abs_nonneg (Q i' j))
        (Finset.mem_univ i)) hR

/-- A fixed unit cube with `r+d` coordinates is similarity-universal for
bounded full-dimensional intersections of `r` affine halfspaces in `d+1`
dimensions. The image of a strict target point is strictly inside the cube. -/
theorem cube_universal_facets {d : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix ι (Fin (d+1)) ℝ) (b : ι → ℝ)
    (hne : A ≠ 0) (hbd : CoordBounded (polytope A b)) (hstrict : StrictPoint A b) :
    ∃ (Q : Matrix (ι ⊕ Fin d) (Fin (d+1)) ℝ) (δ : ℝ)
      (y : ι ⊕ Fin d → ℝ),
      Qᵀ * Q = 1 ∧ 0 < δ ∧
      (∀ x, x ∈ polytope A b ↔ y + δ • (Q *ᵥ x) ∈ cube (ι ⊕ Fin d)) ∧
      ∃ x ∈ polytope A b, ∀ i,
        0 < (y + δ • (Q *ᵥ x)) i ∧ (y + δ • (Q *ᵥ x)) i < 1 := by
  classical
  obtain ⟨c,hc,B,hgram⟩ := frameCompletion (-A) (neg_ne_zero.mpr hne)
  let Q := stack (c • (-A)) B
  obtain ⟨R,hR⟩ := hbd
  let R' := max R 0
  let L : ℝ := ∑ i : ι ⊕ Fin d, ∑ j : Fin (d+1), |Q i j|
  let H : ℝ := ∑ i : ι, |c*b i|
  let M := 1 + H + R'*L
  have hR' : 0 ≤ R' := le_max_right ..
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 < M := by dsimp [M]; linarith [mul_nonneg hR' hL]
  let δ : ℝ := (4*M)⁻¹
  have hd : 0 < δ := inv_pos.mpr (mul_pos (by norm_num) hM)
  have hdM : δ*M = 1/4 := by
    dsimp [δ]
    field_simp [ne_of_gt hM]
  let y : ι ⊕ Fin d → ℝ := Sum.elim (fun i => δ*c*b i) (fun _ => 1/2)
  have hQi (x : Fin (d+1) → ℝ) (i : ι) :
      (Q *ᵥ x) (Sum.inl i) = -(c * (A *ᵥ x) i) := by
    change ((c • (-A))*ᵥx) i = _
    rw [Matrix.smul_mulVec,Matrix.neg_mulVec]
    simp [Pi.smul_apply,smul_eq_mul]
  have first (x : Fin (d+1) → ℝ) (i : ι) :
      (y + δ • (Q *ᵥ x)) (Sum.inl i) = δ*c*(b i - (A *ᵥ x) i) := by
    change δ*c*b i + δ * (Q *ᵥ x) (Sum.inl i) = _
    rw [hQi]
    ring
  have pad (x : Fin (d+1) → ℝ) (i : Fin d) :
      (y + δ • (Q *ᵥ x)) (Sum.inr i) = 1/2 + δ*(Q *ᵥ x) (Sum.inr i) := rfl
  have hxbound {x : Fin (d+1) → ℝ} (hx : x ∈ polytope A b) (i) :
      |(Q *ᵥ x) i| ≤ R'*L := row_bound Q x R' hR'
      (fun j => (hR x hx j).trans (le_max_left ..)) i
  have hb (i : ι) : |c*b i| ≤ H :=
    Finset.single_le_sum (fun j _ => abs_nonneg (c*b j)) (Finset.mem_univ i)
  have padSmall {x} (hx : x ∈ polytope A b) (i : Fin d) :
      |δ * (Q *ᵥ x) (Sum.inr i)| < 1/2 := by
    have hb' := mul_le_mul_of_nonneg_left (hxbound hx (Sum.inr i)) hd.le
    have hML : R'*L < M := by dsimp [M]; linarith
    have hp := mul_lt_mul_of_pos_left hML hd
    rw [hdM] at hp
    rw [abs_mul,abs_of_pos hd]
    linarith
  have firstSmall {x} (hx : x ∈ polytope A b) (i : ι) :
      |(y+δ • (Q *ᵥ x)) (Sum.inl i)| < 1/2 := by
    change |δ*c*b i + δ*(Q *ᵥ x) (Sum.inl i)| < 1/2
    rw [show δ*c*b i + δ*(Q *ᵥ x) (Sum.inl i) = δ*(c*b i+(Q *ᵥ x) (Sum.inl i)) by ring,
      abs_mul,abs_of_pos hd]
    have hb' := abs_add_le (c*b i) ((Q *ᵥ x) (Sum.inl i))
    have hb'' := hb i
    have hq := hxbound hx (Sum.inl i)
    have hsum : |c*b i+(Q *ᵥ x) (Sum.inl i)| < M := by dsimp [M]; linarith
    have hlt := mul_lt_mul_of_pos_left hsum hd
    rw [hdM] at hlt
    linarith
  refine ⟨Q,δ,y,hgram,hd,?_,?_⟩
  · intro x
    constructor
    · intro hx i
      rcases i with i|i
      · have hlo := show (A *ᵥ x) i ≤ b i from hx i
        exact ⟨by rw [first]; exact mul_nonneg (mul_nonneg hd.le hc.le) (sub_nonneg.mpr hlo),
          by have hh := (abs_lt.mp (firstSmall hx i)).2; linarith⟩
      · rw [pad]
        obtain ⟨hl,hr⟩ := abs_lt.mp (padSmall hx i)
        constructor <;> linarith
    · intro hx i
      have hh := (hx (Sum.inl i)).1
      rw [first] at hh
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (mul_pos hd hc))
  · obtain ⟨x,hx⟩ := hstrict
    have hxS : x ∈ polytope A b := fun i => (hx i).le
    refine ⟨x,hxS,?_⟩
    intro i
    rcases i with i|i
    · exact ⟨by rw [first]; exact mul_pos (mul_pos hd hc) (sub_pos.mpr (hx i)),
        by have hh := (abs_lt.mp (firstSmall hxS i)).2; linarith⟩
    · rw [pad]
      obtain ⟨hl,hr⟩ := abs_lt.mp (padSmall hxS i)
      constructor <;> linarith


/-- The diagonal case has exactly `2(d+1)` ambient coordinates. -/
theorem cube_universal {d : ℕ}
    (A : Matrix (Fin (d+2)) (Fin (d+1)) ℝ) (b : Fin (d+2) → ℝ)
    (hne : A ≠ 0) (hbd : CoordBounded (polytope A b)) (hstrict : StrictPoint A b) :
    ∃ (Q : Matrix ((Fin (d+2)) ⊕ Fin d) (Fin (d+1)) ℝ) (δ : ℝ)
      (y : (Fin (d+2)) ⊕ Fin d → ℝ),
      Qᵀ * Q = 1 ∧ 0 < δ ∧
      (∀ x, x ∈ polytope A b ↔ y + δ • (Q *ᵥ x) ∈ cube ((Fin (d+2)) ⊕ Fin d)) ∧
      ∃ x ∈ polytope A b, ∀ i,
        0 < (y + δ • (Q *ᵥ x)) i ∧ (y + δ • (Q *ᵥ x)) i < 1  :=
  cube_universal_facets A b hne hbd hstrict

end KleeSimilarity
