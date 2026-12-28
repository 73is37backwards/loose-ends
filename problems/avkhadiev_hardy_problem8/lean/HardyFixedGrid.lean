module
public import problems.avkhadiev_hardy_problem8.lean.HardyFacetGrid
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace HardyFixedGrid
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Index := Fin 2 → ℤ

/-- Fixed lattice in the facet's intrinsic orthonormal coordinates. -/
def center (a : ℝ) (k : Index) : Plane :=
  WithLp.toLp 2 (fun i => a * (k i : ℝ))

def rounded (a : ℝ) (x : Plane) : Index :=
  fun i => ⌊ x i / a + 1/2 ⌋

/-- The closed square cell, centered at the fixed lattice point, of side a. -/
def cell (a : ℝ) (k : Index) : Set Plane :=
  {x | ∀ i, |x i - center a k i| ≤ a/2}

theorem round_coord (a : ℝ) (ha : 0 < a) (x : Plane) (i : Fin 2) :
    |x i - center a (rounded a x) i| ≤ a/2 := by
  have h₁ := Int.floor_le (x i / a + 1/2)
  have h₂ := Int.lt_floor_add_one (x i / a + 1/2)
  unfold center rounded
  change |x i - a * (⌊x i / a + 1 / 2⌋ : ℝ)| ≤ a/2
  rw [abs_le]
  have e : x i / a * a = x i := div_mul_cancel₀ _ ha.ne'
  constructor
  · have hh := mul_le_mul_of_nonneg_right h₁ ha.le
    nlinarith
  · have hh := mul_lt_mul_of_pos_right h₂ ha
    nlinarith

theorem mem_round_cell (a : ℝ) (ha : 0 < a) (x : Plane) :
    x ∈ cell a (rounded a x) :=
  round_coord a ha x

/-- Rounded center is a nearest grid center, coordinate by coordinate. -/
theorem round_coord_nearest (a : ℝ) (ha : 0 < a) (x : Plane) (k : Index) (i : Fin 2) :
    |x i - center a (rounded a x) i| ≤ |x i - center a k i| := by
  let j := rounded a x i
  have hr := round_coord a ha x i
  change |x i - a * (j : ℝ)| ≤ a/2 at hr
  change |x i - a * (j : ℝ)| ≤ |x i - a*(k i : ℝ)|
  rcases lt_trichotomy (k i) j with h | h | h
  · have h' : (k i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k i + 1 ≤ j by omega)
    have hgap := mul_le_mul_of_nonneg_left h' ha.le
    have hc := (abs_le.mp hr).1
    have hright : a/2 ≤ x i - a*(k i : ℝ) := by linarith
    exact hr.trans (hright.trans (le_abs_self _))
  · simp [h]
  · have h' : (j : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast (show j + 1 ≤ k i by omega)
    have hgap := mul_le_mul_of_nonneg_left h' ha.le
    have hc := (abs_le.mp hr).2
    have hright : a/2 ≤ -(x i-a*(k i : ℝ)) := by linarith
    exact hr.trans (hright.trans (neg_le_abs _))

theorem cell_dist (a : ℝ) (ha : 0 < a) (k : Index) (x : Plane)
    (hx : x ∈ cell a k) : dist x (center a k) ≤ Real.sqrt 2 * (a/2) := by
  rw [dist_eq_norm]
  have hs : ‖x - center a k‖^2 ≤ (Real.sqrt 2 * (a/2))^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ a/2)).2 (hx 0)
    have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ a/2)).2 (hx 1)
    rw [sq_abs] at h0 h1
    have hsq := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
    change (x 0-center a k 0)^2+(x 1-center a k 1)^2 ≤ _
    rw [mul_pow, hsq]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hs

theorem round_nearest (a : ℝ) (ha : 0 < a) (x : Plane) (k : Index) :
    dist x (center a (rounded a x)) ≤ dist x (center a k) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hs : ‖x - center a (rounded a x)‖^2 ≤ ‖x-center a k‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 (round_coord_nearest a ha x k 0)
    have h1 := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 (round_coord_nearest a ha x k 1)
    rw [sq_abs, sq_abs] at h0 h1
    change (x 0-center a (rounded a x) 0)^2+(x 1-center a (rounded a x) 1)^2 ≤
      (x 0-center a k 0)^2+(x 1-center a k 1)^2
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hs

/-- Intrinsic Lebesgue area of the actual fixed cell. -/
theorem cell_volume (a : ℝ) (ha : 0 < a) (k : Index) :
    volume (cell a k) = ENNReal.ofReal (a^2) := by
  let box : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ (fun i => Set.Icc (center a k i-a/2) (center a k i+a/2))
  have hbox : MeasurableSet box := MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)
  have heq : cell a k = WithLp.ofLp ⁻¹' box := by
    ext x
    simp only [cell, Set.mem_ofPred_eq, Set.mem_preimage, box, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    constructor
    · intro h i
      have hh := abs_le.mp (h i)
      change center a k i - a/2 ≤ x i ∧ x i ≤ center a k i+a/2
      constructor <;> linarith
    · intro h i
      have hh := h i
      change center a k i - a/2 ≤ x i ∧ x i ≤ center a k i+a/2 at hh
      exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hbox.nullMeasurableSet]
  unfold box
  rw [volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc]
  have hdiff (i : Fin 2) : center a k i + a / 2 - (center a k i - a / 2) = a := by ring
  simp [hdiff, ← ENNReal.ofReal_mul ha.le, pow_two]

def retained (a : ℝ) (R : Set Plane) : Set Index :=
  {k | center a k ∈ R}

/-- Bounded center region contains only finitely many fixed grid points. -/
theorem retained_finite (a : ℝ) (ha : 0 < a) (R : Set Plane) (B : ℝ)
    (hB : ∀ x ∈ R, ∀ i, |x i| ≤ B) :
    (retained a R).Finite := by
  let N : ℤ := ⌈B/a⌉
  refine (Set.Finite.pi' (fun _ : Fin 2 => Set.finite_Icc (-N) N)).subset ?_
  intro k hk i
  have h := hB _ hk i
  change |a*(k i : ℝ)| ≤ B at h
  rw [abs_mul, abs_of_pos ha] at h
  have h' := (le_div_iff₀ ha).2 (by simpa [mul_comm] using h)
  have hN : B/a ≤ (N : ℝ) := Int.le_ceil _
  have h'' := abs_le.mp (h'.trans hN)
  exact ⟨by exact_mod_cast h''.1, by exact_mod_cast h''.2⟩

/-- Finite cell area bound for a subset covered by the fixed grid's retained cells.
The margin hypothesis is given in the intrinsic Euclidean distance. -/
theorem fixed_grid_cover (a : ℝ) (ha : 0 < a) (K R : Set Plane) (B : ℝ)
    (hB : ∀ x ∈ R, ∀ i, |x i| ≤ B)
    (hmargin : ∀ x ∈ K, ∀ y, dist x y ≤ Real.sqrt 2*(a/2) → y ∈ R) :
    ∃ t : Finset Index,
      (∀ k, k ∈ t ↔ center a k ∈ R) ∧
      K ⊆ ⋃ k ∈ t, cell a k ∧
      volume K ≤ (t.card : ℝ≥0∞) * ENNReal.ofReal (a^2) := by
  classical
  let t := (retained_finite a ha R B hB).toFinset
  have ht (k : Index) : k ∈ t ↔ center a k ∈ R := by
    simp [t, retained]
  have hcover : K ⊆ ⋃ k ∈ t, cell a k := by
    intro x hx
    let k := rounded a x
    have hcell := mem_round_cell a ha x
    have hR : center a k ∈ R := hmargin x hx _ (cell_dist a ha k x hcell)
    exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨(ht k).2 hR, hcell⟩⟩
  refine ⟨t, ht, hcover, ?_⟩
  calc
    volume K ≤ volume (⋃ k ∈ t, cell a k) := measure_mono hcover
    _ ≤ ∑ k ∈ t, volume (cell a k) := measure_biUnion_finset_le t _
    _ = _ := by simp [cell_volume a ha]

/-- Specialization to the exact spacing 2(1+γ)λ and radius √2(1+γ)λ. -/
theorem facet_fixed_grid_cover (γ l : ℝ) (hγ : 0 ≤ γ) (hl : 0 < l)
    (K R : Set Plane) (B : ℝ)
    (hB : ∀ x ∈ R, ∀ i, |x i| ≤ B)
    (hmargin : ∀ x ∈ K, ∀ y, dist x y ≤ Real.sqrt 2*(1+γ)*l → y ∈ R) :
    ∃ t : Finset Index,
      (∀ k, k ∈ t ↔ center (2*(1+γ)*l) k ∈ R) ∧
      K ⊆ ⋃ k ∈ t, cell (2*(1+γ)*l) k ∧
      volume K ≤ (t.card : ℝ≥0∞) * ENNReal.ofReal ((2*(1+γ)*l)^2) := by
  refine fixed_grid_cover _ (by positivity) K R B hB ?_
  intro x hx y hy
  exact hmargin x hx y (by convert hy using 1; ring)

#print axioms round_coord
#print axioms mem_round_cell
#print axioms round_coord_nearest
#print axioms cell_dist
#print axioms round_nearest
#print axioms cell_volume
#print axioms retained_finite
#print axioms fixed_grid_cover
#print axioms facet_fixed_grid_cover
end
end HardyFixedGrid

end AvkhadievHardyProblem8
