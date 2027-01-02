module
public import problems.melzak_right_cylinder.lean.Defs
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

noncomputable section

/-- The regular simplex described by its unit outward normals and unit inradius. -/
def simplex {n : ℕ} (ν : Fin (n+1) → E n) : Set (E n) :=
  {x | ∀ i, inner ℝ (ν i) x ≤ 1}

theorem simplex_zero_mem {n : ℕ} (ν : Fin (n+1) → E n) :
    0 ∈ simplex ν := by simp [simplex]

theorem simplex_convex {n : ℕ} (ν : Fin (n+1) → E n) :
    Convex ℝ (simplex ν) := by
  intro x hx y hy a b ha hb hab i
  have hx' := hx i
  have hy' := hy i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith

theorem simplex_ball_subset {n : ℕ} (ν : Fin (n+1) → E n)
    (hunit : ∀ i, ‖ν i‖ = 1) :
    Metric.closedBall 0 1 ⊆ simplex ν := by
  intro x hx i
  have hnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  calc
    inner ℝ (ν i) x ≤ ‖ν i‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ 1 := by simpa [hunit] using hnorm

theorem simplex_sum_inner {n : ℕ} (ν : Fin (n+1) → E n)
    (hsum : ∑ i, ν i = 0) (x : E n) :
    ∑ i, inner ℝ (ν i) x = 0 := by
  rw [← sum_inner, hsum, inner_zero_left]

theorem simplex_eq_convexHull {n : ℕ} (hn : 0 < n) (ν : Fin (n+1) → E n)
    (hsum : ∑ i, ν i = 0)
    (hinner : ∀ i j, inner ℝ (ν i) (ν j) = if i = j then 1 else -1/(n:ℝ))
    (hreconstruct : ∀ x : E n,
      ∑ i, inner ℝ (ν i) x • ν i = (((n+1:ℕ):ℝ)/(n:ℝ)) • x) :
    simplex ν = convexHull ℝ (Set.range fun i => (-(n:ℝ)) • ν i) := by
  classical
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hNR : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have hv : ∀ j, (-(n:ℝ)) • ν j ∈ simplex ν := by
    intro j i
    rw [real_inner_smul_right, hinner]
    split_ifs with h
    · nlinarith
    · field_simp
      exact le_rfl
  apply Set.Subset.antisymm
  · intro x hx
    let a : Fin (n+1) → ℝ := fun i => (1-inner ℝ (ν i) x)/((n+1:ℕ):ℝ)
    have ha0 : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), 0 ≤ a i :=
      fun i _ => div_nonneg (sub_nonneg.mpr (hx i)) hNR.le
    have ha1 : ∑ i, a i = 1 := by
      simp only [a, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, simplex_sum_inner ν hsum,
        sub_zero]
      exact div_self hNR.ne'
    have hrep : (∑ i, a i • ((-(n:ℝ)) • ν i)) = x := by
      calc
        _ = ∑ i, ((-(n:ℝ))/((n+1:ℕ):ℝ)) •
            (ν i - inner ℝ (ν i) x • ν i) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp only [a, smul_sub, smul_smul, ← sub_smul]
              congr 1
              ring
        _ = ((-(n:ℝ))/((n+1:ℕ):ℝ)) • (∑ i, ν i - ∑ i, inner ℝ (ν i) x • ν i) := by
              rw [← Finset.sum_sub_distrib, Finset.smul_sum]
        _ = x := by
              rw [hsum, hreconstruct, zero_sub, smul_neg, smul_smul]
              have hcoef : (-(n:ℝ))/((n+1:ℕ):ℝ) * (((n+1:ℕ):ℝ)/(n:ℝ)) = -1 := by
                field_simp
              rw [hcoef, neg_one_smul, neg_neg]
    rw [← hrep]
    exact (convex_convexHull ℝ _).sum_mem ha0 ha1
      (fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩)
  · apply convexHull_min _ (simplex_convex ν)
    rintro x ⟨i,rfl⟩
    exact hv i

theorem simplex_body {n : ℕ} (hn : 0 < n) (ν : Fin (n+1) → E n)
    (hunit : ∀ i, ‖ν i‖ = 1)
    (hsum : ∑ i, ν i = 0)
    (hinner : ∀ i j, inner ℝ (ν i) (ν j) = if i = j then 1 else -1/(n:ℝ))
    (hreconstruct : ∀ x : E n,
      ∑ i, inner ℝ (ν i) x • ν i = (((n+1:ℕ):ℝ)/(n:ℝ)) • x) :
    Body (simplex ν) := by
  refine ⟨?_,simplex_convex ν,?_⟩
  · rw [simplex_eq_convexHull hn ν hsum hinner hreconstruct]
    exact (Set.finite_range _).isCompact_convexHull ℝ
  · refine ⟨0, ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 zero_lt_one)
      (simplex_ball_subset ν hunit)

theorem simplex_normals_separate {n : ℕ} (hn : 0 < n) (ν : Fin (n+1) → E n)
    (hreconstruct : ∀ x : E n,
      ∑ i, inner ℝ (ν i) x • ν i = (((n+1:ℕ):ℝ)/(n:ℝ)) • x)
    {x : E n} (hx : ∀ i, inner ℝ (ν i) x = 0) : x = 0 := by
  have h := hreconstruct x
  simp only [hx, zero_smul, Finset.sum_const_zero] at h
  have hcoef : (((n+1:ℕ):ℝ)/(n:ℝ)) ≠ 0 := by positivity
  exact (smul_eq_zero.mp h.symm).resolve_left hcoef

/-- Every zero-sum prescribed vector of facet offsets is attained by a translation. -/
theorem simplex_translate_offsets {n : ℕ} (hn : 0 < n) (ν : Fin (n+1) → E n)
    (hinner : ∀ i j, inner ℝ (ν i) (ν j) = if i = j then 1 else -1/(n:ℝ))
    (a : Fin (n+1) → ℝ) (ha : ∑ i, a i = 0) :
    ∃ c : E n, ∀ i, inner ℝ (ν i) c = a i := by
  classical
  let c : E n := ((n:ℝ)/((n+1:ℕ):ℝ)) • ∑ j, a j • ν j
  refine ⟨c,?_⟩
  intro i
  have hnR : (n:ℝ) ≠ 0 := by positivity
  have hNR : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  have hsumErase : ∑ j ∈ Finset.univ.erase i, a j = -a i := by
    have h := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
    rw [ha] at h
    linarith
  rw [show inner ℝ (ν i) c = ((n:ℝ)/((n+1:ℕ):ℝ)) *
      ∑ j, a j * inner ℝ (ν i) (ν j) by
        simp [c, real_inner_smul_right, inner_sum]]
  have htotal : ∑ j, a j * inner ℝ (ν i) (ν j) = a i + (-1/(n:ℝ)) * (-a i) := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    simp only [hinner i i, ite_true, mul_one]
    rw [add_comm]
    congr 1
    rw [← hsumErase, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    simp [hinner, hne, mul_comm]
  rw [htotal]
  push_cast
  field_simp

def erosionCharge {n : ℕ} (ν : Fin (n+1) → E n) (v : E n) : ℝ :=
  ∑ i, max 0 (inner ℝ (ν i) v)

def erosionScale {n : ℕ} (ν : Fin (n+1) → E n) (v : E n) (l : ℝ) : ℝ :=
  1-l*erosionCharge ν v/((n+1:ℕ):ℝ)

def erosionOffset {n : ℕ} (ν : Fin (n+1) → E n) (v : E n) (l : ℝ)
    (i : Fin (n+1)) : ℝ := 1-l*max 0 (inner ℝ (ν i) v)

theorem erosionCharge_twice {n : ℕ} (ν : Fin (n+1) → E n)
    (hsum : ∑ i, ν i = 0) (v : E n) :
    2 * erosionCharge ν v = ∑ i, |inner ℝ (ν i) v| := by
  have hpoint : ∀ x : ℝ, 2 * max 0 x = |x| + x := by
    intro x
    rcases le_total 0 x with hx|hx
    · rw [max_eq_right hx, abs_of_nonneg hx]; ring
    · rw [max_eq_left hx, abs_of_nonpos hx]; ring
  simp only [erosionCharge, Finset.mul_sum, hpoint, Finset.sum_add_distrib,
    simplex_sum_inner ν hsum, add_zero]

theorem erosionCharge_pos {n : ℕ} (hn : 0 < n) (ν : Fin (n+1) → E n)
    (hsum : ∑ i, ν i = 0)
    (hreconstruct : ∀ x : E n,
      ∑ i, inner ℝ (ν i) x • ν i = (((n+1:ℕ):ℝ)/(n:ℝ)) • x)
    {v : E n} (hv : v ≠ 0) : 0 < erosionCharge ν v := by
  by_contra! h
  have hq := erosionCharge_twice ν hsum v
  have hsum0 : ∑ i, |inner ℝ (ν i) v| = 0 := by
    have hnon : 0 ≤ ∑ i, |inner ℝ (ν i) v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hi : ∀ i, inner ℝ (ν i) v = 0 := by
    intro i
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => abs_nonneg (inner ℝ (ν j) v))).mp hsum0 i
        (Finset.mem_univ i)
    exact abs_eq_zero.mp hzero
  exact hv (simplex_normals_separate hn ν hreconstruct hi)

theorem simplex_erode_mem {n : ℕ} (ν : Fin (n+1) → E n) (v : E n) {l : ℝ}
    (hl : 0 ≤ l) (x : E n) :
    x ∈ erode (simplex ν) v l ↔ ∀ i, inner ℝ (ν i) x ≤ erosionOffset ν v l i := by
  constructor
  · rintro ⟨h₁,h₂⟩ i
    have ha := h₁ i
    have hb := h₂ i
    rw [inner_add_right, real_inner_smul_right] at hb
    unfold erosionOffset
    rcases le_total 0 (inner ℝ (ν i) v) with hh|hh
    · rw [max_eq_right hh]; linarith
    · rw [max_eq_left hh, mul_zero, sub_zero]; exact ha
  · intro hx
    constructor
    · intro i
      have hi := hx i
      unfold erosionOffset at hi
      have hnon : 0 ≤ l * max 0 (inner ℝ (ν i) v) :=
        mul_nonneg hl (le_max_left _ _)
      linarith
    · intro i
      rw [inner_add_right, real_inner_smul_right]
      have hi := hx i
      unfold erosionOffset at hi
      have hle := mul_le_mul_of_nonneg_left (le_max_right 0 (inner ℝ (ν i) v)) hl
      linarith

theorem erosionOffset_sum {n : ℕ} (ν : Fin (n+1) → E n) (v : E n) (l : ℝ) :
    ∑ i, erosionOffset ν v l i = ((n+1:ℕ):ℝ)*erosionScale ν v l := by
  have hNR : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  simp only [erosionOffset, erosionScale, erosionCharge, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]
  field_simp

theorem simplex_erosion {n : ℕ} (hn : 0 < n) (ν : Fin (n+1) → E n)
    (hsum : ∑ i, ν i = 0)
    (hinner : ∀ i j, inner ℝ (ν i) (ν j) = if i = j then 1 else -1/(n:ℝ))
    (hreconstruct : ∀ x : E n,
      ∑ i, inner ℝ (ν i) x • ν i = (((n+1:ℕ):ℝ)/(n:ℝ)) • x)
    (v : E n) {l : ℝ} (hl : 0 ≤ l) (hne : (erode (simplex ν) v l).Nonempty) :
    ∃ c : E n, 0 ≤ erosionScale ν v l ∧
      erode (simplex ν) v l = homothety (simplex ν) c (erosionScale ν v l) := by
  let scale : ℝ := erosionScale ν v l
  let a : Fin (n+1) → ℝ := fun i => erosionOffset ν v l i - scale
  have hNR : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have ha : ∑ i, a i = 0 := by
    simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, erosionOffset_sum, scale, sub_self]
  obtain ⟨c,hc⟩ := simplex_translate_offsets hn ν hinner a ha
  obtain ⟨x,hx⟩ := hne
  have hx' := (simplex_erode_mem ν v hl x).mp hx
  have hscale : 0 ≤ scale := by
    have hsumle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx' i)
    rw [simplex_sum_inner ν hsum, erosionOffset_sum] at hsumle
    exact nonneg_of_mul_nonneg_right hsumle hNR
  refine ⟨c,hscale,?_⟩
  have hchar (z : E n) :
      z ∈ erode (simplex ν) v l ↔ ∀ i, inner ℝ (ν i) (z-c) ≤ scale := by
    rw [simplex_erode_mem ν v hl]
    simp only [inner_sub_right, hc, a]
    constructor <;> intro hz i <;> have h := hz i <;> linarith
  apply Set.Subset.antisymm
  · intro z hz
    have hz' := (hchar z).mp hz
    rcases eq_or_lt_of_le hscale with hzero|hpos
    · have hscale0 : scale=0 := hzero.symm
      have hneg : ∀ i, inner ℝ (ν i) (z-c) ≤ 0 := fun i => hscale0 ▸ hz' i
      have hall : ∀ i, inner ℝ (ν i) (z-c) = 0 := by
        have hsum0 := simplex_sum_inner ν hsum (z-c)
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonpos
          (fun j (_ : j ∈ Finset.univ) => hneg j)).mp hsum0 i (Finset.mem_univ i)
      have hzc : z = c := sub_eq_zero.mp (simplex_normals_separate hn ν hreconstruct hall)
      refine ⟨0,simplex_zero_mem ν,?_⟩
      simp [hzc]
    · refine ⟨scale⁻¹ • (z-c), ?_, ?_⟩
      · intro i
        rw [real_inner_smul_right, ← div_eq_inv_mul]
        exact (div_le_iff₀ hpos).mpr (by simpa using hz' i)
      · change c + scale • (scale⁻¹ • (z-c)) = z
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        abel
  · rintro z ⟨y,hy,rfl⟩
    apply (hchar _).mpr
    intro i
    change inner ℝ (ν i) (c+scale • y-c) ≤ scale
    rw [add_sub_cancel_left, real_inner_smul_right]
    simpa using mul_le_mul_of_nonneg_left (hy i) hscale

theorem homothety_zero_simplex {n : ℕ} (ν : Fin (n+1) → E n) (c : E n) :
    homothety (simplex ν) c 0 = {c} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simp
  · intro hx
    have hx' : x=c := hx
    refine ⟨0,simplex_zero_mem ν,?_⟩
    simp [hx']

end
end MelzakCylinder
