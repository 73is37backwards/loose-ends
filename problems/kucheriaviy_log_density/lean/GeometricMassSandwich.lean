module
public import problems.kucheriaviy_log_density.lean.GeometricDecomposition
public import problems.kucheriaviy_log_density.lean.GeometricRankNormalization
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace Kucheriaviy
open Finset WeightedSperner
noncomputable section

/-- The full mass of any finite subset of the exponent lattice does not exceed
the normalizer. This does not require the antichain property. -/
theorem finite_exponent_mass_le_normalizer {d : ℕ} (q : Fin d → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i < 1) (E : Finset (Fin d → ℕ)) :
    ∑ e ∈ E, vectorWeight q e ≤ normalizer q := by
  classical
  let rank : (Fin d → ℕ) → ℕ := fun e => ∑ i, e i
  let R := E.image rank
  have hm : ∀ e ∈ E, rank e ∈ R := fun e he => mem_image.mpr ⟨e,he,rfl⟩
  have hsum : ∑ k ∈ R, ∑ e ∈ E.filter (fun e => rank e = k), vectorWeight q e =
      ∑ e ∈ E, vectorWeight q e := sum_fiberwise_of_maps_to hm (vectorWeight q)
  rw [← hsum]
  calc
    _ ≤ ∑ k ∈ R, rankMass q k := by
      apply sum_le_sum
      intro k _
      unfold rankMass
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he
        exact mem_rankLayer.mpr (mem_filter.mp he).2
      · intro e _ _
        exact Finset.prod_nonneg (fun i _ => pow_nonneg (hq0 i) _)
    _ ≤ ∑' k, rankMass q k :=
      (hasSum_rankMass q hq0 hq1).summable.sum_le_tsum R (fun k _ => rankMass_nonneg q hq0 k)
    _ = normalizer q := (hasSum_rankMass q hq0 hq1).tsum_eq

theorem finite_selected_mass_identity {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (z : ℝ)
    (A B : Finset ℕ) (hA : ∀ a ∈ A, a ≠ 0) (hB : ∀ b ∈ B, b ≠ 0)
    (hmap : ∀ a ∈ A, selectedCore p a ∈ B) :
    ∑ a ∈ A, weight z a =
      ∑ b ∈ B, weight z b * ∑ e ∈ fiberExponents p A b, vectorWeight (selectedRatio z p) e := by
  classical
  have hs : ∑ b ∈ B, ∑ a ∈ selectedFiber p A b, weight z a =
      ∑ a ∈ A, weight z a := by
    unfold selectedFiber
    exact sum_fiberwise_of_maps_to hmap (weight z)
  rw [← hs]
  apply sum_congr rfl
  intro b hb
  exact selectedFiber_weight_identity hp hinj hA z (hB b hb)

theorem finite_selected_mass_upper {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {z : ℝ} (hz : 0 ≤ z)
    (hq1 : ∀ i, selectedRatio z p i < 1)
    (A B : Finset ℕ) (hA : ∀ a ∈ A, a ≠ 0) (hB : ∀ b ∈ B, b ≠ 0)
    (hmap : ∀ a ∈ A, selectedCore p a ∈ B) :
    ∑ a ∈ A, weight z a ≤ normalizer (selectedRatio z p) * ∑ b ∈ B, weight z b := by
  have hq0 : ∀ i, 0 ≤ selectedRatio z p i := fun i =>
    div_nonneg hz (Nat.cast_nonneg _)
  rw [finite_selected_mass_identity hp hinj z A B hA hB hmap]
  calc
    _ ≤ ∑ b ∈ B, weight z b * normalizer (selectedRatio z p) := by
      apply sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (finite_exponent_mass_le_normalizer _ hq0 hq1 _)
        (weight_nonneg hz b)
    _ = _ := by rw [← sum_mul, mul_comm]

theorem totalWeight_selected_upper {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {z : ℝ} (hz : 0 ≤ z)
    (hq1 : ∀ i, selectedRatio z p i < 1) (N : ℕ) :
    totalWeight z N ≤ normalizer (selectedRatio z p) * roughMass z p N := by
  unfold totalWeight roughMass
  apply finite_selected_mass_upper hp hinj hz hq1
  · intro a ha
    have := (mem_Icc.mp ha).1
    omega
  · intro b hb
    exact (mem_roughSet.mp hb).2.1.ne'
  · intro a ha
    have ha0 : a ≠ 0 := by have := (mem_Icc.mp ha).1; omega
    have hr := selectedCore_rough hp hinj ha0
    exact mem_roughSet.mpr ⟨mem_Icc.mpr ⟨hr.1,
      (selectedCore_le p a).trans (mem_Icc.mp ha).2⟩, hr⟩

def roughOddSet {d : ℕ} (p : Fin d → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (roughSet p N).filter Odd

def roughOddMass {d : ℕ} (z : ℝ) (p : Fin d → ℕ) (N : ℕ) : ℝ :=
  ∑ b ∈ roughOddSet p N, weight z b

theorem mem_roughOddSet {d N b : ℕ} {p : Fin d → ℕ} :
    b ∈ roughOddSet p N ↔ b ∈ roughSet p N ∧ Odd b := by
  classical
  simp [roughOddSet]

theorem oddWeight_selected_upper {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {z : ℝ} (hz : 0 ≤ z)
    (hq1 : ∀ i, selectedRatio z p i < 1) (N : ℕ) :
    oddWeightSum z N ≤ normalizer (selectedRatio z p) * roughOddMass z p N := by
  classical
  unfold oddWeightSum roughOddMass
  apply finite_selected_mass_upper hp hinj hz hq1
  · intro a ha
    have := (mem_Icc.mp (mem_filter.mp ha).1).1
    omega
  · intro b hb
    exact (mem_roughSet.mp (mem_roughOddSet.mp hb).1).2.1.ne'
  · intro a ha
    obtain ⟨ha', hoa⟩ := mem_filter.mp ha
    have ha0 : a ≠ 0 := by have := (mem_Icc.mp ha').1; omega
    have hr := selectedCore_rough hp hinj ha0
    have hoCore : Odd (selectedCore p a) := by
      have hh : Odd (selectedCore p a * primeMonomial p (selectedExponent p a)) := by
        rwa [selected_repr hp hinj ha0]
      exact (Nat.odd_mul.mp hh).1
    exact mem_roughOddSet.mpr ⟨mem_roughSet.mpr ⟨mem_Icc.mpr ⟨hr.1,
      (selectedCore_le p a).trans (mem_Icc.mp ha').2⟩, hr⟩, hoCore⟩

def selectedProduct {d : ℕ} (p : Fin d → ℕ) (B : Finset ℕ)
    (E : Finset (Fin d → ℕ)) : Finset ℕ := by
  classical
  exact (B.product E).image (fun x => x.1 * primeMonomial p x.2)

theorem selectedProduct_injectiveOn {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (B : Finset ℕ) (E : Finset (Fin d → ℕ))
    (hB : ∀ b ∈ B, selectedRough p b) :
    Set.InjOn (fun x : ℕ × (Fin d → ℕ) => x.1 * primeMonomial p x.2)
      (↑(B.product E) : Set (ℕ × (Fin d → ℕ))) := by
  intro x hx y hy he
  have hxb := hB x.1 (mem_product.mp hx).1
  have hyb := hB y.1 (mem_product.mp hy).1
  obtain ⟨hb,he'⟩ := rough_monomial_injective hp hinj hxb.1.ne' hyb.1.ne' hxb.2 hyb.2 he
  exact Prod.ext hb he'

theorem selectedProduct_subset_Icc {d N : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (B : Finset ℕ) (E : Finset (Fin d → ℕ))
    (hB : ∀ b ∈ B, selectedRough p b)
    (hcut : ∀ b ∈ B, ∀ e ∈ E, b * primeMonomial p e ≤ N) :
    selectedProduct p B E ⊆ Icc 1 N := by
  classical
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨hb,he⟩ := mem_product.mp hx
  exact mem_Icc.mpr ⟨Nat.mul_pos (hB x.1 hb).1 (primeMonomial_pos hp x.2),
    hcut x.1 hb x.2 he⟩

theorem primeMonomial_odd {d : ℕ} {p : Fin d → ℕ} (hpOdd : ∀ i, Odd (p i))
    (e : Fin d → ℕ) : Odd (primeMonomial p e) := by
  classical
  unfold primeMonomial
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hpOdd i).pow.mul ih

theorem selectedProduct_odd {d : ℕ} {p : Fin d → ℕ} (hpOdd : ∀ i, Odd (p i))
    (B : Finset ℕ) (E : Finset (Fin d → ℕ)) (hOdd : ∀ b ∈ B, Odd b)
    {a : ℕ} (ha : a ∈ selectedProduct p B E) : Odd a := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact (hOdd x.1 (mem_product.mp hx).1).mul (primeMonomial_odd hpOdd x.2)

theorem selectedProduct_mass {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (z : ℝ) (B : Finset ℕ) (E : Finset (Fin d → ℕ))
    (hB : ∀ b ∈ B, selectedRough p b) :
    ∑ a ∈ selectedProduct p B E, weight z a =
      (∑ b ∈ B, weight z b) * (∑ e ∈ E, vectorWeight (selectedRatio z p) e) := by
  classical
  unfold selectedProduct
  rw [sum_image (selectedProduct_injectiveOn hp hinj B E hB)]
  change (∑ x ∈ B ×ˢ E, weight z (x.1 * primeMonomial p x.2)) = _
  rw [sum_product' B E (fun b e => weight z (b * primeMonomial p e))]
  calc
    _ = ∑ b ∈ B, ∑ e ∈ E, weight z b * vectorWeight (selectedRatio z p) e := by
      apply sum_congr rfl
      intro b hb
      exact sum_congr rfl fun e _ => weight_mul_primeMonomial z hp (hB b hb).1.ne' e
    _ = _ := by simp_rw [← mul_sum]; rw [sum_mul]

theorem totalWeight_selected_lower {d N : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {z : ℝ} (hz : 0 ≤ z)
    (B : Finset ℕ) (E : Finset (Fin d → ℕ))
    (hB : ∀ b ∈ B, selectedRough p b)
    (hcut : ∀ b ∈ B, ∀ e ∈ E, b * primeMonomial p e ≤ N) :
    (∑ b ∈ B, weight z b) * (∑ e ∈ E, vectorWeight (selectedRatio z p) e) ≤ totalWeight z N := by
  rw [← selectedProduct_mass hp hinj z B E hB]
  exact sum_le_sum_of_subset_of_nonneg (selectedProduct_subset_Icc hp B E hB hcut)
    (fun a _ _ => weight_nonneg hz a)

theorem oddWeight_selected_lower {d N : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hpOdd : ∀ i, Odd (p i))
    {z : ℝ} (hz : 0 ≤ z) (B : Finset ℕ) (E : Finset (Fin d → ℕ))
    (hB : ∀ b ∈ B, selectedRough p b) (hOdd : ∀ b ∈ B, Odd b)
    (hcut : ∀ b ∈ B, ∀ e ∈ E, b * primeMonomial p e ≤ N) :
    (∑ b ∈ B, weight z b) * (∑ e ∈ E, vectorWeight (selectedRatio z p) e) ≤ oddWeightSum z N := by
  classical
  rw [← selectedProduct_mass hp hinj z B E hB]
  unfold oddWeightSum
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact mem_filter.mpr ⟨selectedProduct_subset_Icc hp B E hB hcut ha,
      selectedProduct_odd hpOdd B E hOdd ha⟩
  · intro a _ _
    exact weight_nonneg hz a

end
end Kucheriaviy
