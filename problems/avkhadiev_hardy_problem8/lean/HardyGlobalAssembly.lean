module
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators
namespace HardyGlobalAssembly
noncomputable section
open Classical
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Countable multiplicity estimate, without a finite support assumption. -/
theorem multiplicity_lintegral [Countable I] (B : I → Set X) (hB : ∀ i, MeasurableSet (B i))
    (f : X → ℝ≥0∞) (hf : Measurable f) (M : ℝ≥0∞)
    (hoverlap : ∀ x, (∑' i, (B i).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ M) :
    (∑' i, ∫⁻ x in B i, f x ∂μ) ≤ M * ∫⁻ x, f x ∂μ := by
  simp_rw [← lintegral_indicator (hB _)]
  rw [← lintegral_tsum (fun i => (hf.indicator (hB i)).aemeasurable),
      ← lintegral_const_mul M hf]
  apply lintegral_mono
  intro x
  have heq : ∀ i, (B i).indicator f x = ((B i).indicator (fun _ => (1:ℝ≥0∞)) x)*f x := by
    intro i
    by_cases h : x ∈ B i <;> simp [h]
  calc
    _ = ∑' i, ((B i).indicator (fun _ => (1:ℝ≥0∞)) x)*f x := tsum_congr heq
    _ = (∑' i, (B i).indicator (fun _ => (1:ℝ≥0∞)) x)*f x := ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul_left (hoverlap x) _

/-- First ball in the enumeration containing the point. -/
def cell (B : ℕ → Set X) (i : ℕ) : Set X := B i \ ⋃ j < i, B j

theorem cell_measurable (B : ℕ → Set X) (hB : ∀ i, MeasurableSet (B i)) (i : ℕ) :
    MeasurableSet (cell B i) :=
  (hB i).diff (MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => hB j)))

omit [MeasurableSpace X] in
theorem cell_subset (B : ℕ → Set X) (i : ℕ) : cell B i ⊆ B i := sdiff_subset

omit [MeasurableSpace X] in
theorem cell_pairwise (B : ℕ → Set X) : Pairwise (Disjoint on (cell B)) := by
  intro i j hij
  change Disjoint (cell B i) (cell B j)
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact hj.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,hi.1⟩⟩)
  · exact hi.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨h,hj.1⟩⟩)

omit [MeasurableSpace X] in
theorem cell_cover (B : ℕ → Set X) : (⋃ i, cell B i) = ⋃ i, B i := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hi.1⟩
  · intro h
    classical
    have hex : ∃ i, x ∈ B i := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨Nat.find hex,Nat.find_spec hex,?_⟩
    intro hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    obtain ⟨hlt,hmem⟩ := mem_iUnion.mp hj
    exact (not_lt_of_ge (Nat.find_min' hex hmem)) hlt

def cellSample (B : ℕ → Set X) (V : ℕ → ℝ) (x : X) : ℝ :=
  if h : ∃ i, x ∈ B i then V (Nat.find h) else 0

omit [MeasurableSpace X] in
theorem cellSample_eq (B : ℕ → Set X) (V : ℕ → ℝ) (i : ℕ) (x : X) (hx : x ∈ cell B i) :
    cellSample B V x = V i := by
  have hex : ∃ j, x ∈ B j := ⟨i,hx.1⟩
  rw [cellSample, dite_eq_left hex]
  have hle := Nat.find_min' hex hx.1
  have hge : i ≤ Nat.find hex := by
    by_contra! h
    exact hx.2 (mem_iUnion.mpr ⟨Nat.find hex,mem_iUnion.mpr ⟨h,Nat.find_spec hex⟩⟩)
  rw [le_antisymm hle hge]

theorem cellSample_measurable (B : ℕ → Set X) (V : ℕ → ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (cellSample B V) := by
  have h : ∀ x, cellSample B V x = ∑' i, (cell B i).indicator (fun _ => V i) x := by
    intro x
    by_cases hex : ∃ i, x ∈ B i
    · have hmem : x ∈ ⋃ i, cell B i := by rw [cell_cover]; exact mem_iUnion.mpr hex
      obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
      rw [cellSample_eq B V i x hi, tsum_eq_single i]
      · simp [hi]
      · intro j hj
        have hn : x ∉ cell B j := fun hh => (Set.disjoint_left.mp (cell_pairwise B hj)) hh hi
        simp [hn]
    · rw [cellSample, dite_eq_right hex]
      have hzero : ∀ i, (cell B i).indicator (fun _ => V i) x = 0 := by
        intro i
        have hn : x ∉ cell B i := fun hi => hex ⟨i,hi.1⟩
        simp [hn]
      simp_rw [hzero, tsum_zero]
  rw [funext h]
  exact Measurable.tsum (fun i => measurable_const.indicator (cell_measurable B hB i))

/-- Exact sampling identity, restricted to the union of the covering balls. -/
theorem cellSample_power (B : ℕ → Set X) (V : ℕ → ℝ) (hB : ∀ i, MeasurableSet (B i)) (p : ℝ) :
    (∫⁻ x in ⋃ i, B i, (ENNReal.ofReal |cellSample B V x|)^p ∂μ) =
      ∑' i, μ (cell B i)*(ENNReal.ofReal |V i|)^p := by
  rw [← cell_cover B, lintegral_iUnion (fun i => cell_measurable B hB i) (cell_pairwise B)]
  apply tsum_congr
  intro i
  rw [mul_comm, ← setLIntegral_const]
  apply setLIntegral_congr_fun (cell_measurable B hB i)
  intro x hx
  change (ENNReal.ofReal |cellSample B V x|)^p = (ENNReal.ofReal |V i|)^p
  rw [cellSample_eq B V i x hx]

/-- Comparison from geometric volume of cells and the weighted discrete power. -/
theorem cellSample_bound (B : ℕ → Set X) (V : ℕ → ℝ) (hB : ∀ i, MeasurableSet (B i))
    (p : ℝ) (w : ℕ → ℝ≥0∞) (K : ℝ≥0∞) (hvol : ∀ i, μ (cell B i) ≤ K*w i) :
    (∫⁻ x in ⋃ i, B i, (ENNReal.ofReal |cellSample B V x|)^p ∂μ) ≤
      K * ∑' i, w i*(ENNReal.ofReal |V i|)^p := by
  rw [cellSample_power B V hB, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro i
  change μ (cell B i)*(ENNReal.ofReal |V i|)^p ≤ K*(w i*(ENNReal.ofReal |V i|)^p)
  rw [← mul_assoc]
  exact mul_le_mul_left (hvol i) _

/-- Countable cell-error estimate. Pointwise path bound is in p-th power form;
geometry provides only cell volume and overlap, not the conclusion. -/
theorem cell_error_bound (B C : ℕ → Set X) (hB : ∀ i, MeasurableSet (B i))
    (hC : ∀ i, MeasurableSet (C i)) (f : X → ℝ≥0∞) (hf : Measurable f) (v : X → ℝ)
    (V : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ≥0∞) (K J M : ℝ≥0∞)
    (hw : ∀ i, w i ≠ 0 ∧ w i ≠ ⊤)
    (hvol : ∀ i, μ (cell B i) ≤ K*w i)
    (hoverlap : ∀ x, (∑' i, (C i).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ M)
    (hpath : ∀ i x, x ∈ cell B i →
      (ENNReal.ofReal |v x-V i|)^p ≤ J/w i * ∫⁻ y in C i, f y ∂μ) :
    (∫⁻ x in ⋃ i, B i, (ENNReal.ofReal |v x-cellSample B V x|)^p ∂μ) ≤
      K*J*M * ∫⁻ x, f x ∂μ := by
  rw [← cell_cover B, lintegral_iUnion (fun i => cell_measurable B hB i) (cell_pairwise B)]
  calc
    _ ≤ ∑' i, (K*J)*(∫⁻ y in C i, f y ∂μ) := by
      apply tsum_le_tsum
      intro i
      calc
        _ ≤ ∫⁻ x in cell B i, (J/w i * ∫⁻ y in C i, f y ∂μ) ∂μ := by
          apply setLIntegral_mono' (cell_measurable B hB i)
          intro x hx
          rw [cellSample_eq B V i x hx]
          exact hpath i x hx
        _ = μ (cell B i)*(J/w i * ∫⁻ y in C i, f y ∂μ) := by rw [setLIntegral_const, mul_comm]
        _ ≤ (K*w i)*(J/w i * ∫⁻ y in C i, f y ∂μ) := mul_le_mul_left (hvol i) _
        _ = _ := by
          rw [ENNReal.div_eq_inv_mul]
          calc
            _ = (K*J)*(w i * (w i)⁻¹)*(∫⁻ y in C i, f y ∂μ) := by ac_rfl
            _ = _ := by rw [ENNReal.mul_inv_cancel (hw i).1 (hw i).2, mul_one]
    _ = (K*J)*(∑' i, ∫⁻ y in C i, f y ∂μ) := ENNReal.tsum_mul_left
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_right (multiplicity_lintegral (μ := μ) C hC f hf M hoverlap) (K*J)

#print axioms multiplicity_lintegral
#print axioms cell_measurable
#print axioms cell_pairwise
#print axioms cell_cover
#print axioms cellSample_eq
#print axioms cellSample_measurable
#print axioms cellSample_power
#print axioms cellSample_bound
#print axioms cell_error_bound
end
end HardyGlobalAssembly

end AvkhadievHardyProblem8
