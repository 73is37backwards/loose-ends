module
public import problems.dense_cyclic_sums.lean.MarkedSelection
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace DenseCyclicSums.FinLaw

variable {Ω Q : Type*} [Fintype Ω]

private theorem eventProb_nonneg' (P : FinLaw Ω) (E : Ω→Prop) : 0 ≤ P.eventProb E :=
  P.expect_nonneg (fun ω => eventIndicator_nonneg E ω)

private theorem eventProb_le_one' (P : FinLaw Ω) (E : Ω→Prop) : P.eventProb E ≤ 1 := by
  rw [← P.expect_const 1]
  apply P.expect_mono
  intro ω
  unfold eventIndicator
  split_ifs <;> norm_num

omit [Fintype Ω] in
private theorem indicator_prod (s : Finset Q) (E : Q→Ω→Prop) (ω : Ω) :
    ∏ q∈s, eventIndicator (E q) ω = eventIndicator (fun ω => ∀ q∈s, E q ω) ω := by
  classical
  by_cases h : ∀ q∈s, E q ω
  · have hm (q : Q) (hq : q∈s) : eventIndicator (E q) ω = 1 := by simp [eventIndicator,h q hq]
    rw [Finset.prod_congr rfl hm]
    simpa [eventIndicator] using h
  · have hh : ∃ q∈s, ¬E q ω := by push Not at h; exact h
    obtain ⟨q,hq,hE⟩ := hh
    have hzero : (∏ q∈s, eventIndicator (E q) ω) = 0 := Finset.prod_eq_zero hq (by simp [eventIndicator,hE])
    rw [hzero]
    simp [eventIndicator,h]

omit [Fintype Ω] in
private theorem eventCount_real (s : Finset Q) (E : Q→Ω→Prop) (ω : Ω) :
    (eventCount s E ω : ℝ) = ∑ q∈s, eventIndicator (E q) ω := by
  classical
  unfold eventCount eventIndicator
  rw [← Finset.sum_filter]
  simp

/-- The probability of conjunctions determines the exact product generating function. -/
theorem expect_independent_prod (P : FinLaw Ω) (E : Q→Ω→Prop) (s : Finset Q)
    (h : P.IndependentOn E s) (z : ℝ) :
    P.expect (fun ω => ∏ q∈s, (1+z*eventIndicator (E q) ω)) =
      ∏ q∈s, (1+z*P.eventProb (E q)) := by
  classical
  have hL (ω : Ω) : (∏ q∈s, (1+z*eventIndicator (E q) ω)) =
      ∑ t∈s.powerset, z^t.card*eventIndicator (fun ω => ∀ q∈t, E q ω) ω := by
    simp_rw [add_comm (1:ℝ), Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_mul_distrib,Finset.prod_const,indicator_prod]
    simp
  have hR : (∏ q∈s, (1+z*P.eventProb (E q))) =
      ∑ t∈s.powerset, z^t.card*∏ q∈t, P.eventProb (E q) := by
    simp_rw [add_comm (1:ℝ), Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    simp
  simp_rw [hL,P.expect_sum,P.expect_const_mul]
  change (∑ t∈s.powerset, z^t.card*P.eventProb (fun ω => ∀ q∈t, E q ω)) = _
  rw [hR]
  apply Finset.sum_congr rfl
  intro t ht
  rw [h t (Finset.mem_powerset.mp ht)]

private theorem exp_neg_half_bound : Real.exp (-(1/2:ℝ)) ≤ 5/8 := by
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) 3
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero] at h
  norm_num at h
  rw [Real.exp_neg,inv_eq_one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).2 (by linarith)

/-- The usual half-mean Chernoff lower tail, proved here from finite independence
and the elementary exponential estimate. -/
theorem finiteChernoffHalf (Ω Q : Type*) [Fintype Ω] : FiniteChernoffHalf Ω Q := by
  classical
  intro P E s h hμpos
  let μ : ℝ := ∑ q∈s, P.eventProb (E q)
  let X : Ω→ℝ := fun ω => (eventCount s E ω : ℝ)
  let z : ℝ := Real.exp (-(1/2:ℝ))-1
  have hμ : 0 < μ := hμpos
  have hzlo : -1 < z := by dsimp [z]; linarith [Real.exp_pos (-(1/2:ℝ))]
  have hzhi : z ≤ -(3/8:ℝ) := by dsimp [z]; linarith [exp_neg_half_bound]
  have hex (ω : Ω) : Real.exp (-X ω/2) = ∏ q∈s, (1+z*eventIndicator (E q) ω) := by
    dsimp [X]
    rw [eventCount_real]
    have he : -(∑ q∈s, eventIndicator (E q) ω)/2 = ∑ q∈s, -eventIndicator (E q) ω/2 := by
      rw [← Finset.sum_neg_distrib,Finset.sum_div]
    rw [he,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro q _
    unfold eventIndicator z
    by_cases hq : E q ω <;> simp [hq]
    · ring_nf
  have hmgf : P.expect (fun ω => Real.exp (-X ω/2)) ≤ Real.exp (z*μ) := by
    simp_rw [hex]
    rw [expect_independent_prod P E s h]
    have hr : ∀ q∈s, 0 ≤ 1+z*P.eventProb (E q) := by
      intro q _
      have hn := eventProb_nonneg' P (E q)
      have hl := eventProb_le_one' P (E q)
      have hmul := mul_le_mul_of_nonpos_left hl (show z≤0 by linarith)
      linarith
    calc
      _ ≤ ∏ q∈s, Real.exp (z*P.eventProb (E q)) := Finset.prod_le_prod₀ hr
        (fun q _ => by linarith [Real.add_one_le_exp (z*P.eventProb (E q))])
      _ = Real.exp (z*μ) := by rw [← Real.exp_sum]; congr 1; exact (Finset.mul_sum s _ _).symm
  let Bad : Ω→Prop := fun ω => X ω≤μ/2
  have hm : Real.exp (-μ/4)*P.eventProb Bad ≤ P.expect (fun ω => Real.exp (-X ω/2)) := by
    rw [eventProb,← P.expect_const_mul]
    apply P.expect_mono
    intro ω
    unfold eventIndicator Bad
    by_cases hw : X ω≤μ/2
    · simp [hw]
      linarith
    · simp [hw,Real.exp_nonneg]
  have hprob : P.eventProb Bad ≤ Real.exp (z*μ)/Real.exp (-μ/4) :=
    (le_div_iff₀ (Real.exp_pos _)).2 (by linarith [hm.trans hmgf])
  change P.eventProb Bad ≤ Real.exp (-μ/8)
  apply hprob.trans
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hzhi hμ.le]

end DenseCyclicSums.FinLaw
