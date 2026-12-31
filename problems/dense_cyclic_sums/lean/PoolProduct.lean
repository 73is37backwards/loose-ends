module
public import problems.dense_cyclic_sums.lean.PoolProbability
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace DenseCyclicSums

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The probability of arbitrary specified included and omitted bits, derived by expanding a product.
This proves exactly the finite Bernoulli identities used in the pool construction. -/
theorem bernoulli_fixed (p : ℝ) (A B : Finset I) (hAB : Disjoint A B) :
    bernoulliProb p (fun P => A ⊆ P ∧ Disjoint P B) = p^A.card * (1-p)^B.card := by
  classical
  let f : I → ℝ := fun i => if i ∈ B then 0 else p
  let g : I → ℝ := fun i => if i ∈ A then 0 else 1-p
  have hsum (i : I) : f i + g i = (if i ∈ A then p else 1) * (if i ∈ B then 1-p else 1) := by
    by_cases ha : i∈A <;> by_cases hb : i∈B
    · exact False.elim (Finset.disjoint_left.mp hAB ha hb)
    · simp [f,g,ha,hb]
    · simp [f,g,ha,hb]
    · simp [f,g,ha,hb]
  have hleft : (∏ i : I, (f i+g i)) = p^A.card*(1-p)^B.card := by
    simp_rw [hsum]
    rw [Finset.prod_mul_distrib]
    have hA : (∏ i : I, if i∈A then p else 1) = p^A.card := by rw [← Finset.prod_filter]; simp
    have hB : (∏ i : I, if i∈B then 1-p else 1) = (1-p)^B.card := by rw [← Finset.prod_filter]; simp
    rw [hA,hB]
  have hright (P : Finset I) : ((∏ i ∈ P, f i) * ∏ i ∈ Finset.univ \ P, g i) =
      (if A ⊆ P ∧ Disjoint P B then bernoulliWeight p P else 0) := by
    by_cases ha : A ⊆ P
    · by_cases hb : Disjoint P B
      · have hf : (∏ i ∈ P, f i) = p^P.card := by
          rw [← Finset.prod_const]
          apply Finset.prod_congr rfl
          intro i hi
          simp [f, fun hiB => Finset.disjoint_left.mp hb hi hiB]
        have hg : (∏ i ∈ Finset.univ \ P, g i) = (1-p)^(Fintype.card I - P.card) := by
          have hC : (Finset.univ \ P).card = Fintype.card I - P.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ]
          rw [← hC, ← Finset.prod_const]
          apply Finset.prod_congr rfl
          intro i hi
          have hnot := (Finset.mem_sdiff.mp hi).2
          have hna : i ∉ A := fun hiA => hnot (ha hiA)
          simp [g,hna]
        simp [ha,hb,hf,hg,bernoulliWeight]
      · obtain ⟨i,hiP,hiB⟩ := Finset.not_disjoint_iff.mp hb
        have hf : (∏ j ∈ P, f j) = 0 := Finset.prod_eq_zero hiP (by simp [f,hiB])
        simp [ha,hb,hf]
    · obtain ⟨i,hiA,hiP⟩ := Finset.not_subset.mp ha
      have hm : i∈Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiP⟩
      have hg : (∏ j ∈ Finset.univ \ P, g j) = 0 := Finset.prod_eq_zero hm (by simp [g,hiA])
      simp [ha,hg]
  have H := Finset.prod_add f g (Finset.univ : Finset I)
  rw [hleft, Finset.powerset_univ] at H
  simp_rw [hright] at H
  unfold bernoulliProb
  calc
    _ = ∑ P : Finset I, if A ⊆ P ∧ Disjoint P B then bernoulliWeight p P else 0 := by
      apply Finset.sum_congr rfl
      intro P _
      by_cases h : A ⊆ P ∧ Disjoint P B <;> simp [h]
    _ = _ := H.symm

theorem bernoulli_total (p : ℝ) : ∑ P : Finset I, bernoulliWeight p P = 1 := by
  have h := bernoulli_fixed p (∅ : Finset I) ∅ (by simp)
  unfold bernoulliProb at h
  simp at h
  exact h

theorem bernoulli_one (p : ℝ) (i : I) : bernoulliProb p (fun P => i ∈ P) = p := by
  have h := bernoulli_fixed p ({i} : Finset I) ∅ (by simp)
  simpa using h

theorem bernoulli_three (p : ℝ) (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    bernoulliProb p (fun P => a ∈ P ∧ b ∈ P ∧ c ∉ P) = p^2*(1-p) := by
  have hd : Disjoint ({a,b} : Finset I) {c} := by
    simp [Finset.disjoint_left, hac,hbc]
  have h := bernoulli_fixed p ({a,b} : Finset I) {c} hd
  have hcard : ({a,b} : Finset I).card = 2 := by simp [hab]
  rw [hcard, Finset.card_singleton, pow_one] at h
  have he : (fun P : Finset I => ({a,b} : Finset I) ⊆ P ∧ Disjoint P {c}) =
      (fun P : Finset I => a∈P ∧ b∈P ∧ c∉P) := by
    funext P
    simp [Finset.insert_subset_iff, Finset.disjoint_singleton_right, and_assoc]
  rw [he] at h
  exact h

/-- Only the generic bounded-differences theorem remains as an external premise. -/
def McDiarmidFinite (I : Type*) [Fintype I] [DecidableEq I] (p : ℝ) : Prop :=
  ∀ (f : Finset I → ℝ) (C t : ℝ), 0 < C → 0 < t →
    (∀ P Q d, OneCoordinate P Q d → |f P-f Q| ≤ C) →
    bernoulliProb p (fun P => f P ≤ bernoulliExpect p f - t) ≤
      Real.exp (-(2*t^2)/((Fintype.card I : ℝ)*C^2))

theorem BernoulliInputs.of_mcDiarmid (p : ℝ) (h : McDiarmidFinite I p) : BernoulliInputs I p :=
  ⟨bernoulli_total p, bernoulli_one p, bernoulli_three p, h⟩

end DenseCyclicSums
