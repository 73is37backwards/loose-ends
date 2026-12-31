module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

variable {A T : Type*} [DecidableEq A]

/-- A deterministic weighted choice from a finite set. Every target has a
fraction `q` of good available candidates, so some candidate covers at least
that fraction of the total nonnegative target weight. -/
theorem exists_weighted_candidate (V : Finset A) (hV : V.Nonempty)
    (targets : Finset T) (good : T → Finset A) (w : T → ℝ)
    (hw : ∀ t ∈ targets, 0 ≤ w t) (q : ℝ)
    (hq : ∀ t ∈ targets, q * (V.card : ℝ) ≤ ((V ∩ good t).card : ℝ)) :
    ∃ a ∈ V, q * (∑ t ∈ targets, w t) ≤
      ∑ t ∈ targets.filter (fun t => a∈good t), w t := by
  classical
  let score (a : A) := ∑ t ∈ targets.filter (fun t => a∈good t), w t
  have hs : (∑ a ∈ V, score a) = ∑ t ∈ targets, ((V ∩ good t).card : ℝ)*w t := by
    simp only [score,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← Finset.sum_filter]
    have he : V.filter (fun a => a ∈ good t) = V ∩ good t := by
      ext a
      simp
    rw [he,Finset.sum_const,nsmul_eq_mul]
  have hsum : (V.card:ℝ)*(q*(∑ t ∈ targets, w t)) ≤ ∑ a ∈ V, score a := by
    rw [hs, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (hw t ht)
    rw [mul_comm]
    exact hq t ht
  by_contra hn
  push Not at hn
  have hlt : ∑ a ∈ V, score a < ∑ _a ∈ V, q*(∑ t ∈ targets,w t) := by
    apply Finset.sum_lt_sum_of_nonempty hV
    intro a ha
    exact hn a ha
  rw [Finset.sum_const,nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hsum) hlt

/-- The exponentially decreasing deterministic potential. -/
def reservePotential (targets : Finset T) (good : T → Finset A) (R : Finset A) : ℝ :=
  ∑ t ∈ targets, (1/2:ℝ)^((R ∩ good t).card)

theorem reservePotential_nonneg (targets : Finset T) (good : T → Finset A) (R : Finset A) :
    0 ≤ reservePotential targets good R := by
  unfold reservePotential
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem reservePotential_insert (targets : Finset T) (good : T → Finset A)
    (R : Finset A) (a : A) (ha : a ∉ R) :
    reservePotential targets good (insert a R) = reservePotential targets good R -
      (1/2:ℝ)*(∑ t ∈ targets.filter (fun t => a∈good t), (1/2:ℝ)^((R ∩ good t).card)) := by
  classical
  unfold reservePotential
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : a ∈ good t
  · have he : insert a R ∩ good t = insert a (R ∩ good t) := by
      ext b
      by_cases hb : b=a <;> simp [hb,h]
    rw [he,Finset.card_insert_of_notMem (by simp [ha]),pow_succ]
    simp [h]
    ring
  · have he : insert a R ∩ good t = R ∩ good t := by
      ext b
      by_cases hb : b=a <;> simp [hb,h]
    rw [he]
    simp [h]

theorem reservePotential_term_le (targets : Finset T) (good : T → Finset A)
    (R : Finset A) {t : T} (ht : t∈targets) :
    (1/2:ℝ)^((R∩good t).card)≤reservePotential targets good R := by
  unfold reservePotential
  apply Finset.single_le_sum (f:=fun i => (1/2:ℝ)^((R∩good i).card)) _ ht
  intro i hi
  positivity

/-- One step contracts the potential. This replaces a conditional concentration
argument by direct finite averaging. -/
theorem exists_potential_step (V : Finset A) (hV : V.Nonempty)
    (targets : Finset T) (good : T → Finset A) (R : Finset A) (q : ℝ)
    (hd : Disjoint V R)
    (hq : ∀ t ∈ targets, q * (V.card : ℝ) ≤ ((V ∩ good t).card : ℝ)) :
    ∃ a ∈ V, reservePotential targets good (insert a R) ≤
      (1-q/2)*reservePotential targets good R := by
  let w (t : T) := (1/2:ℝ)^((R ∩ good t).card)
  obtain ⟨a,ha,hs⟩ := exists_weighted_candidate V hV targets good w
    (fun t ht => by positivity) q hq
  refine ⟨a,ha,?_⟩
  have han : a ∉ R := fun h => (Finset.disjoint_left.mp hd ha) h
  rw [reservePotential_insert targets good R a han]
  change q * reservePotential targets good R ≤ _ at hs
  have h := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤1/2)
  change (1/2:ℝ)*(q*reservePotential targets good R) ≤
    (1/2:ℝ)*(∑ t ∈ targets.filter (fun t => a∈good t), w t) at h
  change reservePotential targets good R - _ ≤ _
  linarith

end DenseCyclicSums
