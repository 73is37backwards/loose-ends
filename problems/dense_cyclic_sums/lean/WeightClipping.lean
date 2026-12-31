module

public import problems.dense_cyclic_sums.lean.Basic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- The weighted incidence degree at a vertex. -/
def incidenceLoad (H : Finset E) (inc : V → E → Prop) (w : E → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ e ∈ H.filter (inc v), w e

def incidenceMass (H : Finset E) (w : E → ℝ) : ℝ := ∑ e ∈ H, w e

def clipAt (H : Finset E) (inc : V → E → Prop) (w : E → ℝ) (v : V) (e : E) : ℝ := by
  classical
  exact if 1 < incidenceLoad H inc w v ∧ inc v e then w e / incidenceLoad H inc w v else w e

omit [DecidableEq E] [DecidableEq V] in
lemma incidenceLoad_mono {H : Finset E} {inc : V → E → Prop} {w w' : E → ℝ}
    (hle : ∀ e, w' e ≤ w e) (v : V) : incidenceLoad H inc w' v ≤ incidenceLoad H inc w v := by
  classical
  exact sum_le_sum (fun e _ => hle e)

omit [DecidableEq E] [DecidableEq V] in
lemma clipAt_nonneg {H : Finset E} {inc : V → E → Prop} {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) (v : V) (e : E) : 0 ≤ clipAt H inc w v e := by
  classical
  unfold clipAt
  split
  · rename_i h
    exact div_nonneg (hw e) (by linarith [h.1])
  · exact hw e

omit [DecidableEq E] [DecidableEq V] in
lemma clipAt_le {H : Finset E} {inc : V → E → Prop} {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) (v : V) (e : E) : clipAt H inc w v e ≤ w e := by
  classical
  unfold clipAt
  split
  · rename_i h
    exact (div_le_iff₀ (by linarith [h.1])).mpr (by nlinarith [hw e, h.1])
  · exact le_rfl

omit [DecidableEq E] [DecidableEq V] in
lemma clipAt_load {H : Finset E} {inc : V → E → Prop} {w : E → ℝ}
    (v : V) : incidenceLoad H inc (clipAt H inc w v) v ≤ 1 := by
  classical
  by_cases h : 1 < incidenceLoad H inc w v
  · unfold incidenceLoad at ⊢
    calc
      (∑ e ∈ H.filter (inc v), clipAt H inc w v e) =
          ∑ e ∈ H.filter (inc v), w e / incidenceLoad H inc w v := by
        apply sum_congr rfl
        intro e he
        simp [clipAt, h, (mem_filter.mp he).2]
      _ = 1 := by
        rw [← sum_div]
        change incidenceLoad H inc w v / incidenceLoad H inc w v = 1
        exact div_self (by linarith)
      _ ≤ 1 := le_rfl
  · have heq : clipAt H inc w v = w := by
      funext e
      simp [clipAt, h]
    rw [heq]
    exact le_of_not_gt h

omit [DecidableEq E] [DecidableEq V] in
lemma clipAt_mass {H : Finset E} {inc : V → E → Prop} {w : E → ℝ}
    (v : V) : incidenceMass H (clipAt H inc w v) =
      incidenceMass H w - max 0 (incidenceLoad H inc w v - 1) := by
  classical
  by_cases h : 1 < incidenceLoad H inc w v
  · have hpos : 0 < incidenceLoad H inc w v := by linarith
    have hs : ∑ e ∈ H.filter (inc v), clipAt H inc w v e = 1 := by
      calc
        _ = ∑ e ∈ H.filter (inc v), w e / incidenceLoad H inc w v := by
          apply sum_congr rfl
          intro e he
          simp [clipAt, h, (mem_filter.mp he).2]
        _ = 1 := by
          rw [← sum_div]
          change incidenceLoad H inc w v / incidenceLoad H inc w v = 1
          exact div_self hpos.ne'
    have ht : ∑ e ∈ H.filter (fun e => ¬inc v e), clipAt H inc w v e =
        ∑ e ∈ H.filter (fun e => ¬inc v e), w e := by
      apply sum_congr rfl
      intro e he
      simp [clipAt, (mem_filter.mp he).2]
    have hsplitA := sum_filter_add_sum_filter_not H (inc v) (clipAt H inc w v)
    have hsplitB := sum_filter_add_sum_filter_not H (inc v) w
    rw [hs, ht] at hsplitA
    change incidenceLoad H inc w v + _ = _ at hsplitB
    unfold incidenceMass
    rw [max_eq_right (by linarith)]
    linarith
  · have heq : clipAt H inc w v = w := by
      funext e
      simp [clipAt, h]
    rw [heq, max_eq_left (by linarith [le_of_not_gt h]), sub_zero]

set_option maxHeartbeats 800000 in
omit [DecidableEq E] in
/-- Clipping vertex loads sequentially costs at most their original total excess. -/
theorem clip_weights (H : Finset E) (inc : V → E → Prop) (S : Finset V) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    ∃ u : E → ℝ, (∀ e, 0 ≤ u e ∧ u e ≤ w e) ∧
      (∀ v ∈ S, incidenceLoad H inc u v ≤ 1) ∧
      incidenceMass H w - ∑ v ∈ S, max 0 (incidenceLoad H inc w v - 1) ≤ incidenceMass H u := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨w, fun e => ⟨hw e, le_rfl⟩, by simp, by simp⟩
  | @insert v S hv ih =>
    obtain ⟨u,hu,hcap,hm⟩ := ih
    let u' := clipAt H inc u v
    have hu0 : ∀ e, 0 ≤ u e := fun e => (hu e).1
    have hu' : ∀ e, u' e ≤ u e := clipAt_le hu0 v
    refine ⟨u', fun e => ⟨clipAt_nonneg hu0 v e, (hu' e).trans (hu e).2⟩, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact clipAt_load (H := H) (inc := inc) (w := u) a
      · exact (incidenceLoad_mono hu' a).trans (hcap a ha)
    · have hmassclip : incidenceMass H u' = incidenceMass H u -
          max 0 (incidenceLoad H inc u v - 1) := clipAt_mass v
      rw [sum_insert hv, hmassclip]
      have hmon := incidenceLoad_mono (H := H) (inc := inc) (fun e => (hu e).2) v
      have hm' : max 0 (incidenceLoad H inc u v - 1) ≤
          max 0 (incidenceLoad H inc w v - 1) := max_le_max le_rfl (sub_le_sub_right hmon 1)
      linarith

end DenseCyclicSums
