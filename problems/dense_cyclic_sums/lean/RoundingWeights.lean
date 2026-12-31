module

public import problems.dense_cyclic_sums.lean.WeightClipping

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

variable {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]

/-- Use full ambient sums, with zero weights on absent edges. -/
def mass (w : Edge G C → ℝ) : ℝ := ∑ e, w e

def loadX (w : Edge G C → ℝ) (x : C) : ℝ := ∑ y, ∑ z, w (x,y,z)
def loadY (w : Edge G C → ℝ) (y : G) : ℝ := ∑ x, ∑ z, w (x,y,z)
def loadZ (w : Edge G C → ℝ) (z : G) : ℝ := ∑ x, ∑ y, w (x,y,z)
def pairMass (w : Edge G C → ℝ) (y z : G) : ℝ := ∑ x, w (x,y,z)

/-- Three distinct tagged classes for the incidence graph. -/
abbrev RoundingVertex (G C : Type*) := C ⊕ (G ⊕ G)

def roundingInc : RoundingVertex G C → Edge G C → Prop
  | .inl x, e => e.1 = x
  | .inr (.inl y), e => e.2.1 = y
  | .inr (.inr z), e => e.2.2 = z

def load (w : Edge G C → ℝ) : RoundingVertex G C → ℝ
  | .inl x => loadX w x
  | .inr (.inl y) => loadY w y
  | .inr (.inr z) => loadZ w z

omit [DecidableEq G] [DecidableEq C] in
lemma mass_sum_X (w : Edge G C → ℝ) : mass w = ∑ x, loadX w x := by
  simp [mass, loadX, Fintype.sum_prod_type]

omit [DecidableEq G] [DecidableEq C] in
lemma mass_sum_Y (w : Edge G C → ℝ) : mass w = ∑ y, loadY w y := by
  rw [mass_sum_X]
  simp only [loadX, loadY]
  exact sum_comm

omit [DecidableEq G] [DecidableEq C] in
lemma mass_sum_Z (w : Edge G C → ℝ) : mass w = ∑ z, loadZ w z := by
  rw [mass_sum_X]
  simp only [loadX, loadZ]
  calc
    (∑ x : C, ∑ y : G, ∑ z : G, w (x,y,z)) = ∑ x : C, ∑ z : G, ∑ y : G, w (x,y,z) := by
      apply sum_congr rfl
      intro x _
      exact sum_comm
    _ = _ := sum_comm

omit [DecidableEq G] [DecidableEq C] in
lemma pairMass_row (w : Edge G C → ℝ) (y : G) : ∑ z, pairMass w y z = loadY w y := by
  unfold pairMass loadY
  exact sum_comm

omit [DecidableEq G] [DecidableEq C] in
lemma pairMass_col (w : Edge G C → ℝ) (z : G) : ∑ y, pairMass w y z = loadZ w z := by
  unfold pairMass loadZ
  exact sum_comm

omit [DecidableEq G] [DecidableEq C] in
lemma pairMass_sum (w : Edge G C → ℝ) : ∑ y, ∑ z, pairMass w y z = mass w := by
  rw [mass_sum_Y]
  simp only [pairMass_row]

omit [DecidableEq G] [DecidableEq C] in
lemma mass_eq_totalWeight {H : Finset (Edge G C)} {w : Edge G C → ℝ}
    (hoff : ∀ e ∉ H, w e = 0) : mass w = totalWeight H w := by
  unfold mass totalWeight
  exact (sum_subset (subset_univ H) (fun e _ h => hoff e h)).symm

lemma full_incidence_load (w : Edge G C → ℝ) (v : RoundingVertex G C) :
    incidenceLoad univ roundingInc w v = load w v := by
  classical
  cases v with
  | inl x =>
    simp only [incidenceLoad, roundingInc, load, loadX, sum_filter, Fintype.sum_prod_type]
    calc
      _ = ∑ a : C, if a = x then ∑ y : G, ∑ z : G, w (a,y,z) else 0 := by
        apply sum_congr rfl
        intro a _
        by_cases ha : a = x <;> simp [ha]
      _ = _ := by simp
  | inr a =>
    cases a with
    | inl y =>
      simp only [incidenceLoad, roundingInc, load, loadY, sum_filter, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      calc
        _ = ∑ a : G, if a = y then ∑ z : G, w (x,a,z) else 0 := by
          apply sum_congr rfl
          intro a _
          by_cases ha : a = y <;> simp [ha]
        _ = _ := by simp
    | inr z =>
      simp only [incidenceLoad, roundingInc, load, loadZ, sum_filter, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      calc
        _ = ∑ a : G, if a = z then w (x,y,a) else 0 := by
          apply sum_congr rfl
          intro a _
          by_cases ha : a = z <;> simp [ha]
        _ = _ := by simp

lemma load_eq_degree {H : Finset (Edge G C)} {w : Edge G C → ℝ}
    (hoff : ∀ e ∉ H, w e = 0) :
    (∀ x, loadX w x = degreeX H w x) ∧
    (∀ y, loadY w y = degreeY H w y) ∧
    (∀ z, loadZ w z = degreeZ H w z) := by
  classical
  have h (v : RoundingVertex G C) : incidenceLoad univ roundingInc w v =
      incidenceLoad H roundingInc w v := by
    unfold incidenceLoad
    apply Eq.symm
    apply sum_subset (filter_subset_filter _ (subset_univ H))
    intro e he hne
    exact hoff e (fun hm => hne (mem_filter.mpr ⟨hm, (mem_filter.mp he).2⟩))
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [← show load w (.inl x) = loadX w x by rfl, ← full_incidence_load, h]
    unfold incidenceLoad degreeX
    congr 1
    ext e
    simp [roundingInc]
  · intro y
    rw [← show load w (.inr (.inl y)) = loadY w y by rfl, ← full_incidence_load, h]
    unfold incidenceLoad degreeY
    congr 1
    ext e
    simp [roundingInc]
  · intro z
    rw [← show load w (.inr (.inr z)) = loadZ w z by rfl, ← full_incidence_load, h]
    unfold incidenceLoad degreeZ
    congr 1
    ext e
    simp [roundingInc]

omit [DecidableEq G] [DecidableEq C] in
lemma load_nonneg {w : Edge G C → ℝ} (hw : ∀ e, 0 ≤ w e) (v : RoundingVertex G C) :
    0 ≤ load w v := by
  cases v with
  | inl x => exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hw _))
  | inr a => cases a <;> exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hw _))

lemma frac_iff_full {H : Finset (Edge G C)} {w : Edge G C → ℝ} :
    IsFractionalMatching H w ↔ (∀ e, 0 ≤ w e) ∧ (∀ e ∉ H, w e = 0) ∧ ∀ v, load w v ≤ 1 := by
  constructor
  · intro h
    obtain ⟨hx,hy,hz⟩ := load_eq_degree h.zero_off
    refine ⟨h.nonneg,h.zero_off,?_⟩
    intro v
    cases v with
    | inl x => exact (hx x).le.trans (h.capX x)
    | inr a => cases a with
      | inl y => exact (hy y).le.trans (h.capY y)
      | inr z => exact (hz z).le.trans (h.capZ z)
  · rintro ⟨hw,hoff,hcap⟩
    obtain ⟨hx,hy,hz⟩ := load_eq_degree hoff
    exact ⟨hw,hoff,fun x => (hx x).ge.trans (hcap (.inl x)),
      fun y => (hy y).ge.trans (hcap (.inr (.inl y))),
      fun z => (hz z).ge.trans (hcap (.inr (.inr z)))⟩

/-- Clip weights over the full ambient vertex type, preserving zero support. -/
theorem clip_rounding_weights (H : Finset (Edge G C)) (w : Edge G C → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hoff : ∀ e ∉ H, w e = 0) :
    ∃ u : Edge G C → ℝ, IsFractionalMatching H u ∧ (∀ e, u e ≤ w e) ∧
      mass w - ∑ v : RoundingVertex G C, max (load w v - 1) 0 ≤ mass u := by
  classical
  obtain ⟨u,hu,hc,hm⟩ := clip_weights (Finset.univ : Finset (Edge G C)) roundingInc
    (Finset.univ : Finset (RoundingVertex G C)) w hw
  refine ⟨u, frac_iff_full.mpr ⟨fun e => (hu e).1, fun e he => ?_, fun v => ?_⟩,
    fun e => (hu e).2, ?_⟩
  · exact le_antisymm ((hu e).2.trans (hoff e he).le) (hu e).1
  · rw [← full_incidence_load]
    exact hc v (mem_univ v)
  · simpa only [incidenceMass, mass, full_incidence_load, max_comm] using hm

end DenseCyclicSums
