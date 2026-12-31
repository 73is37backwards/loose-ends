module
public import problems.dense_cyclic_sums.lean.Basic
public import problems.dense_cyclic_sums.lean.ReserveMatching

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {G C : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [DecidableEq C]

/-- Edges good for the target pair, described by actual occurrence labels. -/
def goodReserveEdges (I : DenseInstance G C) (P : Finset G)
    (R : Finset (Edge G C)) (x y : G) : Finset (Edge G C) :=
  R.filter (fun e => I.label e.1 + y ∈ P ∧ x+e.2.1∈P ∧ I.label e.1+y≠x+e.2.1)

/-- Lift a reserve with distinct additive labels to actual occurrence vertices. -/
theorem exists_reserve_lift (I : DenseInstance G C) (P : Finset G)
    (hZ : I.Z=univ) (R : Finset (G×G)) (hR : IsReserve P I.support I.Y R) :
    ∃ B : Finset (Edge G C), B⊆I.edges ∧ IsMatching B ∧ B.card=R.card ∧
      (∀ a∈B,∀ b∈B,I.label a.1=I.label b.1→a=b) ∧
      (∀ e∈B,e.2.2∉P) ∧
      ∀ x y, (R∩poolGood P I.support I.Y x y).card≤(goodReserveEdges I P B x y).card := by
  classical
  by_cases he : R=∅
  · subst R
    refine ⟨∅,Finset.empty_subset _,?_,rfl,?_,?_,?_⟩
    · constructor <;> simp
    · simp
    · simp
    · simp
  have hex (a : G) (ha : a∈I.support) : ∃ c ∈ I.X, I.label c=a := by
    exact Finset.mem_image.mp ha
  have hC : Nonempty C := by
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨c,_,_⟩ := hex a.1 (hR.mem a ha).1
    exact ⟨c⟩
  let c (a:G) : C := if ha : a∈I.support then Classical.choose (hex a ha) else Classical.choice hC
  have hc (a:G) (ha:a∈I.support) : c a∈I.X ∧ I.label (c a)=a := by
    simp only [c,dite_eq_left ha]
    exact Classical.choose_spec (hex a ha)
  let f (a:G×G) : Edge G C := (c a.1,a.2,a.1+a.2)
  have hf : Set.InjOn f (↑R:Set (G×G)) := by
    intro a ha b hb he
    apply hR.injA a ha b hb
    have H := congrArg (fun e : Edge G C => I.label e.1) he
    exact ((hc _ (hR.mem a ha).1).2).symm.trans (H.trans (hc _ (hR.mem b hb).1).2)
  let B := R.image f
  refine ⟨B,?_,?_,Finset.card_image_of_injOn hf,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    have hh := hR.mem a ha
    exact (I.mem_edges _).2 ⟨(hc _ hh.1).1,hh.2.1,by simp [hZ],
      by change I.label (c a.1)+a.2=a.1+a.2; rw [(hc _ hh.1).2]⟩
  · constructor
    · intro a ha b hb he
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      have hh := congrArg I.label he
      have hh' : a'.1=b'.1 := by
        change I.label (c a'.1)=I.label (c b'.1) at hh
        simpa [(hc _ (hR.mem a' ha').1).2,(hc _ (hR.mem b' hb').1).2] using hh
      rw [hR.injA a' ha' b' hb' hh']
    · intro a ha b hb he
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      rw [hR.injB a' ha' b' hb' he]
    · intro a ha b hb he
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
      rw [hR.injSum a' ha' b' hb' he]
  · intro a ha b hb he
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
    change I.label (c a'.1)=I.label (c b'.1) at he
    rw [(hc _ (hR.mem a' ha').1).2,(hc _ (hR.mem b' hb').1).2] at he
    rw [hR.injA a' ha' b' hb' he]
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact (hR.mem a ha).2.2
  · intro x y
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      obtain ⟨haR,haG⟩ := Finset.mem_inter.mp ha
      have hh := mem_poolGood.mp haG
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨a,haR,rfl⟩,?_⟩
      change I.label (c a.1)+y∈P ∧ x+a.2∈P ∧ I.label (c a.1)+y≠x+a.2
      rw [(hc _ hh.1).2]
      exact ⟨hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1,hh.2.2.2.2.1⟩
    · intro a ha b hb he
      exact hf (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 he

end DenseCyclicSums
