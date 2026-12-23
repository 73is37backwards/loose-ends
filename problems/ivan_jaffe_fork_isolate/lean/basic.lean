module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-! The induced fork-plus-isolate pattern and maximal free families. -/

@[expose] public section

namespace VHat
variable {α : Type*} [DecidableEq α]

def Inc (A B : Finset α) : Prop := ¬ A ≤ B ∧ ¬ B ≤ A

def Fork (b p q z : Finset α) : Prop :=
  b < p ∧ b < q ∧ Inc p q ∧ Inc z b ∧ Inc z p ∧ Inc z q

def Free (F : Finset (Finset α)) : Prop :=
  ∀ b ∈ F, ∀ p ∈ F, ∀ q ∈ F, ∀ z ∈ F, ¬ Fork b p q z

structure Sat (L H : Finset α) (F : Finset (Finset α)) : Prop where
  bounds : ∀ X ∈ F, L ≤ X ∧ X ≤ H
  free : Free F
  maximal : ∀ X, L ≤ X → X ≤ H → X ∉ F → ¬Free (insert X F)

def Sep (L H : Finset α) (F : Finset (Finset α)) : Prop :=
  ∃ S, L < S ∧ S < H ∧ ∀ X ∈ F, X ≤ S ∨ S ≤ X

def AntiLaw (L : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ R ∈ F, L < R → ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
    Inc A B → Inc A C → Inc B C → R ≤ A → ¬ R ≤ B

def Cov (F : Finset (Finset α)) (A B : Finset α) : Prop :=
  A < B ∧ ∀ Z ∈ F, A < Z → ¬ Z < B

def Atom (L : Finset α) (F : Finset (Finset α)) (S : Finset α) : Prop :=
  S ∈ F ∧ Cov F L S

omit [DecidableEq α] in
theorem Inc.symm {A B : Finset α} (h : Inc A B) : Inc B A := ⟨h.2,h.1⟩

omit [DecidableEq α] in
theorem notFree {F : Finset (Finset α)} (hn : ¬ Free F) :
    ∃ b ∈ F, ∃ p ∈ F, ∃ q ∈ F, ∃ z ∈ F, Fork b p q z := by
  classical
  simpa [Free] using hn

omit [DecidableEq α] in
theorem Fork.swap {b p q z : Finset α} (h : Fork b p q z) : Fork b q p z :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩

theorem Sat.new_roles {L H : Finset α} {F : Finset (Finset α)} (h : Sat L H F)
    {X : Finset α} (hl : L ≤ X) (hu : X ≤ H) (hx : X ∉ F) :
    (∃ p ∈ F, ∃ q ∈ F, ∃ z ∈ F, Fork X p q z) ∨
    (∃ b ∈ F, ∃ q ∈ F, ∃ z ∈ F, Fork b X q z) ∨
    (∃ b ∈ F, ∃ p ∈ F, ∃ q ∈ F, Fork b p q X) := by
  obtain ⟨b,hb,p,hp,q,hq,z,hz,hf⟩ := notFree (h.maximal X hl hu hx)
  simp only [Finset.mem_insert] at hb hp hq hz
  have hbp := hf.1.ne
  have hbq := hf.2.1.ne
  have hpq : p ≠ q := fun H => hf.2.2.1.1 H.le
  have hzb : z ≠ b := fun H => hf.2.2.2.1.1 H.le
  have hzp : z ≠ p := fun H => hf.2.2.2.2.1.1 H.le
  have hzq : z ≠ q := fun H => hf.2.2.2.2.2.1 H.le
  rcases hb with rfl | hb
  · exact Or.inl ⟨p,hp.resolve_left hbp.symm,q,hq.resolve_left hbq.symm,z,hz.resolve_left hzb,hf⟩
  rcases hp with rfl | hp
  · exact Or.inr <| Or.inl ⟨b,hb,q,hq.resolve_left hpq.symm,z,hz.resolve_left hzp,hf⟩
  rcases hq with rfl | hq
  · exact Or.inr <| Or.inl ⟨b,hb,p,hp,z,hz.resolve_left hzq,hf.swap⟩
  rcases hz with rfl | hz
  · exact Or.inr <| Or.inr ⟨b,hb,p,hp,q,hq,hf⟩
  exact False.elim (h.free b hb p hp q hq z hz hf)
end VHat
