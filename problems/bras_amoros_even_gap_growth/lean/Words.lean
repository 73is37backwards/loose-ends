module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.GetD

@[expose] public section


namespace EvenGapGrowth

abbrev Symbol := Bool × Bool
abbrev Word := List Symbol

def prepend (b : Bool) : Bool × Word ↪ Word where
  toFun p := (b,p.1) :: p.2
  inj' := by
    rintro ⟨x,l⟩ ⟨y,k⟩ h
    simp only [List.cons.injEq, Prod.mk.injEq, true_and] at h
    exact Prod.ext h.1 h.2

def extension (b : Bool) (s : Finset Word) : Finset Word :=
  ((Finset.univ : Finset Bool) ×ˢ s).map (prepend b)

theorem mem_extension {b : Bool} {s : Finset Word} {w : Word} :
    w ∈ extension b s ↔ ∃ c : Bool, ∃ v ∈ s, w = (b,c) :: v := by
  constructor
  · intro h
    obtain ⟨⟨c,v⟩,hp,rfl⟩ := Finset.mem_map.mp h
    exact ⟨c,v,(Finset.mem_product.mp hp).2,rfl⟩
  · rintro ⟨c,v,hv,rfl⟩
    exact Finset.mem_map.mpr ⟨(c,v),Finset.mem_product.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩

theorem extension_disjoint (s t : Finset Word) :
    Disjoint (extension false s) (extension true t) := by
  rw [Finset.disjoint_left]
  intro w hs ht
  obtain ⟨c,v,_,rfl⟩ := mem_extension.mp hs
  obtain ⟨d,u,_,he⟩ := mem_extension.mp ht
  simp at he

theorem card_extension (b : Bool) (s : Finset Word) :
    (extension b s).card = 2*s.card := by
  have h : (Finset.univ : Finset Bool).card = 2 := by decide
  simp [extension,h]

def words : ℕ → Finset Word
  | 0 => {[]}
  | 1 => extension false {[]}
  | n+2 => extension false (words (n+1)) ∪ extension true (words n)

def weight : Word → ℕ
  | [] => 0
  | (b,_)::w => (if b then 2 else 1) + weight w

theorem weight_eq {w : Word} {n : ℕ} (h : w ∈ words n) : weight w = n := by
  induction n using Nat.twoStepInduction generalizing w with
  | zero =>
    have : w=[] := by simpa [words] using h
    subst w
    rfl
  | one =>
    obtain ⟨c,v,hv,rfl⟩ := mem_extension.mp (by simpa only [words] using h)
    have : v=[] := by simpa using hv
    subst v
    rfl
  | more n h0 h1 =>
    rcases Finset.mem_union.mp (by simpa only [words] using h) with h | h
    · obtain ⟨c,v,hv,rfl⟩ := mem_extension.mp h
      simp [weight,h1 hv]; omega
    · obtain ⟨c,v,hv,rfl⟩ := mem_extension.mp h
      simp [weight,h0 hv]; omega

def lower (n : ℕ) : ℕ := (words n).card

@[simp] theorem lower_zero : lower 0 = 1 := by simp [lower,words]
@[simp] theorem lower_one : lower 1 = 2 := by simp [lower,words,card_extension]
theorem lower_step (n : ℕ) : lower (n+2) = 2*lower (n+1)+2*lower n := by
  rw [lower,words,Finset.card_union_of_disjoint (extension_disjoint _ _),card_extension,card_extension]
  rfl

end EvenGapGrowth
