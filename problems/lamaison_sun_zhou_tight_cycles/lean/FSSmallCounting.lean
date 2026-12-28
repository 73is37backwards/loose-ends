module
public import Mathlib
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open Finset

/-- All ranks within ordinary distance R of a forbidden rank. -/
def fsRankBall (R : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun x=>Icc (x-R) (x+R))

theorem fsRankBall_card (R : ℕ) (S : Finset ℕ) :
    (fsRankBall R S).card≤S.card*(2*R+1) := by
  unfold fsRankBall
  calc
    _ ≤ ∑ x∈S,(Icc (x-R) (x+R)).card := card_biUnion_le
    _ ≤ ∑ _x∈S,(2*R+1) := by
      apply sum_le_sum
      intro x _
      rw [Nat.card_Icc]
      omega
    _ = _ := by simp

theorem fsRankBall_mem {R x y : ℕ} {S : Finset ℕ}
    (hy : y∈S) (h1 : x≤y+R) (h2 : y≤x+R) : x∈fsRankBall R S := by
  apply mem_biUnion.mpr
  exact ⟨y,hy,mem_Icc.mpr ⟨by omega,h1⟩⟩

theorem fsRankBall_avoid {R x y : ℕ} {S : Finset ℕ}
    (hx : x∉fsRankBall R S) (h1 : x≤y+R) (h2 : y≤x+R) : y∉S := by
  intro hy
  exact hx (fsRankBall_mem hy h1 h2)

/-- A cyclic neighborhood, including the center. -/
def fsCyclicBall (n R x : ℕ) : Finset ℕ :=
    ((range (R+1)).image (fun t=>(x+t)%n)) ∪
      ((range (R+1)).image (fun t=>(x+n-t)%n))

theorem fsCyclicBall_card (n R x : ℕ) : (fsCyclicBall n R x).card≤2*(R+1) := by
  unfold fsCyclicBall
  calc
    _ ≤ _ := card_union_le _ _
    _ ≤ (range (R+1)).card+(range (R+1)).card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp; omega

theorem fsCyclicBall_mem_forward {n R x t : ℕ} (ht : t≤R) :
    (x+t)%n∈fsCyclicBall n R x := mem_union_left _ (mem_image.mpr ⟨t,mem_range.mpr (by omega),rfl⟩)
theorem fsCyclicBall_mem_backward {n R x t : ℕ} (ht : t≤R) :
    (x+n-t)%n∈fsCyclicBall n R x := mem_union_right _ (mem_image.mpr ⟨t,mem_range.mpr (by omega),rfl⟩)

theorem fsCyclicBall_symm {n R x y : ℕ} (hR : R<n) (hx : x<n) ( _hy : y<n)
    (h : y∈fsCyclicBall n R x) : x∈fsCyclicBall n R y := by
  rcases mem_union.mp h with h|h
  · obtain ⟨t,ht,he⟩ := mem_image.mp h
    have ht' : t≤R := by simpa using Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hmod : (y+n-t)%n=x := by
      by_cases hxt : x+t<n
      · rw [Nat.mod_eq_of_lt hxt] at he
        have E : y+n-t=x+n := by omega
        rw [E,Nat.add_mod_right,Nat.mod_eq_of_lt hx]
      · have hb : x+t-n<n := by omega
        rw [Nat.mod_eq_sub_mod (by omega : n≤x+t),Nat.mod_eq_of_lt hb] at he
        have E : y+n-t=x := by omega
        rw [E,Nat.mod_eq_of_lt hx]
    rw [←hmod]
    exact fsCyclicBall_mem_backward ht'
  · obtain ⟨t,ht,he⟩ := mem_image.mp h
    have ht' : t≤R := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hmod : (y+t)%n=x := by
      by_cases htX : t≤x
      · have E : x+n-t=n+(x-t) := by omega
        rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : x-t<n)] at he
        have E' : y+t=x := by omega
        rw [E',Nat.mod_eq_of_lt hx]
      · have hh : x+n-t<n := by omega
        rw [Nat.mod_eq_of_lt hh] at he
        have E : y+t=x+n := by omega
        rw [E,Nat.add_mod_right,Nat.mod_eq_of_lt hx]
    rw [←hmod]
    exact fsCyclicBall_mem_forward ht'

def fsManyCyclicBalls (n R : ℕ) (E : Finset ℕ) :=
  E.biUnion (fsCyclicBall n R)

theorem fsManyCyclicBalls_card (n R : ℕ) (E : Finset ℕ) :
    (fsManyCyclicBalls n R E).card≤E.card*(2*(R+1)) := by
  unfold fsManyCyclicBalls
  calc
    _ ≤ ∑ x∈E,(fsCyclicBall n R x).card := card_biUnion_le
    _ ≤ ∑ _x∈E,2*(R+1) := sum_le_sum (fun x _=>fsCyclicBall_card n R x)
    _ = _ := by simp

/-- A bad preimage under an injection has no more points than the bad target set. -/
theorem fsBadPreimage_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (S : Finset β) (f : α → β)
    (hf : Set.InjOn f D) :
    (D.filter (fun t=>f t∈S)).card≤S.card := by
  let E := D.filter (fun t=>f t∈S)
  have he : Set.InjOn f E := fun x hx y hy => hf (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have hh : E.image f⊆S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  rw [←card_image_of_injOn he]
  exact card_le_card hh

/-- Count excluded points when a rank function is injective up to a factor two. -/
theorem fsBadPreimage_two {α : Type*} [DecidableEq α]
    (D : Finset α) (S : Finset ℕ) (f : α → ℕ)
    (g : α → ℕ) (hg : Set.InjOn g D)
    (hf : ∀ t∈D, g t=2*f t ∨ g t=2*f t+1) :
    (D.filter (fun t=>f t∈S)).card≤2*S.card := by
  let V := (S.image fun x=>2*x)∪(S.image fun x=>2*x+1)
  have hV : V.card≤2*S.card := by
    calc
      _ ≤ _ := card_union_le _ _
      _ ≤ S.card+S.card := Nat.add_le_add card_image_le card_image_le
      _ = _ := by omega
  have hsub : D.filter (fun t=>f t∈S)⊆D.filter (fun t=>g t∈V) := by
    intro t ht
    obtain ⟨htD,htS⟩ := mem_filter.mp ht
    apply mem_filter.mpr
    refine ⟨htD,?_⟩
    rcases hf t htD with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨f t,htS,h.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨f t,htS,h.symm⟩)
  exact (card_le_card hsub).trans ((fsBadPreimage_card D V g hg).trans hV)

end LSZTightCycles.GeneralCycle
