module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic

@[expose] public section

namespace Happy
open Finset
open Function

/-- Finite compositions of shifts by nonnegative integers and the map f. -/
inductive Word (f : ℕ → ℕ) : (ℕ → ℕ) → Prop
  | id : Word f id
  | shift (n : ℕ) : Word f (fun t => t+n)
  | step : Word f f
  | comp {v w} : Word f v → Word f w → Word f (v ∘ w)

/-- The finite set can be translated, then sent into a target by one iterate count. -/
def Good (f : ℕ → ℕ) (C : Set ℕ) (T : Finset ℕ) : Prop :=
  ∃ n k : ℕ, ∀ t∈T, f^[k] (t+n) ∈ C

/-- Digit shifts allow adding any desired constant after applying f, by a
single shift before f, uniformly over bounded inputs. -/
def ShiftLift (f : ℕ → ℕ) : Prop :=
  ∀ M k : ℕ, ∃ N : ℕ, ∀ t≤M, f (t+N)=f t+k

theorem good_subset {f : ℕ→ℕ} {C : Set ℕ} {T U : Finset ℕ}
    (h : T⊆U) (hg : Good f C U) : Good f C T := by
  obtain ⟨n,k,hg⟩:=hg
  exact ⟨n,k,fun t ht=>hg t (h ht)⟩

theorem good_shift_back {f : ℕ→ℕ} {C : Set ℕ} {T : Finset ℕ} (a : ℕ)
    (h : Good f C (T.image (fun t=>t+a))) : Good f C T := by
  obtain ⟨n,k,h⟩ := h
  refine ⟨a+n,k,?_⟩
  intro t ht
  have hh := h (t+a) (mem_image_of_mem _ ht)
  simpa [Nat.add_assoc] using hh

theorem good_step_back {f : ℕ→ℕ} {C : Set ℕ} {T : Finset ℕ} (lift : ShiftLift f)
    (h : Good f C (T.image f)) : Good f C T := by
  obtain ⟨n,k,h⟩ := h
  obtain ⟨N,hN⟩ := lift (T.sup id) n
  refine ⟨N,k+1,?_⟩
  intro t ht
  rw [Function.iterate_succ_apply, hN t (le_sup (f:=id) ht)]
  exact h (f t) (mem_image_of_mem _ ht)

theorem good_word_back {f : ℕ→ℕ} {C : Set ℕ} (lift : ShiftLift f)
    {w : ℕ→ℕ} (hw : Word f w) (T : Finset ℕ)
    (h : Good f C (T.image w)) : Good f C T := by
  induction hw generalizing T with
  | id => simpa using h
  | shift n => exact good_shift_back n h
  | step => exact good_step_back lift h
  | comp hv hw ihv ihw =>
    rw [←Finset.image_image] at h
    exact ihw T (ihv _ h)

theorem good_of_word {f : ℕ→ℕ} {C : Set ℕ} (lift : ShiftLift f)
    {w : ℕ→ℕ} (hw : Word f w) (T : Finset ℕ)
    (h : ∀ t∈T,w t∈C) : Good f C T := by
  apply good_word_back lift hw
  refine ⟨0,0,?_⟩
  intro t ht
  obtain ⟨v,hv,rfl⟩:=mem_image.mp ht
  simpa using h v hv

/-- Pairwise same-parity merge and opposite-parity attraction imply that every
finite set is attracted to the target, with a single initial shift. -/
theorem finite_good {f : ℕ→ℕ} {C : Set ℕ} (lift : ShiftLift f)
    (merge : ∀ x y, x%2=y%2 → ∃ w, Word f w ∧ w x=w y)
    (opp : ∀ x y, x%2≠y%2 → ∃ w, Word f w ∧ w x∈C ∧ w y∈C)
    (T : Finset ℕ) : Good f C T := by
  classical
  generalize hn : T.card = n
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hpair : ∃ x∈T, ∃ y∈T, x≠y ∧ x%2=y%2
    · obtain ⟨x,hx,y,hy,hxy,hp⟩:=hpair
      obtain ⟨w,hw,heq⟩:=merge x y hp
      have hlt : (T.image w).card < n := by
        have hle : (T.image w).card ≤ T.card := card_image_le
        by_contra hh
        have hi : (T.image w).card = T.card := by omega
        exact hxy ((card_image_iff.mp hi) hx hy heq)
      exact good_word_back lift hw T (ih _ hlt _ rfl)
    · have hInj : Set.InjOn (fun x : ℕ=>x%2) T := by
        intro x hx y hy he
        by_contra hne
        exact hpair ⟨x,hx,y,hy,hne,he⟩
      have hs : T.image (fun x=>x%2) ⊆ range 2 := by
        intro x hx
        obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
        exact mem_range.mpr (Nat.mod_lt _ (by decide))
      have hcard := card_le_card hs
      rw [card_image_of_injOn hInj,card_range] at hcard
      rcases (show T.card=0 ∨ T.card=1 ∨ T.card=2 by omega) with h0|h1|h2
      · have he := card_eq_zero.mp h0
        subst T
        exact ⟨0,0,by simp⟩
      · obtain ⟨x,rfl⟩:=card_eq_one.mp h1
        obtain ⟨w,hw,hx,_⟩:=opp x (x+1) (by omega)
        exact good_of_word lift hw _ (by simpa)
      · obtain ⟨x,y,hne,rfl⟩:=card_eq_two.mp h2
        have hp : x%2≠y%2 := by
          intro he
          exact hne (hInj (by simp) (by simp) he)
        obtain ⟨w,hw,hx,hy⟩:=opp x y hp
        exact good_of_word lift hw _ (by simp [hx,hy])


end Happy
