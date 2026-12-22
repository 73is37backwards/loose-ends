module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace NathansonRMinimal
theorem disjoint_reps_survive {ι : Type*} [DecidableEq ι] (J : Finset ι) (S : Finset ℕ)
    (l : ι → List ℕ) (hcard : S.card < J.card)
    (hdisj : ∀ i∈J, ∀ j∈J, i≠j → ∀x, x∈l i → x∉l j) :
    ∃ i∈J, ∀x∈l i, x∉S := by
  classical
  by_contra! h
  have H (i : J) : ∃ x, x∈l i.val ∧ x∈S := by
    obtain ⟨x,hx,hs⟩ := h i.val i.property
    exact ⟨x,hx,hs⟩
  let f (i : ι) : ℕ := if hi : i∈J then Classical.choose (H ⟨i,hi⟩) else 0
  have hf (i : ι) (hi : i∈J) : f i ∈ l i ∧ f i ∈ S := by
    simpa [f, hi] using Classical.choose_spec (H ⟨i,hi⟩)
  have hc : J.card ≤ S.card := Finset.card_le_card_of_injOn f
    (fun i hi => (hf i hi).2) (fun i hi j hj he => by
      by_contra! hn
      exact hdisj i hi j hj hn (f i) (hf i hi).1 (he ▸ (hf j hj).1))
  omega

theorem affine_sum (h : ℕ) (l : List ℕ) :
    (l.map (fun x => h*x+1)).sum = h*l.sum + l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.mul_add]; omega

theorem low_residue_coverage (h : ℕ) (A : Set ℕ) (u v N : ℕ)
    (hu : h*u+1∈A) (hv : h*v∈A)
    (hcover : ∀ m≥N, ∃x y : ℕ, h*x∈A ∧ h*y∈A ∧ x+y=m) :
    ∀ Q e, N + h*(u+v) ≤ Q → e+2≤h →
      ∃ l : List ℕ, l.length=h ∧ l.sum=h*Q+e ∧ ∀ x∈l, x∈A := by
  intro Q e hQ he
  let m := Q - (e*u+(h-e-2)*v)
  have hbound : e*u + (h-e-2)*v ≤ h*(u+v) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  have hm : N ≤ m := by dsimp [m]; omega
  obtain ⟨x,y,hx,hy,hxy⟩ := hcover m hm
  let l := List.replicate e (h*u+1) ++ List.replicate (h-e-2) (h*v) ++ [h*x,h*y]
  refine ⟨l,?_,?_,?_⟩
  · simp [l]; omega
  · have H : e*u+(h-e-2)*v+x+y=Q := by dsimp [m] at hxy; omega
    simp [l, List.sum_replicate]
    nlinarith
  · intro z hz
    simp [l] at hz
    rcases hz with hz | hz | hz | hz <;> aesop

def anchorRep (h Q : ℕ) (a : List ℕ) : List ℕ :=
  (a.map (fun x => h*x+1)) ++ [h*(Q-a.sum)]
theorem anchor_rep_valid (h Q : ℕ) (a : List ℕ) (ha : a.length+1=h) (hs : a.sum≤Q)
    (A : Set ℕ) (hA : ∀ x∈a, h*x+1∈A) (hc : h*(Q-a.sum)∈A) :
    (anchorRep h Q a).length=h ∧ (anchorRep h Q a).sum=h*Q+(h-1) ∧
      ∀x∈anchorRep h Q a, x∈A := by
  unfold anchorRep
  refine ⟨by simp; omega,?_,?_⟩
  · rw [List.sum_append, affine_sum]
    simp
    have hh : a.sum + (Q-a.sum)=Q := by omega
    calc
      _ = h*(a.sum+(Q-a.sum))+a.length := by ring
      _ = _ := by rw [hh]; congr 1; omega
  · intro x hx
    simp at hx
    rcases hx with ⟨y,hy,rfl⟩ | rfl
    · exact hA y hy
    · exact hc

theorem anchor_rep_disjoint (h Q : ℕ) (a b : List ℕ) (hh : 2≤h)
    (ha : a.sum≤Q) (hb : b.sum≤Q) (hs : a.sum≠b.sum)
    (hab : ∀ x∈a, x∉b) :
    ∀ x∈anchorRep h Q a, x∉anchorRep h Q b := by
  intro x hx hy
  simp [anchorRep] at hx hy
  rcases hx with ⟨u,hu,rfl⟩ | rfl
  · rcases hy with ⟨v,hv,he⟩ | he
    · have hEq : u=v := by nlinarith [Nat.mul_left_cancel (show 0<h by omega) (show h*u=h*v by omega)]
      exact hab u hu (hEq ▸ hv)
    · have H := congrArg (fun z : ℕ => z%h) he
      simp [Nat.add_mod, Nat.mod_eq_of_lt (show 1<h by omega)] at H
  · rcases hy with ⟨v,hv,he⟩ | he
    · have H := congrArg (fun z : ℕ => z%h) he
      simp [Nat.add_mod, Nat.mod_eq_of_lt (show 1<h by omega)] at H
    · have H : Q-a.sum=Q-b.sum := Nat.mul_left_cancel (show 0<h by omega) he
      omega

end NathansonRMinimal

