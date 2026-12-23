module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic

@[expose] public section

namespace FreimanLocal
open Finset

def GapValid (s : ℕ) (g : ℕ→ℕ) : Prop :=
  (∀ i,0<g i) ∧ ∀ i j k, i<j → j<k → k-i<s →
    (∑ r∈Ico i j,g r) ≠ (∑ r∈Ico j k,g r)

/-- A polynomial-size alphabet bound. -/
def gapCap (s:ℕ) : ℕ := (s+1)^3+1

private theorem sum_update (S:Finset ℕ) (g:ℕ→ℕ) (u v:ℕ) :
    (∑ r∈S,Function.update g u v r) =
      (∑ r∈S.erase u,g r) + (if u∈S then v else 0) := by
  by_cases hu:u∈S
  · rw [ite_eq_left hu,← Finset.sum_erase_add _ _ hu,Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    exact Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _
  · rw [ite_eq_right hu,add_zero,Finset.erase_eq_of_notMem hu]
    apply Finset.sum_congr rfl
    intro r hr
    exact Function.update_of_ne (by rintro rfl; exact hu hr) _ _

def forbiddenGap (g:ℕ→ℕ) (u i j k:ℕ) : ℕ :=
  if u<j then (∑ r∈Ico j k,g r) - (∑ r∈(Ico i j).erase u,g r)
  else (∑ r∈Ico i j,g r) - (∑ r∈(Ico j k).erase u,g r)

def forbiddenSet (s:ℕ) (g:ℕ→ℕ) (u:ℕ) : Finset ℕ :=
  ((range (s+1) ×ˢ range (s+1)) ×ˢ range (s+1)).image
      (fun z=> forbiddenGap g u (u-z.1.1) (u-z.1.1+z.1.2) (u-z.1.1+z.2))

theorem forbidden_card (s:ℕ) (g:ℕ→ℕ) (u:ℕ) :
    (forbiddenSet s g u).card ≤ (s+1)^3 := by
  unfold forbiddenSet
  apply Finset.card_image_le.trans
  simp [pow_succ]

theorem forbidden_mem (s:ℕ) (g:ℕ→ℕ) (u i j k:ℕ)
    (hi:i≤u) (hk:u<k) (hij:i<j) (hjk:j<k) (hs:k-i<s) :
    forbiddenGap g u i j k ∈ forbiddenSet s g u := by
  unfold forbiddenSet
  apply Finset.mem_image.mpr
  refine ⟨((u-i,j-i),k-i),?_,?_⟩
  · simp only [Finset.mem_product,Finset.mem_range]
    omega
  · dsimp
    congr 1 <;> omega

theorem update_valid {s u v:ℕ} {g:ℕ→ℕ} (hg:GapValid s g)
    (hv:0<v) (hnot:v∉forbiddenSet s g u) :
    GapValid s (Function.update g u v) := by
  constructor
  · intro r
    by_cases hr:r=u
    · subst r; simpa using hv
    · rw [Function.update_of_ne hr]
      exact hg.1 r
  · intro i j k hij hjk hs he
    rw [sum_update,sum_update] at he
    by_cases h : i≤u ∧ u<k
    · have hfor := forbidden_mem s g u i j k h.1 h.2 hij hjk hs
      apply hnot
      suffices v=forbiddenGap g u i j k by rwa [this]
      unfold forbiddenGap
      by_cases hj:u<j
      · have hL:u∈Ico i j:=Finset.mem_Ico.mpr ⟨h.1,hj⟩
        have hR:u∉Ico j k:=by simp [Finset.mem_Ico];omega
        rw [ite_eq_left hj]
        rw [ite_eq_left hL,ite_eq_right hR,Finset.erase_eq_of_notMem hR] at he
        omega
      · have hR:u∈Ico j k:=Finset.mem_Ico.mpr ⟨by omega,h.2⟩
        have hL:u∉Ico i j:=by simp [Finset.mem_Ico];omega
        rw [ite_eq_right hj]
        rw [ite_eq_right hL,ite_eq_left hR,Finset.erase_eq_of_notMem hL] at he
        omega
    · have hL:u∉Ico i j:=by simp [Finset.mem_Ico];omega
      have hR:u∉Ico j k:=by simp [Finset.mem_Ico];omega
      rw [ite_eq_right hL,ite_eq_right hR,Finset.erase_eq_of_notMem hL,
        Finset.erase_eq_of_notMem hR,add_zero,add_zero] at he
      exact hg.2 i j k hij hjk hs he

theorem exists_update_valid {s:ℕ} {g:ℕ→ℕ} (hg:GapValid s g) (u:ℕ) :
    ∃ v,0<v ∧ v≤gapCap s ∧ GapValid s (Function.update g u v) := by
  let B:=forbiddenSet s g u
  have hc : B.card < (Icc 1 (gapCap s)).card := by
    have H:=forbidden_card s g u
    rw [Nat.card_Icc]
    unfold gapCap
    dsimp [B]
    omega
  have hex : ∃ v, v∈Icc 1 (gapCap s) ∧ v∉B := by
    by_contra! hn
    exact (not_le_of_gt hc) (Finset.card_le_card hn)
  obtain ⟨v,hv,hvB⟩ := hex
  obtain ⟨hv0,hvK⟩ := Finset.mem_Icc.mp hv
  exact ⟨v,by omega,hvK,update_valid hg (by omega) hvB⟩

noncomputable def compressStep (s:ℕ) (g:ℕ→ℕ) (u:ℕ) : ℕ→ℕ := by
  classical
  exact if h:GapValid s g ∧ gapCap s<g u then Function.update g u
    (Classical.choose (exists_update_valid h.1 u)) else g

theorem compressStep_valid {s:ℕ} {g:ℕ→ℕ} (hg:GapValid s g) (u:ℕ) :
    GapValid s (compressStep s g u) := by
  unfold compressStep
  split
  · rename_i h
    exact (Classical.choose_spec (exists_update_valid h.1 u)).2.2
  · exact hg

theorem compressStep_cap {s:ℕ} {g:ℕ→ℕ} (hg:GapValid s g) (u:ℕ) :
    compressStep s g u u≤gapCap s := by
  unfold compressStep
  split
  · rename_i h
    rw [Function.update_self]
    exact (Classical.choose_spec (exists_update_valid h.1 u)).2.1
  · rename_i hn
    exact le_of_not_gt (fun h=>hn ⟨hg,h⟩)

theorem compressStep_other (s:ℕ) (g:ℕ→ℕ) (u r:ℕ) (h:r≠u) :
    compressStep s g u r=g r := by
  unfold compressStep
  split
  · exact Function.update_of_ne h _ _
  · rfl

theorem compressStep_le (s:ℕ) (g:ℕ→ℕ) (u r:ℕ) :
    compressStep s g u r≤g r := by
  by_cases h:r=u
  · subst r
    unfold compressStep
    split
    · rename_i hh
      rw [Function.update_self]
      have hv:Classical.choose (exists_update_valid hh.1 u)≤gapCap s :=
        (Classical.choose_spec (exists_update_valid hh.1 u)).2.1
      omega
    · exact le_rfl
  · rw [compressStep_other _ _ _ _ h]

noncomputable def compressAt (s:ℕ) (g:ℕ→ℕ) : ℕ→(ℕ→ℕ)
  | 0 => g
  | n+1 => compressStep s (compressAt s g n) n

theorem compressAt_valid {s:ℕ} {g:ℕ→ℕ} (hg:GapValid s g) (n:ℕ) :
    GapValid s (compressAt s g n) := by
  induction n with
  | zero=>exact hg
  | succ n ih=>exact compressStep_valid ih n

theorem compressAt_le (s:ℕ) (g:ℕ→ℕ) (n r:ℕ) : compressAt s g n r≤g r := by
  induction n with
  | zero=>exact le_rfl
  | succ n ih=>exact (compressStep_le s (compressAt s g n) n r).trans ih

noncomputable def boundedGaps (s:ℕ) (g:ℕ→ℕ) (r:ℕ) : ℕ :=
  compressAt s g (r+1) r

theorem bounded_stable (s:ℕ) (g:ℕ→ℕ) (n r:ℕ) (hr:r<n) :
    compressAt s g n r=boundedGaps s g r := by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases h:r=n
    · subst r; rfl
    · rw [compressAt,compressStep_other _ _ _ _ h]
      exact ih (by omega)

theorem bounded_valid {s:ℕ} {g:ℕ→ℕ} (hg:GapValid s g) :
    GapValid s (boundedGaps s g) := by
  constructor
  · intro r
    exact (compressAt_valid hg (r+1)).1 r
  · intro i j k hij hjk hs
    have H := (compressAt_valid hg k).2 i j k hij hjk hs
    convert H using 1 <;> apply Finset.sum_congr rfl <;> intro r hr <;>
      exact (bounded_stable s g k r (by have := Finset.mem_Ico.mp hr; omega)).symm

theorem bounded_cap {s:ℕ} {g:ℕ→ℕ} (hg:GapValid s g) (r:ℕ) :
    boundedGaps s g r≤gapCap s := by
  exact compressStep_cap (compressAt_valid hg r) r

theorem bounded_le (s:ℕ) (g:ℕ→ℕ) (r:ℕ) : boundedGaps s g r≤g r :=
  compressAt_le s g (r+1) r

#print axioms exists_update_valid
#print axioms bounded_valid
#print axioms bounded_cap
#print axioms bounded_le
end FreimanLocal

