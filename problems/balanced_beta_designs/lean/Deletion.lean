module

public import problems.balanced_beta_designs.lean.Puncture
public import problems.balanced_beta_designs.lean.Neighbours

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]
open scoped BigOperators

def countShell (C : Family α) (j : ℕ) (X : Finset α) : ℕ :=
  (C.filter (fun B=>dist X B=j)).card

def countInner (C : Family α) (R : ℕ) (X : Finset α) : ℕ :=
  (C.filter (fun B=>dist X B<R)).card

theorem countInner_eq_sum (C : Family α) (R : ℕ) (X : Finset α) :
    countInner C R X = ∑ j ∈ Finset.range R, countShell C j X := by
  simp only [countInner,countShell,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B hB
  simp [eq_comm]

theorem at_most_one_inner {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    {X : Finset α} (hX : X∈verts U k) : countInner C R X≤1 := by
  apply Finset.card_le_one.mpr
  intro B hB D hD
  obtain ⟨hBC,hXB⟩ := Finset.mem_filter.mp hB
  obtain ⟨hDC,hXD⟩ := Finset.mem_filter.mp hD
  by_contra hn
  have H := h.2.2.1 B hBC D hDC hn
  have H' := dist_triangle B X D
  have hc := (mem_verts.mp (h.2.1 hBC)).2.trans (mem_verts.mp hX).2.symm
  rw [dist_symm hc] at H'
  omega

theorem card_erase_inter (X B : Finset α) {a : α} (ha : a∈X) :
    ((X.erase a)∩B).card = (X∩B).card - if a∈B then 1 else 0 := by
  have hset : X.erase a∩B = (X∩B).erase a := by ext c; simp
  rw [hset,Finset.card_erase_eq_ite]
  by_cases hab : a∈B <;> simp [ha,hab]

theorem deletion_count {X B : Finset α} {k R : ℕ} (hX : X.card=k) (hR : R≤k) :
    (X.filter (fun a=>k-R ≤ (X.erase a∩B).card)).card =
      (if dist X B<R then k else 0) + (if dist X B=R then R else 0) := by
  have H := dist_inter X B
  rw [hX] at H
  by_cases hlt : dist X B<R
  · have Hset : (X.filter (fun a=>k-R ≤ (X.erase a∩B).card)) = X := by
      apply Finset.filter_eq_self.mpr
      intro a ha
      rw [card_erase_inter X B ha]; split_ifs <;> omega
    rw [Hset,hX,ite_eq_left hlt,ite_eq_right (by omega : dist X B≠R),Nat.add_zero]
  · by_cases he : dist X B=R
    · have hset : (X.filter (fun a=>k-R ≤ (X.erase a∩B).card)) = X\B := by
        ext a
        constructor
        · intro ha
          obtain ⟨ha,h⟩ := Finset.mem_filter.mp ha
          refine Finset.mem_sdiff.mpr ⟨ha,?_⟩
          intro hB
          rw [card_erase_inter X B ha,ite_eq_left hB] at h
          -- Here only the nontrivial range R<k is needed.
          have hpos : 0<(X∩B).card := Finset.card_pos.mpr ⟨a,Finset.mem_inter.mpr ⟨ha,hB⟩⟩
          omega
        · intro ha
          obtain ⟨ha,hB⟩ := Finset.mem_sdiff.mp ha
          exact Finset.mem_filter.mpr ⟨ha,by rw [card_erase_inter X B ha,ite_eq_right hB]; omega⟩
      rw [hset,←show dist X B=(X\B).card from rfl,he]; simp
    · have hset : (X.filter (fun a=>k-R ≤ (X.erase a∩B).card)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨ha,h⟩ := Finset.mem_filter.mp ha
        rw [card_erase_inter X B ha] at h; split_ifs at h <;> omega
      rw [hset,Finset.card_empty,ite_eq_right hlt,ite_eq_right he]

omit [DecidableEq α] in
theorem existsUnique_card_eq_one {C : Family α} (P : Finset α → Prop) [DecidablePred P]
    (h : ∃! B, B∈C ∧ P B) : (C.filter P).card=1 := by
  obtain ⟨B,hB,huniq⟩ := h
  apply Finset.card_eq_one.mpr
  refine ⟨B,?_⟩
  ext D
  simp only [Finset.mem_filter,Finset.mem_singleton]
  exact ⟨huniq D,fun hd=>hd ▸ hB⟩

theorem beta_deletion_identity {U : Finset α} {k R : ℕ} {C : Family α}
    (hR : R≤k) (h : Beta U k R C) {X : Finset α} (hX : X∈verts U k) :
    k = k*countInner C R X + R*countShell C R X := by
  have hcard := (mem_verts.mp hX).2
  have hcover (a : α) (ha : a∈X) : (C.filter (fun B=>k-R ≤ (X.erase a∩B).card)).card=1 := by
    apply existsUnique_card_eq_one
    apply h.2.2.2
    exact mem_verts.mpr ⟨(Finset.erase_subset _ _).trans (mem_verts.mp hX).1,
      by rw [Finset.card_erase_of_mem ha,hcard]⟩
  calc
    k = ∑ a∈X, (C.filter (fun B=>k-R ≤ (X.erase a∩B).card)).card := by
      rw [Finset.sum_congr rfl (fun a ha=>hcover a ha)]; simp [hcard]
    _ = ∑ B∈C, (X.filter (fun a=>k-R ≤ (X.erase a∩B).card)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    _ = ∑ B∈C, ((if dist X B<R then k else 0) + (if dist X B=R then R else 0)) := by
      exact Finset.sum_congr rfl (fun B _=>deletion_count hcard hR)
    _ = k*countInner C R X + R*countShell C R X := by
      rw [Finset.sum_add_distrib, countInner,countShell]
      simp [←Finset.sum_filter,mul_comm]

theorem inner_or_outer {U : Finset α} {k R : ℕ} {C : Family α}
    (hR : 0<R) (hk : R≤k) (h : Beta U k R C) {X : Finset α} (hX : X∈verts U k) :
    (countInner C R X=1 ∧ countShell C R X=0) ∨
    (countInner C R X=0 ∧ R*countShell C R X=k) := by
  have hb := at_most_one_inner h hX
  have he := beta_deletion_identity hk h hX
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hh|hh
  · right; simp [hh] at he; exact ⟨hh,he.symm⟩
  · left; simp [hh] at he; exact ⟨hh,by omega⟩

end BalancedBeta
