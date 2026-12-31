module
public import problems.erdos_0983.lean.growth.GraphParent
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators
variable {α β : Type*} [DecidableEq β]

theorem ball_step_endpoints {C : Finset α} {g h : α → β} {v : β} {i : ℕ} {e : α}
    (he : e ∈ C) (hi : g e ∈ ball C g h v i ∨ h e ∈ ball C g h v i) :
    g e ∈ ball C g h v (i+1) ∧ h e ∈ ball C g h v (i+1) := by
  have hE : e ∈ edgeIncident C g h (ball C g h v i) := mem_filter.mpr ⟨he,hi⟩
  exact (mem_filter.mp (edgeIncident_inside_ball C g h v i hE)).2

theorem ball_step_new_edge {C : Finset α} {g h : α → β} {v w : β} {i : ℕ}
    (hw : w ∈ ball C g h v (i+1)) (hnew : w ∉ ball C g h v i) :
    ∃ e ∈ C, ∃ z ∈ ball C g h v i,
      (g e=w ∧ h e=z) ∨ (h e=w ∧ g e=z) := by
  rcases mem_union.mp ((mem_union.mp hw).resolve_left hnew) with H|H
  · obtain ⟨e,he,hew⟩ := mem_image.mp H
    have hi := (mem_filter.mp he).2
    exact ⟨e,(mem_filter.mp he).1,h e,hi.resolve_left (by simpa [hew] using hnew),Or.inl ⟨hew,rfl⟩⟩
  · obtain ⟨e,he,hew⟩ := mem_image.mp H
    have hi := (mem_filter.mp he).2
    exact ⟨e,(mem_filter.mp he).1,g e,hi.resolve_right (by simpa [hew] using hnew),Or.inr ⟨hew,rfl⟩⟩

theorem ball_triangle {C : Finset α} {g h : α → β} {v w z : β} {i j : ℕ}
    (hw : w ∈ ball C g h v i) (hz : z ∈ ball C g h w j) :
    z ∈ ball C g h v (i+j) := by
  induction j generalizing z with
  | zero =>
    change z ∈ ({w}:Finset β) at hz
    simpa [mem_singleton.mp hz] using hw
  | succ j ih =>
    by_cases hz' : z ∈ ball C g h w j
    · exact ball_mono C g h v (by omega : i+j ≤ i+(j+1)) (ih hz')
    · obtain ⟨e,he,u,hu,H⟩ := ball_step_new_edge hz hz'
      have hu' := ih hu
      rcases H with ⟨hzE,huE⟩|⟨hzE,huE⟩
      · rw [←hzE]
        exact (ball_step_endpoints (g:=g) (h:=h) he (Or.inr (huE.symm ▸ hu'))).1
      · rw [←hzE]
        exact (ball_step_endpoints (g:=g) (h:=h) he (Or.inl (huE.symm ▸ hu'))).2

theorem ball_symm {C : Finset α} {g h : α → β} {v w : β} {i : ℕ}
    (hw : w ∈ ball C g h v i) : v ∈ ball C g h w i := by
  induction i generalizing w with
  | zero =>
    change w ∈ ({v}:Finset β) at hw
    simp [mem_singleton.mp hw,ball]
  | succ i ih =>
    by_cases H : w ∈ ball C g h v i
    · exact ball_mono C g h w (Nat.le_succ i) (ih H)
    · obtain ⟨e,he,z,hz,heq⟩ := ball_step_new_edge hw H
      have hz' : v ∈ ball C g h z i := ih hz
      have hzw : z ∈ ball C g h w 1 := by
        rcases heq with ⟨hg,hh⟩|⟨hh,hg⟩
        · rw [←hh]
          exact (ball_step_endpoints (g:=g) (h:=h) (v:=w) (i:=0) he (Or.inl (by simp [ball,hg]))).2
        · rw [←hg]
          exact (ball_step_endpoints (g:=g) (h:=h) (v:=w) (i:=0) he (Or.inr (by simp [ball,hh]))).1
      simpa [Nat.add_comm] using ball_triangle hzw hz'

theorem ball_stable {C : Finset α} {g h : α → β} {v : β} {i : ℕ}
    (H : ball C g h v (i+1)=ball C g h v i) :
    ∀ j, ball C g h v (i+j)=ball C g h v i := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    change ball C g h v (i+j) ∪ edgeVertices (edgeIncident C g h (ball C g h v (i+j))) g h = _
    rw [ih]
    exact H

theorem ball_not_stable_of_far {C : Finset α} {g h : α → β} {v w : β} {i L j : ℕ}
    (hfar : w ∉ ball C g h v L) (hreach : w ∈ ball C g h v j) (hi : i ≤ L) :
    ∃ z ∈ ball C g h v (i+1), z ∉ ball C g h v i := by
  by_contra! H
  have heq : ball C g h v (i+1)=ball C g h v i := Subset.antisymm H (ball_mono C g h v (Nat.le_succ i))
  have hji : i ≤ j := by
    by_contra! hji
    exact hfar (ball_mono C g h v (hji.le.trans hi) hreach)
  have H' := ball_stable heq (j-i)
  rw [Nat.add_sub_of_le hji] at H'
  rw [H'] at hreach
  exact hfar (ball_mono C g h v hi hreach)

theorem ball_small_two_layers {C : Finset α} {g h : α → β} {v w : β} {S : Finset β} {i L j : ℕ}
    (hsmall : ∀ e∈C, g e∈S ∨ h e∈S)
    (hfar : w ∉ ball C g h v L) (hreach : w ∈ ball C g h v j) (hi : i+1 ≤ L) :
    ∃ x ∈ S ∩ ball C g h v (i+2), x ∉ S ∩ ball C g h v i := by
  obtain ⟨z,hz,hnew⟩ := ball_not_stable_of_far hfar hreach hi
  obtain ⟨e,he,u,hu,H⟩ := ball_step_new_edge hz hnew
  have hunew : u ∉ ball C g h v i := by
    intro hu0
    rcases H with ⟨hzg,huh⟩|⟨hzh,hug⟩
    · exact hnew (hzg ▸ (ball_step_endpoints (g:=g) (h:=h) (v:=v) (i:=i) he (Or.inr (huh.symm ▸ hu0))).1)
    · exact hnew (hzh ▸ (ball_step_endpoints (g:=g) (h:=h) (v:=v) (i:=i) he (Or.inl (hug.symm ▸ hu0))).2)
  have hz0 : z ∉ ball C g h v i := fun hz0=>hnew (ball_mono C g h v (Nat.le_succ i) hz0)
  have hu2 := ball_mono C g h v (Nat.le_succ (i+1)) hu
  rcases H with ⟨hzg,huh⟩|⟨hzh,hug⟩
  · rcases hsmall e he with Sg|Sh
    · exact ⟨z,mem_inter.mpr ⟨hzg ▸ Sg,hz⟩,fun hh=>hz0 (mem_inter.mp hh).2⟩
    · exact ⟨u,mem_inter.mpr ⟨huh ▸ Sh,hu2⟩,fun hh=>hunew (mem_inter.mp hh).2⟩
  · rcases hsmall e he with Sg|Sh
    · exact ⟨u,mem_inter.mpr ⟨hug ▸ Sg,hu2⟩,fun hh=>hunew (mem_inter.mp hh).2⟩
    · exact ⟨z,mem_inter.mpr ⟨hzh ▸ Sh,hz⟩,fun hh=>hz0 (mem_inter.mp hh).2⟩

theorem ball_small_card {C : Finset α} {g h : α → β} {v w : β} {S : Finset β} {L j : ℕ}
    (hsmall : ∀ e∈C, g e∈S ∨ h e∈S)
    (hfar : w ∉ ball C g h v L) (hreach : w ∈ ball C g h v j) :
    ∀ m, 2*m ≤ L → m ≤ (S ∩ ball C g h v (2*m)).card := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have hm' : 2*m+1 ≤ L := by omega
    obtain ⟨x,hx,hnew⟩ := ball_small_two_layers hsmall hfar hreach hm'
    have hsub : S ∩ ball C g h v (2*m) ⊆ S ∩ ball C g h v (2*m+2) := by
      intro y hy
      exact mem_inter.mpr ⟨(mem_inter.mp hy).1,ball_mono C g h v (by omega) (mem_inter.mp hy).2⟩
    have hc := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun H=>hnew (H.symm ▸ hx)⟩)
    have J := ih (by omega)
    rw [Nat.mul_succ]
    omega

theorem separated_roots_small_packing {C : Finset α} {g h : α → β} {S R : Finset β} {L : ℕ}
    (hsmall : ∀ e∈C, g e∈S ∨ h e∈S)
    (hsep : ∀ r∈R, ∀ q∈R, r≠q → q∉ball C g h r L)
    (hbad : ∀ r∈R, ∃ q∈R, q≠r ∧ ∃ j, q∈ball C g h r j) :
    R.card*(L/4) ≤ S.card := by
  classical
  let m := L/4
  let F := fun r => S ∩ ball C g h r (2*m)
  have hc : ∀ r∈R,m≤(F r).card := by
    intro r hr
    obtain ⟨q,hq,hqr,j,hreach⟩ := hbad r hr
    exact ball_small_card hsmall (hsep r hr q hq hqr.symm) hreach m (by dsimp [m]; omega)
  have hdis : ∀ r∈R, ∀ q∈R, r≠q → Disjoint (F r) (F q) := by
    intro r hr q hq hne
    apply disjoint_left.mpr
    intro z hzr hzq
    have H := ball_triangle (mem_inter.mp hzr).2 (ball_symm (mem_inter.mp hzq).2)
    exact hsep r hr q hq hne (ball_mono C g h r (by dsimp [m]; omega) H)
  have hU : R.biUnion F ⊆ S := by
    intro x hx
    obtain ⟨r,hr,hxr⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hxr).1
  calc
    R.card*(L/4) = ∑ r∈R,m := by simp [m]
    _ ≤ ∑ r∈R,(F r).card := sum_le_sum hc
    _ = (R.biUnion F).card := by
      symm
      apply card_biUnion
      intro r hr q hq hne
      exact hdis r hr q hq hne
    _ ≤ S.card := card_le_card hU

#print axioms separated_roots_small_packing
end Erdos983Intermediate.Growth
