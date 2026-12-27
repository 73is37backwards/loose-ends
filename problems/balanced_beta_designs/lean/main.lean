module
public import problems.balanced_beta_designs.lean.Nonexistence
public import problems.balanced_beta_designs.lean.R2Elementary
public import problems.balanced_beta_designs.lean.LiftOdd
public import problems.balanced_beta_designs.lean.LiftEven
@[expose] public section
namespace BalancedBeta
open Finset
variable {α : Type*} [DecidableEq α]
theorem beta_nonexistence (hL : Laurent) (hAx : Axler)
    {U : Finset α} {k R : ℕ} {C : Family α} (hR : 2≤R)
    (h : Beta U k R C) (hnt : Nontrivial C) : False := by
  by_cases h2 : R=2
  · subst R
    obtain ⟨B,hB,D,hD,hne,hi⟩ := hnt
    have H := h.2.2.1 B hB D hD hne
    have H' := dist_inter B D
    rw [(mem_verts.mp (h.2.1 hB)).2] at H'
    exact r2_no_balanced h (by omega)
  · exact beta_nonexistence_ge_three hL hAx (by omega) h hnt
theorem bannai_noda_problem_three (hL : Laurent) (hAx : Axler)
    {U : Finset α} {k R d : ℕ} {C : Family α}
    (hR : 2≤R) (hd : 0<d) (hkd : k=d+2*R)
    (hU : U.card=2*k) (hC : C⊆verts U k)
    (hinter : ∀ B∈C,∀ D∈C,B≠D→(B∩D).card≤d)
    (hcover : ∀ X∈verts U (d+2*R-1), ∃ B∈C,d+R≤(X∩B).card) : False := by
  have hsep : ∀ B∈C, ∀ D∈C, B≠D→2*R≤dist B D := by
    intro B hB D hD hne
    have H := dist_inter B D
    rw [(mem_verts.mp (hC hB)).2] at H
    have := hinter B hB D hD hne
    omega
  have hcov : ∀ X∈verts U (k-1), ∃! B, B∈C ∧ k-R≤(X∩B).card := by
    intro X hX
    obtain ⟨B,hB,hBi⟩ := hcover X (by simpa [hkd] using hX)
    have hcard := cap_at_most_one hC hsep (by omega) (by omega) hX
    have hBf : B∈C.filter (fun B=>k-R≤(X∩B).card) :=
      Finset.mem_filter.mpr ⟨hB,by omega⟩
    refine ⟨B,⟨hB,by omega⟩,?_⟩
    intro D hD
    exact (Finset.card_le_one.mp hcard) D (Finset.mem_filter.mpr hD) B hBf
  have h : Beta U k R C := ⟨hU,hC,hsep,hcov⟩
  exact beta_nonexistence hL hAx hR h (beta_nontrivial_of_lt h (by omega) (by omega))
theorem odd_graph_odd_radius_nonexistence (hL : Laurent) (hAx : Axler)
    {W : Finset α} {m R : ℕ} {P : Family α}
    (hR : 2≤R) (h : PerfectOdd W m R P) (hnt : 2≤P.card) : False := by
  obtain ⟨U,C,hb,hbnt⟩ := perfect_odd_implies_beta (by omega : 0<R) h hnt
  exact beta_nonexistence hL hAx hR hb hbnt
universe u
theorem godsil_odd_graph_no_nontrivial_perfect
    (hL : Laurent) (hAx : Axler) (hJ : EZJohnsonNoNontrivial.{u})
    {β : Type u} [DecidableEq β] {W : Finset β} {m e : ℕ} {P : Family β}
    (he : 2≤e) (hn : 2≤P.card) : ¬ PerfectOddRadius W m e P := by
  apply godsil_of_beta_and_EZ hJ _ he hn
  intro γ _ U k R C hR h hnt
  exact beta_nonexistence hL hAx (by omega) h hnt
end BalancedBeta
