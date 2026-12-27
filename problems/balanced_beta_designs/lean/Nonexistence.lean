module
public import problems.balanced_beta_designs.lean.ActualSpectral
public import problems.balanced_beta_designs.lean.Moments
public import problems.balanced_beta_designs.lean.Localization
public import problems.balanced_beta_designs.lean.ThreeFour
public import problems.balanced_beta_designs.lean.LargeAssembly
@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators
variable {α : Type*} [DecidableEq α]
theorem beta_nonexistence_three {U : Finset α} {k : ℕ} {C : Family α}
    (h : Beta U k 3 C) (hnt : Nontrivial C) : False := by
  obtain ⟨hparam,hk,_,_⟩ := beta_steiner_parameters h hnt (by decide)
  have hk2R : 2*3≤k := by omega
  have hkpos : 0<k := by omega
  have hnt' := hnt
  obtain ⟨B,hB,_,_,_,_⟩ := hnt'
  have hC : C.Nonempty := ⟨B,hB⟩
  obtain ⟨a,hai,ha,hw,hw3,_,hr,hproj⟩ := beta_spectral_data h hnt (by decide)
  obtain ⟨b,hb,hbmax,hbk,_,hwidth⟩ := max_root_index (by decide : 3≤3) hk a ha hw hw3
  have hp := projection_sphere_eval h (by decide) hk2R hC hproj
  have hfac := sphere_factorization hkpos (by decide : 0<3) (fun i => (ha i).2.le) hp
  have hdiv := design_divisibility h (by decide : 0<3) hk2R
    (by omega : k-b-1≤k) hC hproj
    (fun j hj => nonprincipal_eval_ne_zero hbk hbmax hj)
  obtain ⟨_,s,hloc⟩ := localize_from_strength hwidth hdiv
  exact no_three_arithmetic a hparam hai ha hr hb hbmax
    (by simpa [Nat.factorial,Fin.prod_univ_two] using hfac) s hloc
theorem beta_nonexistence_four {U : Finset α} {k : ℕ} {C : Family α}
    (h : Beta U k 4 C) (hnt : Nontrivial C) : False := by
  obtain ⟨hparam,_,_,_⟩ := beta_steiner_parameters h hnt (by decide)
  obtain ⟨a,hai,ha,_,_,_,hr,_⟩ := beta_spectral_data h hnt (by decide)
  exact no_four_arithmetic a hparam hai ha hr
theorem beta_nonexistence_ge_three (hL : Laurent) (hAx : Axler)
    {U : Finset α} {k R : ℕ} {C : Family α}
    (hR : 3≤R) (h : Beta U k R C) (hnt : Nontrivial C) : False := by
  by_cases h3 : R=3
  · subst R; exact beta_nonexistence_three h hnt
  by_cases h4 : R=4
  · subst R; exact beta_nonexistence_four h hnt
  obtain ⟨hparam,hk,hstein,_⟩ := beta_steiner_parameters h hnt (by omega)
  have hk2R : 2*R≤k := by nlinarith
  have hkpos : 0<k := by omega
  have hnt' := hnt
  obtain ⟨B,hB,_,_,_,_⟩ := hnt'
  have hC : C.Nonempty := ⟨B,hB⟩
  obtain ⟨a,_,ha,hw,hw3,_,_,hproj⟩ := beta_spectral_data h hnt (by omega)
  obtain ⟨b,_,hbmax,hbk,hbw,hwidth⟩ := max_root_index hR hk a ha hw hw3
  have hp := projection_sphere_eval h (by omega) hk2R hC hproj
  have hfac := sphere_factorization hkpos (by omega : 0<R) (fun i => (ha i).2.le) hp
  have hdiv := design_divisibility h (by omega : 0<R) hk2R
    (by omega : k-b-1≤k) hC hproj
    (fun j hj => nonprincipal_eval_ne_zero hbk hbmax hj)
  obtain ⟨hsq,s,hloc⟩ := localize_from_strength hwidth hdiv
  by_cases h23 : R≤23
  · exact no_small_arithmetic hL (by omega) h23 hparam hstein hwidth hbw a hbmax hw hfac hsq s hloc
  · exact beta_large_impossible hL hAx a s (by omega) hk rfl hsq hbmax hbw hfac hstein hloc
end BalancedBeta
