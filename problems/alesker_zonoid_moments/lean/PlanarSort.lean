module
public import problems.alesker_zonoid_moments.lean.PlanarProjection
@[expose] public section
open Finset
open scoped BigOperators
namespace AleskerMoment
noncomputable section

theorem finite_strict_sort {m:ℕ} (s:Fin m→ℝ) (hs:Function.Injective s) :
    ∃ σ:Equiv.Perm (Fin m),StrictMono (fun i=>s (σ i)) := by
  classical
  let S:Finset ℝ:=univ.image s
  have hc:S.card=m:=by
    simp [S,card_image_of_injective _ hs]
  let f:Fin m→S:=fun i=>⟨s i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hf:Function.Bijective f:=by
    constructor
    · intro a b hab
      exact hs (congrArg Subtype.val hab)
    · intro a
      obtain ⟨i,_,hi⟩:=mem_image.mp a.property
      exact ⟨i,Subtype.ext hi⟩
  let e:=Equiv.ofBijective f hf
  let σ:Equiv.Perm (Fin m):=(S.orderIsoOfFin hc).toEquiv.trans e.symm
  refine ⟨σ,?_⟩
  have H:∀i,s (σ i)=(S.orderIsoOfFin hc i).val:=by
    intro i
    change (f (e.symm (S.orderIsoOfFin hc i))).val=_
    exact congrArg Subtype.val (e.apply_symm_apply _)
  intro i j hij
  change s (σ i)<s (σ j)
  rw [H,H]
  exact (S.orderIsoOfFin hc).strictMono hij

theorem proj_slope_injective {m:ℕ} {e:Vec 2} (he:e≠0) (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0)
    (hAll:∀ I∈(univ:Finset (Fin m)).powersetCard 2,basisDet U I≠0) :
    Function.Injective (projSlope e U) := by
  intro i j heq
  by_contra hn
  wlog hij:i<j generalizing i j
  · exact this heq.symm (Ne.symm hn) (lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hn))
  let I:Finset (Fin m):={i,j}
  have h:I.card=2:=card_pair hij.ne
  have hI:I∈(univ:Finset (Fin m)).powersetCard 2:=mem_powersetCard.mpr ⟨subset_univ _,h⟩
  have H:=proj_basis_det_mul e U ht h
  have hp:=planar_pair_order_pair hij h
  rw [hp.1,hp.2,heq,sub_self,mul_zero] at H
  exact (mul_ne_zero (hAll I hI) (dirNormSq_pos he).ne') H

theorem proj_lp_nonempty {m:ℕ} (hm:2≤m) {e:Vec 2} (he:e≠0) (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0) (hs:StrictMono (projSlope e U)) :
    (lpBases U).Nonempty := by
  rw [proj_lp_bases he U ht hs]
  have H:=planar_lp_nonempty hm (fun i=>abs_pos.mpr (ht i)) hs
  rwa [planar_lp_bases (fun i=>abs_pos.mpr (ht i)) hs] at H

theorem proj_full_minors {m:ℕ} {e:Vec 2} (he:e≠0) (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0) (hs:StrictMono (projSlope e U)) :
    ∀ I∈(univ:Finset (Fin m)).powersetCard 2,basisDet U I≠0 := by
  intro I hI
  rw [←proj_lp_bases he U ht hs] at hI
  exact (mem_filter.mp hI).2

#print axioms finite_strict_sort
#print axioms proj_slope_injective
end
end AleskerMoment
