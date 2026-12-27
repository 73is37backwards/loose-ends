module

public import problems.balanced_beta_designs.lean.Profile
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]
open scoped BigOperators Classical
open Polynomial
noncomputable section

def Inc (U : Finset α) (k : ℕ) (S : Finset α) : Fn α := fun X=>if X∈verts U k ∧ S⊆X then 1 else 0

def theta (k j : ℕ) : ℚ := ((k:ℚ)-j)^2-j

theorem contains_swap_iff {X S : Finset α} {ab : α×α} (ha : ab.1∈X) (hb : ab.2∉X) :
    S⊆swap X ab ↔ ab.1∉S ∧ S\X⊆{ab.2} := by
  have hne : ab.1≠ab.2 := fun he=>hb (he ▸ ha)
  constructor
  · intro hs
    refine ⟨fun h=>?_,?_⟩
    · have hnot := hs h
      simp [swap,hne] at hnot
    · intro a h
      obtain ⟨hS,hnX⟩ := Finset.mem_sdiff.mp h
      have hswap := hs hS
      simp only [swap,Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton] at *
      tauto
  · rintro ⟨haS,hs⟩ a ha'
    by_cases h : a∈X
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_,h⟩)
      intro he; exact haS (he ▸ ha')
    · have he := Finset.mem_singleton.mp (hs (Finset.mem_sdiff.mpr ⟨ha',h⟩))
      exact Finset.mem_insert.mpr (Or.inl he)

theorem inclusion_neighbour_count {U X S : Finset α} {k : ℕ} (hU : U.card=2*k)
    (hx : X∈verts U k) (hS : S⊆U) (hs : S.card≤k) :
    ((shell U k X 1).filter (fun Y=>S⊆Y)).card =
      if S⊆X then k*(k-S.card) else
        (k-S.card+1)*(S.filter (fun a=>S.erase a⊆X)).card := by
  let P := (X.product (U\X)).filter (fun ab=>S⊆swap X ab)
  have hImage : (shell U k X 1).filter (fun Y=>S⊆Y) = P.image (swap X) := by
    rw [shell_one_image hx]
    ext Y
    simp only [P,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨ab,hab,rfl⟩,h⟩; exact ⟨ab,⟨hab,h⟩,rfl⟩
    · rintro ⟨ab,⟨hab,h⟩,rfl⟩; exact ⟨⟨ab,hab,rfl⟩,h⟩
  have hPs : P⊆X.product (U\X) := Finset.filter_subset _ _
  rw [hImage,Finset.card_image_of_injOn (swap_injective.mono hPs)]
  let K := (U\X).filter (fun b=>S\X⊆{b})
  have hP : P=(X\S).product K := by
    ext ab
    constructor
    · intro hab
      obtain ⟨hab,hsub⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      have H := (contains_swap_iff ha (Finset.mem_sdiff.mp hb).2).mp hsub
      exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,H.1⟩,Finset.mem_filter.mpr ⟨hb,H.2⟩⟩
    · intro h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      obtain ⟨haX,haS⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hbW,hbS⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haX,hbW⟩,
        (contains_swap_iff haX (Finset.mem_sdiff.mp hbW).2).mpr ⟨haS,hbS⟩⟩
  rw [hP,Finset.product_eq_sprod,Finset.card_product]
  by_cases he : S⊆X
  · have hK : K=U\X := by
      apply Finset.filter_eq_self.mpr
      intro b hb
      rw [Finset.sdiff_eq_empty_iff_subset.mpr he]; simp
    rw [ite_eq_left he,hK,Finset.card_sdiff_of_subset he,(mem_verts.mp hx).2,
      Finset.card_sdiff_of_subset (mem_verts.mp hx).1,hU,(mem_verts.mp hx).2,show 2*k-k=k by omega,mul_comm]
  · have hEx : ∃ a∈S, a∉X := by
      by_contra! h; exact he h
    obtain ⟨a,ha,haX⟩ := hEx
    have H (b : α) : S.erase b⊆X ↔ S\X⊆{b} := by
      constructor
      · intro hsub c hc
        obtain ⟨hcS,hcX⟩ := Finset.mem_sdiff.mp hc
        apply Finset.mem_singleton.mpr
        by_contra hn; exact hcX (hsub (Finset.mem_erase.mpr ⟨hn,hcS⟩))
      · intro hsub c hc
        obtain ⟨hn,hcS⟩ := Finset.mem_erase.mp hc
        by_contra hcX; exact hn (Finset.mem_singleton.mp (hsub (Finset.mem_sdiff.mpr ⟨hcS,hcX⟩)))
    have hK : K=S.filter (fun b=>S.erase b⊆X) := by
      ext b
      simp only [K,Finset.mem_filter,Finset.mem_sdiff,H]
      constructor
      · rintro ⟨⟨hb,hbX⟩,hsub⟩
        have hEq := Finset.mem_singleton.mp (hsub (Finset.mem_sdiff.mpr ⟨ha,haX⟩))
        exact ⟨hEq ▸ ha,hsub⟩
      · rintro ⟨hb,hsub⟩
        have hEq := Finset.mem_singleton.mp (hsub (Finset.mem_sdiff.mpr ⟨ha,haX⟩))
        exact ⟨⟨hS hb, hEq ▸ haX⟩,hsub⟩
    rw [ite_eq_right he,←hK]
    by_cases h0 : K.card=0
    · simp [h0]
    · obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hbsub := (Finset.mem_filter.mp hb).2
      have hEq : S\X={b} := by
        apply Finset.eq_of_subset_of_card_le hbsub
        simp; exact ⟨a,Finset.mem_sdiff.mpr ⟨ha,haX⟩⟩
      have hD : (S\X).card=1 := by rw [hEq,Finset.card_singleton]
      have hl := Finset.card_sdiff_add_card_inter S X
      have hr := Finset.card_sdiff_add_card_inter X S
      rw [Finset.inter_comm X S,(mem_verts.mp hx).2] at hr
      have hc : (X\S).card=k-S.card+1 := by omega
      rw [hc]

theorem A_Inc {U S : Finset α} {k : ℕ} (hU : U.card=2*k) (hS : S⊆U) (hs : S.card≤k) :
    A U k (Inc U k S) = theta k S.card • Inc U k S +
      (((k:ℚ)-(S.card:ℚ)+1)) • ∑ a∈S, Inc U k (S.erase a) := by
  classical
  ext X
  rw [A_apply]
  by_cases hx : X∈verts U k
  · rw [ite_eq_left hx]
    have H : ∑ Y∈shell U k X 1, Inc U k S Y = (((shell U k X 1).filter (fun Y=>S⊆Y)).card:ℚ) := by
      rw [Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl; intro Y hY
      simp [Inc,(Finset.mem_filter.mp hY).1]
    rw [H,inclusion_neighbour_count hU hx hS hs]
    have H' : (∑ a∈S, Inc U k (S.erase a)) X = (S.filter (fun a=>S.erase a⊆X)).card := by
      simp only [Finset.sum_apply,Finset.card_filter,Nat.cast_sum,Inc,hx,true_and,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,H',Inc,hx,true_and]
    have hc : (S.card:ℚ)≤k := by exact_mod_cast hs
    by_cases hsub : S⊆X
    · have hfilter : S.filter (fun a=>S.erase a⊆X)=S := Finset.filter_eq_self.mpr (fun a _=>(Finset.erase_subset a S).trans hsub)
      simp [hsub,hfilter,theta,Nat.cast_sub hs]; ring
    · simp [hsub,Nat.cast_sub hs]
  · simp [hx,Inc,Finset.sum_apply]

theorem F_zero_eq_sum_Inc {U : Finset α} {k : ℕ} {C : Family α} (hC : C⊆verts U k) :
    F U k C 0 = ∑ B∈C, Inc U k B := by
  ext X
  by_cases hx : X∈verts U k
  · rw [F,ite_eq_left hx, countShell,Finset.card_filter,Nat.cast_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro B hB
    have hc := (mem_verts.mp hx).2.trans (mem_verts.mp (hC hB)).2.symm
    have he : B⊆X ↔ X=B := by
      constructor
      · intro h; exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
      · rintro rfl; exact Finset.Subset.rfl
    simp [Inc,hx,he,dist_eq_zero hc]
  · simp [F,Inc,hx,Finset.sum_apply]

def spectrumPoly (k : ℕ) : ℚ[X] := ∏ j∈Finset.range (k+1), (Polynomial.X-Polynomial.C (theta k j))

theorem annihilate_inc {U S : Finset α} {k : ℕ} (hU : U.card=2*k) (hS : S⊆U) (hs : S.card≤k) :
    Polynomial.aeval (A U k) (∏ j∈Finset.range (S.card+1), (Polynomial.X-Polynomial.C (theta k j))) (Inc U k S)=0 := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind s ih =>
    rw [Finset.prod_range_succ,map_mul,mul_apply_eq_comp,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
    have hlin : (A U k - algebraMap ℚ (Module.End ℚ (Fn α)) (theta k s)) (Inc U k S) =
        ((k:ℚ)-(s:ℚ)+1) • ∑ a∈S, Inc U k (S.erase a) := by
      rw [LinearMap.sub_apply, A_Inc hU hS hs, hcard, Algebra.algebraMap_eq_smul_one]
      change _ - theta k s • Inc U k S = _
      abel
    rw [hlin,map_smul,map_sum]
    rw [Finset.sum_eq_zero]
    · simp
    · intro a ha
      have hc := Finset.card_erase_add_one ha
      rw [hcard] at hc
      have hless : (S.erase a).card<s := by omega
      have hsub := (Finset.erase_subset a S).trans hS
      have hh := ih (S.erase a).card hless hsub (by omega : (S.erase a).card≤k) rfl
      rwa [hc] at hh

theorem spectrum_annihilate_F0 {U : Finset α} {k : ℕ} {C : Family α} (hU : U.card=2*k)
    (hC : C⊆verts U k) : Polynomial.aeval (A U k) (spectrumPoly k) (F U k C 0)=0 := by
  rw [F_zero_eq_sum_Inc hC,map_sum]
  apply Finset.sum_eq_zero
  intro B hB
  have hcard := (mem_verts.mp (hC hB)).2
  have H := annihilate_inc hU (mem_verts.mp (hC hB)).1 (show B.card≤k by omega)
  simpa [hcard,spectrumPoly] using H


theorem supported_expansion {U : Finset α} {k : ℕ} (f : Fn α)
    (hf : ∀ X, X∉verts U k → f X=0) : f = ∑ B∈verts U k, f B • Inc U k B := by
  ext X
  by_cases hx : X∈verts U k
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Inc,hx,true_and]
    rw [Finset.sum_eq_single X]
    · simp
    · intro B hB hn
      have hc := (mem_verts.mp hx).2.trans (mem_verts.mp hB).2.symm
      have hsub : ¬B⊆X := fun hsub=>hn (Finset.eq_of_subset_of_card_le hsub (by omega))
      simp [hsub]
    · exact fun h => (h hx).elim
  · simp [hf X hx,Inc,hx,Finset.sum_apply]

theorem spectrum_annihilate_supported {U : Finset α} {k : ℕ} (hU : U.card=2*k)
    (f : Fn α) (hf : ∀ X, X∉verts U k → f X=0) :
    Polynomial.aeval (A U k) (spectrumPoly k) f=0 := by
  conv_lhs => rw [supported_expansion f hf]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro B hB
  rw [map_smul]
  have hcard := (mem_verts.mp hB).2
  have H := annihilate_inc hU (mem_verts.mp hB).1 (show B.card≤k by omega)
  rw [hcard] at H
  rw [spectrumPoly,H,smul_zero]

end
end BalancedBeta
