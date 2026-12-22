module

public import problems.tenenbaum_occupancy_linear_upper.lean.EnergyDefs
public import problems.tenenbaum_occupancy_linear_lower.lean.TiltBits
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators Classical
open Finset ErdosHall
namespace OccupancyLinearUpper
noncomputable section
set_option maxHeartbeats 500000

def coeffWeight {ι:Type*} [Fintype ι] (q:ι→ℝ) (σ:ι→Fin 3) : ℝ :=
  ∏ i, if σ i=1 then 1 else q i/2

def weightedNonzero {ι:Type*} [Fintype ι] (q a:ι→ℝ) (u:ℝ) : ℝ :=
  ∑ σ∈(univ : Finset (ι→Fin 3)).filter (fun σ=>σ≠fun _=>1),
    coeffWeight q σ * tri (u+signedLog a σ)

theorem coeffWeight_nonneg {ι:Type*} [Fintype ι] (q:ι→ℝ) (hq:∀ i,0≤q i) (σ:ι→Fin 3) :
    0≤coeffWeight q σ := by
  unfold coeffWeight
  apply prod_nonneg
  intro i _
  by_cases h:σ i=1
  · simp [h]
  · simpa [h] using div_nonneg (hq i) (by norm_num : (0:ℝ)≤2)

theorem coeffWeight_sum {ι:Type*} [Fintype ι] (q:ι→ℝ) :
    (∑ σ:ι→Fin 3,coeffWeight q σ)=∏ i, (1+q i) := by
  unfold coeffWeight
  have H := Finset.prod_univ_sum (fun _ : ι=>(univ:Finset (Fin 3))) (fun i s=>if s=1 then 1 else q i/2)
  calc
    _ = ∏ i,∑ s:Fin 3,if s=1 then 1 else q i/2 := by simpa using H.symm
    _ = _ := by
      apply prod_congr rfl
      intro i _
      rw [Fin.sum_univ_three]
      norm_num
      ring

theorem coeffWeight_update {ι:Type*} [Fintype ι]
    (q:ι→ℝ) (σ:ι→Fin 3) (p:ι) (hσ:σ p=1) (s:Fin 3) (hs:s≠1) :
    coeffWeight q (Function.update σ p s)=coeffWeight q σ*(q p/2) := by
  unfold coeffWeight
  rw [←prod_erase_mul _ _ (mem_univ p),←prod_erase_mul _ _ (mem_univ p)]
  simp only [Function.update_self,hs,ite_false,hσ,ite_true,mul_one]
  have H : (∏ i∈univ.erase p,if (Function.update σ p s) i=1 then 1 else q i/2)=
      ∏ i∈univ.erase p,if σ i=1 then 1 else q i/2 := by
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [H]

theorem signedLog_update {ι:Type*} [Fintype ι]
    (a:ι→ℝ) (σ:ι→Fin 3) (p:ι) (hσ:σ p=1) (s:Fin 3) :
    signedLog a (Function.update σ p s)=signedLog a σ+((s.val:ℝ)-1)*a p := by
  unfold signedLog
  rw [←sum_erase_add _ _ (mem_univ p),←sum_erase_add _ _ (mem_univ p)]
  simp only [Function.update_self,hσ]
  have H : (∑ i∈univ.erase p,(((Function.update σ p s) i).val-1:ℝ)*a i)=
      ∑ i∈univ.erase p,((σ i).val-1:ℝ)*a i := by
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [H]
  norm_num

theorem designated_sign_sum {ι:Type*} [Fintype ι]
    (q a:ι→ℝ) (u:ℝ) (p:ι) (s:Fin 3) (hs:s≠1) :
    (∑ σ∈(univ:Finset (ι→Fin 3)).filter (fun σ=>σ p=s),
      coeffWeight q σ*tri (u+signedLog a σ)) =
    ∑ σ∈(univ:Finset (ι→Fin 3)).filter (fun σ=>σ p=1),
      coeffWeight q σ*(q p/2)*tri (u+signedLog a σ+((s.val:ℝ)-1)*a p) := by
  symm
  apply Finset.sum_bij (fun σ _=>Function.update σ p s)
  · intro σ hσ
    simp
  · intro σ hσ τ hτ hEq
    have Hσ:σ p=1 := (mem_filter.mp hσ).2
    have Hτ:τ p=1 := (mem_filter.mp hτ).2
    funext j
    by_cases hj:j=p
    · subst j;rw [Hσ,Hτ]
    · have H := congrFun hEq j
      simpa [Function.update_of_ne hj] using H
  · intro τ hτ
    have Hτ:τ p=s := (mem_filter.mp hτ).2
    refine ⟨Function.update τ p 1,by simp,?_⟩
    funext j
    by_cases hj:j=p
    · subst j; simp [Hτ]
    · simp [Function.update_of_ne hj]
  · intro σ hσ
    have Hσ:σ p=1 := (mem_filter.mp hσ).2
    rw [coeffWeight_update q σ p Hσ s hs,signedLog_update a σ p Hσ s]
    simp only [add_assoc]

theorem weightedNonzero_le_designated {ι:Type*} [Fintype ι]
    (q a:ι→ℝ) (u:ℝ) (hq:∀ i,0≤q i) :
    weightedNonzero q a u ≤ ∑ p:ι,∑ σ:ι→Fin 3,
      coeffWeight q σ*(q p/2)*(tri (u+signedLog a σ-a p)+tri (u+signedLog a σ+a p)) := by
  let f : (ι→Fin 3)→ℝ := fun σ=>coeffWeight q σ*tri (u+signedLog a σ)
  have hf : ∀ σ,0≤f σ := fun σ=>mul_nonneg (coeffWeight_nonneg q hq σ) (tri_nonneg _)
  have h1 : weightedNonzero q a u ≤∑ p:ι,∑ σ∈(univ:Finset (ι→Fin 3)).filter (fun σ=>σ p≠1),f σ := by
    unfold weightedNonzero
    change (∑ σ∈univ.filter (fun σ=>σ≠fun _=>1),f σ)≤_
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro σ _
    by_cases h:σ=(fun _=>1)
    · simp [h]
    · have H : ∃ p,σ p≠1 := by
        by_contra! hh
        exact h (funext hh)
      obtain ⟨p,hp⟩:=H
      rw [ite_eq_left h]
      have hnon : ∀ i:ι,i∈univ → 0 ≤ (if σ i≠1 then f σ else 0) := by
        intro i _
        by_cases hi:σ i≠1
        · simpa [hi] using hf σ
        · simp [hi]
      have H := single_le_sum (f:=fun i=>if σ i≠1 then f σ else 0) hnon (mem_univ p)
      simpa [hp] using H
  apply h1.trans
  apply sum_le_sum
  intro p _
  have hs : (univ:Finset (ι→Fin 3)).filter (fun σ=>σ p≠1) =
      (univ.filter (fun σ=>σ p=0)) ∪ (univ.filter (fun σ=>σ p=2)) := by
    ext σ
    simp only [mem_filter,mem_union,mem_univ,true_and]
    have H : σ p=0∨σ p=1∨σ p=2 := by omega
    rcases H with h|h|h <;> simp [h]
  have hd : Disjoint ((univ:Finset (ι→Fin 3)).filter (fun σ=>σ p=0)) (univ.filter (fun σ=>σ p=2)) := by
    apply disjoint_left.mpr
    intro σ h₁ h₂
    have H₁:σ p=0 := (mem_filter.mp h₁).2
    have H₂:σ p=2 := (mem_filter.mp h₂).2
    omega
  rw [hs,sum_union hd]
  dsimp only [f]
  rw [designated_sign_sum q a u p 0 (by decide),designated_sign_sum q a u p 2 (by decide),←sum_add_distrib]
  have hsubset : (∑ σ∈(univ:Finset (ι→Fin 3)).filter (fun σ=>σ p=1),
        (coeffWeight q σ*(q p/2)*tri (u+signedLog a σ-a p)+
          coeffWeight q σ*(q p/2)*tri (u+signedLog a σ+a p)))≤
        ∑ σ:ι→Fin 3,(coeffWeight q σ*(q p/2)*tri (u+signedLog a σ-a p)+
          coeffWeight q σ*(q p/2)*tri (u+signedLog a σ+a p)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun σ _ _=>by
      exact add_nonneg
        (mul_nonneg (mul_nonneg (coeffWeight_nonneg q hq σ) (div_nonneg (hq p) (by norm_num))) (tri_nonneg _))
        (mul_nonneg (mul_nonneg (coeffWeight_nonneg q hq σ) (div_nonneg (hq p) (by norm_num))) (tri_nonneg _)))
  have he : ∀ σ:ι→Fin 3,
      coeffWeight q σ*(q p/2)*tri (u+signedLog a σ+(((0:Fin 3).val:ℝ)-1)*a p)+
      coeffWeight q σ*(q p/2)*tri (u+signedLog a σ+(((2:Fin 3).val:ℝ)-1)*a p) =
      coeffWeight q σ*(q p/2)*tri (u+signedLog a σ-a p)+
      coeffWeight q σ*(q p/2)*tri (u+signedLog a σ+a p) := by
    intro σ
    norm_num [sub_eq_add_neg]
  simp_rw [he]
  apply hsubset.trans
  apply le_of_eq
  apply sum_congr rfl
  intro σ _
  ring

/-- Uniform short-interval weighted prime mass gives a conditional
energy increment bound, independent of the old signed sum. -/
theorem weightedNonzero_bound {ι:Type*} [Fintype ι]
    (q a:ι→ℝ) (u C:ℝ) (hq:∀ i,0≤q i)
    (hshort:∀ v:ℝ, (∑ p:ι,q p*tri (v-a p))≤C) :
    weightedNonzero q a u≤C*∏ i,(1+q i) := by
  apply (weightedNonzero_le_designated q a u hq).trans
  rw [sum_comm,←coeffWeight_sum,Finset.mul_sum]
  apply sum_le_sum
  intro σ _
  simp_rw [mul_assoc]
  rw [←mul_sum,mul_comm C]
  apply mul_le_mul_of_nonneg_left _ (coeffWeight_nonneg q hq σ)
  have ht (v:ℝ) : ∀ p:ι,tri (v+a p)=tri (-v-a p) := by
    intro p
    have H : -v-a p=-(v+a p):=by ring
    rw [H]
    unfold tri
    rw [abs_neg]
  simp_rw [ht (u+signedLog a σ)]
  have H₁:=hshort (u+signedLog a σ)
  have H₂:=hshort (-(u+signedLog a σ))
  have he : (∑ p:ι,(q p/2)*(tri (u+signedLog a σ-a p)+tri (-(u+signedLog a σ)-a p))) =
      ((∑ p:ι,q p*tri (u+signedLog a σ-a p))+
        (∑ p:ι,q p*tri (-(u+signedLog a σ)-a p)))/2 := by
    rw [←sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro p _
    ring
  rw [he]
  linarith

#print axioms weightedNonzero_bound
end
end OccupancyLinearUpper

