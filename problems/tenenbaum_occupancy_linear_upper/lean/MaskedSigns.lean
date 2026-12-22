module

public import problems.tenenbaum_occupancy_linear_upper.lean.WeightedSigns
public import problems.tenenbaum_occupancy_linear_lower.lean.TiltBits
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators Classical
open Finset ErdosHall Occupancy
namespace OccupancyLinearUpper
noncomputable section
set_option maxHeartbeats 500000

def maskProb {ι:Type*} (A:Finset ι) (i:ι) : ℝ := if i∈A then 1 else 0

def maskRestrict {ι:Type*} (A:Finset ι) (σ:ι→Fin 3) : A→Fin 3 := fun i=>σ i.val

def zeroOutside {ι:Type*} (A:Finset ι) (σ:ι→Fin 3) : Prop :=
  ∀ i∉A,σ i=1

theorem coeffWeight_zero_outside {ι:Type*} [Fintype ι] (A:Finset ι) (σ:ι→Fin 3)
    (h:¬zeroOutside A σ) : coeffWeight (maskProb A) σ=0 := by
  unfold zeroOutside at h
  push Not at h
  obtain ⟨i,hi,hσ⟩:=h
  unfold coeffWeight
  exact prod_eq_zero (mem_univ i) (by simp [maskProb,hi,hσ])

theorem coeffWeight_restrict {ι:Type*} [Fintype ι] (A:Finset ι) (σ:ι→Fin 3)
    (h:zeroOutside A σ) :
    coeffWeight (maskProb A) σ=signWeight (maskRestrict A σ) := by
  unfold coeffWeight signWeight maskRestrict
  rw [←prod_subset (subset_univ A) (fun i _ hi=>by rw [h i hi,ite_eq_left rfl])]
  calc
    _ = ∏ i∈A,if σ i=1 then 1 else (1/2:ℝ) := by
      apply prod_congr rfl
      intro i hi
      simp [maskProb,hi]
    _ = _ := by
      rw [←Finset.prod_attach A (fun i=>if σ i=1 then 1 else (1/2:ℝ)),attach_eq_univ]

theorem signedLog_restrict {ι:Type*} [Fintype ι] (A:Finset ι) (a:ι→ℝ) (σ:ι→Fin 3)
    (h:zeroOutside A σ) :
    signedLog a σ=signedLog (fun i:A=>a i.val) (maskRestrict A σ) := by
  unfold signedLog maskRestrict
  rw [←sum_subset (subset_univ A) (fun i _ hi=>by rw [h i hi];norm_num)]
  rw [←Finset.sum_attach A (fun i=>((σ i).val-1:ℝ)*a i),attach_eq_univ]

theorem masked_corr {ι:Type*} [Fintype ι] (A:Finset ι) (a:ι→ℝ) (u:ℝ) :
    (∑ σ:ι→Fin 3,coeffWeight (maskProb A) σ*tri (u+signedLog a σ)) =
      signedCorr (fun i:A=>a i.val) u := by
  let S:Finset (ι→Fin 3) := univ.filter (zeroOutside A)
  have he : (∑ σ:ι→Fin 3,coeffWeight (maskProb A) σ*tri (u+signedLog a σ)) =
      ∑ σ∈S,coeffWeight (maskProb A) σ*tri (u+signedLog a σ) := by
    symm
    apply sum_subset (subset_univ S)
    intro σ _ hσ
    rw [coeffWeight_zero_outside A σ (fun H=>hσ (mem_filter.mpr ⟨mem_univ _,H⟩)),zero_mul]
  rw [he]
  unfold signedCorr
  apply sum_bij (fun σ _=>maskRestrict A σ)
  · intro σ hσ
    exact mem_univ _
  · intro σ hσ τ hτ hEq
    funext i
    by_cases hi:i∈A
    · exact congrFun hEq ⟨i,hi⟩
    · exact ((mem_filter.mp hσ).2 i hi).trans ((mem_filter.mp hτ).2 i hi).symm
  · intro σ hσ
    let τ : ι→Fin 3 := fun i=>if hi:i∈A then σ ⟨i,hi⟩ else 1
    have H : zeroOutside A τ := by intro i hi; simp [τ,hi]
    refine ⟨τ,mem_filter.mpr ⟨mem_univ _,H⟩,?_⟩
    funext i
    simp [maskRestrict,τ,i.property]
  · intro σ hσ
    rw [coeffWeight_restrict A σ (mem_filter.mp hσ).2,signedLog_restrict A a σ (mem_filter.mp hσ).2]

theorem weightedNonzero_add_neutral {ι:Type*} [Fintype ι] (q a:ι→ℝ) (u:ℝ) :
    weightedNonzero q a u+tri u=∑ σ:ι→Fin 3,coeffWeight q σ*tri (u+signedLog a σ) := by
  let z:ι→Fin 3 := fun _=>1
  have he : (univ:Finset (ι→Fin 3)).filter (fun σ=>σ≠fun _=>1)=univ.erase z := by
    ext σ; simp [z]
  unfold weightedNonzero
  rw [he]
  conv_rhs => rw [←sum_erase_add _ (fun σ=>coeffWeight q σ*tri (u+signedLog a σ)) (mem_univ z)]
  simp [z,coeffWeight,signedLog]

theorem masked_nonzero {ι:Type*} [Fintype ι] (A:Finset ι) (a:ι→ℝ) (u:ℝ) :
    weightedNonzero (maskProb A) a u=signedCorr (fun i:A=>a i.val) u-tri u := by
  have H:=weightedNonzero_add_neutral (maskProb A) a u
  rw [masked_corr A a u] at H
  linarith

def localMask {ι:Type*} [Fintype ι] (X:ι→Type*) (Y:∀i,Finset (X i))
    [∀i,DecidableEq (X i)] (ω:∀ i,X i) : Finset ι :=
  univ.filter (fun i=>ω i∈Y i)

theorem expected_coeffWeight {ι:Type*} [Fintype ι] (X:ι→Type*)
    [∀i,Fintype (X i)] [∀i,DecidableEq (X i)] [∀i,Nonempty (X i)]
    (Y:∀i,Finset (X i)) (σ:ι→Fin 3) :
    expect (fun ω:∀i,X i=>coeffWeight (maskProb (localMask X Y ω)) σ) =
      coeffWeight (fun i=>eventProb (Y i)) σ := by
  let f : ∀ i,X i→ℝ := fun i x=>if σ i=1 then 1 else (if x∈Y i then 1 else 0)/2
  have he : (fun ω:∀i,X i=>coeffWeight (maskProb (localMask X Y ω)) σ) =
      fun ω=>∏ i,f i (ω i) := by
    funext ω
    unfold coeffWeight
    apply prod_congr rfl
    intro i _
    simp [f,maskProb,localMask]
  rw [he,Occupancy.expect_product]
  unfold coeffWeight
  apply prod_congr rfl
  intro i _
  by_cases hi:σ i=1
  · simp [f,hi,ErdosHall.expect_const]
  · have H : f i=fun x=>(1/2:ℝ)*ind (Y i) x := by
      funext x
      by_cases hx:x∈Y i <;> simp [f,hi,ind,hx]
    rw [H,ErdosHall.expect_mul,ErdosHall.expect_ind]
    simp [hi]
    ring

theorem expected_weightedNonzero {ι:Type*} [Fintype ι] (X:ι→Type*)
    [∀i,Fintype (X i)] [∀i,DecidableEq (X i)] [∀i,Nonempty (X i)]
    (Y:∀i,Finset (X i)) (a:ι→ℝ) (u:ℝ) :
    expect (fun ω:∀i,X i=>weightedNonzero (maskProb (localMask X Y ω)) a u) =
      weightedNonzero (fun i=>eventProb (Y i)) a u := by
  unfold weightedNonzero
  simp_rw [sum_filter]
  rw [ErdosHall.expect_sum]
  apply sum_congr rfl
  intro σ _
  by_cases hi:σ≠fun _=>1
  · simp only [ite_eq_left hi]
    have he : (fun ω:∀i,X i=>coeffWeight (maskProb (localMask X Y ω)) σ*tri (u+signedLog a σ)) =
        fun ω=>tri (u+signedLog a σ)*coeffWeight (maskProb (localMask X Y ω)) σ := by funext ω;ring
    rw [he,ErdosHall.expect_mul,expected_coeffWeight]
    ring
  · simp [hi,ErdosHall.expect_const]

theorem expected_masked_nonzero_bound {ι:Type*} [Fintype ι] (X:ι→Type*)
    [∀i,Fintype (X i)] [∀i,DecidableEq (X i)] [∀i,Nonempty (X i)]
    (Y:∀i,Finset (X i)) (a:ι→ℝ) (u C:ℝ)
    (hshort:∀ v:ℝ,(∑ i,eventProb (Y i)*tri (v-a i))≤C) :
    expect (fun ω:∀i,X i=>weightedNonzero (maskProb (localMask X Y ω)) a u)≤
      C*∏ i,(1+eventProb (Y i)) := by
  rw [expected_weightedNonzero]
  exact weightedNonzero_bound _ _ _ _ (fun i=>eventProb_nonneg _) hshort

#print axioms masked_nonzero
#print axioms expected_masked_nonzero_bound
end
end OccupancyLinearUpper

