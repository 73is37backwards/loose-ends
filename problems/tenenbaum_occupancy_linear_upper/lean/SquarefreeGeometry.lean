module
public import problems.tenenbaum_occupancy_linear_upper.lean.Pulse
public import problems.tenenbaum_occupancy_linear_upper.lean.SignedPairs

@[expose] public section
open Occupancy Finset
open scoped BigOperators
namespace OccupancyLinearUpper
noncomputable section

def subsetCenters (P:Finset ℕ) : Finset ℝ :=
  P.powerset.image (fun S:Finset ℕ=>∑p∈S,Real.logb 2 p)

theorem bitCenter_image (P:Finset ℕ) :
    Finset.univ.image (bitCenter (fun p:↑P=>Real.logb 2 p.val))=subsetCenters P := by
  ext x
  constructor
  · intro hx
    obtain ⟨σ,_,rfl⟩:=Finset.mem_image.mp hx
    let T:Finset ↑P:=Finset.univ.filter (fun p=>σ p)
    let S:=T.image Subtype.val
    have H : S⊆P := by
      intro p hp
      obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hp
      exact q.property
    apply Finset.mem_image.mpr
    refine ⟨S,Finset.mem_powerset.mpr H,?_⟩
    unfold bitCenter
    rw [←Finset.sum_filter]
    unfold S T
    rw [Finset.sum_image]
    intro a _ b _ hab; exact Subtype.ext hab
  · intro hx
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hx
    have hS' := Finset.mem_powerset.mp hS
    let σ:↑P→Bool:=fun p=>decide (p.val∈S)
    let T:Finset ↑P:=Finset.univ.filter (fun p=>σ p)
    have H:T.image Subtype.val=S := by
      ext p
      simp only [T,σ,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
      constructor
      · rintro ⟨q,hq,rfl⟩;exact hq
      · intro hp;exact ⟨⟨p,hS' hp⟩,hp,rfl⟩
    refine Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,?_⟩
    unfold bitCenter
    rw [←Finset.sum_filter]
    change (∑p∈T,Real.logb 2 p.val)=_
    rw [←H,Finset.sum_image]
    intro a _ b _ hab; exact Subtype.ext hab

theorem subsetCenters_insert (p:ℕ) (P:Finset ℕ) (hp:p∉P) :
    subsetCenters (insert p P)=sumCenters (subsetCenters P) {0,Real.logb 2 p} := by
  unfold subsetCenters sumCenters
  ext x
  constructor
  · intro hx
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hx
    have hS' := Finset.mem_powerset.mp hS
    by_cases h:p∈S
    · have hsub : S.erase p⊆P := by
        intro q hq; obtain ⟨hne,hq'⟩:=Finset.mem_erase.mp hq
        exact (Finset.mem_insert.mp (hS' hq')).resolve_left hne
      refine Finset.mem_image.mpr ⟨(∑q∈S.erase p,Real.logb 2 q,Real.logb 2 p),Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,Finset.mem_powerset.mpr hsub,rfl⟩,by simp⟩,?_⟩
      change (∑q∈S.erase p,Real.logb 2 q)+Real.logb 2 p=∑q∈S,Real.logb 2 q
      have HH := Finset.sum_insert (f:=fun q:ℕ=>Real.logb 2 q) (Finset.notMem_erase p S)
      rw [Finset.insert_erase h] at HH
      rw [HH,add_comm]
    · have hsub : S⊆P := by
        intro q hq
        exact (Finset.mem_insert.mp (hS' hq)).resolve_left (fun H=>h (H▸hq))
      exact Finset.mem_image.mpr ⟨(∑q∈S,Real.logb 2 q,0),Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,Finset.mem_powerset.mpr hsub,rfl⟩,by simp⟩,by simp⟩
  · intro hx
    obtain ⟨⟨u,v⟩,huv,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hu,hv⟩:=Finset.mem_product.mp huv
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hu
    have hS' := Finset.mem_powerset.mp hS
    change v∈({0,Real.logb 2 p}:Finset ℝ) at hv
    change (∑q∈S,Real.logb 2 q)+v ∈ _
    rcases Finset.mem_insert.mp hv with h|h
    · subst v
      exact Finset.mem_image.mpr ⟨S,Finset.mem_powerset.mpr (hS'.trans (Finset.subset_insert _ _)),by simp⟩
    · have hv':v=Real.logb 2 p := Finset.mem_singleton.mp h
      subst v
      refine Finset.mem_image.mpr ⟨insert p S,Finset.mem_powerset.mpr (Finset.insert_subset_insert _ hS'),?_⟩
      rw [Finset.sum_insert (fun h=>hp (hS' h)),add_comm]

theorem subsetCenters_divisors (P:Finset ℕ) (hP:∀p∈P,p.Prime) :
    subsetCenters P = divisorCenters (∏p∈P,p) := by
  induction P using Finset.induction_on with
  | empty => simp [subsetCenters,divisorCenters]
  | insert p P hp ih =>
    rw [subsetCenters_insert p P hp,ih (fun q hq=>hP q (Finset.mem_insert_of_mem hq)),Finset.prod_insert hp]
    rw [mul_comm,divisorCenters_mul]
    have H:=divisorCenters_prime_pow p 1 (hP p (Finset.mem_insert_self _ _))
    rw [pow_one] at H
    rw [H]
    congr 1
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,by omega,by simp⟩
      · exact ⟨1,by omega,by simp⟩
    · rintro ⟨i,hi,rfl⟩
      have hi' : i=0∨i=1 := by omega
      rcases hi' with rfl|rfl <;> simp

theorem product_divisor_count (P:Finset ℕ) (hP:∀p∈P,p.Prime) :
    (∏p∈P,p).divisors.card=2^P.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    have hp' := hP p (Finset.mem_insert_self _ _)
    have hc : p.Coprime (∏q∈P,q) := Nat.Coprime.prod_right (fun q hq=>
      hp'.coprime_iff_not_dvd.mpr (fun h=>hp ((Nat.prime_dvd_prime_iff_eq hp' (hP q (Finset.mem_insert_of_mem hq))).mp h ▸ hq)))
    rw [Finset.prod_insert hp,divisor_count_mul hc,ih (fun q hq=>hP q (Finset.mem_insert_of_mem hq)),
      Finset.card_insert_of_notMem hp,pow_succ]
    simp [Nat.Prime.divisors hp',hp'.ne_one.symm,mul_comm]

theorem squareEnergy_occupancy (P:Finset ℕ) (hP:∀p∈P,p.Prime) :
    1/squareEnergy P ≤ occupancy (∏p∈P,p) := by
  have H:=reciprocal_energy_le_normalized_length (fun p:↑P→Bool=>bitCenter (fun p:↑P=>Real.logb 2 p.val) p)
  unfold squareEnergy
  rw [signedCorr_eq_corr]
  change 1/energy _≤_
  unfold occupancy
  rw [←subsetCenters_divisors P hP,←bitCenter_image,product_divisor_count P hP]
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat] using H

end
end OccupancyLinearUpper

#print axioms OccupancyLinearUpper.squareEnergy_occupancy

