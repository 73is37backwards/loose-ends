module
public import problems.tenenbaum_occupancy_linear_upper.lean.Pulse
public import problems.tenenbaum_occupancy_linear_upper.lean.SignedTransport
public import problems.tenenbaum_occupancy_linear_upper.lean.SignedPairs

@[expose] public section
open Finset
open scoped BigOperators
namespace OccupancyLinearUpper
noncomputable section

theorem signedCorr_le_zeroShift {ι:Type*} [Fintype ι] [DecidableEq ι] (a:ι→ℝ) (u:ℝ) :
    signedCorr a u≤signedCorr a 0 := by
  rw [signedCorr_eq_corr,signedCorr_eq_corr]
  exact corr_le_energy (bitCenter a) u

theorem weight_sum {ι:Type*} [Fintype ι] [DecidableEq ι] :
    ∑ σ:ι→Fin 3,signWeight σ=(2:ℝ)^Fintype.card ι := by
  unfold signWeight
  rw [←Fintype.prod_sum (fun (_i:ι) (j:Fin 3)=>if j=1 then 1 else (1/2:ℝ))]
  have H : (∑ j:Fin 3,if j=1 then 1 else (1/2:ℝ))=2 := by
    norm_num [Fin.sum_univ_succ]
  simp only [H,Finset.prod_const,Finset.card_univ]

theorem neutral_weight {ι:Type*} [Fintype ι] :
    signWeight (fun _i:ι=>1)=1 := by simp [signWeight]

theorem neutral_log {ι:Type*} [Fintype ι] (a:ι→ℝ) :
    signedLog a (fun _i:ι=>1)=0 := by simp [signedLog]

theorem squareEnergy_nonneg (P:Finset ℕ) : 0≤squareEnergy P := signedCorr_nonneg _ _

theorem squareEnergy_union_bounds (P Q:Finset ℕ) (h:Disjoint P Q) :
    squareEnergy P≤squareEnergy (P∪Q) ∧ squareEnergy (P∪Q)≤(2:ℝ)^Q.card * squareEnergy P := by
  rw [squareEnergy_union P Q h]
  constructor
  · have H := Finset.single_le_sum (f:=fun σ:↑Q→Fin 3=>signWeight σ*signedCorr (fun p:↑P=>Real.logb 2 p.val) (signedLog (fun p:↑Q=>Real.logb 2 p.val) σ))
      (fun σ _=>mul_nonneg (signWeight_nonneg σ) (signedCorr_nonneg _ _)) (Finset.mem_univ (fun _p:↑Q=>1))
    simpa only [neutral_weight,neutral_log,one_mul,squareEnergy] using H
  · unfold squareEnergy
    calc
      _ ≤ ∑ σ:↑Q→Fin 3, signWeight σ*signedCorr (fun p:↑P=>Real.logb 2 p.val) 0 :=
        Finset.sum_le_sum (fun σ _=>mul_le_mul_of_nonneg_left (signedCorr_le_zeroShift _ _) (signWeight_nonneg σ))
      _ = _ := by rw [←Finset.sum_mul,weight_sum,Fintype.card_coe]

theorem squareEnergy_mono {P Q:Finset ℕ} (h:P⊆Q) : squareEnergy P≤squareEnergy Q := by
  have H:= (squareEnergy_union_bounds P (Q\P) (Finset.disjoint_sdiff)).1
  rwa [Finset.union_sdiff_of_subset h] at H

theorem squareEnergy_empty : squareEnergy ∅=1 := by
  unfold squareEnergy signedCorr
  have E : (Finset.univ:Finset (↑(∅:Finset ℕ)→Fin 3))={fun _=>1} := by
    ext x; simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    funext y
    exact False.elim (Finset.notMem_empty y.val y.property)
  rw [E,Finset.sum_singleton,neutral_log,neutral_weight,one_mul,zero_add]
  norm_num [tri]

theorem squareEnergy_two : squareEnergy {2}=1 := by
  unfold squareEnergy
  let e : (↑({2}:Finset ℕ)) ≃ Unit := Equiv.ofUnique _ _
  rw [←signedCorr_equiv e.symm]
  have H : (fun p:↑({2}:Finset ℕ)=>Real.logb 2 p.val)∘e.symm = fun _=>1 := by
    funext x
    have hh : (e.symm x).val=2 := Finset.mem_singleton.mp (e.symm x).property
    simp [hh]
  rw [H]
  unfold signedCorr
  rw [Fintype.sum_equiv (Equiv.funUnique Unit (Fin 3)) _
    (fun s=> (if s=1 then 1 else (1/2:ℝ))*tri (s.val-1)) (by intro σ; simp [signWeight,signedLog])]
  norm_num [Fin.sum_univ_succ,tri]

end
end OccupancyLinearUpper

