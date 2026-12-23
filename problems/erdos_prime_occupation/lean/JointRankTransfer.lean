module

public import problems.erdos_prime_occupation.lean.JointGapTransfer

@[expose] public section
namespace PrimeOccupation
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy ErdosPrimeTargets
open scoped BigOperators Topology ENNReal Classical
noncomputable section

theorem windowMass_relative (hM:MertensRecipQuant) (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ,∀ N k:ℕ,k≤N→K≤k→|windowMass (modelPrimes N) k-1|≤ε := by
  obtain ⟨C,D,hD,hM⟩:=hM
  obtain ⟨K,hK⟩:=exists_nat_gt ((2*D+1)/ε)
  refine ⟨K,?_⟩
  intro N k hk hkn
  have H := windowMass_approx C D hD hM N k hk
  have h1 : 1≤Real.exp (k:ℝ) := Real.one_le_exp (by positivity)
  have h2 : (k:ℝ)+1≤Real.exp (k:ℝ) := Real.add_one_le_exp _
  have h3 : (k:ℝ)+1≤(Real.exp (k:ℝ))^2 := by nlinarith
  have h4 : 0<(k:ℝ)+1:=by positivity
  have h5 : 2*D+1≤ε*((k:ℝ)+1) := by
    have H' := (div_lt_iff₀ hε).mp hK
    have H'' : (K:ℝ)≤k:=by exact_mod_cast hkn
    nlinarith [mul_le_mul_of_nonneg_left H'' hε.le]
  calc
    _ ≤ 2*D/(Real.exp (k:ℝ))^2+Real.exp (-(k:ℝ)) := H
    _ ≤ 2*D/((k:ℝ)+1)+1/((k:ℝ)+1) := by
      rw [Real.exp_neg,←one_div]
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) h4 h3)
        (one_div_le_one_div_of_le h4 h2)
    _ = (2*D+1)/((k:ℝ)+1) := by ring
    _ ≤ ε := (div_le_iff₀ h4).mpr h5

theorem windowMass_bounded (hM:MertensRecipQuant) :
    ∃ C>0,∀ N k:ℕ,k≤N→windowMass (modelPrimes N) k≤C := by
  obtain ⟨C,D,hD,hM⟩:=hM
  refine ⟨2*D+2,by linarith,?_⟩
  intro N k hk
  have H := windowMass_approx C D hD hM N k hk
  have h1 : 1≤Real.exp (k:ℝ) := Real.one_le_exp (by positivity)
  have h2 : 1≤(Real.exp (k:ℝ))^2 := by nlinarith
  have h3 : 2*D/(Real.exp (k:ℝ))^2≤2*D := by
    simpa using div_le_div_of_nonneg_left (show 0≤2*D by positivity) (show (0:ℝ)<1 by norm_num) h2
  have h4 : Real.exp (-(k:ℝ))≤1 := by rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)
  linarith [(abs_le.mp H).2]

theorem finiteProd_relative (r:ℕ) (b ε:ℝ) (hε:0<ε) :
    ∃ δ>0,∀ a:Fin r→ℝ,(∀i,|a i-b|≤δ)→|∏ i,a i-b^r|≤ε := by
  let f : (Fin r→ℝ)→ℝ := fun a=>∏i,a i
  have hcont : Continuous f := continuous_finsetProd _ (fun i _=>continuous_apply i)
  obtain ⟨δ,hδ,h⟩:=Metric.continuousAt_iff.mp (hcont.continuousAt (x:=fun _:Fin r=>b)) ε hε
  refine ⟨δ/2,by positivity,?_⟩
  intro a ha
  have hd : dist a (fun _:Fin r=>b)<δ := (dist_pi_lt_iff hδ).mpr
    (fun i=>by rw [Real.dist_eq];exact (ha i).trans_lt (by linarith))
  have H := h hd
  rw [Real.dist_eq] at H
  simpa [f] using H.le

def rankTupleWeight {r:ℕ} (k:Fin r→ℕ) : ℝ := ∏i,gapWeight (gapSize k i)

def rankJoint {r:ℕ} (N:ℕ) (k:Fin r→ℕ) : ℝ := eventProb (windowHitEvent (modelPrimes N) k)

def rankNormalized {r:ℕ} (N:ℕ) (k:Fin r→ℕ) : ℝ := rankJoint N k / rankTupleWeight k

theorem rankTupleWeight_pos {r:ℕ} {k:Fin r→ℕ} (hk:StrictMono k) (hkpos:∀ i,0<k i) :
    0<rankTupleWeight k := prod_pos (fun i _=>gapWeight_pos' (gapSize_pos hk hkpos i))

theorem rankJoint_nonneg {r:ℕ} (N:ℕ) (k:Fin r→ℕ) : 0≤rankJoint N k := eventProb_nonneg _

theorem rankNormalized_eq {r:ℕ} (N:ℕ) (k:Fin r→ℕ)
    (hk:StrictMono k) (hkpos:∀i,0<k i) :
    rankNormalized N k =
      ∑ q∈admissibleTuples (modelPrimes N) k,
        (∏i,1/((q i).val:ℝ))*(∏i,localRatio N q k i) := by
  unfold rankNormalized rankJoint rankTupleWeight
  rw [windowHitEvent_prob _ (fun _ hp=>(mem_modelPrimes.mp hp).1) k hk hkpos,sum_div]
  apply sum_congr rfl
  intro q hq
  rw [←prod_div_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold localRatio jointLocal
  ring

theorem rankNormalized_bounded (hM:MertensRecipQuant) (hL:AuldNeammaneeLocal) (r:ℕ) :
    ∃ C>0,∀ N:ℕ,∀ k:Fin r→ℕ,StrictMono k→(∀i,0<k i)→(∀i,k i≤N)→
      rankNormalized N k≤C := by
  obtain ⟨C,hC,hCB⟩:=localRatio_bounded hM hL
  obtain ⟨D,hD,hDB⟩:=windowMass_bounded hM
  refine ⟨C^r*D^r,by positivity,?_⟩
  intro N k hk hkpos hkN
  rw [rankNormalized_eq N k hk hkpos]
  calc
    _ ≤ ∑q∈admissibleTuples (modelPrimes N) k,
        (∏i,1/((q i).val:ℝ))*C^r := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _=>by positivity))
      calc
        _ ≤ ∏ _i:Fin r,C := Finset.prod_le_prod₀ (fun i _=>localRatio_nonneg N q k i) (fun i _=>hCB N r q k hk hkpos hq i)
        _ = C^r := by simp
    _ = (∏i,windowMass (modelPrimes N) (k i))*C^r := by rw [←sum_mul,sum_admissible_weights]
    _ ≤ C^r*D^r := by
      rw [mul_comm (C^r) (D^r)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∏ _i:Fin r,D := Finset.prod_le_prod₀ (fun i _=>windowMass_nonneg _ _) (fun i _=>hDB N (k i) (hkN i))
        _ = D^r := by simp

theorem rankJoint_domination (hM:MertensRecipQuant) (hL:AuldNeammaneeLocal) (r:ℕ) :
    ∃ C>0,∀ N:ℕ,∀ k:Fin r→ℕ,StrictMono k→(∀i,0<k i)→(∀i,k i≤N)→
      0≤rankJoint N k ∧ rankJoint N k≤C*rankTupleWeight k := by
  obtain ⟨C,hC,hCB⟩:=rankNormalized_bounded hM hL r
  refine ⟨C,hC,?_⟩
  intro N k hk hkpos hkN
  exact ⟨rankJoint_nonneg _ _,(div_le_iff₀ (rankTupleWeight_pos hk hkpos)).mp (hCB N k hk hkpos hkN)⟩

theorem rankNormalized_relative (hM:MertensRecipQuant) (hL:AuldNeammaneeLocal)
    (r:ℕ) (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ,∀ N:ℕ,∀ k:Fin r→ℕ,StrictMono k→(∀i,0<k i)→(∀i,k i≤N)→
      (∀i,K≤gapSize k i)→|rankNormalized N k-(1/Real.sqrt 2)^r|≤ε := by
  obtain ⟨D,hD,hDB⟩:=windowMass_bounded hM
  let lam:ℝ:=1/Real.sqrt 2
  have hlam:0<lam:=by positivity
  let δ:=ε/(D^r+lam^r+1)
  have hδ:0<δ:=by positivity
  obtain ⟨η,hη,hprod⟩:=finiteProd_relative r lam δ hδ
  obtain ⟨K1,hK1⟩:=localRatio_relative hM hL η hη
  obtain ⟨η',hη',hprod'⟩:=finiteProd_relative r 1 δ hδ
  obtain ⟨K2,hK2⟩:=windowMass_relative hM η' hη'
  refine ⟨max K1 K2,?_⟩
  intro N k hk hkpos hkN hkg
  let A (q:Fin r→modelPrimes N):ℝ := ∏i,1/((q i).val:ℝ)
  let B (q:Fin r→modelPrimes N):ℝ := ∏i,localRatio N q k i
  let T:=admissibleTuples (modelPrimes N) k
  let W:=∑q∈T,A q
  have hA (q:Fin r→modelPrimes N):0≤A q:=prod_nonneg (fun _ _=>by positivity)
  have hWW : W = ∏i,windowMass (modelPrimes N) (k i) := sum_admissible_weights _ _
  have hWb : W≤D^r := by
    rw [hWW]
    calc
      _ ≤ ∏_i:Fin r,D := Finset.prod_le_prod₀ (fun i _=>windowMass_nonneg _ _) (fun i _=>hDB N (k i) (hkN i))
      _ = D^r := by simp
  have hW : |W-1|≤δ := by
    rw [hWW]
    have H := hprod' (fun i=>windowMass (modelPrimes N) (k i))
      (fun i=>hK2 N (k i) (hkN i)
        ((le_max_right _ _).trans ((hkg i).trans (Nat.sub_le _ _))))
    simpa using H
  have hB (q:Fin r→modelPrimes N) (hq:q∈T) : |B q-lam^r|≤δ := by
    exact hprod (fun i=>localRatio N q k i)
      (fun i=>hK1 N r q k hk hkpos hq i ((le_max_left _ _).trans (hkg i)))
  have hEq : rankNormalized N k = ∑q∈T,A q*B q := rankNormalized_eq _ _ hk hkpos
  have hErr : |rankNormalized N k-lam^r*W|≤δ*D^r := by
    rw [hEq,show lam^r*W=∑q∈T,A q*lam^r from by unfold W; rw [←sum_mul,mul_comm],←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑q∈T,A q*δ := by
        apply sum_le_sum
        intro q hq
        rw [←mul_sub,abs_mul,abs_of_nonneg (hA q)]
        exact mul_le_mul_of_nonneg_left (hB q hq) (hA q)
      _ = W*δ := by unfold W; rw [sum_mul]
      _ ≤ δ*D^r := by rw [mul_comm δ];exact mul_le_mul_of_nonneg_right hWb hδ.le
  change |rankNormalized N k-lam^r|≤ε
  calc
    _ = |(rankNormalized N k-lam^r*W)+lam^r*(W-1)| := by ring_nf
    _ ≤ |rankNormalized N k-lam^r*W|+|lam^r*(W-1)| := abs_add_le _ _
    _ ≤ δ*D^r+lam^r*δ := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤lam^r)]
      exact add_le_add hErr (mul_le_mul_of_nonneg_left hW (by positivity))
    _ ≤ ε := by
      have hd : δ*(D^r+lam^r+1)=ε := by unfold δ; field_simp
      nlinarith [hδ.le]

theorem rankJoint_relative (hM:MertensRecipQuant) (hL:AuldNeammaneeLocal)
    (r:ℕ) (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ,∀ N:ℕ,∀ k:Fin r→ℕ,StrictMono k→(∀i,0<k i)→(∀i,k i≤N)→
      (∀i,K≤gapSize k i)→
      |rankJoint N k-(1/Real.sqrt 2)^r*rankTupleWeight k|≤ε*rankTupleWeight k := by
  obtain ⟨K,hK⟩:=rankNormalized_relative hM hL r ε hε
  refine ⟨K,?_⟩
  intro N k hk hkpos hkN hkg
  have hW := rankTupleWeight_pos hk hkpos
  have H := hK N k hk hkpos hkN hkg
  unfold rankNormalized at H
  have he : rankJoint N k / rankTupleWeight k-(1/Real.sqrt 2)^r =
      (rankJoint N k-(1/Real.sqrt 2)^r*rankTupleWeight k)/rankTupleWeight k := by
    field_simp [hW.ne']
  rw [he,abs_div,abs_of_pos hW] at H
  exact (div_le_iff₀ hW).mp H

#print axioms rankNormalized_relative
#print axioms rankJoint_relative
#print axioms windowMass_relative
#print axioms finiteProd_relative
#print axioms rankJoint_domination
end
end PrimeOccupation
