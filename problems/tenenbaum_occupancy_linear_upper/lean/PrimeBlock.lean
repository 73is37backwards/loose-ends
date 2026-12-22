module

public import problems.tenenbaum_occupancy_linear_upper.lean.EnergyDefs
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerMeans
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshEstimates
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators Classical
open Finset Occupancy
namespace OccupancyLinearUpper
noncomputable section
set_option maxHeartbeats 500000

def upperBlock (j:ℕ) : Finset ℕ := lowerPrimes (j+1)\lowerPrimes j

theorem mem_upperBlock {j p:ℕ} :
    p∈upperBlock j ↔ p.Prime ∧ Real.exp (j:ℝ)<Real.log p ∧ Real.log p≤Real.exp (j+1:ℝ) := by
  unfold upperBlock lowerPrimes
  simp only [mem_sdiff,mem_logPrimes,Nat.cast_add,Nat.cast_one]
  constructor
  · rintro ⟨⟨hp,hp'⟩,h⟩
    exact ⟨hp,lt_of_not_ge (fun hh=>h ⟨hp,hh⟩),hp'⟩
  · rintro ⟨hp,hp',hp''⟩
    exact ⟨⟨hp,hp''⟩,fun h=>not_lt_of_ge h.2 hp'⟩

theorem block_reciprocal_sum (hM:MertensRecipQuant) :
    ∃ C:ℝ,0<C ∧ ∀ j:ℕ,
      (∑ p:↑(upperBlock j),(1:ℝ)/p.val)≤C := by
  obtain ⟨B,K,hK,hM⟩:=hM
  refine ⟨1+2*K,by linarith,?_⟩
  intro j
  let t:=Real.exp (j:ℝ)
  let v:=Real.exp (j+1:ℝ)
  have ht1:1≤t := Real.one_le_exp_iff.mpr (by positivity)
  have htv:t≤v := Real.exp_le_exp.mpr (by linarith)
  have htlog : Real.log 2≤t := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by linarith)
  have H := recip_interval_error_quant B K t v hK (Real.exp_pos _) htv (hM _ htlog) (hM _ (htlog.trans htv))
  have he : Real.log v-Real.log t=1 := by dsimp [t,v];rw [Real.log_exp,Real.log_exp];ring
  have hsum : (∑ p:↑(upperBlock j),(1:ℝ)/p.val)=primeRecipLog v-primeRecipLog t := by
    rw [primeRecipLog_sub t v htv,←Finset.attach_eq_univ,
      Finset.sum_attach (upperBlock j) (fun p:ℕ=>(1:ℝ)/p)]
    congr 1
    ext p
    rw [mem_upperBlock]
    simp only [Finset.mem_filter,mem_logPrimes]
    change p.Prime ∧ t<Real.log p ∧ Real.log p≤v ↔ _
    tauto
  rw [hsum]
  rw [he] at H
  have hfrac : 2*K/t^2≤2*K := by
    apply (div_le_iff₀ (by positivity)).2
    have H':1≤t^2 := by nlinarith
    nlinarith
  linarith [(abs_le.mp H).2]

theorem block_short_reciprocal (hM:MertensRecipQuant) :
    ∃ C:ℝ,0<C ∧ ∀ j:ℕ,∀ u:ℝ,
      (∑ p:↑(upperBlock j),(1/(p.val:ℝ))*tri (u-Real.logb 2 p.val))≤C/Real.exp j := by
  obtain ⟨B,K,hK,hM⟩:=hM
  have hlog0 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*Real.log 2+2*K,by linarith,?_⟩
  intro j u
  let t:=Real.exp (j:ℝ)
  let v:=Real.exp (j+1:ℝ)
  let L:=max t ((u-1)*Real.log 2)
  let U:=min v ((u+1)*Real.log 2)
  let S : Finset ↑(upperBlock j) := univ.filter (fun p=>|u-Real.logb 2 p.val|<1)
  have ht1:1≤t:=Real.one_le_exp_iff.mpr (by positivity)
  have ht0:0<t:=Real.exp_pos _
  have htL:t≤L:=le_max_left _ _
  have hL0:0<L:=ht0.trans_le htL
  have hsum : (∑ p:↑(upperBlock j),(1/(p.val:ℝ))*tri (u-Real.logb 2 p.val))
      ≤∑ p∈S,(1:ℝ)/p.val := by
    rw [sum_filter]
    apply sum_le_sum
    intro p _
    by_cases h:|u-Real.logb 2 p.val|<1
    · simp [h]
      have hh:=tri_le_one (u-Real.logb 2 p.val)
      exact mul_le_of_le_one_right (by positivity) hh
    · have h' : 1≤|u-Real.logb 2 p.val|:=le_of_not_gt h
      rw [tri_zero_of_one_le_abs _ h']
      simp [h]
  apply hsum.trans
  have hbounds : ∀ p∈S,L<Real.log p.val ∧ Real.log p.val≤U := by
    intro p hp
    have h := abs_lt.mp (mem_filter.mp hp).2
    have H := mem_upperBlock.mp p.property
    unfold Real.logb at h
    have h1 := (lt_div_iff₀ hlog0).mp (show u-1<Real.log (p.val:ℝ)/Real.log 2 by linarith)
    have h2 := (div_lt_iff₀ hlog0).mp (show Real.log (p.val:ℝ)/Real.log 2<u+1 by linarith)
    exact ⟨max_lt H.2.1 h1,le_min H.2.2 h2.le⟩
  by_cases hLU:L≤U
  · have hsub : S.image Subtype.val⊆(logPrimes U).filter (fun p:ℕ=>L<Real.log p) := by
      intro p hp
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
      exact mem_filter.mpr ⟨mem_logPrimes.mpr ⟨(mem_upperBlock.mp q.property).1,(hbounds q hq).2⟩,(hbounds q hq).1⟩
    have Hsum : (∑ p∈S,(1:ℝ)/p.val)≤primeRecipLog U-primeRecipLog L := by
      rw [primeRecipLog_sub L U hLU]
      rw [←sum_image (s:=S) (f:=fun p:ℕ=>(1:ℝ)/p) (g:=Subtype.val) (by intro a _ b _ he;exact Subtype.ext he)]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
    have hLlog : Real.log 2≤L := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by linarith)
    have H := recip_interval_error_quant B K L U hK hL0 hLU (hM _ hLlog) (hM _ (hLlog.trans hLU))
    have hlen : U-L≤2*Real.log 2 := by
      have h₁:=le_min_iff.mp (show U≤min v ((u+1)*Real.log 2) from le_rfl)
      have h₂: (u-1)*Real.log 2≤L := le_max_right _ _
      nlinarith [h₁.2,h₂]
    have hlog : Real.log U-Real.log L≤2*Real.log 2/t := by
      rw [←Real.log_div (ne_of_gt (hL0.trans_le hLU)) hL0.ne']
      have H' := Real.log_le_sub_one_of_pos (div_pos (hL0.trans_le hLU) hL0)
      apply H'.trans
      rw [show U/L-1=(U-L)/L by field_simp [hL0.ne']]
      
      exact (div_le_div_of_nonneg_right hlen hL0.le).trans (div_le_div_of_nonneg_left (by positivity) ht0 htL)
    have hfrac : 2*K/L^2≤2*K/t := by
      apply div_le_div_of_nonneg_left (by positivity) ht0
      nlinarith
    exact Hsum.trans (by rw [add_div];linarith [(abs_le.mp H).2,hlog,hfrac])
  · have hS : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hLU ((hbounds p hp).1.le.trans (hbounds p hp).2)
    rw [hS,sum_empty]
    positivity

theorem block_weight_bounds (hM:MertensRecipQuant) :
    ∃ C:ℝ,0<C ∧ ∀ j:ℕ,∀ q:↑(upperBlock j)→ℝ,
      (∀ i,0≤q i) → (∀ i,q i≤2/(i.val:ℝ)) →
      (∀ u:ℝ,(∑ i,q i*tri (u-Real.logb 2 i.val))≤C/Real.exp j) ∧
        ∏ i,(1+q i)≤C := by
  obtain ⟨C1,hC1,hshort⟩:=block_short_reciprocal hM
  obtain ⟨C2,hC2,htotal⟩:=block_reciprocal_sum hM
  let C:=max (2*C1) (Real.exp (2*C2))
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro j q hq0 hq
  have H₁ : ∀ u:ℝ,(∑ i,q i*tri (u-Real.logb 2 i.val))≤2*C1/Real.exp j := by
    intro u
    calc
      _ ≤ ∑ i,(2/(i.val:ℝ))*tri (u-Real.logb 2 i.val) := sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hq i) (tri_nonneg _))
      _ = 2*(∑ i:↑(upperBlock j), (1/(i.val:ℝ))*tri (u-Real.logb 2 i.val)) := by rw [mul_sum];apply sum_congr rfl;intro i _;ring
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hshort j u) (by norm_num)
  have H₂ : ∑ i,q i≤2*C2 := by
    calc
      _ ≤ ∑ i:↑(upperBlock j),2/(i.val:ℝ) := sum_le_sum (fun i _=>hq i)
      _ = 2*(∑ i:↑(upperBlock j),1/(i.val:ℝ)) := by rw [mul_sum];apply sum_congr rfl;intro i _;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (htotal j) (by norm_num)
  refine ⟨fun u=>(H₁ u).trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),?_⟩
  apply le_trans _ (le_max_right _ _)
  calc
    _ ≤ ∏ i,Real.exp (q i) := prod_le_prod₀ (fun i _=>by linarith [hq0 i]) (fun i _=>by simpa [add_comm] using Real.add_one_le_exp (q i))
    _ = Real.exp (∑ i,q i) := by rw [Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr H₂

#print axioms block_short_reciprocal
#print axioms block_weight_bounds
end
end OccupancyLinearUpper

