module

public import problems.erdos_prime_occupation.lean.GapAsymptotic

@[expose] public section
namespace ErdosPrimeTargets
open Finset Filter Real Nat
open scoped BigOperators Topology
noncomputable section

def tupleWeight {r:ℕ} (d:Fin r→ℕ) : ℝ := ∏ i,gapWeight (d i)
def smallGaps (r N K:ℕ) : Finset (Fin r→ℕ) :=
  (gapTuples r N).filter (fun d=>∃i,d i<K)
theorem gapWeight_nonneg (d:ℕ) : 0≤gapWeight d := by
  cases d <;> simp [gapWeight,centralWeight_nonneg]
theorem gapWeight_le_one (d:ℕ) : gapWeight d≤1 := by
  cases d with
  | zero=>simp [gapWeight]
  | succ n =>
    rw [gapWeight_succ,centralWeight]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.centralBinom_le_four_pow n)
theorem tupleWeight_nonneg {r} (d:Fin r→ℕ) : 0≤tupleWeight d :=
  prod_nonneg (fun _ _=>gapWeight_nonneg _)

/-- The shifted central weights have an exact cumulative sum. -/
theorem sum_gapWeight (N:ℕ) :
    (∑ d∈range (N+1),gapWeight d)=2*(N:ℝ)*centralWeight N := by
  induction N with
  | zero=>simp [gapWeight]
  | succ n ih =>
    rw [sum_range_succ,ih,gapWeight_succ]
    have H := centralWeight_recurrence n
    push_cast
    linarith

theorem sum_gapWeight_bound :
    ∃ C:ℝ,0<C ∧ ∀ N:ℕ,(∑d∈range (N+1),gapWeight d)≤C*Real.sqrt (N:ℝ) := by
  obtain ⟨c,C,hc,hC,hb⟩:=gapWeight_sqrt_bounds
  refine ⟨2*C,by positivity,?_⟩
  intro N
  rw [sum_gapWeight]
  have H := (hb (N+1) (by omega)).2
  rw [gapWeight_succ,Nat.cast_add,Nat.cast_one] at H
  have hroot : Real.sqrt (N:ℝ)≤Real.sqrt ((N:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
  have he : (N:ℝ)=Real.sqrt (N:ℝ)*Real.sqrt (N:ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  calc
    _ = 2*Real.sqrt (N:ℝ)*(Real.sqrt (N:ℝ)*centralWeight N) := by nth_rw 1 [he]; ring
    _ ≤ 2*Real.sqrt (N:ℝ)*C := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hroot (centralWeight_nonneg N)).trans H) (by positivity)
    _ = _ := by ring

/-- A tuple in a positive-gap simplex is contained in the corresponding box. -/
theorem gapTuples_box {r N:ℕ} {d:Fin r→ℕ} (hd:d∈gapTuples r N) (i:Fin r) : d i≤N :=
  (single_le_sum (fun j (_:j∈(univ:Finset (Fin r)))=>Nat.zero_le (d j)) (mem_univ i)).trans
    (mem_gapTuples.mp hd).2

theorem small_gap_coordinate (r N K:ℕ) (i:Fin r) :
    (∑ d∈(gapTuples r N).filter (fun d=>d i<K),tupleWeight d)≤
      (K:ℝ)*(∑d∈range (N+1),gapWeight d)^(r-1) := by
  let S (j:Fin r) := if j=i then range K else range (N+1)
  have hbox : (gapTuples r N).filter (fun d=>d i<K)⊆Fintype.piFinset S := by
    intro d hd
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases h:j=i
    · subst j
      simp only [S,ite_true,mem_range]
      exact (mem_filter.mp hd).2
    · simp only [S,h,ite_false,mem_range]
      exact Nat.lt_succ_of_le (gapTuples_box (mem_filter.mp hd).1 j)
  apply (sum_le_sum_of_subset_of_nonneg hbox (fun d _ _=>tupleWeight_nonneg d)).trans
  unfold tupleWeight
  rw [←prod_univ_sum]
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
  simp only [S,ite_true]
  have H : (∏j∈(univ:Finset (Fin r))\{i}, ∑d∈if j=i then range K else range (N+1),gapWeight d) =
      (∑d∈range (N+1),gapWeight d)^(r-1) := by
    calc
      _ = ∏j∈(univ:Finset (Fin r))\{i},∑d∈range (N+1),gapWeight d := by
        apply prod_congr rfl
        intro j hj
        have hji:j≠i := by simpa using (mem_sdiff.mp hj).2
        simp [hji]
      _ = _ := by rw [prod_const,card_sdiff_of_subset (subset_univ _),Finset.card_univ,Fintype.card_fin,card_singleton]
  rw [H]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sum_nonneg (fun _ _=>gapWeight_nonneg _)) _)
  calc
    _ ≤ ∑_d∈range K,(1:ℝ) := sum_le_sum (fun _ _=>gapWeight_le_one _)
    _ = _ := by simp

theorem small_gap_weight_bound (r N K:ℕ) :
    (∑ d∈smallGaps r N K,tupleWeight d)≤
      (r:ℝ)*K*(∑d∈range (N+1),gapWeight d)^(r-1) := by
  unfold smallGaps
  rw [sum_filter]
  have H : (∑ d∈gapTuples r N,if ∃ i,d i<K then tupleWeight d else 0)≤
      ∑ d∈gapTuples r N,∑i:Fin r,if d i<K then tupleWeight d else 0 := by
    apply sum_le_sum
    intro d _
    by_cases h:∃i,d i<K
    · obtain ⟨i,hi⟩:=h
      rw [ite_eq_left ⟨i,hi⟩]
      have HH := single_le_sum (s:=univ) (f:=fun i:Fin r=>if d i<K then tupleWeight d else 0)
        (fun j _=>by split;exact tupleWeight_nonneg _;norm_num) (mem_univ i)
      simpa [hi] using HH
    · rw [ite_eq_right h]
      exact sum_nonneg (fun j _=>by split;exact tupleWeight_nonneg _;norm_num)
  apply H.trans
  rw [sum_comm]
  simp_rw [←sum_filter]
  calc
    _ ≤ ∑i:Fin r,(K:ℝ)*(∑d∈range (N+1),gapWeight d)^(r-1) :=
      sum_le_sum (fun i _=>small_gap_coordinate r N K i)
    _ = _ := by simp [mul_assoc]

theorem even_small_gap_limit (m K:ℕ) (hm:0<m) :
    Tendsto (fun N:ℕ=>(∑d∈smallGaps (2*m) N K,tupleWeight d)/(N:ℝ)^m)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩:=sum_gapWeight_bound
  let A:ℝ := (2*m:ℕ)*(K:ℝ)*C^(2*m-1)
  have hA:0≤A := by unfold A; positivity
  have htop : Tendsto (fun N:ℕ=>A/Real.sqrt (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
  · exact Eventually.of_forall (fun N=>div_nonneg (sum_nonneg (fun d _=>tupleWeight_nonneg d)) (by positivity))
  · apply eventually_atTop.mpr
    refine ⟨1,fun N hN=>?_⟩
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hpow : Real.sqrt (N:ℝ)^(2*m-1)*Real.sqrt (N:ℝ)=(N:ℝ)^m := by
      rw [←pow_succ,show 2*m-1+1=2*m by omega,pow_mul,Real.sq_sqrt hN0.le]
    calc
      _ ≤ ((2*m:ℕ):ℝ)*K*(∑d∈range (N+1),gapWeight d)^(2*m-1)/(N:ℝ)^m :=
        div_le_div_of_nonneg_right (small_gap_weight_bound (2*m) N K) (by positivity)
      _ ≤ ((2*m:ℕ):ℝ)*K*(C*Real.sqrt (N:ℝ))^(2*m-1)/(N:ℝ)^m := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _=>gapWeight_nonneg _) (hbound N) _) (by positivity)
      _ = A/Real.sqrt (N:ℝ) := by
        unfold A
        rw [mul_pow,←hpow]
        field_simp

theorem all_gap_weight_bound (r N:ℕ) :
    (∑ d∈gapTuples r N,tupleWeight d)≤(∑d∈range (N+1),gapWeight d)^r := by
  let S:Fin r→Finset ℕ:=fun _=>range (N+1)
  have hs : gapTuples r N⊆Fintype.piFinset S := by
    intro d hd
    exact Fintype.mem_piFinset.mpr (fun i=>mem_range.mpr (Nat.lt_succ_of_le (gapTuples_box hd i)))
  apply (sum_le_sum_of_subset_of_nonneg hs (fun d _ _=>tupleWeight_nonneg d)).trans_eq
  unfold tupleWeight
  rw [←prod_univ_sum]
  simp [S]

theorem all_gap_order_bound :
    ∃ C:ℝ,0<C ∧ ∀ r N:ℕ,(∑d∈gapTuples r N,tupleWeight d)≤(C*Real.sqrt (N:ℝ))^r := by
  obtain ⟨C,hC,h⟩:=sum_gapWeight_bound
  refine ⟨C,hC,?_⟩
  intro r N
  exact (all_gap_weight_bound r N).trans (pow_le_pow_left₀ (sum_nonneg fun _ _=>gapWeight_nonneg _) (h N) _)

#print axioms all_gap_order_bound
#print axioms sum_gapWeight
#print axioms small_gap_weight_bound
#print axioms even_small_gap_limit
end
end ErdosPrimeTargets

