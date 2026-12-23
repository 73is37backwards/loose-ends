module

public import problems.erdos_prime_occupation.lean.SmallGaps

@[expose] public section
namespace ErdosPrimeTargets
open Finset Filter Real Nat
open scoped BigOperators Topology
noncomputable section

/-- Uniform local relative approximation leaves only the tuples with a small
gap as an exceptional contribution. -/
theorem gap_error_bound (r N K:ℕ) (J:(Fin r→ℕ)→ℝ) (lam D ε:ℝ)
    (_hD:0≤D) (hε:0≤ε)
    (hdom:∀d∈gapTuples r N,|J d-lam*tupleWeight d|≤D*tupleWeight d)
    (hlarge:∀d∈gapTuples r N,(∀i,K≤d i)→|J d-lam*tupleWeight d|≤ε*tupleWeight d) :
    |(∑d∈gapTuples r N,J d)-lam*(∑d∈gapTuples r N,tupleWeight d)|≤
      ε*(∑d∈gapTuples r N,tupleWeight d)+D*(∑d∈smallGaps r N K,tupleWeight d) := by
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑d∈gapTuples r N,(ε*tupleWeight d+
        if ∃i,d i<K then D*tupleWeight d else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases h:∃i,d i<K
      · simp only [h,ite_true]
        exact (hdom d hd).trans (by linarith [mul_nonneg hε (tupleWeight_nonneg d)])
      · simp only [h,ite_false,add_zero]
        exact hlarge d hd (fun i=>le_of_not_gt (fun hi=>h ⟨i,hi⟩))
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,←sum_filter,←mul_sum]
      rfl

/-- For even length, the exact discrete convolution asymptotic plus a
uniform local approximation yields the full moment limit. J may depend
on the horizon; all assumptions are uniform over admissible gap tuples. -/
theorem even_gap_relative_transfer (m:ℕ) (hm:0<m) (J:ℕ→(Fin (2*m)→ℕ)→ℝ)
    (lam D:ℝ) (hD:0≤D)
    (hdom:∀N d,d∈gapTuples (2*m) N→|J N d-lam*tupleWeight d|≤D*tupleWeight d)
    (hlarge:∀ ε>0,∃ K:ℕ,∀ N d,d∈gapTuples (2*m) N→
      (∀i,K≤d i)→|J N d-lam*tupleWeight d|≤ε*tupleWeight d) :
    Tendsto (fun N:ℕ=>(∑d∈gapTuples (2*m) N,J N d)/(N:ℝ)^m)
      atTop (𝓝 (lam/(m.factorial:ℝ))) := by
  let W (N:ℕ):ℝ := (∑d∈gapTuples (2*m) N,tupleWeight d)/(N:ℝ)^m
  let V (N:ℕ):ℝ := (∑d∈gapTuples (2*m) N,J N d)/(N:ℝ)^m
  let B:=1/(m.factorial:ℝ)+1
  have hB : 0<B := by unfold B; positivity
  have hW:Tendsto W atTop (𝓝 (1/(m.factorial:ℝ))) := even_gap_limit m
  have hWb : ∀ᶠ N in atTop,W N≤B := by
    filter_upwards [Metric.tendsto_nhds.mp hW 1 (by norm_num)] with N hN
    rw [Real.dist_eq] at hN
    unfold B
    linarith [(abs_lt.mp hN).2]
  have hDiff : Tendsto (fun N=>V N-lam*W N) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let ε:=δ/(4*B)
    have hε:0<ε := by unfold ε;positivity
    obtain ⟨K,hK⟩:=hlarge ε hε
    let S (N:ℕ):ℝ := (∑d∈smallGaps (2*m) N K,tupleWeight d)/(N:ℝ)^m
    have hS : Tendsto S atTop (𝓝 0) := even_small_gap_limit m K hm
    have hSbound := Metric.tendsto_nhds.mp hS (δ/(4*(D+1))) (by positivity)
    filter_upwards [hWb,hSbound,eventually_ge_atTop (1:ℕ)] with N hWN hSN hN
    have hn0:(0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hPow : 0<(N:ℝ)^m := pow_pos hn0 _
    have hE := gap_error_bound (2*m) N K (J N) lam D ε hD hε.le (hdom N) (hK N)
    have hE' : |V N-lam*W N|≤ ε*W N+D*S N := by
      unfold V W S
      rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,←sub_div,←add_div,abs_div,abs_of_pos hPow]
      exact div_le_div_of_nonneg_right hE hPow.le
    have hSN' : S N<δ/(4*(D+1)) := by
      rw [Real.dist_eq,sub_zero] at hSN
      exact (le_abs_self _).trans_lt hSN
    have hFirst : ε*W N≤δ/4 := by
      calc
        _ ≤ ε*B := mul_le_mul_of_nonneg_left hWN hε.le
        _ = _ := by unfold ε;field_simp
    have hSecond : D*S N≤δ/4 := by
      calc
        _ ≤ D*(δ/(4*(D+1))) := mul_le_mul_of_nonneg_left hSN'.le hD
        _ ≤ _ := by
          have hDen : 0<4*(D+1) := by positivity
          rw [←mul_div_assoc]
          apply (div_le_iff₀ hDen).mpr
          nlinarith
    rw [Real.dist_eq,sub_zero]
    linarith
  have H := hDiff.add (hW.const_mul lam)
  rw [zero_add] at H
  convert H using 1
  · funext N
    ring
  · ring

theorem even_gap_relative_transfer_nonneg (m:ℕ) (hm:0<m) (J:ℕ→(Fin (2*m)→ℕ)→ℝ)
    (lam C:ℝ) (hlam:0≤lam) (hC:0≤C)
    (hdom:∀ N d,d∈gapTuples (2*m) N→0≤J N d ∧ J N d≤C*tupleWeight d)
    (hlarge:∀ ε>0,∃ K:ℕ,∀ N d,d∈gapTuples (2*m) N→
      (∀i,K≤d i)→|J N d-lam*tupleWeight d|≤ε*tupleWeight d) :
    Tendsto (fun N:ℕ=>(∑d∈gapTuples (2*m) N,J N d)/(N:ℝ)^m)
      atTop (𝓝 (lam/(m.factorial:ℝ))) := by
  apply even_gap_relative_transfer m hm J lam (C+lam) (by linarith) _ hlarge
  intro N d hd
  have H := hdom N d hd
  have hW:=tupleWeight_nonneg d
  exact abs_le.mpr ⟨by linarith [mul_nonneg hC hW],by linarith [mul_nonneg hlam hW]⟩

theorem even_factorial_gap_transfer (m:ℕ) (hm:0<m) (J:ℕ→(Fin (2*m)→ℕ)→ℝ)
    (C:ℝ) (hC:0≤C)
    (hdom:∀ N d,d∈gapTuples (2*m) N→0≤J N d ∧ J N d≤C*tupleWeight d)
    (hlarge:∀ ε>0,∃ K:ℕ,∀ N d,d∈gapTuples (2*m) N→
      (∀i,K≤d i)→|J N d-(1/Real.sqrt 2)^(2*m)*tupleWeight d|≤ε*tupleWeight d) :
    Tendsto (fun N:ℕ=>((2*m).factorial:ℝ)*(∑d∈gapTuples (2*m) N,J N d)/(N:ℝ)^m)
      atTop (𝓝 (((2*m).factorial:ℝ)/((2:ℝ)^m*(m.factorial:ℝ)))) := by
  have H := even_gap_relative_transfer_nonneg m hm J ((1/Real.sqrt 2)^(2*m)) C
    (by positivity) hC hdom hlarge
  have HH := H.const_mul ((2*m).factorial:ℝ)
  convert HH using 1
  · funext N
    ring
  · rw [pow_mul,div_pow,one_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),div_pow,one_pow]
    ring

#print axioms even_factorial_gap_transfer
#print axioms gap_error_bound
#print axioms even_gap_relative_transfer_nonneg
end
end ErdosPrimeTargets

