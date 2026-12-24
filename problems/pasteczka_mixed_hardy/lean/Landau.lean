module

public import problems.pasteczka_mixed_hardy.lean.RemainingCases
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Finset Set

namespace PasteczkaHardy

/-- Negative powers are convex on the positive half-line. -/
theorem convexOn_negative_rpow {r : ℝ} (hr : r ≤ 0) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x^r) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (fun x hx => (Real.continuousAt_rpow_const x r (Or.inl (ne_of_gt hx))).continuousWithinAt)
    (f' := fun x => r*x^(r-1)) (f'' := fun x => r*((r-1)*x^(r-2))) ?_ ?_ ?_
  · intro x hx
    rw [interior_Ioi] at hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have H := (Real.hasDerivAt_rpow_const (p:=r-1) (Or.inl (ne_of_gt hx))).const_mul r
    convert H.hasDerivWithinAt using 1; ring_nf
  · intro x hx
    rw [interior_Ioi] at hx
    exact mul_nonneg_of_nonpos_of_nonpos hr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.rpow_nonneg hx.le _))

/-- The midpoint value of the derivative of x^r/r is bounded by the secant
slope, for r<1. The endpoint 0 is allowed when r>0. -/
theorem midpoint_secant {r m d : ℝ} (hr : r < 1) (hr0 : r ≠ 0) (hd : 0 < d)
    (hmd : d ≤ m) (hpos : d < m ∨ 0 < r) :
    (2*d)*m^(r-1) ≤ ((m+d)^r-(m-d)^r)/r := by
  let f (t : ℝ) := ((m+t)^r-(m-t)^r)/r-2*t*m^(r-1)
  have hm : 0 < m := hd.trans_le hmd
  have hD (t : ℝ) (ht : t ∈ Ioo (0:ℝ) d) : HasDerivAt f
      ((m+t)^(r-1)+(m-t)^(r-1)-2*m^(r-1)) t := by
    have ht0 : 0 < t := ht.1
    have htd : t < d := ht.2
    have ht1 : 0 < m+t := by linarith
    have ht2 : 0 < m-t := by linarith
    have h1 := ((hasDerivAt_const t m).add (hasDerivAt_id t)).rpow_const (p:=r) (Or.inl ht1.ne')
    have h2 := ((hasDerivAt_const t m).sub (hasDerivAt_id t)).rpow_const (p:=r) (Or.inl ht2.ne')
    have h3 := ((hasDerivAt_id t).const_mul 2).mul_const (m^(r-1))
    have H := ((h1.sub h2).div_const r).sub h3
    convert H using 1
    · rfl
    · simp [id]; field_simp [hr0]
  have hmono : MonotoneOn f (Icc 0 d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 d)
    · intro t ht
      have ht0 : 0 ≤ t := ht.1
      have htd : t ≤ d := ht.2
      have h1 : (m+t) ≠ 0 := by linarith
      have h2 : (m-t) ≠ 0 ∨ 0 ≤ r := by
        rcases hpos with h|h
        · left; linarith
        · right; linarith
      have H1 := ((continuousAt_const (y:=m)).add continuousAt_id).rpow_const (p:=r) (Or.inl h1)
      have H2 := ((continuousAt_const (y:=m)).sub continuousAt_id).rpow_const (p:=r) h2
      exact (((H1.sub H2).div_const r).sub ((continuousAt_id.const_mul 2).mul_const (m^(r-1)))).continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hD t ht).deriv]
      have H := (convexOn_negative_rpow (by linarith : r-1≤0)).2
        (show m+t ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (by have := ht.1; linarith))
        (show m-t ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (by have := ht.2; linarith))
        (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2=1)
      simp only [smul_eq_mul] at H
      have he : (1/2:ℝ)*(m+t)+(1/2:ℝ)*(m-t)=m := by ring
      rw [he] at H
      linarith
  have H := hmono (show 0 ∈ Icc 0 d from ⟨le_rfl,hd.le⟩)
    (show d ∈ Icc 0 d from ⟨hd.le,le_rfl⟩) hd.le
  simp [f] at H
  linarith

/-- The midpoint quadrature bounds that make the sharp discrete constant possible. -/
theorem midpoint_prefix_sum {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ∑ i ∈ range n, ((i:ℝ)+1/2)^(-p) ≤ (n:ℝ)^(1-p)/(1-p) := by
  have h : 0 < 1-p := by linarith
  induction n with
  | zero => simp [Real.zero_rpow h.ne']
  | succ n ih =>
      have H := midpoint_secant (r:=1-p) (m:=(n:ℝ)+1/2) (d:=1/2)
        (by linarith) h.ne' (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (Or.inr h)
      have e1 : ((n:ℝ)+1/2)+1/2 = (n:ℝ)+1 := by ring
      have e2 : ((n:ℝ)+1/2)-1/2 = n := by ring
      rw [e1,e2,show 1-p-1 = -p by ring] at H
      norm_num at H
      rw [sum_range_succ,Nat.cast_succ]
      rw [sub_div] at H
      linarith

theorem midpoint_tail_sum {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (i N : ℕ) :
    ∑ n ∈ Finset.Ico i N, ((n:ℝ)+1)^(p-2) ≤ ((i:ℝ)+1/2)^(p-1)/(1-p) := by
  have h : p-1 < 0 := by linarith
  by_cases hiN : i ≤ N
  · have H : ∑ n ∈ Finset.Ico i N, ((n:ℝ)+1)^(p-2) ≤
        (((i:ℝ)+1/2)^(p-1)-((N:ℝ)+1/2)^(p-1))/(1-p) := by
      induction N, hiN using Nat.le_induction with
      | base => simp
      | succ N hN ih =>
          have H := midpoint_secant (r:=p-1) (m:=(N:ℝ)+1) (d:=1/2)
            (by linarith) h.ne (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (Or.inl (by linarith [Nat.cast_nonneg (α:=ℝ) N]))
          have e2 : ((N:ℝ)+1)-1/2 = (N:ℝ)+1/2 := by ring
          rw [e2,show p-1-1 = p-2 by ring] at H
          norm_num at H
          have he : (((N:ℝ)+1+1/2)^(p-1)-((N:ℝ)+1/2)^(p-1))/(p-1) =
              (((N:ℝ)+1/2)^(p-1)-((N:ℝ)+1+1/2)^(p-1))/(1-p) := by
            field_simp [h.ne]; ring
          rw [he] at H
          rw [Finset.sum_Ico_succ_top hN,Nat.cast_succ]
          rw [sub_div] at H ih ⊢
          linarith
    refine H.trans ?_
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact sub_le_self _ (Real.rpow_nonneg (by positivity) _)
  · rw [Finset.Ico_eq_empty_of_le (by omega),sum_empty]
    exact div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)

/-- Weighted Jensen and the midpoint prefix bound give a summable kernel.
The half-integer shift is essential for the exact constant. -/
theorem landau_pointwise {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (x : ℕ → ℝ)
    (hx : ∀ i, 0 < x i) (n : ℕ) :
    prefixPowerMean p x n ≤
      (1-p)^(1-p⁻¹)*((n:ℝ)+1)^(p-2) *
        ∑ i ∈ range (n+1), ((i:ℝ)+1/2)^(1-p) * x i := by
  let T := range (n+1)
  let w (i : ℕ) : ℝ := ((i:ℝ)+1/2)^(-p)
  let z (i : ℕ) : ℝ := ((i:ℝ)+1/2)*x i
  let W := ∑ i ∈ T, w i
  have hw (i : ℕ) : 0 < w i := Real.rpow_pos_of_pos (by positivity) _
  have hz (i : ℕ) : 0 < z i := mul_pos (by positivity) (hx i)
  have hT : T.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  have hW : 0 < W := sum_pos (fun i _ => hw i) hT
  have hn : 0 < (n:ℝ)+1 := by positivity
  have h1p : 0 < 1-p := by linarith
  have hsum : ∑ i ∈ T, w i/W = 1 := by rw [← sum_div]; exact div_self hW.ne'
  have H := (Real.concaveOn_rpow hp.le hp1.le).le_map_sum
    (fun i hi => div_nonneg (hw i).le hW.le) hsum (fun i hi => (hz i).le)
  simp only [smul_eq_mul] at H
  have he (i : ℕ) : w i * z i ^ p = x i ^ p := by
    change ((i:ℝ)+1/2)^(-p)*(((i:ℝ)+1/2)*x i)^p=x i^p
    rw [Real.mul_rpow (by positivity) (hx i).le,← mul_assoc,← Real.rpow_add (by positivity),neg_add_cancel,Real.rpow_zero,one_mul]
  have he' (i : ℕ) : w i * z i = ((i:ℝ)+1/2)^(1-p) * x i := by
    change ((i:ℝ)+1/2)^(-p)*(((i:ℝ)+1/2)*x i) = ((i:ℝ)+1/2)^(1-p)*x i
    rw [← mul_assoc]
    congr 1
    nth_rewrite 2 [← Real.rpow_one ((i:ℝ)+1/2)]
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  have H1 : (∑ i ∈ T, x i ^ p)/W ≤ ((∑ i ∈ T, ((i:ℝ)+1/2)^(1-p)*x i)/W)^p := by
    simpa only [div_eq_mul_inv,mul_right_comm (w _) W⁻¹, he,he', ← sum_mul] using H
  have hA : 0 ≤ ∑ i ∈ T, x i ^ p := sum_nonneg fun i _ => Real.rpow_nonneg (hx i).le _
  have hB : 0 ≤ ∑ i ∈ T, ((i:ℝ)+1/2)^(1-p)*x i := sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (hx i).le
  have H2 := (Real.rpow_inv_le_iff_of_pos (div_nonneg hA hW.le) (div_nonneg hB hW.le) hp).mpr H1
  have hWbound : W ≤ ((n:ℝ)+1)^(1-p)/(1-p) := by
    simpa [W,T,w,Nat.cast_succ] using midpoint_prefix_sum hp hp1 (n+1)
  have hpow : 0 ≤ p⁻¹-1 := by
    apply sub_nonneg.mpr
    rw [← one_div,le_div_iff₀ hp]
    simpa using hp1.le
  have hN : prefixPowerMean p x n = (((∑ i ∈ T, x i ^ p)/W)*(W/((n:ℝ)+1)))^p⁻¹ := by
    rw [prefixPowerMean,powerMean,ite_eq_right hp.ne',avg]
    simp only [card_range,Nat.cast_succ]
    congr 1
    simp only [T]
    field_simp [hW.ne',hn.ne']
  rw [hN,Real.mul_rpow (div_nonneg hA hW.le) (div_nonneg hW.le hn.le)]
  refine (mul_le_mul_of_nonneg_right H2 (Real.rpow_nonneg (div_nonneg hW.le hn.le) _)).trans ?_
  have hAeq : ((∑ i ∈ T, ((i:ℝ)+1/2)^(1-p)*x i)/W)*(W/((n:ℝ)+1))^p⁻¹ =
      W^(p⁻¹-1)*((n:ℝ)+1)^(-p⁻¹)*(∑ i ∈ T, ((i:ℝ)+1/2)^(1-p)*x i) := by
    rw [Real.div_rpow hW.le hn.le,div_eq_mul_inv,div_eq_mul_inv,Real.rpow_sub hW,Real.rpow_neg hn.le,Real.rpow_one]
    ring
  rw [hAeq]
  have H3 := Real.rpow_le_rpow hW.le hWbound hpow
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H3 (Real.rpow_nonneg hn.le _)) hB).trans_eq ?_
  congr 1
  rw [Real.div_rpow (Real.rpow_nonneg hn.le _) h1p.le,← Real.rpow_mul hn.le,div_eq_mul_inv,← Real.rpow_neg h1p.le]
  rw [mul_comm (((n:ℝ)+1)^((1-p)*(p⁻¹-1))),mul_assoc,← Real.rpow_add hn]
  have hE : (1-p)*(p⁻¹-1) + -p⁻¹ = p-2 := by field_simp [hp.ne']; ring
  rw [hE,neg_sub]

/-- The classical sharp Hardy--Landau upper bound, proved here by weighted
Jensen and midpoint quadrature, without imported inequality premises. -/
theorem hardyLandau_proved : HardyLandau := by
  intro p hp hp1 x hx hS
  let C := (1-p)^(1-p⁻¹)
  let a (n : ℕ) := ((n:ℝ)+1)^(p-2)
  let b (i : ℕ) := ((i:ℝ)+1/2)^(1-p)*x i
  have hC : 0 ≤ C := Real.rpow_nonneg (by linarith) _
  have h1p : 0 < 1-p := by linarith
  have hB (i : ℕ) : 0 ≤ b i := mul_nonneg (Real.rpow_nonneg (by positivity) _) (hx i).le
  have hnon (n : ℕ) : 0 ≤ prefixPowerMean p x n :=
    (powerMean_pos (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) p (fun i _ => hx i)).le
  have H (N : ℕ) : ∑ n ∈ range N, prefixPowerMean p x n ≤
      (1-p)^(-p⁻¹)* (∑' n, x n) := by
    have H1 := sum_le_sum (s:=range N) fun n _ => landau_pointwise hp hp1 x hx n
    change (∑ n ∈ range N, prefixPowerMean p x n) ≤ ∑ n ∈ range N, C*a n*∑ i ∈ range (n+1), b i at H1
    have he : (∑ n ∈ range N, a n*∑ i ∈ range (n+1), b i) =
        ∑ i ∈ range N, b i*∑ n ∈ Finset.Ico i N, a n := by
      simp only [mul_sum]
      calc
        _ = ∑ n ∈ range N, ∑ i ∈ range N, if i≤n then a n*b i else 0 := by
          apply sum_congr rfl
          intro n hn
          rw [← sum_filter]
          congr 1
          ext i
          simp only [Finset.mem_range,mem_filter] at hn ⊢
          omega
        _ = ∑ i ∈ range N, ∑ n ∈ range N, if i≤n then a n*b i else 0 := sum_comm
        _ = ∑ i ∈ range N, ∑ n ∈ Finset.Ico i N, b i*a n := by
          apply sum_congr rfl
          intro i hi
          rw [← sum_filter]
          have E : (range N).filter (fun n => i≤n) = Finset.Ico i N := by
            ext n; simp [and_comm]
          rw [E]
          apply sum_congr rfl
          intro n hn
          ring
    have H2 : (∑ i ∈ range N, b i*∑ n ∈ Finset.Ico i N, a n) ≤
        ∑ i ∈ range N, b i*(((i:ℝ)+1/2)^(p-1)/(1-p)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (midpoint_tail_sum hp hp1 i N) (hB i)
    have he' (i : ℕ) : C*(b i*(((i:ℝ)+1/2)^(p-1)/(1-p))) = (1-p)^(-p⁻¹)*x i := by
      unfold C b
      have hI : 0 < (i:ℝ)+1/2 := by positivity
      calc
        _ = ((1-p)^(1-p⁻¹)/(1-p)) * (((i:ℝ)+1/2)^(1-p)*((i:ℝ)+1/2)^(p-1)) * x i := by ring
        _ = ((1-p)^(1-p⁻¹)/(1-p))*x i := by
          rw [← Real.rpow_add hI,show 1-p+(p-1)=0 by ring,Real.rpow_zero,mul_one]
        _ = _ := by
          congr 1
          nth_rewrite 2 [← Real.rpow_one (1-p)]
          rw [← Real.rpow_sub h1p,show 1-p⁻¹-1 = -p⁻¹ by ring]
    calc
      _ ≤ C*(∑ n ∈ range N, a n*∑ i ∈ range (n+1), b i) := by
        simpa only [mul_sum,mul_assoc] using H1
      _ = C*(∑ i ∈ range N, b i*∑ n ∈ Finset.Ico i N, a n) := by rw [he]
      _ ≤ C*(∑ i ∈ range N, b i*(((i:ℝ)+1/2)^(p-1)/(1-p))) := mul_le_mul_of_nonneg_left H2 hC
      _ = (1-p)^(-p⁻¹) * (∑ i ∈ range N, x i) := by simp only [mul_sum,he']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hS.sum_le_tsum (range N) (fun i _ => (hx i).le))
        (Real.rpow_nonneg h1p.le _)
  have hSp := summable_of_sum_range_le hnon H
  exact ⟨hSp,hSp.tsum_le_of_sum_range_le H⟩

/-- The complete open region, now with no hypotheses beyond the original
parameter conditions and the positive summable input sequence. -/
theorem pasteczka_remaining_cases_unconditional
    {k : ℕ} (hk : 2 ≤ k) {s q : ℝ} (hs₁ : 1 < s) (hsk : s < k) (hq : q ≤ 0)
    (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (hSum : Summable x) :
    Summable (prefixMixedMean k s q x) ∧
    (∑' n, prefixMixedMean k s q x n) ≤ (1-s/(k:ℝ))^(-(s/(k:ℝ))⁻¹) * (∑' n, x n) :=
  pasteczka_2015_remaining_cases hardyLandau_proved hk hs₁ hsk hq x hx hSum

end PasteczkaHardy
