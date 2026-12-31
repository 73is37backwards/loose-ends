module
public import problems.erdos_sarkozy_divisor_constant.lean.PrimeCut
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

noncomputable def lowerCut (θ:ℝ) (n:ℕ) : ℕ := ⌊exp (exp (θ*ell n))⌋₊
noncomputable def lowerLift (θ:ℝ) (n:ℕ) : ℕ := ⌈exp (exp (ell n/θ))⌉₊

theorem lowerLift_top {θ:ℝ} (hθ:0<θ) : Tendsto (lowerLift θ) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp ((ell_top.const_mul_atTop (inv_pos.mpr hθ)).congr (fun n=>by simp [div_eq_mul_inv,mul_comm]))))

theorem lowerLift_ell_ratio {θ:ℝ} (hθ:0<θ) :
    Tendsto (fun n=>ell (lowerLift θ n)/ell n) atTop (𝓝 (1/θ)) := by
  have hraw : Tendsto (fun n=>ell n/θ) atTop atTop := by
    simpa [div_eq_mul_inv,mul_comm] using ell_top.const_mul_atTop (inv_pos.mpr hθ)
  have he := Real.tendsto_exp_atTop.comp hraw
  have hee := Real.tendsto_exp_atTop.comp he
  have hr := tendsto_nat_ceil_div_atTop.comp hee
  have hlog := (Real.continuousAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto.comp hr
  simp only [log_one] at hlog
  have J := hlog.mul he.inv_tendsto_atTop
  simp only [zero_mul] at J
  have K := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).add J
  simp only [add_zero] at K
  have K' : Tendsto (fun n=>log (lowerLift θ n:ℝ)/exp (ell n/θ)) atTop (𝓝 1) := by
    apply K.congr
    intro n
    change 1+log ((lowerLift θ n:ℝ)/exp (exp (ell n/θ)))*(exp (ell n/θ))⁻¹ = _
    have hp : (0:ℝ)<lowerLift θ n := lt_of_lt_of_le (exp_pos _) (Nat.le_ceil _)
    rw [Real.log_div hp.ne' (exp_pos _).ne',Real.log_exp]
    field_simp
    ring
  have Q := ((Real.continuousAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto.comp K').mul ell_top.inv_tendsto_atTop
  simp only [log_one,zero_mul] at Q
  have R := (tendsto_const_nhds (x:=(1/θ:ℝ)) (f:=atTop)).add Q
  simp only [add_zero] at R
  apply R.congr'
  filter_upwards [ell_top.eventually_gt_atTop 0,hraw.eventually_gt_atTop 0] with n hl hraw
  change 1/θ+log (log (lowerLift θ n:ℝ)/exp (ell n/θ))*(ell n)⁻¹=ell (lowerLift θ n)/ell n
  have hp : 1<(lowerLift θ n:ℝ) := lt_of_lt_of_le (by exact Real.one_lt_exp_iff.mpr (exp_pos _)) (Nat.le_ceil _)
  rw [Real.log_div (Real.log_pos hp).ne' (exp_pos _).ne',Real.log_exp]
  unfold ell at *
  field_simp [hl.ne',hθ.ne']
  ring

theorem lowerLift_hit {θ:ℝ} (hθ:0<θ) (hθ1:θ<1) :
    ∀ᶠ n in atTop,n≤lowerLift θ n ∧ n≤lowerCut θ (lowerLift θ n) := by
  filter_upwards [ell_top.eventually_gt_atTop 0,eventually_gt_atTop (2:ℕ)] with n hl hn
  have hnR : (2:ℝ)<n := by exact_mod_cast hn
  have hp : (1:ℝ)<n := by linarith
  have hN : (n:ℝ)=exp (exp (ell n)) := by unfold ell; rw [Real.exp_log (Real.log_pos hp),Real.exp_log (by linarith)]
  have hge : ell n≤ell n/θ := (le_div_iff₀ hθ).mpr (by nlinarith)
  have hle : (n:ℝ)≤lowerLift θ n := by
    calc
      _ = exp (exp (ell n)) := hN
      _ ≤ exp (exp (ell n/θ)) := by gcongr
      _ ≤ _ := Nat.le_ceil _
  have hlN : 1<(lowerLift θ n:ℝ) := hp.trans_le hle
  have hE : ell n/θ≤ell (lowerLift θ n) := by
    have H := Real.log_le_log (exp_pos (exp (ell n/θ))) (Nat.le_ceil (exp (exp (ell n/θ))))
    rw [Real.log_exp] at H
    have J := Real.log_le_log (exp_pos (ell n/θ)) H
    rw [Real.log_exp] at J
    exact J
  refine ⟨by exact_mod_cast hle,?_⟩
  apply Nat.le_floor
  rw [hN]
  gcongr
  exact (div_le_iff₀ hθ).mp hE |>.trans_eq (mul_comm _ _)

theorem harmonic_log_bound (n:ℕ) : ∑ a∈Icc 1 n,(1:ℝ)/a≤1+log (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn:n=0
    · subst n; norm_num
    · rw [sum_Icc_succ_top (show 1≤n+1 by omega)]
      have hp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hp' : (0:ℝ)<n+1 := by positivity
      have J := Real.log_le_sub_one_of_pos (div_pos hp hp')
      rw [Real.log_div hp.ne' hp'.ne'] at J
      have he : (n:ℝ)/(n+1)-1= -(1/(n+1)) := by field_simp; ring
      rw [he] at J
      push_cast
      linarith

theorem H_log_bound (A:Set ℕ) (n:ℕ) : H A n≤1+log (n:ℝ) := by
  classical
  unfold H
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)).trans (harmonic_log_bound n)

theorem logH_top {A:Set ℕ} (hA:Tendsto (H A) atTop atTop) :
    Tendsto (fun n=>log (H A n)) atTop atTop := Real.tendsto_log_atTop.comp hA

noncomputable def densityRatio (A:Set ℕ) (n:ℕ) : ℝ := log (H A n)/ell n

theorem densityRatio_bound {A:Set ℕ} (hA:Tendsto (H A) atTop atTop) :
    ∀ᶠ n in atTop,densityRatio A n∈Set.Icc (0:ℝ) 2 := by
  filter_upwards [hA.eventually_gt_atTop 1,ell_top.eventually_gt_atTop (log 2+1)] with n hn hl
  have hp : 0<log (H A n) := log_pos hn
  have hl0 : 0<ell n := by linarith [Real.log_nonneg (by norm_num:(1:ℝ)≤2)]
  have hln : 1<log (n:ℝ) := by
    by_contra! h
    have H := Real.log_nonpos (by
      have := H_nonneg A n
      by_contra! he
      linarith [H_log_bound A n]) h
    exact (not_le_of_gt hl0) H
  have H := Real.log_le_log (zero_lt_one.trans hn) (show H A n≤2*log (n:ℝ) by linarith [H_log_bound A n])
  rw [Real.log_mul (by norm_num) (by linarith)] at H
  change log (ErdosSarkozySharp.H A n)≤log 2+ell n at H
  exact ⟨div_nonneg hp.le hl0.le,(div_le_iff₀ hl0).mpr (by linarith)⟩

/-- Bounded eventual ratios admit a finite limsup and arbitrarily late
terms above every strict lower bound on it. -/
theorem densityRatio_records {A:Set ℕ} (hA:Tendsto (H A) atTop atTop) :
    ∃ δ:ℝ,0≤δ ∧ δ≤2 ∧
      (∀ ε>0,∀ᶠ n in atTop,densityRatio A n<δ+ε) ∧
      (∀ c<δ,∃ᶠ n in atTop,c<densityRatio A n) := by
  let S : Set ℝ := {c | ∀ᶠ n in atTop,densityRatio A n≤c}
  have hS : S.Nonempty := ⟨2,(densityRatio_bound hA).mono (fun _ H=>H.2)⟩
  have hSbdd : BddBelow S := ⟨0,fun c hc=>by
    obtain ⟨n,hn⟩ := ((densityRatio_bound hA).and hc).exists
    exact hn.1.1.trans hn.2⟩
  let δ := sInf S
  refine ⟨δ,le_csInf hS (fun c hc=>by obtain ⟨n,hn⟩ := ((densityRatio_bound hA).and hc).exists; exact hn.1.1.trans hn.2),csInf_le hSbdd (show (2:ℝ)∈S from (densityRatio_bound hA).mono (fun _ H=>H.2)),?_,?_⟩
  · intro ε hε
    obtain ⟨c,hc,hcl⟩ := exists_lt_of_csInf_lt hS (show δ<δ+ε by linarith)
    exact hc.mono (fun _ H=>H.trans_lt hcl)
  · intro c hc
    by_contra! he
    have H : c∈S := he
    exact (not_le_of_gt hc) (csInf_le hSbdd H)

end ErdosSarkozySharp
