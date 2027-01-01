module
public import problems.kucheriaviy_log_density.lean.RoughShellLimit
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Filter
open scoped Topology

/-- A common elementary majorant for the cutoff-moment coefficient. -/
def roughMomentMajorant (T : ℝ) : ℝ := Real.log 4 + 3*Real.log T + 1/(Real.log 2)^2

theorem roughMomentMajorant_nonneg {T : ℝ} (hT : 1≤T) :
    0≤roughMomentMajorant T := by
  unfold roughMomentMajorant
  have h4 : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  have ht := Real.log_nonneg hT
  positivity

theorem roughMomentCoefficient_nonneg {z : ℝ} (hz : 0≤z) {t : ℕ} (ht : 1≤t) :
    0≤roughMomentCoefficient z t := by
  unfold roughMomentCoefficient
  have ht' : (1:ℝ)≤t := by exact_mod_cast ht
  have hlog : 0≤Real.log (4*(t:ℝ)^3) := Real.log_nonneg (by nlinarith [one_le_pow₀ (n:=3) ht'])
  positivity

theorem roughMomentCoefficient_le {z : ℝ} (hz : 0≤z) {t : ℕ} (ht : 1≤t)
    {T : ℝ} (hT : (t:ℝ)≤T) :
    roughMomentCoefficient z t≤2*z*roughMomentMajorant T := by
  have ht' : (1:ℝ)≤t := by exact_mod_cast ht
  have ht0 : 0<(t:ℝ) := by linarith
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log ht0 hT
  have hInv : 1/((t:ℝ)*Real.log 2)^2≤1/(Real.log 2)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity) _ 2
    simpa using mul_le_mul_of_nonneg_right ht' hlog2.le
  unfold roughMomentCoefficient roughMomentMajorant
  rw [Real.log_mul (by norm_num : (4:ℝ)≠0) (pow_ne_zero _ ht0.ne'),Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith only [hlog,hInv]) (by positivity)

theorem roughMomentMajorant_div_sqrt_tendsto :
    Tendsto (fun T => roughMomentMajorant T/Real.sqrt T) atTop (𝓝 0) := by
  have hc : Tendsto (fun T : ℝ => (Real.log 4+1/(Real.log 2)^2)/Real.sqrt T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hl : Tendsto (fun T : ℝ => Real.log T/Real.sqrt T) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using (isLittleO_log_rpow_atTop (by norm_num : 0<(1/2:ℝ))).tendsto_div_nhds_zero
  have h : Tendsto (fun T : ℝ => (Real.log 4+1/(Real.log 2)^2)/Real.sqrt T+3*(Real.log T/Real.sqrt T)) atTop (𝓝 0) := by
    simpa using hc.add (hl.const_mul 3)
  apply h.congr
  intro T
  unfold roughMomentMajorant
  ring

theorem roughMomentMajorant_div_tendsto :
    Tendsto (fun T => roughMomentMajorant T/T) atTop (𝓝 0) := by
  have hc : Tendsto (fun T : ℝ => (Real.log 4+1/(Real.log 2)^2)/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl : Tendsto (fun T : ℝ => Real.log T/T) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : 0<(1:ℝ))).tendsto_div_nhds_zero
  have h : Tendsto (fun T : ℝ => (Real.log 4+1/(Real.log 2)^2)/T+3*(Real.log T/T)) atTop (𝓝 0) := by
    simpa using hc.add (hl.const_mul 3)
  apply h.congr
  intro T
  unfold roughMomentMajorant
  ring

theorem roughMomentCoefficient_div_sigma_limit (t : ℕ→ℕ) (T z : ℕ→ℝ)
    (ht : ∀ᶠ n in atTop, 1≤t n ∧ (t n:ℝ)≤T n)
    (hT : Tendsto T atTop atTop)
    (hz : ∀ᶠ n in atTop, 0<z n ∧ z n≤5/2) :
    Tendsto (fun n => roughMomentCoefficient (z n) (t n)/Real.sqrt (z n*T n)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => 4*(roughMomentMajorant (T n)/Real.sqrt (T n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (roughMomentMajorant_div_sqrt_tendsto.comp hT).const_mul 4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [ht,hz] with n hn hzn
    exact div_nonneg (roughMomentCoefficient_nonneg hzn.1.le hn.1) (Real.sqrt_nonneg _)
  · filter_upwards [ht,hz,hT.eventually_ge_atTop 1] with n hn hzn hTn
    have hT0 : 0<T n := by linarith
    have hz0 := Real.sqrt_pos.mpr hzn.1
    have hTroot := Real.sqrt_pos.mpr hT0
    have hM := roughMomentMajorant_nonneg hTn
    have hE := roughMomentCoefficient_le hzn.1.le hn.1 hn.2
    have hrootz : Real.sqrt (z n)≤2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hzn.2]⟩
    calc
      _ ≤ (2*z n*roughMomentMajorant (T n))/Real.sqrt (z n*T n) :=
        div_le_div_of_nonneg_right hE (Real.sqrt_nonneg _)
      _ = (2*Real.sqrt (z n))*(roughMomentMajorant (T n)/Real.sqrt (T n)) := by
        rw [Real.sqrt_mul hzn.1.le]
        field_simp [hz0.ne',hTroot.ne']
        linear_combination -(roughMomentMajorant (T n)) * (Real.sq_sqrt hzn.1.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hM hTroot.le)

theorem roughMomentCoefficient_bounded_limit (t : ℕ→ℕ) (T z : ℕ→ℝ) (B : ℝ)
    (ht : ∀ᶠ n in atTop, 1≤t n ∧ (t n:ℝ)≤T n)
    (hT : Tendsto T atTop atTop)
    (hz : ∀ᶠ n in atTop, 0≤z n ∧ z n*T n≤B) :
    Tendsto (fun n => roughMomentCoefficient (z n) (t n)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (2*B)*(roughMomentMajorant (T n)/T n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (roughMomentMajorant_div_tendsto.comp hT).const_mul (2*B)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [ht,hz] with n hn hzn
    exact roughMomentCoefficient_nonneg hzn.1 hn.1
  · filter_upwards [ht,hz,hT.eventually_ge_atTop 1] with n hn hzn hTn
    have hT0 : 0<T n := by linarith
    have hM := roughMomentMajorant_nonneg hTn
    calc
      _ ≤ 2*z n*roughMomentMajorant (T n) := roughMomentCoefficient_le hzn.1 hn.1 hn.2
      _ = 2*(z n*T n)*(roughMomentMajorant (T n)/T n) := by field_simp [hT0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hzn.2]) (div_nonneg hM hT0.le)

/-- A rank cutoff balancing the negligible relative shift and the discarded rough mass. -/
def roughRankCutoff (E σ : ℝ) : ℕ := ⌊σ*Real.sqrt (E/σ)⌋₊

theorem roughRankCutoff_bounds {E σ : ℝ} (hE : 0≤E) (hσ : 0<σ) :
    ((roughRankCutoff E σ:ℝ)/σ ≤ Real.sqrt (E/σ)) ∧
      E/((roughRankCutoff E σ:ℝ)+1) ≤ Real.sqrt (E/σ) := by
  let r := Real.sqrt (E/σ)
  have hr : 0≤r := Real.sqrt_nonneg _
  have hrsq : r^2=E/σ := Real.sq_sqrt (div_nonneg hE hσ.le)
  have hrel : σ*r^2=E := by rw [hrsq]; field_simp [hσ.ne']
  have hf : (roughRankCutoff E σ:ℝ)≤σ*r := Nat.floor_le (mul_nonneg hσ.le hr)
  have hlt : σ*r < (roughRankCutoff E σ:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · exact (div_le_iff₀ hσ).mpr (by linarith)
  · apply (div_le_iff₀ (by positivity : 0<(roughRankCutoff E σ:ℝ)+1)).mpr
    nlinarith only [hrel,mul_nonneg hr (sub_nonneg.mpr hlt.le)]

theorem roughRankCutoff_limits (E σ : ℕ→ℝ)
    (hpos : ∀ᶠ n in atTop, 0≤E n ∧ 0<σ n)
    (hRatio : Tendsto (fun n=>E n/σ n) atTop (𝓝 0)) :
    Tendsto (fun n=>(roughRankCutoff (E n) (σ n):ℝ)/σ n) atTop (𝓝 0) ∧
      Tendsto (fun n=>E n/((roughRankCutoff (E n) (σ n):ℝ)+1)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n=>Real.sqrt (E n/σ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.continuous_sqrt.continuousAt).tendsto.comp hRatio)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    · filter_upwards [hpos] with n hn
      exact div_nonneg (by positivity) hn.2.le
    · filter_upwards [hpos] with n hn
      exact (roughRankCutoff_bounds hn.1 hn.2).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    · filter_upwards [hpos] with n hn
      exact div_nonneg hn.1 (by positivity)
    · filter_upwards [hpos] with n hn
      exact (roughRankCutoff_bounds hn.1 hn.2).2

end
end Kucheriaviy
