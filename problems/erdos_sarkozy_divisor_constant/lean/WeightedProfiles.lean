module
public import problems.erdos_sarkozy_divisor_constant.lean.Weighted
public import problems.erdos_sarkozy_divisor_constant.lean.Scalar
public import problems.erdos_sarkozy_divisor_constant.lean.Profile
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval

noncomputable def lowerProfile (s u:ℝ) : ℝ := exp (-s*(1-u))
noncomputable def lowerPrimitive (s u:ℝ) : ℝ := lowerProfile s u/s

theorem lowerProfile_deriv (s u:ℝ) :
    HasDerivAt (lowerProfile s) (s*lowerProfile s u) u := by
  unfold lowerProfile
  convert (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).const_mul (-s)).exp using 1
  · rfl
  · simp only [Pi.sub_apply,id_eq]
    ring

theorem lowerPrimitive_deriv {s:ℝ} (hs:0<s) (u:ℝ) :
    HasDerivAt (lowerPrimitive s) (lowerProfile s u) u := by
  unfold lowerPrimitive
  convert (lowerProfile_deriv s u).div_const s using 1
  field_simp [hs.ne']

theorem lower_weighted_tendsto (hm:PublishedMertens) {a s:ℝ} (_ha:IsRoot a) (hs:0<s)
    {L v:ℕ→ℝ} (hL:Tendsto L atTop atTop)
    (hv:∀ᶠ n in atTop,0≤v n ∧ v n≤1) (hlim:Tendsto v atTop (𝓝 (a/2))) :
    Tendsto (fun n=>weightedPrimeSum (L n) (v n) (lowerProfile s)/L n) atTop (𝓝 (lowerF a s)) := by
  have hc : Continuous (fun t=>s*lowerProfile s t) := by unfold lowerProfile; fun_prop
  have hb (t:ℝ) (ht:t∈Set.Icc (0:ℝ) 1) : |s*lowerProfile s t|≤s := by
    have hpos : 0<lowerProfile s t := exp_pos _
    rw [abs_of_pos (mul_pos hs hpos)]
    have he : lowerProfile s t≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [ht.2]))
    exact (mul_le_mul_of_nonneg_left he hs.le).trans_eq (mul_one s)
  have h := weighted_prime_tendsto hm (lowerProfile_deriv s) hc (lowerPrimitive_deriv hs) hs.le hb hL hv hlim
  have he : lowerPrimitive s (a/2)-lowerPrimitive s 0=lowerF a s := by
    unfold lowerPrimitive lowerF lowerProfile
    rw [show -s*(1-0)=-s by ring, show -s*(1-a/2)=-(1-a/2)*s by ring,sub_div]
  simpa only [he] using h

theorem rho_deriv (a u:ℝ) : HasDerivAt (rho a) (a*rho a u) u := by
  unfold rho
  convert (((hasDerivAt_id u).const_mul a).const_add (-2)).exp using 1
  · rfl
  · simp only [id_eq]
    ring

theorem rho_deriv_bound {a:ℝ} (ha:IsRoot a) {u:ℝ} (hu:u∈Set.Icc (0:ℝ) 1) :
    |a*rho a u|≤2 := by
  have ha0 : 0<a := by linarith [ha.1]
  have hr : 0<rho a u := exp_pos _
  have hr1 : rho a u≤1 := exp_le_one_iff.mpr (by nlinarith [ha.2.1,hu.2,mul_nonneg ha0.le (show 0≤1-u by linarith [hu.2])])
  rw [abs_of_pos (mul_pos ha0 hr)]
  nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr hr1), ha.2.1]

theorem profileCum_deriv {a:ℝ} (ha:0<a) (u:ℝ) :
    HasDerivAt (profileCum a) (rho a u) u := by
  unfold profileCum
  change HasDerivAt (fun v=>(rho a v-exp (-2))/a) _ _
  convert ((rho_deriv a u).sub (hasDerivAt_const u (exp (-2)))).div_const a using 1
  field_simp [ha.ne']
  ring

noncomputable def profileFirst (a u:ℝ) : ℝ :=
  (rho a u*(a*u-1)+exp (-2))/a^2

theorem profileFirst_deriv {a:ℝ} (ha:0<a) (u:ℝ) :
    HasDerivAt (profileFirst a) (u*rho a u) u := by
  unfold profileFirst
  convert (((rho_deriv a u).mul (((hasDerivAt_id u).const_mul a).sub_const 1)).add_const (exp (-2))).div_const (a^2) using 1
  · rfl
  · simp only [id_eq]
    field_simp [ha.ne']
    ring

theorem moment_deriv (a u:ℝ) :
    HasDerivAt (fun t=>t*rho a t) (rho a u+u*(a*rho a u)) u := by
  convert (hasDerivAt_id u).mul (rho_deriv a u) using 1
  · rfl
  · simp

theorem moment_deriv_bound {a:ℝ} (ha:IsRoot a) {u:ℝ} (hu:u∈Set.Icc (0:ℝ) 1) :
    |rho a u+u*(a*rho a u)|≤3 := by
  have ha0 : 0<a := by linarith [ha.1]
  have hr : 0<rho a u := exp_pos _
  have hr1 : rho a u≤1 := exp_le_one_iff.mpr (by nlinarith [ha.2.1,hu.2,mul_nonneg ha0.le (show 0≤1-u by linarith [hu.2])])
  have hd := rho_deriv_bound ha hu
  rw [abs_of_pos (mul_pos ha0 hr)] at hd
  rw [abs_of_nonneg (add_nonneg hr.le (mul_nonneg hu.1 (mul_nonneg ha0.le hr.le)))]
  have hu' := mul_le_mul_of_nonneg_right hu.2 (mul_nonneg ha0.le hr.le)
  linarith

theorem rho_weighted_tendsto (hm:PublishedMertens) {a:ℝ} (ha:IsRoot a)
    {L v:ℕ→ℝ} {v0:ℝ} (hL:Tendsto L atTop atTop)
    (hv:∀ᶠ n in atTop,0≤v n ∧ v n≤1) (hlim:Tendsto v atTop (𝓝 v0)) :
    Tendsto (fun n=>weightedPrimeSum (L n) (v n) (rho a)/L n) atTop (𝓝 (profileCum a v0)) := by
  have ha0 : 0<a := by linarith [ha.1]
  have hc : Continuous (fun t=>a*rho a t) := by unfold rho; fun_prop
  have h := weighted_prime_tendsto hm (rho_deriv a) hc (profileCum_deriv ha0)
    (by norm_num : (0:ℝ)≤2) (fun t ht=>rho_deriv_bound ha ht) hL hv hlim
  have hz : profileCum a 0=0 := by simp [profileCum]
  simpa only [hz,sub_zero] using h

theorem moment_weighted_tendsto (hm:PublishedMertens) {a:ℝ} (ha:IsRoot a)
    {L v:ℕ→ℝ} {v0:ℝ} (hL:Tendsto L atTop atTop)
    (hv:∀ᶠ n in atTop,0≤v n ∧ v n≤1) (hlim:Tendsto v atTop (𝓝 v0)) :
    Tendsto (fun n=>weightedPrimeSum (L n) (v n) (fun u=>u*rho a u)/L n) atTop (𝓝 (profileFirst a v0)) := by
  have ha0 : 0<a := by linarith [ha.1]
  have hc : Continuous (fun t=>rho a t+t*(a*rho a t)) := by unfold rho; fun_prop
  have h := weighted_prime_tendsto hm (moment_deriv a) hc (profileFirst_deriv ha0)
    (by norm_num : (0:ℝ)≤3) (fun t ht=>moment_deriv_bound ha ht) hL hv hlim
  have hz : profileFirst a 0=0 := by simp [profileFirst,rho]
  simpa only [hz,sub_zero] using h

theorem profileFirst_one (a:ℝ) : profileFirst a 1=profileU a := by
  unfold profileFirst profileU rho
  rw [mul_one,show -2+a=a-2 by ring]

#print axioms lower_weighted_tendsto
#print axioms rho_weighted_tendsto
#print axioms moment_weighted_tendsto
end ErdosSarkozySharp
