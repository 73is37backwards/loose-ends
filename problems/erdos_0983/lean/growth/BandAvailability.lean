module
public import problems.erdos_0983.lean.growth.BandArithmetic
public import problems.erdos_0983.lean.growth.LowerScalar
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- Availability of enough primes in all broad bands at once.  Only the
asymptotic lower band endpoint, rather than a uniform analytic premise, is used. -/
theorem broad_availability {d B w : ℕ→ℕ} {a C : ℝ} (ha : 0<a) (hC:0<C)
    (hlower : ∀ᶠ n in atTop, a * L n ≤ (B n-w n-2:ℕ))
    (hdiv : Tendsto (fun n => ((B n-w n-2:ℕ):ℝ)/L n) atTop atTop)
    (hupper : ∀ᶠ n in atTop, (d n:ℝ)≤C*X n ∧ (B n:ℝ)≤C*X n ∧ w n≤B n) :
    Tendsto (fun n=>B n-w n-2) atTop atTop ∧
    (∀ᶠ n in atTop, (d n:ℝ)≤(2:ℝ)^(B n-w n-2)/(20*((B n+w n+1:ℕ):ℝ))) := by
  have hl2 : 0<log (2:ℝ) := Real.log_pos (by norm_num)
  have hgrowR : Tendsto (fun n=>((B n-w n-2:ℕ):ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro A
    filter_upwards [hlower,(L_tendsto.const_mul_atTop ha).eventually_ge_atTop A] with n hh hA
    exact hA.trans hh
  have hgrow : Tendsto (fun n=>B n-w n-2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [hgrowR.eventually_ge_atTop (j:ℝ)] with n hn
    exact_mod_cast hn
  refine ⟨hgrow,?_⟩
  filter_upwards [hdiv.eventually_ge_atTop (3/log 2), hupper, L_tendsto.eventually_gt_atTop 0,
    X_tendsto.eventually_ge_atTop (max 1 (20*C*(2*C+1)))] with n hV hu hL hX
  obtain ⟨hd,hB,hw⟩ := hu
  have hX1 : 1≤X n := (le_max_left _ _).trans hX
  have hX2 : 20*C*(2*C+1)≤X n := (le_max_right _ _).trans hX
  have hE : 3*L n≤((B n-w n-2:ℕ):ℝ)*log 2 := by
    have H := (le_div_iff₀ hL).mp hV
    have H' := mul_le_mul_of_nonneg_right H hl2.le
    have H'' : (3/log 2)*L n*log 2=3*L n := by field_simp
    linarith only [H',H'']
  have hPow : (X n)^3≤(2:ℝ)^(B n-w n-2) := by
    apply (Real.log_le_log_iff (show 0<(X n)^3 by positivity) (show 0<(2:ℝ)^(B n-w n-2) by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    change (3:ℝ)*L n ≤ _
    exact hE
  have hwR : (w n:ℝ)≤B n := by exact_mod_cast hw
  have hCden : ((B n+w n+1:ℕ):ℝ)≤(2*C+1)*X n := by
    push_cast
    linarith
  apply (le_div_iff₀ (by positivity)).mpr
  refine le_trans ?_ hPow
  calc
    (d n:ℝ)*(20*((B n+w n+1:ℕ):ℝ)) ≤ (C*X n)*(20*((2*C+1)*X n)) := by gcongr
    _ = (20*C*(2*C+1))*(X n)^2 := by ring
    _ ≤ X n*(X n)^2 := mul_le_mul_of_nonneg_right hX2 (by positivity)
    _ = (X n)^3 := by ring

theorem lower_band_availability {S : ℕ→ℝ} {lam η : ℝ} (hlam:0<lam)
    (hη:0<η) (hη1:η<1) (hSt : Tendsto S atTop atTop)
    (hSX : Tendsto (fun n => S n/X n) atTop (𝓝 0))
    (hSL : Tendsto (fun n => S n/L n) atTop atTop) :
    let d := fun n => lowerDegree lam (X n) (S n)
    let B := fun n => lowerBand (X n) (d n)
    let w := fun n => lowerWidth η (B n)
    (∀ᶠ n in atTop, 2≤d n) ∧
    (∀ᶠ n in atTop, w n+2≤B n) ∧
    (∀ᶠ n in atTop, (2:ℕ)^(d n*B n)≤n) ∧
    (∀ᶠ n in atTop, (2:ℕ)^(B n+w n+1)≤n) ∧
    Tendsto (fun n=>B n-w n-2) atTop atTop ∧
    (∀ᶠ n in atTop, (d n:ℝ)≤(2:ℝ)^(B n-w n-2)/(20*((B n+w n+1:ℕ):ℝ))) := by
  let d := fun n => lowerDegree lam (X n) (S n)
  let B := fun n => lowerBand (X n) (d n)
  let w := fun n => lowerWidth η (B n)
  have hl2 : 0<log (2:ℝ) := Real.log_pos (by norm_num)
  obtain ⟨hd,hB,_,hBS⟩ := lower_scale_limits hlam hSt hSX
  change Tendsto (fun n => (d n:ℝ)) atTop atTop at hd
  change Tendsto (fun n => (B n:ℝ)) atTop atTop at hB
  change Tendsto (fun n => (B n:ℝ)*log 2/S n) atTop (𝓝 (1/lam)) at hBS
  have hwup : ∀ n, (w n:ℝ)≤η*B n := fun n => Nat.floor_le (by positivity)
  have hwB : ∀ n, w n≤B n := by
    intro n
    have H := (hwup n).trans (mul_le_of_le_one_left (by positivity) hη1.le)
    exact_mod_cast H
  have hd2 : ∀ᶠ n in atTop, 2≤d n := by
    filter_upwards [hd.eventually_ge_atTop 2] with n hn
    exact_mod_cast hn
  have hw2 : ∀ᶠ n in atTop, w n+2≤B n := by
    filter_upwards [hB.eventually_ge_atTop (2/(1-η))] with n hn
    have H := (div_le_iff₀ (sub_pos.mpr hη1)).mp hn
    have J : (w n:ℝ)+2≤B n := by nlinarith only [H,hwup n]
    exact_mod_cast J
  have hcut : ∀ᶠ n in atTop, (1-η)/2*(B n:ℝ)≤((B n-w n-2:ℕ):ℝ) := by
    filter_upwards [hB.eventually_ge_atTop (4/(1-η)),hw2] with n hn hw
    have H := (div_le_iff₀ (sub_pos.mpr hη1)).mp hn
    rw [Nat.cast_sub (by omega : 2≤B n-w n),Nat.cast_sub (hwB n)]
    norm_num
    nlinarith only [H,hwup n]
  let c := 1/(2*lam*log 2)
  have hc : 0<c := by dsimp [c]; positivity
  have hBSlo : ∀ᶠ n in atTop, c*S n≤(B n:ℝ) := by
    have H : 1/(2*lam)<1/lam := by gcongr; linarith
    filter_upwards [hBS.eventually_const_lt H,hSt.eventually_gt_atTop 0] with n hn hs
    have J := (lt_div_iff₀ hs).mp hn
    apply le_of_lt
    apply lt_of_mul_lt_mul_right _ hl2.le
    have E : c*S n*log 2=1/(2*lam)*S n := by dsimp [c]; field_simp [hlam.ne',hl2.ne']
    rw [E]
    exact J
  let a := (1-η)/2*c
  have ha : 0<a := by dsimp [a]; positivity
  have hcutS : ∀ᶠ n in atTop, a*S n≤((B n-w n-2:ℕ):ℝ) := by
    filter_upwards [hcut,hBSlo] with n h1 h2
    have H : a*S n≤(1-η)/2*(B n:ℝ) := by dsimp [a]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity : 0≤(1-η)/2)
    exact H.trans h1
  have hcutL : Tendsto (fun n=>((B n-w n-2:ℕ):ℝ)/L n) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro A
    filter_upwards [hcutS,(hSL.const_mul_atTop ha).eventually_ge_atTop A,L_tendsto.eventually_gt_atTop 0] with n hn hA hL
    apply hA.trans
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hn hL.le
  have hcut1 : ∀ᶠ n in atTop, 1*L n≤((B n-w n-2:ℕ):ℝ) := by
    filter_upwards [hcutL.eventually_ge_atTop 1,L_tendsto.eventually_gt_atTop 0] with n hn hL
    exact (le_div_iff₀ hL).mp hn
  have hBX : Tendsto (fun n => (B n:ℝ)*log 2/X n) atTop (𝓝 0) := by
    have H := hBS.mul hSX
    apply (show Tendsto (fun n => (B n:ℝ)*log 2/S n*(S n/X n)) atTop (𝓝 0) by simpa using H).congr'
    filter_upwards [hSt.eventually_gt_atTop 0] with n hs
    field_simp [hs.ne']
  let C := max lam (1/log 2)
  have hC : 0<C := hlam.trans_le (le_max_left _ _)
  have hu : ∀ᶠ n in atTop, (d n:ℝ)≤C*X n ∧ (B n:ℝ)≤C*X n ∧ w n≤B n := by
    filter_upwards [hSt.eventually_ge_atTop 1,X_tendsto.eventually_gt_atTop 0,hBX.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hs hx hbx
    refine ⟨?_,?_,hwB n⟩
    · have H : (d n:ℝ)≤lam*X n/S n := Nat.floor_le (by positivity)
      refine H.trans ?_
      apply (div_le_iff₀ (by positivity : 0<S n)).mpr
      have J := mul_le_mul_of_nonneg_right (le_max_left lam (1/log 2)) hx.le
      have J' := mul_le_mul_of_nonneg_left hs (show 0≤C*X n by positivity)
      nlinarith only [J,J']
    · have H := (div_lt_iff₀ hx).mp hbx
      have J := (le_max_right lam (1/log 2))
      have J' := (div_le_iff₀ hl2).mp J
      have J'' := mul_le_mul_of_nonneg_right J' hx.le
      apply le_of_lt
      apply (lt_of_mul_lt_mul_right _ hl2.le)
      nlinarith only [H,J'']
  obtain ⟨hg,hlg⟩ := broad_availability (a:=1) (by norm_num) hC hcut1 hcutL hu
  refine ⟨hd2,hw2,?_,?_,hg,hlg⟩
  · filter_upwards [hd2,X_tendsto.eventually_gt_atTop 0] with n hd hx
    have hdR : 0<(d n:ℝ) := by exact_mod_cast (show 0<d n by omega)
    have hb : (B n:ℝ)≤X n/((d n:ℝ)*log 2) := Nat.floor_le (by positivity)
    have H := (le_div_iff₀ (mul_pos hdR hl2)).mp hb
    have hn : 0<(n:ℝ) := by
      by_cases h : n=0
      · simp [X,h] at hx
      · exact_mod_cast Nat.pos_of_ne_zero h
    have H' : log ((2:ℝ)^(d n*B n))≤log (n:ℝ) := by rw [Real.log_pow]; push_cast; change _ ≤ X n; nlinarith only [H]
    exact_mod_cast (Real.log_le_log_iff (by positivity) hn).mp H'
  · filter_upwards [hBX.eventually_lt_const (show (0:ℝ)<1/4 by norm_num),X_tendsto.eventually_ge_atTop (2*log 2)] with n hbx hx
    have hx0 : 0<X n := lt_of_lt_of_le (by positivity) hx
    have H := (div_lt_iff₀ hx0).mp hbx
    have HW : (w n:ℝ)≤B n := by exact_mod_cast hwB n
    have J := mul_le_mul_of_nonneg_right HW hl2.le
    have hn : 0<(n:ℝ) := by
      by_cases h : n=0
      · simp [X,h] at hx0
      · exact_mod_cast Nat.pos_of_ne_zero h
    have H' : log ((2:ℝ)^(B n+w n+1))≤log (n:ℝ) := by rw [Real.log_pow]; push_cast; change _ ≤ X n; nlinarith only [H,J,hx]
    exact_mod_cast (Real.log_le_log_iff (by positivity) hn).mp H'

#print axioms broad_availability
#print axioms lower_band_availability
end Erdos983Intermediate.Growth
