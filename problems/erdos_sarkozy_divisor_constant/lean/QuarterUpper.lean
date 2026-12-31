module
public import problems.erdos_sarkozy_divisor_constant.lean.QuarterDivisor
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical
set_option autoImplicit false

/-- Finite sampling moments imply the sharp pointwise upper family.
The exact good-event construction is discharged in a separate module. -/
theorem pointwise_upper_of_sampling {δ:ℝ} (hδ:0<δ)
    (hsample:∀ κ>0,∀ η>0,η<1→∀ B>0,
      ∀ᶠ n in atTop,∃ P:Finset ℕ,
        let M:=κ*sqrt (ell n)
        (∀p∈P,Nat.Prime p) ∧ (∀p∈P,B≤ell n-ell p) ∧
        1-η≤log (normalizer P (quarterTilt M n))/M ∧
        log (normalizer P (quarterTilt M n))/M≤1+η ∧
        (1/2:ℝ)≤eventMass P (profileTilted (quarterTilt M n)) (quarterGood n M η)) :
    PointwiseUpper δ := by
  intro κ hκ ε hε
  let η:=min (1/4) (ε/(16*(κ+κ^2+1)))
  have hη : 0<η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη1 : η≤1/4 := min_le_left _ _
  have hη' : η<1 := by linarith
  have hη2 : η≤ε/(16*(κ+κ^2+1)) := min_le_right _ _
  have hmargin := (le_div_iff₀ (show 0<16*(κ+κ^2+1) by positivity)).mp hη2
  have hsmall1 : 2*η*κ<ε/2 := by
    nlinarith only [hmargin,mul_nonneg hη.le (sq_nonneg κ),hη]
  have hsmall2 : 3*η*κ^2<ε/2 := by
    nlinarith only [hmargin,mul_nonneg hη.le hκ.le,hη]
  let B:=max 1 (log (1+δ)/η)
  have hB : 0<B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB' : log (1+δ)/B≤η := by
    apply (div_le_iff₀ hB).mpr
    exact (div_le_iff₀ hη).mp (le_max_right _ _) |>.trans_eq (mul_comm _ _)
  have hst := Real.tendsto_sqrt_atTop.comp ell_top
  filter_upwards [hsample κ hκ η hη hη' B hB,ell_top.eventually_gt_atTop 0,
    hst.eventually_gt_atTop (2*log 2/ε),ell_top.eventually_gt_atTop (2/ε),
    eventually_ge_atTop (2:ℕ)] with n hs hL hlarge hlarge2 hn
  let M := κ*sqrt (ell n)
  have hM : 0<M := mul_pos hκ (sqrt_pos.mpr hL)
  obtain ⟨P,hP,hmin,hZlo,hZhi,hMass⟩:=hs
  let A : Set ℕ := quarterFamily n P M η
  refine ⟨A,?_ ,?_ ,?_⟩
  · exact quarter_family_subset hP
  · have hHam := quarter_harmonic_sandwich P hP hM hMass
    have Hlo := (le_div_iff₀ hM).mp hZlo
    have Hhi := (div_le_iff₀ hM).mp hZhi
    have hHlo : (2-2*η)*M-log 2≤log (H A n) := by
      nlinarith [hHam.1,Hlo]
    have hHhi : log (H A n)≤(2+2*η)*M := by
      nlinarith [hHam.2,Hhi]
    rw [abs_lt]
    have hsq : 0<sqrt (ell n) := sqrt_pos.mpr hL
    constructor
    · have hJ := (div_lt_iff₀ hε).mp hlarge
      change 2*log 2<sqrt (ell n)*ε at hJ
      have hBnd : (-ε+2*κ)*sqrt (ell n)<log (H A n) := by
        have J := mul_lt_mul_of_pos_right hsmall1 hsq
        dsimp [M] at hHlo
        nlinarith only [J,hJ,hHlo]
      have J := (lt_div_iff₀ hsq).mpr hBnd
      linarith
    · have hBnd : log (H A n)<(ε+2*κ)*sqrt (ell n) := by
        have J := mul_lt_mul_of_pos_right hsmall1 hsq
        dsimp [M] at hHhi
        nlinarith only [J,hHhi,mul_pos hε hsq]
      have J := (div_lt_iff₀ hsq).mpr hBnd
      linarith
  · have HD := quarter_divisor_log_bound hδ hn P hM hη.le hB hP hmin
    have hM2 : M^2=κ^2*ell n := by unfold M; rw [mul_pow,Real.sq_sqrt hL.le]
    have hC : (1+η)*M^2*(1+log (1+δ)/B)≤(1+3*η)*κ^2*ell n := by
      rw [hM2]
      have H := mul_le_mul_of_nonneg_left (show 1+log (1+δ)/B≤1+η by linarith) (show 0≤(1+η)*(κ^2*ell n) by positivity)
      have J : (1+η)*(1+η)≤1+3*η := by nlinarith [mul_nonneg hη.le (show 0≤1-η by linarith)]
      calc
        _≤(1+η)*(κ^2*ell n)*(1+η) := H
        _=(1+η)*(1+η)*(κ^2*ell n) := by ring
        _≤(1+3*η)*(κ^2*ell n) := mul_le_mul_of_nonneg_right J (by positivity)
        _=_ := by ring
    have hJ := (div_lt_iff₀ hε).mp hlarge2
    have J := mul_lt_mul_of_pos_right hsmall2 hL
    apply (div_le_iff₀ hL).mpr
    nlinarith only [HD,hC,hJ,J]

#print axioms pointwise_upper_of_sampling
end ErdosSarkozySharp
