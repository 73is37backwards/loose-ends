module
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

theorem positive_records_lower {A:Set ℕ} (hA:Tendsto (H A) atTop atTop)
    {θ δ b g τ:ℝ} (hθ:0<θ) (hθ1:θ<1) (hδ:0<δ) (hb:0<b)
    (hg:b*δ^2<g) (hτ0:0<τ) (hτ:τ<θ*δ)
    (hup:∀ ε>0,∀ᶠ n in atTop,densityRatio A n<δ+ε)
    (hlow:∀ c<δ,∃ᶠ n in atTop,c<densityRatio A n)
    (hgate:∀ᶠ n in atTop,τ*ell n<log (H A (lowerCut θ n))→g*(ell n)^2≤log (D A n:ℝ)) :
    ∃ᶠ n in atTop,b<score A n := by
  let c := (max 0 (τ/θ)+δ)/2
  have hc : c<δ := by dsimp [c]; have := max_lt hδ ((div_lt_iff₀ hθ).mpr (show τ<δ*θ by linarith)); linarith
  have hc0 : 0<c := by dsimp [c]; linarith [le_max_left (0:ℝ) (τ/θ)]
  have hcτ : τ/θ<c := by dsimp [c]; linarith [le_max_right (0:ℝ) (τ/θ), (div_lt_iff₀ hθ).mpr (show τ<δ*θ by linarith)]
  let η := min 1 ((g-b*δ^2)/(2*b*(2*δ+1)))
  have hη : 0<η := lt_min one_pos (div_pos (sub_pos.mpr hg) (by positivity))
  have hη1 : η≤1 := min_le_left _ _
  have hη2 : η≤(g-b*δ^2)/(2*b*(2*δ+1)) := min_le_right _ _
  have hη2' := (le_div_iff₀ (show 0<2*b*(2*δ+1) by positivity)).mp hη2
  have hmargin : b*(δ+η)^2<g := by
    have H := mul_nonneg (show 0≤b*η by positivity) (show 0≤1-η by linarith)
    nlinarith only [H,hη2',hg]
  have hgate' : ∀ᶠ y in atTop,c<densityRatio A y→b<score A (lowerLift θ y) := by
    filter_upwards [lowerLift_hit hθ hθ1,
      (lowerLift_top hθ).eventually hgate,(lowerLift_top hθ).eventually (hup η hη),
      (lowerLift_top hθ).eventually (ell_top.eventually_gt_atTop 0),
      (lowerLift_top hθ).eventually ((logH_top hA).eventually_gt_atTop 0),
      ell_top.eventually_gt_atTop 0,lowerLift_ell_ratio hθ |>.eventually_lt_const
        (show 1/θ<c/τ by apply (lt_div_iff₀ hτ0).mpr; rw [one_div,mul_comm,←div_eq_mul_inv]; exact hcτ)] with y hh he hu hel hH hy hr
    intro hyc
    have H1 : τ*ell (lowerLift θ y)<c*ell y := by
      have J := (div_lt_iff₀ hy).mp hr
      have K := mul_lt_mul_of_pos_left J hτ0
      rw [←mul_assoc,mul_div_cancel₀ _ hτ0.ne'] at K
      exact K
    have H2 : c*ell y<log (H A y) := (lt_div_iff₀ hy).mp hyc
    have hlog : log (H A y)≤log (H A (lowerCut θ (lowerLift θ y))) :=
      Real.log_le_log (by
        have h := H_nonneg A y
        by_contra! h'
        have : H A y=0 := by linarith
        rw [this,log_zero] at H2
        nlinarith) (H_mono A hh.2)
    have hD := he (H1.trans (H2.trans_le hlog))
    have hH' : log (H A (lowerLift θ y))<(δ+η)*ell (lowerLift θ y) :=
      (div_lt_iff₀ hel).mp hu
    have hsq : (log (H A (lowerLift θ y)))^2<((δ+η)*ell (lowerLift θ y))^2 := by
      exact sq_lt_sq' (by linarith) hH'
    apply (lt_div_iff₀ (sq_pos_of_pos hH)).mpr
    have HM := mul_lt_mul_of_pos_right hmargin (sq_pos_of_pos hel)
    calc
      b*log (H A (lowerLift θ y))^2 < b*((δ+η)*ell (lowerLift θ y))^2 := mul_lt_mul_of_pos_left hsq hb
      _ = (b*(δ+η)^2)*(ell (lowerLift θ y))^2 := by ring
      _ < g*(ell (lowerLift θ y))^2 := HM
      _ ≤ log (D A (lowerLift θ y):ℝ) := hD
  exact (lowerLift_top hθ).frequently (hlow c hc |>.and_eventually hgate' |>.mono (fun y H=>H.2 H.1))

end ErdosSarkozySharp
