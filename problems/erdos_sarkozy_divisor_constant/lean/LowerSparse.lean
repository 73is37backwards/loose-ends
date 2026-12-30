module
public import problems.erdos_sarkozy_divisor_constant.lean.LowerSparseRecords
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

theorem sparse_records_lower {A:Set ℕ} (hA:Tendsto (H A) atTop atTop)
    {θ c b:ℝ} (hθ:0<θ) (hθ1:θ<1) (hc:0<c) (hb:0<b)
    (hz:∀ ε>0,∀ᶠ n in atTop,densityRatio A n<ε)
    (hlarge:∃ᶠ n in atTop,sqrt (ell n)<log (H A n))
    (hgate:∀ᶠ n in atTop,∀ h:ℝ,θ/4*sqrt (ell n)<h→h/ell n<θ/4→
      h≤log (H A (lowerCut θ n))→ c*h*ell n/log (2*ell n/h)≤log (D A n:ℝ)) :
    ∃ᶠ n in atTop,b<score A n := by
  let r : ℕ→ℝ := fun y=>log (H A y)/ell (lowerLift θ y)
  have hzero : Tendsto (densityRatio A) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    exact ⟨fun x hx=>(densityRatio_bound hA).mono (fun _ H=>hx.trans_le H.1),hz⟩
  have hr : Tendsto r atTop (𝓝 0) := by
    have H := hzero.div (lowerLift_ell_ratio hθ) (by positivity : 1/θ≠0)
    simp only [zero_div] at H
    apply H.congr'
    filter_upwards [ell_top.eventually_gt_atTop 0,(ell_top.comp (lowerLift_top hθ)).eventually_gt_atTop 0] with n hn hm
    change 0<ell (lowerLift θ n) at hm
    change (log (ErdosSarkozySharp.H A n)/ell n)/(ell (lowerLift θ n)/ell n)=log (ErdosSarkozySharp.H A n)/ell (lowerLift θ n)
    field_simp [hn.ne',hm.ne']
  have hrpos : ∀ᶠ y in atTop,0<r y := by
    filter_upwards [(logH_top hA).eventually_gt_atTop 0,(ell_top.comp (lowerLift_top hθ)).eventually_gt_atTop 0] with y H J
    exact div_pos H J
  have hrt : Tendsto r atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr,hrpos⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hrt
  have h2 := hinv.const_mul_atTop (show (0:ℝ)<2 by norm_num)
  have hsmall : Tendsto (fun y=>r y*log (2/r y)) atTop (𝓝 0) := by
    have H := (Real.isLittleO_log_id_atTop.comp_tendsto h2).tendsto_div_nhds_zero.const_mul (2:ℝ)
    simp only [mul_zero] at H
    apply H.congr'
    filter_upwards [hrpos] with y H
    change 2*(log (2*(r y)⁻¹)/(2*(r y)⁻¹))=r y*log (2/r y)
    rw [←div_eq_mul_inv]
    field_simp [H.ne']
  have hcarrier : ∀ᶠ y in atTop, (sqrt (ell y)/2<log (H A y) ∧
      ∀ x≥y,densityRatio A x≤2*densityRatio A y)→ b<score A (lowerLift θ y) := by
    filter_upwards [lowerLift_hit hθ hθ1,
      (lowerLift_top hθ).eventually hgate,(lowerLift_top hθ).eventually ((logH_top hA).eventually_gt_atTop 0),
      ell_top.eventually_gt_atTop 0,(ell_top.comp (lowerLift_top hθ)).eventually_gt_atTop 0,
      hr.eventually_lt_const (show 0<θ/4 by positivity),
      hsmall.eventually_lt_const (show 0<c*θ^2/(16*b) by positivity),
      (lowerLift_ell_ratio hθ).eventually_lt_const (show 1/θ<2/θ by gcongr; norm_num)] with y hhit hgate hH hy hx hratio hsmall hscale
    rintro ⟨hh,hrec⟩
    let x := lowerLift θ y
    let h := log (H A y)
    have hpos : 0<h := lt_of_le_of_lt (by positivity) hh
    have hcut : θ/4*sqrt (ell x)<h := by
      have H := (div_lt_iff₀ hy).mp hscale
      have J : θ^2/4*ell x≤ell y := by
        have K := mul_le_mul_of_nonneg_left H.le (show 0≤θ^2/4 by positivity)
        rw [←mul_assoc] at K
        have Q : θ^2/4*(2/θ)=θ/2 := by field_simp; ring
        rw [Q] at K
        exact K.trans (mul_le_of_le_one_left hy.le (by linarith))
      have K := Real.sqrt_le_sqrt J
      rw [Real.sqrt_mul (by positivity),show sqrt (θ^2/4)=θ/2 by
        rw [show θ^2/4=(θ/2)^2 by ring,Real.sqrt_sq (by positivity)]] at K
      linarith
    have hHupper : log (H A x)≤4*h/θ := by
      have H := hrec x hhit.1
      change log (ErdosSarkozySharp.H A x)/ell x≤2*(h/ell y) at H
      have H' := (div_le_iff₀ hx).mp H
      rw [←mul_div_assoc,div_mul_eq_mul_div] at H'
      have J := (le_div_iff₀ hy).mp H'
      have K := (div_lt_iff₀ hy).mp hscale
      change ell x<2/θ*ell y at K
      have K' := mul_lt_mul_of_pos_left K (show 0<2*h by positivity)
      have Q : 2*h*(2/θ*ell y)=(4*h/θ)*ell y := by ring
      rw [Q] at K'
      exact (mul_le_mul_iff_left₀ hy).mp (J.trans K'.le)
    have hHcut : h≤log (H A (lowerCut θ x)) := by
      apply Real.log_le_log
      · have hnH := H_nonneg A y
        by_contra! h'
        have : H A y=0 := by linarith
        rw [show h=log (H A y) from rfl,this,log_zero] at hpos
        norm_num at hpos
      · exact H_mono A hhit.2
    have hD := hgate h hcut hratio hHcut
    have hlog : 0<log (2*ell x/h) := by
      apply Real.log_pos
      apply (lt_div_iff₀ hpos).mpr
      have H := (div_lt_iff₀ hx).mp hratio
      change h<θ/4*ell x at H
      nlinarith
    have hs : h*log (2*ell x/h)<c*θ^2/(16*b)*ell x := by
      change (h/ell x)*log (2/(h/ell x))<_ at hsmall
      rw [div_div_eq_mul_div] at hsmall
      have H := (div_lt_iff₀ hx).mp (by rwa [div_mul_eq_mul_div] at hsmall)
      exact H
    have hHsq : (log (H A x))^2≤(4*h/θ)^2 := by
      exact sq_le_sq' (by linarith) hHupper
    apply (lt_div_iff₀ (sq_pos_of_pos hH)).mpr
    apply (mul_le_mul_of_nonneg_left hHsq hb.le).trans_lt
    apply LT.lt.trans_le _ hD
    apply (lt_div_iff₀ hlog).mpr
    have K := (mul_lt_mul_of_pos_left hs (show 0<16*b*h by positivity))
    have J := (mul_lt_mul_of_pos_right K (show 0<1/θ^2 by positivity))
    field_simp [hθ.ne',hb.ne'] at J ⊢
    nlinarith
  exact (lowerLift_top hθ).frequently ((sparse_records hA hlarge).and_eventually hcarrier |>.mono (fun _ H=>H.2 H.1))

end ErdosSarkozySharp
