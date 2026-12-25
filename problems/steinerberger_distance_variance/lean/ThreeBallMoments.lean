module

public import problems.steinerberger_distance_variance.lean.ProjectedKernel
public import problems.steinerberger_distance_variance.lean.AnnulusMoments
public import problems.steinerberger_distance_variance.lean.ShellKernel
public import problems.steinerberger_distance_variance.lean.SphereCoercivity
public import problems.steinerberger_distance_variance.lean.BallReduction
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments BallReduction
open scoped ENNReal

lemma row3_lo {q s : ℝ} (_hq : 0<q) (hs : 0≤s) (h : s≤q) :
  s^2*ProjectedKernel.mean3 s q = q*s^2+s^4/(3*q) := by
  by_cases he : s=q
  · subst s; simp [ProjectedKernel.mean3]; ring
  · rw [ProjectedKernel.mean3,ite_eq_right (not_le_of_gt (lt_of_le_of_ne h he))]; ring

lemma row3_hi {q s : ℝ} (hq : 0<q) (h : q≤s) :
  s^2*ProjectedKernel.mean3 s q = s^3+q^2*s/3 := by
  rw [ProjectedKernel.mean3,ite_eq_left h]
  have hs : s≠0 := (hq.trans_le h).ne'
  field_simp [hs]

lemma row3_first_integral {q : ℝ} (hq : 0<q) :
    ∫ s in (0:ℝ)..q, s^2*ProjectedKernel.mean3 s q = (2/5)*q^4 := by
  have H : (∫ s in (0:ℝ)..q, s^2*ProjectedKernel.mean3 s q) =
      ∫ s in (0:ℝ)..q, q*s^2+s^4/(3*q) := by
    apply intervalIntegral.integral_congr
    intro s hs; rw [uIcc_of_le hq.le] at hs; exact row3_lo hq hs.1 hs.2
  have I1 : IntervalIntegrable (fun s:ℝ => q*s^2) volume 0 q := (show Continuous (fun s:ℝ => q*s^2) from by fun_prop).intervalIntegrable 0 q
  have I2 : IntervalIntegrable (fun s:ℝ => s^4/(3*q)) volume 0 q := (show Continuous (fun s:ℝ => s^4/(3*q)) from by fun_prop).intervalIntegrable 0 q
  rw [H,intervalIntegral.integral_add I1 I2,intervalIntegral.integral_const_mul,intervalIntegral.integral_div,integral_pow,integral_pow]
  field_simp [hq.ne']; ring

lemma row3_second_integral {q : ℝ} (hq : 0<q) (hq1 : q≤1) :
    ∫ s in q..(1:ℝ), s^2*ProjectedKernel.mean3 s q = (1-q^4)/4+q^2*(1-q^2)/6 := by
  have H : (∫ s in q..(1:ℝ), s^2*ProjectedKernel.mean3 s q) =
      ∫ s in q..(1:ℝ), s^3+q^2*s/3 := by
    apply intervalIntegral.integral_congr
    intro s hs; rw [uIcc_of_le hq1] at hs; exact row3_hi hq hs.1
  have I1 : IntervalIntegrable (fun s:ℝ => s^3) volume q 1 := (show Continuous (fun s:ℝ => s^3) from by fun_prop).intervalIntegrable q 1
  have I2 : IntervalIntegrable (fun s:ℝ => q^2*s/3) volume q 1 := (show Continuous (fun s:ℝ => q^2*s/3) from by fun_prop).intervalIntegrable q 1
  rw [H,intervalIntegral.integral_add I1 I2,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,integral_id]
  ring

lemma row3_total {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    (3:ℝ)*(∫ s in (0:ℝ)..1, s^2*ProjectedKernel.mean3 s q) = 3/4+q^2/2-q^4/20 := by
  by_cases h : q=0
  · subst q
    have H : EqOn (fun s:ℝ => s^2*ProjectedKernel.mean3 s 0) (fun s => s^3) (uIcc 0 1) := by
      intro s hs
      have hs0 : 0≤s := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hs.1
      simp [ProjectedKernel.mean3,hs0]; ring
    rw [intervalIntegral.integral_congr H,integral_pow]; norm_num
  · have hq' := lt_of_le_of_ne hq (Ne.symm h)
    have I1 : IntervalIntegrable (fun s:ℝ => s^2*ProjectedKernel.mean3 s q) volume 0 q := by
      apply ((continuous_const.mul (continuous_id.pow 2)).add ((continuous_id.pow 4).div_const _)).intervalIntegrable _ _ |>.congr
      exact fun s hs => by rw [uIoc_of_le hq] at hs; exact (row3_lo hq' hs.1.le hs.2).symm
    have I2 : IntervalIntegrable (fun s:ℝ => s^2*ProjectedKernel.mean3 s q) volume q 1 := by
      apply ((continuous_id.pow 3).add ((continuous_const.mul continuous_id).div_const _)).intervalIntegrable _ _ |>.congr
      exact fun s hs => by rw [uIoc_of_le hq1] at hs; exact (row3_hi hq' hs.1.le).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals I1 I2, row3_first_integral hq', row3_second_integral hq' hq1]
    ring

section Geometry
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

lemma radial_ball_integral (μ : Measure E) [μ.IsAddHaarMeasure] (f : ℝ→ℝ) :
  (∫ x in ball (0:E) 1, f ‖x‖ ∂μ) = (Module.finrank ℝ E : ℝ)*μ.real (ball 0 1)*
    ∫ t in (0:ℝ)..1, t^(Module.finrank ℝ E-1)*f t := by
  let F : ℝ→ℝ := (Iio (1:ℝ)).indicator f
  have H : (ball (0:E) 1).indicator (fun x:E=>f ‖x‖) = fun x=>F ‖x‖ := by
    funext x
    by_cases h : ‖x‖<1
    · have hB : x∈ball (0:E) 1 := by simpa [mem_ball,dist_zero_right] using h
      simp [F,indicator_of_mem hB,indicator_of_mem (show ‖x‖∈Iio (1:ℝ) from h)]
    · have hB : x∉ball (0:E) 1 := by simpa [mem_ball,dist_zero_right] using h
      simp [F,indicator_of_notMem hB,indicator_of_notMem (show ‖x‖∉Iio (1:ℝ) from h)]
  rw [← integral_indicator measurableSet_ball,H,integral_fun_norm_addHaar μ F]
  simp only [nsmul_eq_mul,smul_eq_mul]
  have he : Set.EqOn (fun s:ℝ=>s^(Module.finrank ℝ E-1)*F s)
      ((Iio (1:ℝ)).indicator (fun s=>s^(Module.finrank ℝ E-1)*f s)) (Ioi 0) := by
    intro s _; by_cases h:s<1 <;> simp [F,h]
  rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iio]
  have hi : Ioi (0:ℝ) ∩ Iio 1 = Ioo 0 1 := by ext x; simp
  rw [hi,Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  ring

def ballPot3 (x:E) : ℝ := (∫ y in ball (0:E) 1,dist x y) / volume.real (ball (0:E) 1)

omit [Nontrivial E] in
lemma ballPot3_radial : Function.IsRadial (ballPot3 : E→ℝ) := by
  apply (Function.isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro g; ext x
  have he : MeasurableEmbedding g := g.toMeasurableEquiv.measurableEmbedding
  have H := g.measurePreserving.setIntegral_preimage_emb he (fun y=>dist (g x) y) (ball (0:E) 1)
  have eq : g ⁻¹' ball (0:E) 1 = ball (0:E) 1 := by ext y; simp [mem_ball,dist_zero_right]
  rw [eq] at H
  unfold ballPot3
  change (∫ y in ball (0:E) 1,dist (g x) y) / _ = (∫ y in ball (0:E) 1,dist x y)/_
  simp_rw [g.dist_map] at H
  rw [H]

omit [Nontrivial E] in
lemma angular_ball_average (e:E) (he:‖e‖=1) (t:ℝ) :
  (∫ y in ball (0:E) 1,sphericalDistanceKernel y t) =
   (volume : Measure E).toSphere.real univ * (∫ y in ball (0:E) 1,dist (Real.sqrt t • e) y) := by
  let B:=ball (0:E) 1
  let ρ:=(volume:Measure E).restrict B
  have : IsFiniteMeasure ρ := ⟨by simpa [ρ,B] using measure_ball_lt_top⟩
  let σ:=(volume:Measure E).toSphere
  have hn : Integrable (fun y:E=>‖y‖) ρ := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with y hy
    simpa [Real.norm_of_nonneg (norm_nonneg y),mem_ball,dist_zero_right] using (le_of_lt (by simpa [B,mem_ball,dist_zero_right] using hy) : ‖y‖≤1)
  have hj : Integrable (fun z : UnitSphere E × E=>dist (Real.sqrt t • (z.1:E)) z.2) (σ.prod ρ) := by
    refine ((integrable_const (Real.sqrt t)).add (hn.comp_snd σ)).mono' (by fun_prop) (ae_of_all _ fun z=>?_)
    change ‖dist (Real.sqrt t • (z.1:E)) z.2‖≤Real.sqrt t+‖z.2‖
    simpa [dist_eq_norm,norm_smul,abs_of_nonneg (Real.sqrt_nonneg _)] using norm_sub_le (Real.sqrt t • (z.1:E)) z.2
  have H := integral_integral_swap (μ:=σ) (ν:=ρ) (f:=fun u:UnitSphere E=>fun y:E=>dist (Real.sqrt t • (u:E)) y) hj
  have hr (u:UnitSphere E) : (∫ y in B,dist (Real.sqrt t • (u:E)) y) = (∫ y in B,dist (Real.sqrt t • e) y) := by
    have H := ballPot3_radial (E:=E) (a:=Real.sqrt t • (u:E)) (b:=Real.sqrt t • e) (by simp [norm_smul,he])
    unfold ballPot3 at H
    exact (div_left_inj₀ (unitvol_pos (volume:Measure E)).ne').mp H
  change (∫ u:UnitSphere E, (∫ y in B,dist (Real.sqrt t • (u:E)) y) ∂σ) = _ at H
  simp_rw [hr,integral_const,smul_eq_mul] at H
  exact H.symm

/-- The actual unit-ball potential for points inside the ball in dimension three.
Only the spherical-kernel identity is supplied externally to this radial calculation. -/
theorem three_ball_potential (hd : Module.finrank ℝ E=3) (e:E) (he:‖e‖=1)
    (hK : ∀ (y:E) (t:ℝ), sphericalDistanceKernel y t =
      (volume : Measure E).toSphere.real univ * ProjectedKernel.mean3 ‖y‖ (Real.sqrt t))
    (t:ℝ) (ht:0≤t) (ht1:t≤1) :
  ballPot3 (Real.sqrt t • e) = 3/4+t/2-t^2/20 := by
  have : NeZero ((volume:Measure E).toSphere) := ⟨Measure.toSphere_ne_zero _⟩
  have hσ := measureReal_univ_pos (μ:=(volume:Measure E).toSphere)
  have hv : 0 < (volume : Measure E).real (ball (0:E) 1) := unitvol_pos (volume:Measure E)
  have H := angular_ball_average e he t
  simp_rw [hK] at H
  rw [integral_const_mul] at H
  have H' := mul_left_cancel₀ hσ.ne' H
  unfold ballPot3
  rw [← H',radial_ball_integral (volume:Measure E) (fun s=>ProjectedKernel.mean3 s (Real.sqrt t)),hd]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub]
  have hq : Real.sqrt t≤1 := (Real.sqrt_le_one).2 ht1
  have Hr := row3_total (Real.sqrt_nonneg t) hq
  rw [Real.sq_sqrt ht,show Real.sqrt t^4=t^2 by calc
      _ = (Real.sqrt t^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ht]] at Hr
  calc
    _ = 3*(∫ s in (0:ℝ)..1,s^2*ProjectedKernel.mean3 s (Real.sqrt t)) := by field_simp [hv.ne']
    _ = _ := Hr

/-- Exact unit-ball mean distance in dimension three, reducing the only geometric
input to the actual angular-kernel identity. -/
theorem three_ball_mean (hd : Module.finrank ℝ E=3) (e:E) (he:‖e‖=1)
    (hK : ∀ (y:E) (t:ℝ), sphericalDistanceKernel y t =
      (volume : Measure E).toSphere.real univ * ProjectedKernel.mean3 ‖y‖ (Real.sqrt t)) :
  (∫ x in ball (0:E) 1, ballPot3 x) / volume.real (ball (0:E) 1) = 36/35 := by
  have hv : 0 < (volume : Measure E).real (ball (0:E) 1) := unitvol_pos (volume:Measure E)
  have H : Set.EqOn (ballPot3 : E→ℝ) (fun x=>3/4+‖x‖^2/2-‖x‖^4/20) (ball 0 1) := by
    intro x hx
    have hnorm : ‖x‖<1 := by simpa [mem_ball,dist_zero_right] using hx
    have hsq : ‖x‖^2≤1 := by nlinarith [mul_self_le_mul_self (norm_nonneg x) hnorm.le]
    have G := three_ball_potential hd e he hK (‖x‖^2) (sq_nonneg _) hsq
    rw [Real.sqrt_sq (norm_nonneg x)] at G
    have T : ballPot3 (‖x‖ • e)=ballPot3 x := ballPot3_radial (by simp [norm_smul,he])
    rw [T] at G
    simpa only [← pow_mul] using G
  rw [setIntegral_congr_fun measurableSet_ball H,radial_ball_integral (volume:Measure E) (fun r=>3/4+r^2/2-r^4/20),hd]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub]
  have Hi : (∫ r in (0:ℝ)..1, r^2*(3/4+r^2/2-r^4/20)) = 12/35 := by
    have F : (fun r:ℝ=>r^2*(3/4+r^2/2-r^4/20)) = fun r=> (3/4)*r^2+(1/2)*r^4-(1/20)*r^6 := by ext r; ring
    rw [F]
    have I1 : IntervalIntegrable (fun r:ℝ=>(3/4)*r^2) volume 0 1 := (show Continuous _ by fun_prop).intervalIntegrable 0 1
    have I2 : IntervalIntegrable (fun r:ℝ=>(1/2)*r^4) volume 0 1 := (show Continuous _ by fun_prop).intervalIntegrable 0 1
    have I3 : IntervalIntegrable (fun r:ℝ=>(1/20)*r^6) volume 0 1 := (show Continuous _ by fun_prop).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (I1.add I2) I3,intervalIntegral.integral_add I1 I2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow,integral_pow,integral_pow]
    norm_num
  rw [Hi]
  field_simp [hv.ne']
  ring
end Geometry
end DistanceVariance
#print axioms DistanceVariance.row3_total
#print axioms DistanceVariance.three_ball_potential
#print axioms DistanceVariance.three_ball_mean
