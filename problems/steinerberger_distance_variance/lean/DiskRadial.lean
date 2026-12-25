module

public import problems.steinerberger_distance_variance.lean.DiskPotential
public import problems.steinerberger_distance_variance.lean.ShellKernel

@[expose] public section

noncomputable section
open MeasureTheory Set Real Metric Function
open DistanceVariance.PlanarGini
namespace DistanceVariance.DiskSlice

private def Ω := Ioc (-π/2) (π/2)
private def angles : Measure ℝ := volume.restrict Ω
private instance : IsFiniteMeasure angles := ⟨by simp [angles,Ω]⟩
private instance : IsFiniteMeasure ((volume:Measure ℂ).restrict B) := ⟨by simp [B]⟩
private lemma disk_preserves (g:ℂ ≃ₗᵢ[ℝ] ℂ) : g ⁻¹' B = B := by ext x; simp [B,mem_ball]
lemma disk_projection (θ:ℝ) (F:ℝ→ℝ) : (∫ x in B, F (projection θ x)) = ∫ x in B, F x.re := by
  let g:=rotation (Circle.exp (-θ))
  have he : MeasurableEmbedding g := g.toMeasurableEquiv.measurableEmbedding
  have H := g.measurePreserving.setIntegral_preimage_emb he (fun z:ℂ=>F z.re) B
  rw [disk_preserves] at H
  have hpt (z:ℂ) : (g z).re = projection θ z := by
    change (Complex.exp ((-θ:ℝ)*Complex.I)*z).re = _
    simp [Complex.mul_re,Complex.exp_re,Complex.exp_im,projection]
  simpa only [hpt] using H

def raw (z:ℂ) : ℝ := ∫ y in B, dist z y
lemma raw_radial : Function.IsRadial raw := by
  apply (isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro g; ext z
  have H := g.measurePreserving.setIntegral_preimage_emb g.toMeasurableEquiv.measurableEmbedding (fun y=>dist (g z) y) B
  simpa only [disk_preserves,LinearIsometryEquiv.dist_map,comp_apply,raw] using H.symm
lemma proj_sub' (θ:ℝ) (x y:ℂ): projection θ (x-y)=projection θ x-projection θ y := by simp [projection]; ring
private lemma proj_norm (θ:ℝ) (z:ℂ) : |projection θ z| ≤ ‖z‖ := by
  have e : projection θ z = ‖z‖*cos (θ-z.arg) := by rw [projection,Real.cos_sub,←Complex.norm_mul_cos_arg z,←Complex.norm_mul_sin_arg z]; ring
  rw [e,abs_mul,abs_norm]; exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
private lemma proj_fubini (r:ℝ) : (∫ θ, H (cos θ*r) ∂angles)=2*raw (r:ℂ) ∧ Integrable (fun θ=>H (cos θ*r)) angles := by
  let ν:Measure ℂ:=volume.restrict B
  let f:=fun (x:ℂ) (θ:ℝ)=>|projection θ ((r:ℂ)-x)|
  have hi : Integrable (Function.uncurry f) (ν.prod angles) := by
    have H1 : Integrable (fun z:ℂ=>‖(r:ℂ)-z‖) ν := ((by fun_prop : Continuous (fun z:ℂ=>‖(r:ℂ)-z‖)).continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
    apply (H1.comp_fst angles).mono' (by dsimp [f,uncurry]; fun_prop [projection]) (ae_of_all _ fun z=>?_)
    simpa [f,uncurry] using (proj_norm z.2 ((r:ℂ)-z.1))
  have he (θ:ℝ) : (∫ x:ℂ, f x θ ∂ν) = H (cos θ*r) := by
    have eq (x:ℂ) : f x θ = |cos θ*r - projection θ x| := by unfold f; rw [proj_sub']; simp [projection]
    simp_rw [eq]; exact disk_projection θ (fun q=>|cos θ*r-q|)
  have hp (x:ℂ) : (∫ θ, f x θ ∂angles) = 2*dist (r:ℂ) x := by simpa only [angles,Ω,f,dist_eq_norm] using (angular_linear_moments ((r:ℂ)-x)).1
  have HF := integral_integral_swap (μ:=ν) (ν:=angles) (f:=f) hi
  have HG:=hi.integral_prod_right
  simp_rw [he,hp] at HF; rw [integral_const_mul] at HF
  refine ⟨HF.symm,?_⟩
  change Integrable (fun θ=>∫ x, f x θ ∂ν) angles at HG
  simpa only [he] using HG
/-- Disk average distance, with true normalization by its area. -/
def diskG (t:ℝ) : ℝ := raw ((Real.sqrt t:ℝ):ℂ)/π
lemma diskG_at (z:ℂ): diskG (‖z‖^2) = raw z/π := by
  unfold diskG; rw [Real.sqrt_sq (norm_nonneg _),raw_radial (a:=((‖z‖:ℝ):ℂ)) (b:=z) (by simp)]
/-- The actual, normalized planar disk potential is 1/2-Lipschitz from above in squared radius. -/
theorem diskG_slope (s t:ℝ) (hs:0≤s) (hst:s≤t) : diskG t-diskG s ≤ (t-s)/2 := by
  let a:=sqrt t; let b:=sqrt s
  obtain ⟨Ha,ia⟩:=proj_fubini a
  obtain ⟨Hb,ib⟩:=proj_fubini b
  have iC : Integrable (fun θ=>(cos θ)^2) angles := ((continuous_cos.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have cos2 : (∫ θ, (cos θ)^2 ∂angles) = π/2 := by simpa [projection,angles,Ω] using (angular_linear_moments (1:ℂ)).2
  have hineq : (∫ θ, H (cos θ*a)-H (cos θ*b) ∂angles) ≤ ∫ θ,(2*(t-s))*(cos θ)^2 ∂angles := by
    apply integral_mono_ae (ia.sub ib) (iC.const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet Ω from measurableSet_Ioc)] with θ hθ
    have hc : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc (by simpa [Ω,neg_div] using (Ioc_subset_Icc_self hθ))
    have G:= H_increment (cos θ*a) (cos θ*b) (mul_nonneg hc (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst) hc)
    have at2 : a^2=t:=Real.sq_sqrt (hs.trans hst); have bs2 : b^2=s:=Real.sq_sqrt hs
    rw [mul_pow,mul_pow,at2,bs2] at G; change H (cos θ*a)-H (cos θ*b) ≤ 2*(t-s)*(cos θ)^2; nlinarith only [G]
  rw [integral_sub ia ib,Ha,Hb,integral_const_mul,cos2] at hineq
  unfold diskG; apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [←sub_div,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos]; nlinarith only [hineq]
#print axioms diskG_slope
end DistanceVariance.DiskSlice
