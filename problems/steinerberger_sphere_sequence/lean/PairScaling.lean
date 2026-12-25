module

public import problems.steinerberger_sphere_sequence.lean.SymmetricPair

@[expose] public section


noncomputable section
namespace SphereSequence
open Set Metric
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma symDiff_precomp_smul (e d x:E) (f:E→ℝ) (c k:ℝ) :
    symDiff e d (fun x=>k*f (c • x)) x=k*symDiff (c•e) (c•d) f (c•x) := by
  simp only [symDiff,smul_add,smul_sub]; ring

omit [FiniteDimensional ℝ E] in
lemma powerNorm_rescale (α:ℝ) {r:ℝ} (hr:0<r) (x:E) :
    powerNorm α x=r^α*powerNorm α (r⁻¹•x) := by
  unfold powerNorm
  rw [← Real.mul_rpow hr.le (norm_nonneg _),norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  congr 1
  rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

omit [FiniteDimensional ℝ E] in
lemma symDiff_pair_scale (α:ℝ) {r:ℝ} (hr:0<r) (z e d f g:E) :
    symDiff e d (symDiff f g (powerNorm α)) z =
      r^α * symDiff (r⁻¹•e) (r⁻¹•d) (symDiff (r⁻¹•f) (r⁻¹•g) (powerNorm α)) (r⁻¹•z) := by
  have h : symDiff f g (powerNorm α : E→ℝ)=fun x=>r^α*symDiff (r⁻¹•f) (r⁻¹•g) (powerNorm α) (r⁻¹•x) := by
    funext x
    rw [← symDiff_precomp_smul f g]
    exact congrArg (fun F=>symDiff f g F x) (funext (powerNorm_rescale α hr))
  rw [h,symDiff_precomp_smul]

lemma pair_scalar_bound {L r h:ℝ} (hL:1≤L) (hr:0<r) (hr2:r≤2) :
    (L*h^2/r)^2 + (L*h^2/r)*(L*h/r)^2 + (L*h/r)^4/4 ≤ 7*L^4*h^4/r^4 := by
  have hL0:0≤L := by linarith
  have rB:r^2≤4 := by nlinarith
  have LL:L^2≤L^4 := by nlinarith [sq_nonneg (L^2-1),mul_nonneg (show 0≤L^2 by positivity) (show 0≤L^2-1 by nlinarith)]
  have LLL:L^3≤L^4 := by nlinarith [mul_nonneg (show 0≤L^3 by positivity) (show 0≤L-1 by linarith)]
  have T : L^2*r^2 + L^3*r + L^4/4 ≤ 7*L^4 := by
    nlinarith only [mul_le_mul_of_nonneg_left rB (show 0≤L^2 by positivity),
      mul_le_mul_of_nonneg_left hr2 (show 0≤L^3 by positivity),LL,LLL]
  apply (mul_le_mul_iff_right₀ (pow_pos hr 4)).mp
  convert mul_le_mul_of_nonneg_right T (show 0≤h^4 by positivity) using 1 <;> field_simp [hr.ne']

/-- Universal double symmetric difference bound. Chart curvature appears only
    through the small shifts e and f of the symmetric image pairs. -/
theorem pair_power_bound (α:ℝ) : ∃ B:ℝ, 0≤B ∧
    ∀ (z e d f g:E) (r h L:ℝ), ‖z‖=r → 0<r → r≤2 → 0<h → h≤1 → 1≤L →
    16*L*h<r → ‖e‖≤L*h^2 → ‖f‖≤L*h^2 → ‖d‖≤L*h → ‖g‖≤L*h →
    |symDiff e d (symDiff f g (powerNorm α)) z| ≤ B*L^4*h^4*r^(α-4) := by
  obtain ⟨B,hB,hder⟩:=power_derivative_bound (E:=E) α
  refine ⟨7*B,by positivity,?_⟩
  intro z e d f g r h L hz hr hr2 hh hh1 hL hfar he hf hd hg
  let U:=L*h^2/r
  let V:=L*h/r
  have hL0:0≤L:=by linarith
  have hU:0≤U:=by dsimp [U]; positivity
  have hV:0≤V:=by dsimp [V]; positivity
  have hv : V<1/16 := by
    dsimp [V]; apply (div_lt_iff₀ hr).mpr
    linarith only [hfar]
  have hu : U≤V := by
    dsimp [U,V]
    apply div_le_div_of_nonneg_right _ hr.le
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]) hL0
  have hsmall : 2*U+4*V≤1/2 := by linarith only [hv,hu]
  have hz' : ‖r⁻¹•z‖=1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),hz,inv_mul_cancel₀ hr.ne']
  have hscaled (x:E) (a:ℝ) (hx:‖x‖≤a) : ‖r⁻¹•x‖≤a/r := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (inv_nonneg.mpr hr.le)
  have H := symDiff_pair_bound α hB hder hz' hU hV (hscaled e _ he) (hscaled f _ hf) (hscaled d _ hd) (hscaled g _ hg) hsmall
  rw [symDiff_pair_scale α hr,abs_mul,abs_of_nonneg (Real.rpow_nonneg hr.le α)]
  have hscalar : U^2+U*V^2+V^4/4≤7*L^4*h^4/r^4 := pair_scalar_bound hL hr hr2
  calc
    _ ≤ r^α*(B*(U^2+U*V^2+V^4/4)) := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hr.le α)
    _ ≤ r^α*(B*(7*L^4*h^4/r^4)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscalar hB) (Real.rpow_nonneg hr.le α)
    _ = _ := by
      rw [Real.rpow_sub hr, show r^(4:ℝ)=r^4 by norm_num]
      ring

end SphereSequence
#print axioms SphereSequence.pair_power_bound
