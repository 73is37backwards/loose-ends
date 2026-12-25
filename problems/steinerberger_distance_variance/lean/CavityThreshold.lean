module

public import problems.steinerberger_distance_variance.lean.BallBoundaryEnergy

@[expose] public section

noncomputable section
namespace DistanceVariance.Cavity
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments ProbabilityTheory
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def lowerPot (d:ℝ) : ℝ := 1+2*d/(5*(d+2))-d/(35*(d+4))

/-- The angular lower bound needed is merely the explicit five-dimensional polynomial
on [0,1]. This lemma integrates it over the *actual* unit ball in arbitrary dimension. -/
theorem boundary_ge_of_angular (e:E) (he:‖e‖=1) (hK:∀ q:ℝ,0≤q → q≤1 →
    (volume:Measure E).toSphere.real univ *(1+2/5*q^2-1/35*q^4)≤sphericalDistanceKernel e (q^2)) :
    lowerPot (dimension E) ≤ ballPot e := by
  let ρ:=ballLaw E
  let σ:=(volume:Measure E).toSphere
  let M:=σ.real univ
  have : NeZero σ:=⟨Measure.toSphere_ne_zero _⟩
  have hM:0<M:=measureReal_univ_pos
  have ii (k:ℕ) : Integrable (fun x:E=>‖x‖^k) ρ :=
    ((show Continuous (fun x:E=>‖x‖^k) by fun_prop).continuousOn.integrableOn_compact
      (μ:=(volume:Measure E)) (isCompact_closedBall (0:E) 1)).smul_measure (ENNReal.inv_ne_top.mpr unit_closed_volume_ne)
  have ij : Integrable (fun z:UnitSphere E × E=>dist (z.1:E) z.2) (σ.prod ρ) := by
    refine ((integrable_const (1:ℝ)).add (unitBall_norm_int.comp_snd σ)).mono' (by fun_prop)
      (ae_of_all _ fun z=>?_); simpa [dist_eq_norm] using norm_sub_le (z.1:E) z.2
  have hswap := integral_integral_swap (μ:=σ) (ν:=ρ)
    (f:=fun u : UnitSphere E =>fun y:E=>dist (u:E) y) ij
  have hrad (u:UnitSphere E) : ballPot (u:E)=ballPot e := ballPot_radial (by simp [he])
  change (∫ u:UnitSphere E,ballPot (u:E) ∂σ)=_ at hswap
  simp only [hrad,integral_const,smul_eq_mul] at hswap
  have key (y:E) : sphericalDistanceKernel y 1 = sphericalDistanceKernel e (‖y‖^2) := by
    have H := sphericalKernel_radial (E:=E) 1 (a:=y) (b:=Real.sqrt (‖y‖^2) • e)
      (by simp [Real.sqrt_sq (norm_nonneg y),norm_smul,he])
    exact H.trans (by simpa only [Real.sqrt_one,one_smul] using sphericalKernel_swap e he 1 (‖y‖^2))
  have eqR (y:E) : (∫u:UnitSphere E,dist (u:E) y ∂σ)=sphericalDistanceKernel y 1 := by
    simp [sphericalDistanceKernel,σ]
  simp_rw [eqR] at hswap
  have hI : Integrable (fun y:E=>sphericalDistanceKernel y 1) ρ := by
    simpa only [eqR] using ij.integral_prod_right
  have i2:= (ii 2).const_mul (2/5:ℝ)
  have i4:= (ii 4).const_mul (1/35:ℝ)
  let F:=fun y:E=>1+2/5*‖y‖^2-1/35*‖y‖^4
  have iF:Integrable F ρ:=((integrable_const 1).add i2).sub i4
  have HH := integral_mono_ae (iF.const_mul M) hI (unitBall_support.mono (fun y hy=>by
    change M*F y≤sphericalDistanceKernel y 1
    rw [key]; exact hK _ (norm_nonneg y) (mem_closedBall_zero_iff.mp hy)))
  change (∫y:E,M*F y ∂ρ)≤∫y:E,sphericalDistanceKernel y 1 ∂ρ at HH
  rw [← hswap,integral_const_mul] at HH
  have H := le_of_mul_le_mul_left HH hM
  dsimp only [F] at H
  have ia : Integrable (fun y:E=>1+2/5*‖y‖^2) ρ := (integrable_const 1).add i2
  rw [integral_sub ia i4,integral_add (integrable_const 1) i2,
    integral_const_mul,integral_const_mul,integral_const] at H
  have hunit:ρ.real univ=1:=by simp [ρ,measureReal_def]
  rw [hunit,one_smul] at H
  simp only [ρ,ball_abs_moment,Nat.cast_ofNat] at H
  unfold lowerPot
  convert H using 1; field_simp

/-- Rational arithmetic behind the uniform phase transition. The numerator becomes a polynomial
with positive coefficients after substituting d=n+5; the dimension-five slack is 31/3969. -/
theorem threshold_algebra {x:ℝ} (hx:5≤x) :
    0 < lowerPot x - x/(x+1) ∧
    1 < 2*((2*x/(2*x+1))*lowerPot x)*(lowerPot x-x/(x+1)) := by
  obtain ⟨n,hn,rfl⟩ : ∃ n:ℝ,0≤n ∧ x=n+5 := ⟨x-5,by linarith,by ring⟩
  have a : 0 < n+5+1 := by positivity
  have b : 0 < n+5+2 := by positivity
  have c : 0 < n+5+4 := by positivity
  have d : 0 < 2*(n+5)+1 := by positivity
  unfold lowerPot
  constructor
  · field_simp
    ring_nf
    positivity
  · field_simp
    apply sub_pos.mp
    ring_nf
    positivity

/-- Full small-hole improvement from the normalized angular kernel in dimensions at least five,
with no Gamma-function inequalities or external local variation theorem. -/
theorem cavity_of_quartic_kernel (hd:5≤dimension E) (e:E) (he:‖e‖=1) (hK:∀ q:ℝ,0≤q → q≤1 →
    (volume:Measure E).toSphere.real univ *(1+2/5*q^2-1/35*q^4)≤sphericalDistanceKernel e (q^2)) :
    ∃ r : ℝ, 0<r ∧ normalizedDistanceVariance
      (band (E:=E) r (radius (dimension E) (1+r^(dimension E)))) <
      normalizedDistanceVariance (closedBall (0:E) 1) := by
  apply cavity_of_potential_gap e he
  let x:ℝ:=dimension E
  have hx:5≤x:=by dsimp [x]; exact_mod_cast hd
  have H:=boundary_ge_of_angular e he hK
  change lowerPot x≤ballPot e at H
  obtain ⟨hpos,hstep⟩ := threshold_algebra hx
  have hx0:0≤x:=by linarith
  have hr:0≤2*x/(2*x+1):=by positivity
  have pnonneg : 0 ≤ ballPot e := integral_nonneg (fun _=>dist_nonneg)
  have bnonneg : 0 ≤ lowerPot x := by linarith only [hpos,div_nonneg (by linarith : 0≤x) (by linarith : 0≤x+1)]
  rw [ballMean_eq_boundary e he,ballPot_zero]
  change 1<2*((2*x/(2*x+1))*ballPot e)*(ballPot e-x/(x+1))
  apply hstep.trans_le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hr) (by norm_num))
    (sub_le_sub_right H _) hpos.le (by positivity)

end DistanceVariance.Cavity
#print axioms DistanceVariance.Cavity.cavity_of_quartic_kernel
