module

public import problems.steinerberger_distance_variance.lean.HighDimRadius
public import problems.steinerberger_distance_variance.lean.HighDimOptimization
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimFinal
open Real MeasureTheory Filter Set HighDimExpectation HighDimRadius HighDimRadial
open scoped Topology

/-- Spherical chord expectation for d=n+3, in the normalized beta law. -/
def chord (n : ℕ) : ℝ :=
  Real.sqrt 2*(∫ z,Real.sqrt (1-z) ∂HighDimBeta.weightedLaw n)

theorem invD_pos (n : ℕ) : 0< invD n := by unfold invD; positivity
theorem invD_le_one (n : ℕ) : invD n≤1 := by
  unfold invD
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

/-- A sharp-enough universal chord deficit bound, derived from the signed
Taylor envelope rather than an asymptotic assumption. -/
theorem chord_lower (n : ℕ) :
    invD n/2-(invD n)^2/32 ≤ 2-(chord n)^2 := by
  let h := invD n
  let k := ∫ z,Real.sqrt (1-z) ∂HighDimBeta.weightedLaw n
  have hh := invD_pos n
  have h1 := invD_le_one n
  have hk : 0≤k := integral_nonneg (fun _=>Real.sqrt_nonneg _)
  have he := (HighDimBeta.beta_angular_bound n 1 (by norm_num)).1
  norm_num at he
  have eq : ((n:ℝ)+3)⁻¹*(1/8)=h/8 := by unfold h invD; ring
  have hpos : 0≤15/(128*((n:ℝ)+3)*((n:ℝ)+5)) := by positivity
  have hku : k≤1-h/8 := by
    change k≤1-((n:ℝ)+3)⁻¹*(1/8)-15/(128*((n:ℝ)+3)*((n:ℝ)+3+2)) at he
    rw [eq,show (n:ℝ)+3+2=n+5 by ring] at he
    linarith
  have hsq : k^2≤(1-h/8)^2 := pow_le_pow_left₀ hk hku _
  unfold chord
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  change h/2-h^2/32≤2-2*k^2
  nlinarith only [hsq]

theorem modelProfile_eq {L : ℝ} (hL : 0<L) :
    modelProfile L=DistanceVariance.HighDimProfile.profile L := by
  calc
    _ = -Real.log (Z L)-moment L 1+(moment L 2-(moment L 1)^2) := by unfold modelProfile; ring
    _ = _ := by rw [variance_formula hL,mean_formula hL]; rfl

def upperC (p : ℝ) := |7/16+modelProfile p|+100*(modelM p)^3
theorem modelM_nonneg (p : ℝ) : 0≤modelM p := by unfold modelM; positivity
theorem upperC_nonneg (p : ℝ) : 0≤upperC p := by unfold upperC; exact add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (modelM_nonneg p) _))

theorem fixed_model_upper {p : ℝ} (hp : 0<p) (n : ℕ) :
    modelVariance n p ≤ invD n/2+upperC p*(invD n)^2 := by
  let h := invD n
  have hh := invD_pos n
  have h1 := invD_le_one n
  have H := (abs_le.mp (model_variance_uniform hp le_rfl n)).2
  have hm : 0≤100*(modelM p)^3 := mul_nonneg (by norm_num) (pow_nonneg (modelM_nonneg p) _)
  have hhh : h^3≤h^2 := by nlinarith only [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr h1)]
  have he := mul_le_mul_of_nonneg_left hhh hm
  have he2 := mul_le_mul_of_nonneg_right (le_abs_self (7/16+modelProfile p)) (sq_nonneg h)
  change modelVariance n p-(h/2+(7/16+modelProfile p)*h^2)≤100*(modelM p)^3*h^3 at H
  change modelVariance n p≤h/2+upperC p*h^2
  unfold upperC
  nlinarith only [H,he,he2]

/-- Pure scalar cutoff: the moment of any optimal positive annulus bounded
by one fixed competitor is ≤ 1 + C_p/d. -/
def cutoffC (p : ℝ) := 3*(upperC p+1/32)
theorem moment_upper {p : ℝ} (hp : 0<p) (n : ℕ) {m L : ℝ}
    (hm : 0≤m)
    (hmin : modelVariance n L≤modelVariance n p)
    (hcoerce : (2-(chord n)^2)*m≤modelVariance n L) :
    m≤1+cutoffC p*invD n := by
  let h := invD n
  have hh := invD_pos n
  have h1 := invD_le_one n
  have hc := chord_lower n
  have hu := fixed_model_upper hp n
  have he := (mul_le_mul_of_nonneg_right hc hm).trans (hcoerce.trans (hmin.trans hu))
  have hden : h/3≤h/2-h^2/32 := by nlinarith only [hh.le,mul_nonneg hh.le (sub_nonneg.mpr h1)]
  have hres : (h/2-h^2/32)*(m-1)≤(upperC p+1/32)*h^2 := by nlinarith only [he]
  have hU := upperC_nonneg p
  by_cases hm' : m≤1
  · have hC : 0≤cutoffC p := by unfold cutoffC; linarith [upperC_nonneg p]
    exact hm'.trans (by nlinarith [mul_nonneg hC hh.le])
  · have h' := (mul_le_mul_of_nonneg_right hden (sub_nonneg.mpr (le_of_not_ge hm'))).trans hres
    have H : h*(m-1)≤h*(cutoffC p*h) := by unfold cutoffC; nlinarith only [h']
    have hh' := (mul_le_mul_iff_right₀ hh).mp H
    change m≤1+cutoffC p*h
    linarith

theorem inner_sq_exp (n : ℕ) {L : ℝ} (hL : 0<L) :
    (HighDimRadius.inner (n+3) L)^2=Real.exp (-2*invD n*Real.log (Real.exp L-1)) := by
  have hZ := Z_pos hL
  have he : Z L*Real.exp L=Real.exp L-1 := by
    unfold Z
    rw [sub_mul,one_mul,←Real.exp_add]
    simp
  have hl : Real.log (Real.exp L-1)=Real.log (Z L)+L := by
    rw [←he,Real.log_mul hZ.ne' (Real.exp_ne_zero _),Real.log_exp]
  rw [hl]
  unfold HighDimRadius.inner radius outer invD
  rw [←Real.exp_add,←Real.exp_nat_mul]
  congr 1
  push_cast
  ring

def cutoff (p : ℝ) := min p (Real.log (1+Real.exp (-cutoffC p/2)))
theorem cutoff_pos {p : ℝ} (hp : 0<p) : 0<cutoff p := by
  unfold cutoff
  apply lt_min hp
  exact Real.log_pos (by linarith [Real.exp_pos (-cutoffC p/2)])
theorem cutoff_le (p : ℝ) : cutoff p≤p := min_le_left _ _

theorem profile_cutoff {p L : ℝ} (hp : 0<p) (hL : 0<L) (n : ℕ) {m : ℝ}
    (hin : (HighDimRadius.inner (n+3) L)^2≤m)
    (hmin : modelVariance n L≤modelVariance n p)
    (hcoerce : (2-(chord n)^2)*m≤modelVariance n L) :
    cutoff p≤L := by
  have hm := moment_upper hp n ((sq_nonneg _).trans hin) hmin hcoerce
  have H := hin.trans hm
  rw [inner_sq_exp n hL] at H
  have h := (add_one_le_exp (-2*invD n*Real.log (Real.exp L-1))).trans H
  have H1 : invD n*(-2*Real.log (Real.exp L-1))≤ invD n*cutoffC p := by nlinarith only [h]
  have H2 := (mul_le_mul_iff_right₀ (invD_pos n)).mp H1
  have H3 : -cutoffC p/2≤Real.log (Real.exp L-1) := by linarith
  have hpos : 0<Real.exp L-1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hL)
  have H4 := Real.exp_le_exp.mpr H3
  rw [Real.exp_log hpos] at H4
  have H5 : 1+Real.exp (-cutoffC p/2)≤Real.exp L := by linarith
  have H6 := Real.log_le_log (by positivity : 0<1+Real.exp (-cutoffC p/2)) H5
  rw [Real.log_exp] at H6
  exact (min_le_right _ _).trans H6

theorem invD_tendsto : Tendsto invD atTop (𝓝 0) := by
  have H : Tendsto (fun n : ℕ => (n:ℝ)+3) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ)) b] with n hn
    linarith
  change Tendsto (fun n : ℕ => 1/((n:ℝ)+3)) atTop (𝓝 0)
  simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp H

/-- All the scalar asymptotic and optimization work: inputs are only a
positive-shell minimization comparison and the moment coercivity bound.
No cutoff or Taylor estimate is assumed. -/
theorem optimal_model_limit {x m : ℕ→ℝ} {p : ℝ} (hp : 0<p) (hroot : p=3*Real.tanh (p/2))
    (hx : ∀ᶠ n in atTop, 0<x n)
    (hin : ∀ᶠ n in atTop, (HighDimRadius.inner (n+3) (x n))^2≤m n)
    (hmin : ∀ᶠ n in atTop, modelVariance n (x n)≤modelVariance n p)
    (hcoerce : ∀ᶠ n in atTop, (2-(chord n)^2)*m n≤modelVariance n (x n)) :
    Tendsto x atTop (𝓝 p) ∧ Tendsto
      (fun n : ℕ => ((n:ℝ)+3)^2*(modelVariance n (x n)-invD n/2))
      atTop (𝓝 (7/16+DistanceVariance.HighDimProfile.profile p)) := by
  let δ := cutoff p
  have hδ := cutoff_pos hp
  have hδp := cutoff_le p
  have hdom : ∀ᶠ n in atTop, δ≤x n := by
    filter_upwards [hx,hin,hmin,hcoerce] with n hxn hm hmi hco
    exact profile_cutoff hp hxn n hm hmi hco
  let g (n : ℕ) (L : ℝ) := (modelVariance n L-invD n/2)/(invD n)^2-7/16
  let C := 100*(modelM δ)^3
  let err (n : ℕ) := C*invD n
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (tendsto_const_nhds (x:=C)).mul invD_tendsto
  have hgmin : ∀ᶠ n in atTop, g n (x n)≤g n p := by
    filter_upwards [hmin] with n hn
    unfold g
    exact sub_le_sub_right (div_le_div_of_nonneg_right (sub_le_sub_right hn _) (sq_nonneg _)) _
  have hglobal : ∀ y, δ≤y → DistanceVariance.HighDimProfile.profile p≤DistanceVariance.HighDimProfile.profile y := by
    intro y hy
    by_cases h : y=p
    · simp [h]
    · exact (DistanceVariance.HighDimProfile.profile_strict_min hp hroot y (hδ.trans_le hy) h).le
  have hsep : ∀ ε>0, ∃ c>0, ∀ y≥δ, ε≤|y-p| →
      DistanceVariance.HighDimProfile.profile p+c≤DistanceVariance.HighDimProfile.profile y := by
    intro ε hε
    obtain ⟨c,hc,H⟩ := DistanceVariance.HighDimProfile.profile_separated_min hp hroot ε hε
    exact ⟨c,hc,fun y hy => H y (hδ.trans_le hy)⟩
  have hb : ∀ᶠ n in atTop, ∀ y≥δ, |g n y-DistanceVariance.HighDimProfile.profile y|≤err n := by
    apply Filter.Eventually.of_forall
    intro n y hy
    have hh := invD_pos n
    have H := model_variance_uniform hδ hy n
    rw [modelProfile_eq (hδ.trans_le hy)] at H
    have he : g n y-DistanceVariance.HighDimProfile.profile y =
      (modelVariance n y-(invD n/2+(7/16+DistanceVariance.HighDimProfile.profile y)*(invD n)^2))/(invD n)^2 := by
      unfold g; field_simp [hh.ne']; ring
    rw [he,abs_div,abs_of_nonneg (sq_nonneg (invD n))]
    calc
      _ ≤ C*(invD n)^3/(invD n)^2 := div_le_div_of_nonneg_right H (sq_nonneg _)
      _ = err n := by unfold err; field_simp [hh.ne']
  obtain ⟨ha,hv⟩ := DistanceVariance.HighDimProfile.uniform_minimizers_tendsto hδp hdom hgmin hglobal hsep hb herr
  refine ⟨ha,?_⟩
  have he := (tendsto_const_nhds (x:=(7:ℝ)/16)).add hv
  convert he using 1
  funext n
  unfold g invD
  have hn : (n:ℝ)+3≠0 := by positivity
  field_simp [hn]; ring

/-- Interface for actual shell radii and actual variance. The only required bridge
is exact equality with the proved radial-beta model and the spherical chord law. -/
theorem actual_optimizer_limit {x m : ℕ→ℝ} {V : ℕ→ℝ→ℝ} {k : ℕ→ℝ} {p : ℝ}
    (hp : 0<p) (hroot : p=3*Real.tanh (p/2))
    (hx : ∀ᶠ n in atTop, 0<x n)
    (hin : ∀ᶠ n in atTop, (HighDimRadius.inner (n+3) (x n))^2≤m n)
    (hV : ∀ n L, 0<L → V n L=modelVariance n L)
    (hk : ∀ n, k n=chord n)
    (hmin : ∀ᶠ n in atTop, V n (x n)≤V n p)
    (hcoerce : ∀ᶠ n in atTop, (2-(k n)^2)*m n≤V n (x n)) :
    Tendsto x atTop (𝓝 p) ∧ Tendsto
      (fun n : ℕ => ((n:ℝ)+3)^2*(V n (x n)-invD n/2))
      atTop (𝓝 (7/16+DistanceVariance.HighDimProfile.profile p)) := by
  have hm : ∀ᶠ n in atTop, modelVariance n (x n)≤modelVariance n p := by
    filter_upwards [hx,hmin] with n hn hmn
    simpa [hV n _ hn,hV n p hp] using hmn
  have hc : ∀ᶠ n in atTop, (2-(chord n)^2)*m n≤modelVariance n (x n) := by
    filter_upwards [hx,hcoerce] with n hn hcn
    simpa [hk n,hV n _ hn] using hcn
  obtain ⟨h1,h2⟩ := optimal_model_limit hp hroot hx hin hm hc
  refine ⟨h1,?_⟩
  apply h2.congr'
  filter_upwards [hx] with n hn
  rw [hV n _ hn]

#print axioms optimal_model_limit
#print axioms actual_optimizer_limit
#print axioms chord_lower
#print axioms profile_cutoff
end DistanceVariance.HighDimFinal
