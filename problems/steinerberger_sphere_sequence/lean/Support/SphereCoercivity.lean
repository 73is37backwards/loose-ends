module

public import problems.steinerberger_sphere_sequence.lean.Support.ShellKernel
public import problems.steinerberger_sphere_sequence.lean.Support.DistanceMoments
public import problems.steinerberger_sphere_sequence.lean.Support.GlobalShape
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric Function
open scoped Pointwise ENNReal InnerProductSpace RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1

def sphereIso (g : E ≃ₗᵢ[ℝ] E) : UnitSphere E ≃ᵐ UnitSphere E where
  toFun x := ⟨g x, by simp⟩
  invFun x := ⟨g.symm x, by simp⟩
  left_inv x := Subtype.ext (g.symm_apply_apply _)
  right_inv x := Subtype.ext (g.apply_symm_apply _)
  measurable_toFun := by
    exact (g.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := by
    exact (g.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

omit [Nontrivial E] in
lemma sphereIso_preserving (g : E ≃ₗᵢ[ℝ] E) :
  MeasurePreserving (sphereIso g) (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  refine ⟨(sphereIso g).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereIso g).measurable hs, Measure.toSphere_apply' _ ((sphereIso g).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  have h : (Ioo (0:ℝ) 1) • ((↑) '' ((sphereIso g) ⁻¹' s)) =
      g ⁻¹' ((Ioo (0:ℝ) 1) • ((↑) '' s)) := by
    ext x; constructor
    · rintro ⟨r,hr,u,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,g (y:E),⟨sphereIso g y,hy,rfl⟩, (g.map_smul r _).symm⟩
    · rintro ⟨r,hr,u,⟨y,hy,rfl⟩,hxy⟩
      let z := (sphereIso g).symm y
      have hz : sphereIso g z = y := (sphereIso g).apply_symm_apply y
      refine ⟨r,hr,(z:E),⟨z,by simpa only [mem_preimage,hz] using hy,rfl⟩,?_⟩
      apply g.injective
      rw [g.map_smul]
      have H : g (z:E) = y := congrArg Subtype.val hz
      rw [H]
      exact hxy
  rw [h]
  have hm : MeasurePreserving g.toMeasurableEquiv (volume : Measure E) volume := g.measurePreserving
  exact hm.measure_preimage_equiv _

omit [Nontrivial E] in
lemma sphericalKernel_radial (t : ℝ) : Function.IsRadial (fun y : E => sphericalDistanceKernel y t) := by
  apply (Function.isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro g
  ext y
  have H := (sphereIso_preserving g).integral_comp' (fun u : UnitSphere E => dist (Real.sqrt t • (u:E)) (g y))
  change (∫ u : UnitSphere E, dist (Real.sqrt t • g (u:E)) (g y) ∂(volume : Measure E).toSphere) = _ at H
  simp_rw [← g.map_smul, g.dist_map] at H
  exact H.symm

omit [Nontrivial E] in
lemma sphericalKernel_swap (e : E) (he : ‖e‖=1) (t m : ℝ) :
  sphericalDistanceKernel (Real.sqrt m • e) t = sphericalDistanceKernel (Real.sqrt t • e) m := by
  unfold sphericalDistanceKernel
  apply integral_congr_ae
  apply ae_of_all
  intro u
  have hu : ‖(u:E)‖=1 := by simp
  change dist (Real.sqrt t • (u:E)) (Real.sqrt m • e) = dist (Real.sqrt m • (u:E)) (Real.sqrt t • e)
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),hu,he,mul_one,
    real_inner_smul_left,real_inner_smul_right]
  ring

omit [Nontrivial E] in
lemma sphericalKernel_diagonal (e : E) (m : ℝ) (_hm : 0≤m) :
  sphericalDistanceKernel (Real.sqrt m • e) m = Real.sqrt m * sphericalDistanceKernel e 1 := by
  unfold sphericalDistanceKernel
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  simp only [Real.sqrt_one,one_smul,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- An integral of uniformly 1-Lipschitz rows is continuous in the parameter. -/
lemma integral_rows_continuous {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : ℝ → α → ℝ) (hi : ∀ t, Integrable (f t) μ)
    (hl : ∀ t s x, |f t x-f s x| ≤ |t-s|) : Continuous (fun t => ∫ x, f t x ∂μ) := by
  apply LipschitzWith.continuous (K := (μ.real univ).toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ measureReal_nonneg, ← integral_sub (hi t) (hi s)]
  calc
    |∫ x, f t x - f s x ∂μ| ≤ ∫ x, |f t x-f s x| ∂μ := by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ) (fun x => f t x-f s x))
    _ ≤ ∫ _ : α, |t-s| ∂μ := integral_mono ((hi t).sub (hi s)).abs (integrable_const _) (hl t s)
    _ = _ := by simp [mul_comm]

omit [Nontrivial E] in
lemma shellPot_integrableRows (a b : ℝ) (hv : volume (radialBand (E := E) a b)=1) (x:E) :
  IntegrableOn (fun y:E => dist x y) (radialBand a b) volume := by
  let μ := (volume : Measure E).restrict (radialBand a b)
  have : IsProbabilityMeasure μ := ⟨by simpa [μ] using hv⟩
  refine ((integrable_const (‖x‖+1)).add (band2 a b hv)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  change ‖dist x y‖ ≤ ‖x‖+1+‖y‖^2
  rw [Real.norm_of_nonneg dist_nonneg,dist_eq_norm]
  nlinarith [norm_sub_le x y,sq_nonneg (‖y‖-1/2)]

omit [Nontrivial E] in
lemma shellPot_continuous (a b : ℝ) (hv : volume (radialBand (E := E) a b)=1) (e:E) (he:‖e‖=1) :
  Continuous (fun t => shellPot a b (Real.sqrt t • e)) := by
  let μ := (volume : Measure E).restrict (radialBand a b)
  have : IsProbabilityMeasure μ := ⟨by simpa [μ] using hv⟩
  have H := integral_rows_continuous μ (fun r : ℝ => fun y : E => dist (r • e) y)
    (fun r => shellPot_integrableRows a b hv (r • e)) (by
      intro r s y
      calc
        |dist (r • e) y - dist (s • e) y| ≤ dist (r • e) (s • e) := abs_dist_sub_le _ _ _
        _ = |r-s| := by rw [dist_eq_norm,← sub_smul,norm_smul,he,mul_one]; rfl)
  exact H.comp Real.continuous_sqrt

omit [Nontrivial E] in
lemma sphericalKernel_integrableRows (y:E) (r:ℝ) :
  Integrable (fun u:UnitSphere E => dist (r • (u:E)) y) (volume : Measure E).toSphere := by
  refine (integrable_const (|r|+‖y‖)).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
  change ‖dist (r • (u:E)) y‖ ≤ |r|+‖y‖
  have hu : ‖(u:E)‖=1 := by simp
  simpa [dist_eq_norm,norm_smul,hu] using norm_sub_le (r • (u:E)) y

omit [Nontrivial E] in
lemma sphericalKernel_continuous (y:E) : Continuous (sphericalDistanceKernel y) := by
  have H := integral_rows_continuous (volume : Measure E).toSphere (fun r : ℝ => fun u : UnitSphere E => dist (r • (u:E)) y)
    (sphericalKernel_integrableRows y) (by
      intro r s u
      have hu : ‖(u:E)‖=1 := by simp
      calc
        |dist (r • (u:E)) y - dist (s • (u:E)) y| ≤ dist (r • (u:E)) (s • (u:E)) := abs_dist_sub_le _ _ _
        _ = |r-s| := by rw [dist_eq_norm,← sub_smul,norm_smul,hu,mul_one]; rfl)
  exact H.comp Real.continuous_sqrt

/-- Angular chord constant for the unit sphere, normalized by its actual surface mass. -/
def sphereChord (e:E) : ℝ := sphericalDistanceKernel e 1 / (volume : Measure E).toSphere.real univ

omit [Nontrivial E] in
lemma sphereChord_nonneg (e:E) : 0≤sphereChord e := by
  unfold sphereChord sphericalDistanceKernel
  exact div_nonneg (integral_nonneg (fun _ => dist_nonneg)) measureReal_nonneg

/-- Two Jensen inequalities on the actual volume-one shell. The only analytic
input is the published spherical squared-radius concavity. -/
theorem shell_mean_coarse (a b : ℝ) (hv : volume (radialBand (E := E) a b)=1)
    (e:E) (he:‖e‖=1) (hK : ∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
  pairDistance volume (radialBand (E:=E) a b) (radialBand a b) ≤
    sphereChord e * Real.sqrt (∫ x in radialBand (E:=E) a b, ‖x‖^2) := by
  let T := radialBand (E:=E) a b
  let μ := (volume : Measure E).restrict T
  have : IsProbabilityMeasure μ := ⟨by simpa [μ,T] using hv⟩
  let σ := (volume : Measure E).toSphere
  have hσ : 0 < σ.real univ := by
    have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
    exact measureReal_univ_pos
  let m := ∫ x : E, ‖x‖^2 ∂μ
  have hm : 0≤m := integral_nonneg fun _ => sq_nonneg _
  let F : ℝ → ℝ := fun t => shellPot a b (Real.sqrt t • e)
  have hf : Continuous F := shellPot_continuous a b hv e he
  have hfc : ConcaveOn ℝ (Ici 0) F := shellPot_concave_of_kernel a b hv e he hK
  have h2 : Integrable (fun x:E => ‖x‖^2) μ := band2 a b hv
  have hn : Integrable (fun x:E => ‖x‖) μ := by
    refine ((integrable_const (1:ℝ)).add h2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    change ‖‖x‖‖≤1+‖x‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖x‖-1/2)]
  have hiTT : Integrable (fun w : E × E => dist w.1 w.2) (μ.prod μ) :=
    ((hn.comp_fst μ).add (hn.comp_snd μ)).mono' (by fun_prop)
      (ae_of_all _ fun w => by simpa [dist_eq_norm] using norm_sub_le w.1 w.2)
  have hrad (x:E) : F (‖x‖^2) = shellPot a b x := by
    apply shellPot_radial
    simp [Real.sqrt_sq (norm_nonneg x),norm_smul,he]
  have hiF : Integrable (fun x:E => F (‖x‖^2)) μ := by
    simp_rw [hrad]
    exact hiTT.integral_prod_left
  have H1 := hfc.le_map_integral hf.continuousOn isClosed_Ici (ae_of_all _ fun x => sq_nonneg ‖x‖) h2 hiF
  simp_rw [hrad] at H1
  change pairDistance volume T T ≤ F m at H1
  obtain ⟨iK,avgK⟩ := kernel_avg a b hv e he m
  let G : ℝ → ℝ := sphericalDistanceKernel (Real.sqrt m • e)
  have hG (y:E) : G (‖y‖^2) = sphericalDistanceKernel y m := by
    unfold G
    rw [sphericalKernel_swap e he]
    apply sphericalKernel_radial
    simp [Real.sqrt_sq (norm_nonneg y),norm_smul,he]
  have hiG : Integrable (fun y:E => G (‖y‖^2)) μ := by
    simp_rw [hG]; exact iK
  have H2 := (hK (Real.sqrt m • e)).le_map_integral (sphericalKernel_continuous _).continuousOn
    isClosed_Ici (ae_of_all _ fun x => sq_nonneg ‖x‖) h2 hiG
  change (∫ y:E, G (‖y‖^2) ∂μ) ≤ G m at H2
  simp_rw [hG] at H2
  change (∫ y in T, sphericalDistanceKernel y m) ≤ G m at H2
  have Havg : (∫ y in T, sphericalDistanceKernel y m) = σ.real univ * F m := avgK
  rw [Havg] at H2
  have Hdiag : G m = Real.sqrt m*sphericalDistanceKernel e 1 := sphericalKernel_diagonal e m hm
  rw [Hdiag] at H2
  have H3 : F m ≤ sphereChord e * Real.sqrt m := by
    unfold sphereChord
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hσ).2
    linarith only [H2]
  exact H1.trans H3

omit [Nontrivial E] in
/-- The uniform sphere has zero first moment, including for the raw surface measure. -/
lemma sphere_center : (∫ u : UnitSphere E, (u:E) ∂(volume : Measure E).toSphere) = 0 := by
  let g := LinearIsometryEquiv.neg ℝ (E:=E)
  have H := (sphereIso_preserving g).integral_comp' (fun u:UnitSphere E => (u:E))
  change (∫ u:UnitSphere E, -(u:E) ∂(volume : Measure E).toSphere) = _ at H
  rw [integral_neg] at H
  let z : E := ∫ u:UnitSphere E, (u:E) ∂(volume : Measure E).toSphere
  change -z=z at H
  have h : (2:ℝ) • z = 0 := by
    rw [two_smul]
    calc
      z+z=(-z)+z := congrArg (·+z) H.symm
      _=0 := neg_add_cancel _
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- The unit-sphere chord length has strictly positive variance. -/
theorem sphereChord_sq_lt_two (e:E) (he:‖e‖=1) : sphereChord e ^ 2 < 2 := by
  let σ := (volume : Measure E).toSphere
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  let C := σ.real univ
  have hC : 0<C := measureReal_univ_pos
  let d : UnitSphere E → ℝ := fun u => dist e (u:E)
  let k := sphereChord e
  have hnorm (u:UnitSphere E) : ‖(u:E)‖=1 := by simp
  have hi : Integrable (fun u:UnitSphere E => (u:E)) σ := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    simp [hnorm]
  have h1 : Integrable d σ := by
    refine (integrable_const (2:ℝ)).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    change ‖dist e (u:E)‖ ≤ 2
    rw [Real.norm_of_nonneg dist_nonneg,dist_eq_norm]
    have H := norm_sub_le e (u:E)
    rw [he,hnorm] at H
    linarith
  have h2 : Integrable (fun u => d u ^ 2) σ := by
    refine (integrable_const (4:ℝ)).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    change ‖dist e (u:E)^2‖≤4
    rw [Real.norm_of_nonneg (sq_nonneg _),dist_eq_norm]
    have hp : ‖e-(u:E)‖≤2 := by
      have H := norm_sub_le e (u:E)
      rw [he,hnorm] at H
      linarith
    nlinarith [mul_self_le_mul_self (norm_nonneg (e-(u:E))) hp]
  have hmean : ∫ u, d u ∂σ = k*C := by
    unfold k sphereChord C sphericalDistanceKernel
    rw [div_mul_cancel₀ _ hC.ne']
    apply integral_congr_ae; apply ae_of_all; intro u
    simp [d,Real.sqrt_one,dist_comm]
  have hsquare : ∫ u, d u^2 ∂σ = 2*C := by
    simp_rw [d,dist_eq_norm,norm_sub_sq_real,he,hnorm]
    have ip : Integrable (fun u:UnitSphere E => (2:ℝ)*⟪e,(u:E)⟫) σ := (hi.const_inner e).const_mul 2
    have hsum : Integrable (fun u:UnitSphere E => (1:ℝ)^2-2*⟪e,(u:E)⟫) σ := (integrable_const _).sub ip
    rw [integral_add hsum (integrable_const _),integral_sub (integrable_const _) ip,integral_const_mul,integral_inner hi e]
    change _ = _
    rw [show (∫ u:UnitSphere E,(u:E) ∂σ)=0 from sphere_center]
    simp [C]
    ring
  let f : UnitSphere E → ℝ := fun u => (d u-k)^2
  have hf : Continuous f := by unfold f d; fun_prop
  have hif : Integrable f σ := by
    have H : f = fun u => d u^2 - 2*k*d u + k^2 := by funext u; dsimp [f]; ring
    rw [H]; exact (h2.sub (h1.const_mul (2*k))).add (integrable_const _)
  have hpos : 0<∫ u,f u ∂σ := by
    have hn : 0≤f := fun u => sq_nonneg _
    have H : 0 ≤ ∫ u, f u ∂σ := integral_nonneg hn
    apply lt_of_le_of_ne H
    intro eq
    have ha := (integral_eq_zero_iff_of_nonneg hn hif).mp eq.symm
    have hfun := Measure.eq_of_ae_eq ha hf continuous_const
    let pp : UnitSphere E := ⟨e,by simpa [mem_sphere] using he⟩
    let pm : UnitSphere E := ⟨-e,by simpa [mem_sphere] using he⟩
    have hpp := congrFun hfun pp
    have hpm := congrFun hfun pm
    have hpp' : (0-k)^2=0 := by simpa [f,d,pp] using hpp
    have he2 : dist e (-e)=2 := by
      rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ e,norm_smul,he]
      norm_num
    have hpm' : (2-k)^2=0 := by simpa [f,d,pm,he2] using hpm
    nlinarith
  have H : ∫ u,f u ∂σ = C*(2-k^2) := by
    have hf' : f = fun u => d u^2 - (2*k)*d u + k^2 := by funext u; dsimp [f]; ring
    rw [hf']
    have hsum : Integrable (fun u:UnitSphere E => d u^2-(2*k)*d u) σ := h2.sub (h1.const_mul (2*k))
    change (∫ u:UnitSphere E,d u^2-(2*k)*d u+k^2 ∂σ)=_
    rw [integral_add hsum (integrable_const _), integral_sub h2 (h1.const_mul (2*k)),integral_const_mul,hsquare,hmean,integral_const]
    simp only [smul_eq_mul]
    change 2*C-2*k*(k*C)+C*k^2=C*(2-k^2)
    ring
  rw [H] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos hC.le)

/-- The angular bound for every unit-volume measurable competitor, by matching
its second moment with a concrete shell. No centeredness premise is needed
for this bound when the moment is taken from the chosen origin. -/
theorem domain_mean_coarse (S : Set E) (hS : MeasurableSet S) (hv : (volume : Measure E) S=1)
    (h2 : IntegrableOn (fun x:E => ‖x‖^2) S volume) (e:E) (he:‖e‖=1)
    (hK : ∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
  pairDistance volume S S ≤ sphereChord e * Real.sqrt (∫ x in S, ‖x‖^2) := by
  obtain ⟨a,b,ha,hab,h1,hm⟩ := DistanceVariance.AnnulusMoments.exists_matching_squared_band volume S hS hv h2
  let T := radialBand (E:=E) a b
  let F : ℝ → ℝ := fun t => shellPot a b (Real.sqrt t • e)
  have hf : ConcaveOn ℝ (Ici 0) F := shellPot_concave_of_kernel a b h1 e he hK
  have hrad (x:E) : F (‖x‖^2) = ∫ y in T, dist x y := by
    change shellPot a b (Real.sqrt (‖x‖^2) • e) = shellPot a b x
    apply shellPot_radial
    simp [Real.sqrt_sq (norm_nonneg x),norm_smul,he]
  have H := euclidean_band_mean_distance volume S T ha hab rfl hS (band_meas a b) hv h1 h2 (band2 a b h1)
    hm.symm F hf hrad e he
  exact H.trans (hm ▸ shell_mean_coarse a b h1 e he hK)

/-- Coercivity for actual volume-one annuli, with positive constant determined by
strict variance of the spherical chord. -/
theorem shell_variance_coercive (e:E) (he:‖e‖=1)
    (hK : ∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
  ∃ c : ℝ, 0<c ∧ ∀ s : ℝ, 0≤s →
    c*(∫ x in unitAnnulus (E:=E) s, ‖x‖^2) ≤ uniformDistanceVariance (unitAnnulus (E:=E) s) := by
  let k := sphereChord e
  refine ⟨2-k^2,sub_pos.mpr (sphereChord_sq_lt_two e he),?_⟩
  intro s hs
  obtain ⟨a,b,_,_,heq,_⟩ := unitAnnulus_geometry (E:=E) s hs
  have hvol := unitAnnulus_mass (E:=E) s hs
  rw [heq] at hvol ⊢
  let T := radialBand (E:=E) a b
  have h := shell_mean_coarse a b hvol e he hK
  have hnn : 0≤pairDistance volume T T := integral_nonneg (fun _ => integral_nonneg (fun _ => dist_nonneg))
  have hm : 0≤∫ x in T, ‖x‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  have hnn2 : 0≤k*Real.sqrt (∫ x in T, ‖x‖^2) := mul_nonneg (sphereChord_nonneg e) (Real.sqrt_nonneg _)
  have H := (sq_le_sq₀ hnn hnn2).mpr h
  rw [mul_pow,Real.sq_sqrt hm] at H
  have : IsProbabilityMeasure ((volume : Measure E).restrict T) := ⟨by simpa [T] using hvol⟩
  have HV := centered_pair_variance ((volume : Measure E).restrict T) (band2 a b hvol) (band_center a b)
  change uniformDistanceVariance T = 2*(∫x in T, ‖x‖^2) - (pairDistance volume T T)^2 at HV
  rw [HV]
  nlinarith only [H]

/-- Global existence of an optimal unit-volume annulus from published spherical
concavity alone: no coercivity, matching or compactness premise remains. -/
theorem global_optimizer_exists_of_kernel
    (hK : ∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
  ∃ s : ℝ, 0≤s ∧ IsUnitDistanceMinimizer (unitAnnulus (E:=E) s) := by
  obtain ⟨e,he⟩ : ∃ e : E, ‖e‖=1 := by
    obtain ⟨x,hx⟩ := exists_ne (0:E)
    exact ⟨‖x‖⁻¹ • x,norm_smul_inv_norm (𝕜 := ℝ) hx⟩
  exact global_optimizer_exists hK (shell_variance_coercive e he hK)

#print axioms domain_mean_coarse
#print axioms shell_variance_coercive
#print axioms global_optimizer_exists_of_kernel
#print axioms sphereIso_preserving
#print axioms shell_mean_coarse
#print axioms sphereChord_sq_lt_two
end DistanceVariance
