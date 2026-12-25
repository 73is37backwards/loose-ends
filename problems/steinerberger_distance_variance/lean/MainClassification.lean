module

public import problems.steinerberger_distance_variance.lean.SteinerbergerFullShape
public import problems.steinerberger_distance_variance.lean.HighDimComplete
public import problems.steinerberger_distance_variance.lean.FixedMoment
public import problems.steinerberger_distance_variance.lean.OptimalParameters
public import problems.steinerberger_distance_variance.lean.LowDimAll

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric DistanceVariance.AnnulusMoments Function
open scoped ENNReal Pointwise Topology
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

/-- Extended variance is translation invariant even in the infinite-cost case. -/
theorem extVariance_translate (S:Set E) (c:E) :
    extendedNormalizedVariance (translateDomain S c)=extendedNormalizedVariance S := by
  let f : E×E ≃ᵐ E×E := (MeasurableEquiv.addRight c).prodCongr (MeasurableEquiv.addRight c)
  have he := ((translate_meas_preserving S c).prod (translate_meas_preserving S c)).map_eq
  change ((cond volume S).prod (cond volume S)).map f=
    (cond volume (translateDomain S c)).prod (cond volume (translateDomain S c)) at he
  unfold extendedNormalizedVariance
  rw [←he]
  simp_rw [evariance,lintegral_map_equiv,integral_map_equiv]
  congr 1
  funext p
  have H (q:E×E) : dist (f q).1 (f q).2=dist q.1 q.2 := dist_add_right _ _ _
  simp_rw [H]

theorem lebesgue_min_translate (S:Set E) (c:E) (hS:IsLebesgueMinimizer S) :
    IsLebesgueMinimizer (translateDomain S c) := by
  obtain ⟨B,hB,heq⟩:=hS.1
  refine ⟨⟨translateDomain B c,translate_meas hB c,translateDomain_ae_congr_haar S B c heq⟩,
    by simpa [translate_volume] using hS.2.1,by simpa [translate_volume] using hS.2.2.1,?_⟩
  intro T ht hm
  rw [extVariance_translate]
  exact hS.2.2.2 T ht (hm.trans (translate_volume S c))

/-- Every optimizer in d≥5 is a genuine translated spherical annulus, now in
ordinary radius coordinates; a centered optimizer exists at every prescribed
volume. This theorem uses no literature premises. -/
theorem steinerberger_high_dimensions (d:ℕ) (hd:5≤d) (v:ℝ) (hv:0<v) :
    (∃ a b:ℝ, 0<a ∧ a<b ∧ volume (band (E:=EuclideanSpace ℝ (Fin d)) a b)=ENNReal.ofReal v ∧
      IsLebesgueMinimizer (band (E:=EuclideanSpace ℝ (Fin d)) a b)) ∧
      ∀ S:Set (EuclideanSpace ℝ (Fin d)), IsLebesgueMinimizer S →
        ∃ z:EuclideanSpace ℝ (Fin d), ∃ a b:ℝ, 0<a ∧ a<b ∧
          (translateDomain S z =ᵐ[volume] band a b) ∧
          volume (band (E:=EuclideanSpace ℝ (Fin d)) a b)=volume S ∧
          IsLebesgueMinimizer (band a b : Set (EuclideanSpace ℝ (Fin d))) ∧
          (∀ K:Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → ¬ K =ᵐ[volume] S) := by
  let : NeZero d:=⟨by omega⟩
  let E:=EuclideanSpace ℝ (Fin d)
  obtain ⟨⟨S,hS,hopt⟩,H⟩ := steinerberger_annulus_unconditional d hd v hv
  have HH (T:Set E) (hT:IsLebesgueMinimizer T) :
      ∃ z:E, ∃ a b:ℝ, 0<a ∧ a<b ∧ (translateDomain T z =ᵐ[volume] band a b) ∧
        volume (band (E:=E) a b)=volume T ∧ IsLebesgueMinimizer (band a b : Set E) ∧
        (∀ K:Set E, Convex ℝ K → ¬ K =ᵐ[volume] T) := by
    obtain ⟨z,a,b,ha,hab,hAE,hNC⟩:=H T hT
    have hB : band (E:=E) (Real.sqrt a) (Real.sqrt b)=radialBand a b := by
      rw [band_eq_sq _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt ha.le,Real.sq_sqrt (ha.trans hab).le]
      rfl
    rw [←hB] at hAE
    let B : Set E := band (Real.sqrt a) (Real.sqrt b)
    have hvol : volume B=volume T := (measure_congr hAE).symm.trans (translate_volume T z)
    have hG : IsLebesgueMinimizer (translateDomain T z) := lebesgue_min_translate T z hT
    have hmin : IsLebesgueMinimizer B := by
      rw [lebesgue_minimizer_iff_borel_rep B B (band_closed _ _).measurableSet .rfl]
      exact (lebesgue_minimizer_iff_borel_rep _ B (band_closed _ _).measurableSet hAE).mp hG
    exact ⟨z,_,_,Real.sqrt_pos.mpr ha,Real.sqrt_lt_sqrt ha.le hab,hAE,hvol,hmin,hNC⟩
  obtain ⟨z,a,b,ha,hab,hAE,hm,hmin,_⟩:=HH S hopt
  exact ⟨⟨a,b,ha,hab,hm.trans hS,hmin⟩,HH⟩

/-- At each dimension at least five, the optimizing radius pair exists for
the unit-ball volume used in the asymptotic theorem. -/
theorem optimizing_unit_ball_profiles_exist (n:ℕ) (hn:2≤n) :
    ∃ L>0, IsLebesgueMinimizer (HighDimComplete.domain n L) := by
  let E:=HighDimComplete.E n
  let v:ℝ:=volume.real (ball (0:E) 1)
  have hv : 0<v := unitvol_pos volume
  obtain ⟨⟨a,b,ha,hab,hm,hmin⟩,_⟩:=steinerberger_high_dimensions (n+3) (by omega) v hv
  change volume (band (E:=E) a b)=ENNReal.ofReal v at hm
  have hV : ENNReal.ofReal v=volume (ball (0:E) 1) := ENNReal.ofReal_toReal measure_ball_lt_top.ne
  obtain ⟨L,hL,_,hdom⟩ := HighDimComplete.geometric_radius_parameter n ha hab (hm.trans hV)
  exact ⟨L,hL,hdom ▸ hmin⟩

end DistanceVariance
#print axioms DistanceVariance.steinerberger_high_dimensions
#print axioms DistanceVariance.optimizing_unit_ball_profiles_exist
