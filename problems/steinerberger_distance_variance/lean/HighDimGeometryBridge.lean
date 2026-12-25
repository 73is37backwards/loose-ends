module

public import problems.steinerberger_distance_variance.lean.HighDimRadius
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimGeometryBridge
open MeasureTheory Set Metric Function HighDimExpectation HighDimRadius HighDimLaw
open scoped ENNReal InnerProductSpace RealInnerProductSpace
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Rearrange two independent pairs into their independent coordinates. -/
theorem crossing (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (A×B)×(A×B) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have H1 := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have H2 := (MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc ν μ ν).symm MeasurableEquiv.prodAssoc)
  have H3 := (MeasurePreserving.id μ).prod ((Measure.measurePreserving_swap (μ:=ν) (ν:=μ)).prod (MeasurePreserving.id ν))
  have H4 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ ν ν)
  have H5 := (measurePreserving_prodAssoc μ μ (ν.prod ν)).symm MeasurableEquiv.prodAssoc
  exact H5.comp (H4.comp (H3.comp (H2.comp H1)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1
def dot (p : Sphere E×Sphere E) : ℝ := ⟪(p.1:E),(p.2:E)⟫_ℝ
def radialPoint (n : ℕ) (L : ℝ) (p : ℝ×Sphere E) : E := radius (n+3) L p.1 • (p.2:E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem radialPoint_cont (n : ℕ) (L : ℝ) : Continuous (radialPoint (E:=E) n L) := by
  unfold radialPoint
  exact ((radius_cont (n+3) L).comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)

omit [MeasurableSpace E] [BorelSpace E] in
theorem dot_cont : Continuous (@dot E _ _) := by
  unfold dot; fun_prop

theorem radius_factor (n : ℕ) (L t : ℝ) :
    radius (n+3) L t=outer (n+3) L*Real.exp (-t*(invD n)) := by
  unfold radius invD
  push_cast
  ring

theorem radius_factor_sq (n : ℕ) (L t : ℝ) :
    (radius (n+3) L t)^2=(outer (n+3) L)^2*HighDimPair.coord t (invD n) := by
  rw [radius_factor,mul_pow,←Real.exp_nat_mul]
  congr 1; unfold HighDimPair.coord; norm_num; ring

theorem radius_product (n : ℕ) (L t u : ℝ) :
    radius (n+3) L t*radius (n+3) L u=(outer (n+3) L)^2*
      Real.sqrt (HighDimPair.coord t (invD n)*HighDimPair.coord u (invD n)) := by
  have h1 := radius_factor_sq n L t
  have h2 := radius_factor_sq n L u
  have h3 := Real.sq_sqrt (mul_nonneg (HighDimPair.coord_pos t (invD n)).le (HighDimPair.coord_pos u (invD n)).le)
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_right (fun h => by nlinarith [mul_pos (radius_pos (n+3) L t) (radius_pos (n+3) L u),mul_nonneg (sq_nonneg (outer (n+3) L)) (Real.sqrt_nonneg (HighDimPair.coord t (invD n)*HighDimPair.coord u (invD n)))])
  rw [mul_pow,h1,h2,mul_pow,h3]; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem distance_factor (n : ℕ) (L t u : ℝ) (x y : Sphere E) :
    ‖radialPoint n L (t,x)-radialPoint n L (u,y)‖ =
      (Real.sqrt 2*outer (n+3) L)*kernel (invD n) (t,u) (dot (x,y)) := by
  have hnx : ‖(x:E)‖=1 := by simp
  have hny : ‖(y:E)‖=1 := by simp
  have hnorm := norm_sub_sq_real (radialPoint n L (t,x)) (radialPoint n L (u,y))
  simp only [radialPoint,norm_smul,Real.norm_of_nonneg (radius_pos (n+3) L t).le,Real.norm_of_nonneg (radius_pos (n+3) L u).le,hnx,hny,mul_one,real_inner_smul_left,real_inner_smul_right] at hnorm
  have hdot : |dot (x,y)|≤1 := by
    have H := abs_real_inner_le_norm (x:E) (y:E)
    simpa [dot,hnx,hny] using H
  let q := HighDimPair.coord t (invD n)
  let r := HighDimPair.coord u (invD n)
  let z := dot (x,y)
  let b := outer (n+3) L
  have hqr : 0≤q*r := mul_nonneg (HighDimPair.coord_pos t (invD n)).le (HighDimPair.coord_pos u (invD n)).le
  have hs : Real.sqrt (q*r)≤(q+r)/2 := by
    have hc := HighDimPair.C_ge_one t u (invD n)
    have hp : 0<Real.sqrt (q*r) := Real.sqrt_pos.mpr (mul_pos (HighDimPair.coord_pos t (invD n)) (HighDimPair.coord_pos u (invD n)))
    change 1≤(q+r)/(2*Real.sqrt (q*r)) at hc
    have h := (le_div_iff₀ (show 0<2*Real.sqrt (q*r) by positivity)).mp hc
    linarith
  have harg : 0≤(q+r)/2-Real.sqrt (q*r)*z := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hdot).2 (Real.sqrt_nonneg (q*r))
    change Real.sqrt (q*r)*z≤_ at this
    linarith
  have hsq : (kernel (invD n) (t,u) z)^2=(q+r)/2-Real.sqrt (q*r)*z := Real.sq_sqrt harg
  have hSq2 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hpos : 0≤(Real.sqrt 2*outer (n+3) L)*kernel (invD n) (t,u) (dot (x,y)) := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (outer_pos _ _).le) (Real.sqrt_nonneg _)
  apply (pow_left_inj₀ (norm_nonneg _) hpos (by decide : (2:ℕ)≠0)).mp
  change ‖radius (n+3) L t • (x:E)-radius (n+3) L u • (y:E)‖^2 = _
  rw [hnorm,radius_factor_sq,radius_factor_sq]
  have hw : radius (n+3) L u*(radius (n+3) L t*⟪(x:E),(y:E)⟫_ℝ) =
      (outer (n+3) L)^2*Real.sqrt (q*r)*z := by
    rw [←mul_assoc,mul_comm (radius (n+3) L u) (radius (n+3) L t),radius_product]; rfl
  rw [hw,mul_pow,mul_pow,hSq2]
  change _=(2*b^2)*kernel (invD n) (t,u) z^2
  rw [hsq]
  change ((b^2)*q-2*(b^2*Real.sqrt (q*r)*z)+(b^2)*r)=(2*b^2)*((q+r)/2-Real.sqrt (q*r)*z)
  ring

end DistanceVariance.HighDimGeometryBridge
