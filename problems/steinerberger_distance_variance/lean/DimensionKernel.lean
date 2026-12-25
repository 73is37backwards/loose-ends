module

public import problems.steinerberger_distance_variance.lean.SphereProjectionIdentity
public import problems.steinerberger_distance_variance.lean.Height3Law
public import problems.steinerberger_distance_variance.lean.SphereCoercivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric Function Module
open scoped Pointwise ENNReal InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [FiniteDimensional ℝ F]

def sphereInterIso (g : E ≃ₗᵢ[ℝ] F) : UnitSphere E ≃ᵐ UnitSphere F where
  toFun x := ⟨g x, by simp⟩
  invFun x := ⟨g.symm x, by simp⟩
  left_inv x := Subtype.ext (g.symm_apply_apply _)
  right_inv x := Subtype.ext (g.apply_symm_apply _)
  measurable_toFun := by exact (g.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := by exact (g.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

lemma sphereInterIso_preserving (g : E ≃ₗᵢ[ℝ] F) :
  MeasurePreserving (sphereInterIso g) (volume : Measure E).toSphere (volume : Measure F).toSphere := by
  refine ⟨(sphereInterIso g).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereInterIso g).measurable hs, Measure.toSphere_apply' _ ((sphereInterIso g).measurable hs), Measure.toSphere_apply' _ hs,
    g.toLinearEquiv.finrank_eq]
  congr 1
  have h : (Ioo (0:ℝ) 1) • ((↑) '' ((sphereInterIso g) ⁻¹' s)) =
      g ⁻¹' ((Ioo (0:ℝ) 1) • ((↑) '' s)) := by
    ext x; constructor
    · rintro ⟨r,hr,u,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,g (y:E),⟨sphereInterIso g y,hy,rfl⟩, (g.map_smul r _).symm⟩
    · rintro ⟨r,hr,u,⟨y,hy,rfl⟩,hxy⟩
      let z := (sphereInterIso g).symm y
      have hz : sphereInterIso g z = y := (sphereInterIso g).apply_symm_apply y
      refine ⟨r,hr,(z:E),⟨z,by simpa only [mem_preimage,hz] using hy,rfl⟩,?_⟩
      apply g.injective
      rw [g.map_smul]
      have H : g (z:E) = y := congrArg Subtype.val hz
      rw [H]
      exact hxy
  rw [h]
  have hm : MeasurePreserving g.toMeasurableEquiv (volume : Measure E) (volume : Measure F) := g.measurePreserving
  exact hm.measure_preimage_equiv _

lemma kernel_isometry (g : E ≃ₗᵢ[ℝ] F) (y:E) (t:ℝ) :
  sphericalDistanceKernel (g y) t = sphericalDistanceKernel y t := by
  have H := (sphereInterIso_preserving g).integral_comp' (fun u:UnitSphere F => dist (Real.sqrt t • (u:F)) (g y))
  change (∫ u : UnitSphere E,dist (Real.sqrt t • g (u:E)) (g y) ∂(volume:Measure E).toSphere) = _ at H
  simp_rw [← g.map_smul,g.dist_map] at H
  exact H.symm

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Erest (d : ℕ) := EuclideanSpace ℝ (Fin (d-3))
abbrev Epartition (d : ℕ) := WithLp 2 (E3 × Erest d)

def dimension_isometry (d : ℕ) (hd : 3≤d) : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] Epartition d := by
  let G := Epartition d
  have hG : finrank ℝ G=d := by
    rw [show finrank ℝ G = finrank ℝ (E3 × Erest d) from
        (WithLp.linearEquiv 2 ℝ (E3 × Erest d)).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
    omega
  exact (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).equiv (stdOrthonormalBasis ℝ G)
    (finCongr (by rw [finrank_euclideanSpace_fin,hG]))

lemma three_kernel_identity (y : E3) (a:ℝ) (ha : 0≤a) :
  sphericalDistanceKernel y (a^2) = (volume : Measure E3).toSphere.real univ * ProjectedKernel.mean3 ‖y‖ a := by
  have hd : finrank ℝ E3=3 := finrank_euclideanSpace_fin
  rw [DistanceVariance.Height3.three_sphericalDistanceKernel y hd,Real.sqrt_sq ha,DistanceVariance.Height3.three_sphere_mass hd]

theorem spherical_concavity_all (d:ℕ) (hd:3≤d) (y:EuclideanSpace ℝ (Fin d)) :
  ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y) := by
  let g := dimension_isometry d hd
  obtain ⟨e,he⟩ : ∃ e:E3, ‖e‖=1 := by
    obtain ⟨x,hx⟩ := exists_ne (0:E3)
    exact ⟨‖x‖⁻¹ • x,norm_smul_inv_norm (𝕜 := ℝ) hx⟩
  have H := SphereProjectionIdentity.split_kernel_concave (G:=Erest d) e he three_kernel_identity (g y)
  exact H.congr (fun t _ => kernel_isometry g y t)

theorem spherical_strict_concavity_all (d:ℕ) (hd:4≤d) (y:EuclideanSpace ℝ (Fin d)) :
  StrictConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y) := by
  let g := dimension_isometry d (by omega)
  let : NeZero (d-3) := ⟨by omega⟩
  obtain ⟨e,he⟩ : ∃ e:E3, ‖e‖=1 := by
    obtain ⟨x,hx⟩ := exists_ne (0:E3)
    exact ⟨‖x‖⁻¹ • x,norm_smul_inv_norm (𝕜 := ℝ) hx⟩
  have H := SphereProjectionIdentity.split_kernel_strict (G:=Erest d) e he three_kernel_identity (g y)
  exact H.congr (fun t _ => kernel_isometry g y t)

#print axioms sphereInterIso_preserving
#print axioms kernel_isometry
#print axioms spherical_concavity_all
#print axioms spherical_strict_concavity_all
end DistanceVariance
