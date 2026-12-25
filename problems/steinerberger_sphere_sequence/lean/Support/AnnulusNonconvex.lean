module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Tactic
public import problems.steinerberger_sphere_sequence.lean.Support.AnnulusMoments

@[expose] public section
noncomputable section
namespace DistanceVariance.AnnulusMoments
open Set MeasureTheory MeasureTheory.Measure Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
/-- An open set contained almost everywhere in a closed set is contained literally. -/
theorem open_subset_closed_of_ae {U A C : Set E} (hU : IsOpen U) (hC : IsClosed C)
    (hUA : U⊆A) (hAE : A =ᵐ[μ] C) : U⊆C := by
  intro x hx
  by_contra h
  have H := ae_eq_set.mp hAE
  have H₀ : μ (U\C)=0 := measure_mono_null (sdiff_subset_sdiff_left hUA) H.1
  have Ho := hU.sdiff hC
  have Hpos : 0<μ (U\C) := by
    apply measure_pos_of_nonempty_interior
    rw [Ho.interior_eq]
    exact ⟨x,hx,h⟩
  exact Hpos.ne' H₀

omit [Nontrivial E] in
theorem convex_closure_ae {K : Set E} (hK : Convex ℝ K) : closure K =ᵐ[μ] K := by
  rw [ae_eq_set]
  refine ⟨?_,?_⟩
  · apply measure_mono_null _ (hK.addHaar_frontier μ)
    intro x hx
    exact ⟨hx.1,fun H ↦ hx.2 (interior_subset H)⟩
  · rw [sdiff_eq_empty.mpr subset_closure,measure_empty]

/-- No positive-mass annulus with a genuine hole agrees almost everywhere with any
convex set. This uses actual Haar volume, not merely pointwise non-convexity. -/
theorem genuine_band_not_convex_ae (K : Set E) (hK : Convex ℝ K) {a b : ℝ}
    (ha : 0<a) (hab : a<b) : ¬ K =ᵐ[μ] band (E:=E) a b := by
  intro hAE
  let T := band (E:=E) a b
  let U : Set E := {x | a<‖x‖ ∧ ‖x‖<b}
  let C := closure K
  have hC : IsClosed C := isClosed_closure
  have hConv : Convex ℝ C := hK.closure
  have hTC : T =ᵐ[μ] C := (convex_closure_ae μ hK).trans hAE |>.symm
  have hU : IsOpen U := by
    dsimp [U]; rw [Set.ofPred_and]
    exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUT : U⊆T := fun x hx ↦ ⟨hx.1.le,hx.2.le⟩
  have hUC : U⊆C := open_subset_closed_of_ae μ hU hC hUT hTC
  obtain ⟨e,he⟩ := exists_ne (0:E)
  let r := (a+b)/2
  let p := (r/‖e‖) • e
  have hr : 0<r := by dsimp [r]; linarith
  have he' : 0<‖e‖ := norm_pos_iff.mpr he
  have hP : ‖p‖=r := by
    rw [show p = (r/‖e‖) • e from rfl,norm_smul,Real.norm_of_nonneg (div_nonneg hr.le he'.le)]
    field_simp [he'.ne']
  have hp : p∈U := by dsimp [U]; rw [hP]; dsimp [r]; constructor <;> linarith
  have hnp : -p∈U := by simpa [U,norm_neg] using hp
  have hci : (interior C).Nonempty := ⟨p,hU.subset_interior_iff.mpr hUC hp⟩
  have hIT : interior C⊆T := open_subset_closed_of_ae μ isOpen_interior
    (band_closed a b) interior_subset hTC.symm
  have hCT : C⊆T := by
    have H := closure_mono hIT
    rw [hConv.closure_interior_eq_closure_of_nonempty_interior hci,hC.closure_eq,
      (band_closed (E:=E) a b).closure_eq] at H
    exact H
  have hz : (0:E)∈C := by
    have H := hConv (hUC hp) (hUC hnp) (a:=(1/2:ℝ)) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg,add_neg_cancel] using H
  have H := (hCT hz).1
  simp at H
  linarith

theorem genuine_squared_band_not_convex_ae (K : Set E) (hK : Convex ℝ K) {a b : ℝ}
    (ha : 0<a) (hab : a<b) :
    ¬ K =ᵐ[μ] {x : E | a≤‖x‖^2 ∧ ‖x‖^2≤b} := by
  have hb : 0≤b := (ha.trans hab).le
  have H := band_eq_sq (E:=E) (Real.sqrt a) (Real.sqrt b) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt ha.le,Real.sq_sqrt hb] at H
  rw [← H]
  exact genuine_band_not_convex_ae μ K hK (Real.sqrt_pos.mpr ha) (Real.sqrt_lt_sqrt ha.le hab)

#print axioms genuine_band_not_convex_ae
#print axioms genuine_squared_band_not_convex_ae
end DistanceVariance.AnnulusMoments
