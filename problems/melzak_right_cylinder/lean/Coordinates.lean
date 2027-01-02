module
public import problems.melzak_right_cylinder.lean.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped Pointwise
noncomputable section

variable {n : ℕ}

theorem perp_inner (u : E n) (y : Perp u) : inner ℝ u (y : E n) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property

theorem unit_inner_self {u : E n} (hu : ‖u‖ = 1) : inner ℝ u u = 1 := by
  rw [real_inner_self_eq_norm_sq, hu]; norm_num

def coordIso (u : E n) (hu : ‖u‖ = 1) : WithLp 2 (Perp u × ℝ) ≃ₗᵢ[ℝ] E n :=
  (LinearIsometryEquiv.withLpProdComm 2 ℝ (Perp u) ℝ).trans
    ((LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton u hu)
      (LinearIsometryEquiv.refl ℝ (Perp u))).trans
      (ℝ ∙ u).orthogonalDecomposition.symm)

def coordEquiv (u : E n) (hu : ‖u‖ = 1) : (Perp u × ℝ) ≃ᵐ E n :=
  (MeasurableEquiv.toLp 2 (Perp u × ℝ)).trans (coordIso u hu).toMeasurableEquiv

@[simp] theorem coordEquiv_apply (u : E n) (hu : ‖u‖ = 1) (p : Perp u × ℝ) :
    coordEquiv u hu p = (p.1 : E n) + p.2 • u := by
  change p.2 • u + (p.1 : E n) = _
  exact add_comm _ _

theorem coordMeasurePreserving (u : E n) (hu : ‖u‖ = 1) :
    MeasurePreserving (coordEquiv u hu) volume volume :=
  (WithLp.volume_preserving_toLp (Perp u) ℝ).trans (coordIso u hu).measurePreserving

theorem height_coord {u : E n} (hu : ‖u‖ = 1) (y : Perp u) (s : ℝ) :
    inner ℝ u ((y : E n) + s • u) = s := by
  simp [inner_add_right, real_inner_smul_right, perp_inner, hu]

theorem coord_unique {u : E n} (hu : ‖u‖ = 1) {y z : Perp u} {s t : ℝ}
    (h : (y : E n) + s • u = (z : E n) + t • u) : y = z ∧ s = t := by
  have h' : (y,s) = (z,t) := (coordEquiv u hu).injective (by simpa using h)
  exact Prod.mk.inj h'

theorem coord_repr {u : E n} (hu : ‖u‖ = 1) (x : E n) :
    ∃ y : Perp u, x = (y : E n) + (inner ℝ u x) • u := by
  let p := (coordEquiv u hu).symm x
  have hp : (p.1 : E n) + p.2 • u = x := by
    have h := (coordEquiv u hu).apply_symm_apply x
    change coordEquiv u hu p = x at h
    rw [coordEquiv_apply] at h
    exact h
  have ht : inner ℝ u x = p.2 := by rw [← hp, height_coord hu]
  exact ⟨p.1, by rw [ht, hp]⟩

end
end MelzakCylinder
