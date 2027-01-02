module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace VasilyevReflection

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev EuclideanIso (d : ℕ) := Point d ≃ᵃⁱ[ℝ] Point d

/-- An affine hyperplane, specified by a unit normal and signed offset. -/
structure NormalPlane (d : ℕ) where
  normal : Point d
  unit_normal : ‖normal‖ = 1
  offset : ℝ

namespace NormalPlane

variable {d : ℕ} (H : NormalPlane d)

def points : Set (Point d) := {x | inner ℝ H.normal x = H.offset}

def linearMirror : Point d ≃ₗᵢ[ℝ] Point d :=
  (ℝ ∙ H.normal)ᗮ.reflection

theorem normal_self : inner ℝ H.normal H.normal = 1 := by
  rw [real_inner_self_eq_norm_sq, H.unit_normal]
  norm_num

theorem linearMirror_apply (x : Point d) :
    H.linearMirror x = x - (2 * inner ℝ H.normal x) • H.normal := by
  change (ℝ ∙ H.normal)ᗮ.reflection x = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [H.unit_normal]
  rw [two_smul, ← add_smul, ← two_mul]

def mirror : EuclideanIso d :=
  AffineIsometryEquiv.mk'
    (fun x => H.linearMirror x + (2 * H.offset) • H.normal)
    H.linearMirror 0 (by intro x; simp)

theorem mirror_apply (x : Point d) :
    H.mirror x = x - (2 * (inner ℝ H.normal x - H.offset)) • H.normal := by
  change H.linearMirror x + (2 * H.offset) • H.normal = _
  rw [H.linearMirror_apply]
  rw [mul_sub, sub_smul]
  abel

theorem mirror_fixed_iff (x : Point d) : H.mirror x = x ↔ x ∈ H.points := by
  rw [H.mirror_apply]
  change x - _ = x ↔ inner ℝ H.normal x = H.offset
  have hn : H.normal ≠ 0 := by
    intro hz
    have := H.unit_normal
    rw [hz, norm_zero] at this
    norm_num at this
  rw [sub_eq_self, smul_eq_zero, or_iff_left hn, mul_eq_zero]
  simp [sub_eq_zero]

end NormalPlane

def reflectionGroup {d m : ℕ} (H : Fin m → NormalPlane d) :
    Subgroup (EuclideanIso d) :=
  Subgroup.closure (Set.range fun i => (H i).mirror)

/-- Translation vectors of the actual subgroup of affine isometries. -/
def translationVectors {d : ℕ} (G : Subgroup (EuclideanIso d)) : Set (Point d) :=
  {v | ∃ g ∈ G, ∀ x, g x = x + v}

/-- Identity isolation in the ordinary finite-dimensional Euclidean isometry topology, expressed
by uniform closeness on one bounded ball. -/
def IdentityIsolated {d : ℕ} (G : Subgroup (EuclideanIso d)) : Prop :=
  ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧
    ∀ g ∈ G, (∀ x : Point d, ‖x‖ ≤ R → dist (g x) x < ε) → g = 1

def normalSpan {d m : ℕ} (H : Fin m → NormalPlane d) : Submodule ℝ (Point d) :=
  Submodule.span ℝ (Set.range fun i => (H i).normal)

/-- Every reflection word displaces every point by a vector in the span of the given normals. -/
theorem displacement_mem_span {d m : ℕ} (H : Fin m → NormalPlane d)
    {g : EuclideanIso d} (hg : g ∈ reflectionGroup H) :
    ∀ x, g x - x ∈ normalSpan H := by
  unfold reflectionGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    intro x
    rw [(H i).mirror_apply]
    have h : x - (2 * (inner ℝ (H i).normal x - (H i).offset)) • (H i).normal - x =
      -((2 * (inner ℝ (H i).normal x - (H i).offset)) • (H i).normal) := by abel
    rw [h]
    exact (normalSpan H).neg_mem ((normalSpan H).smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
  | one => simp
  | mul g h hg hh ihg ihh =>
    intro x
    have hz : (g * h) x - x = (g (h x) - h x) + (h x - x) := by
      simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply]
      abel
    rw [hz]
    exact (normalSpan H).add_mem (ihg (h x)) (ihh x)
  | inv g hg ih =>
    intro x
    have hz : g⁻¹ x - x = -(g (g⁻¹ x) - g⁻¹ x) := by
      simp
    rw [hz]
    exact (normalSpan H).neg_mem (ih (g⁻¹ x))

/-- If a subgroup element preserves every signed normal coordinate, it is the identity. -/
theorem identity_of_normal_coordinates {d m : ℕ} (H : Fin m → NormalPlane d)
    {g : EuclideanIso d} (hg : g ∈ reflectionGroup H)
    (hfix : ∀ i x, inner ℝ (H i).normal (g x) = inner ℝ (H i).normal x) : g = 1 := by
  apply AffineIsometryEquiv.ext
  intro x
  have hm := displacement_mem_span H hg x
  have ho : g x - x ∈ (normalSpan H)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      rw [inner_sub_right, hfix, sub_self]
    | zero => simp
    | add x y hx hy ihx ihy => simp [inner_add_left, ihx, ihy]
    | smul a x hx ih => simp [real_inner_smul_left, ih]
  have hz : inner ℝ (g x - x) (g x - x) = 0 := (Submodule.mem_orthogonal _ _).mp ho _ hm
  rw [real_inner_self_eq_norm_sq] at hz
  have hnorm : ‖g x - x‖ = 0 := by nlinarith
  simpa using sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end VasilyevReflection
