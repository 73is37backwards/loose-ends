module
public import problems.melzak_right_cylinder.lean.TubeVolume
public import Mathlib.Analysis.Convex.Measure
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped Pointwise
noncomputable section

/-- The nondegenerate literal cylinder of Melzak: the base has interior in its
(n-1)-dimensional affine hyperplane, not necessarily in the ambient space. -/
def GenuineRightCylinder {n : ℕ} (C : Set (E n)) : Prop :=
  ∃ (B : Set (E n)) (u : E n) (l s : ℝ), ‖u‖=1 ∧ 0<l ∧
    IsCompact B ∧ Convex ℝ B ∧ (∀ b∈B, inner ℝ u b=s) ∧
    (interior (slice B u s)).Nonempty ∧ C=tube B u l

theorem genuine_is_right {n : ℕ} {C : Set (E n)} (h : GenuineRightCylinder C) :
    RightCylinder C := by
  obtain ⟨B,u,l,s,hu,hl,hBc,hBv,hp,_,he⟩ := h
  exact ⟨B,u,l,s,hu,hl,hBc,hBv,hp,he⟩

theorem slice_convex {n : ℕ} {K : Set (E n)} (hK : Convex ℝ K) (u : E n) (s : ℝ) :
    Convex ℝ (slice K u s) := by
  intro x hx y hy a b ha hb hab
  change ((a • x + b • y : Perp u) : E n) + s • u ∈ K
  have hh := hK hx hy ha hb hab
  change a • ((x : E n) + s • u) + b • ((y : E n) + s • u) ∈ K at hh
  convert hh using 1
  simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul]
  have hs : a*s+b*s=s := by rw [← add_mul, hab, one_mul]
  conv_lhs => rw [← hs, add_smul]
  abel

theorem positive_right_is_genuine {n : ℕ} {C : Set (E n)} (h : RightCylinder C)
    (hpos : 0<vol C) : GenuineRightCylinder C := by
  obtain ⟨B,u,l,s,hu,hl,hBc,hBv,hp,he⟩ := h
  refine ⟨B,u,l,s,hu,hl,hBc,hBv,hp,?_ ,he⟩
  have huv : 0 < inner ℝ u u := by rw [unit_inner_self hu]; norm_num
  rw [he, vol_tube_oblique B u u s l hBc hu huv hl.le hp, unit_inner_self hu, mul_one] at hpos
  have harea : 0<area B u s := (mul_pos_iff_of_pos_left hl).mp hpos
  by_contra hn
  have hzero := (slice_convex hBv u s).addHaar_frontier (volume : Measure (Perp u))
  rw [frontier, not_nonempty_iff_eq_empty.mp hn, sdiff_empty,
    (slice_compact hBc hu s).isClosed.closure_eq] at hzero
  unfold area vol at harea
  rw [measureReal_def, hzero, ENNReal.toReal_zero] at harea
  exact (lt_irrefl _ harea)

/-- Positive volume rules out degeneracy also in ambient dimension n. -/
theorem positive_right_body {n : ℕ} {C : Set (E n)} (h : RightCylinder C)
    (hpos : 0 < vol C) : Body C := by
  obtain ⟨B,u,l,s,hu,hl,hBc,hBv,hp,he⟩ := h
  have hC : IsCompact C := he.symm ▸ tube_compact hBc u l
  have hconv : Convex ℝ C := by
    have ht : tube B u l = B + segment u 0 l := by
      ext x; constructor
      · rintro ⟨b,hb,t,ht,rfl⟩; exact ⟨b,hb,t•u,⟨t,ht,rfl⟩,rfl⟩
      · rintro ⟨b,hb,_,⟨t,ht,rfl⟩,rfl⟩; exact ⟨b,hb,t,ht,rfl⟩
    rw [he,ht]
    exact hBv.add (segment_convex u _ _)
  refine ⟨hC,hconv,?_⟩
  by_contra hn
  have hzero := hconv.addHaar_frontier (volume : Measure (E n))
  rw [frontier,not_nonempty_iff_eq_empty.mp hn, sdiff_empty, hC.isClosed.closure_eq] at hzero
  unfold vol at hpos
  rw [measureReal_def,hzero,ENNReal.toReal_zero] at hpos
  exact lt_irrefl _ hpos

end
end MelzakCylinder
