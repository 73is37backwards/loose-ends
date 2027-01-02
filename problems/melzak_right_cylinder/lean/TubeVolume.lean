module
public import problems.melzak_right_cylinder.lean.MeasureBasic
public import problems.melzak_right_cylinder.lean.Upper
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

noncomputable section

/-- An oblique sweep of a compact base in a fixed hyperplane has sections
that are literal translates of that base, throughout the traversed interval. -/
theorem tube_slice_mem {n : ℕ} (B : Set (E n)) {u v : E n} {s l : ℝ}
    (hu : ‖u‖=1) (ha : 0 < inner ℝ u v)
    (hplane : ∀ b∈B, inner ℝ u b=s)
    (p : Perp u) (hp : v=(p:E n)+(inner ℝ u v) • u)
    (t : ℝ) (y : Perp u) :
    y ∈ slice (tube B v l) u t ↔
      t ∈ Icc s (s+l*inner ℝ u v) ∧
        y ∈ (fun z : Perp u => z+((t-s)/inner ℝ u v) • p) '' slice B u s := by
  let a := inner ℝ u v
  have hdecomp (z : Perp u) (r : ℝ) :
      (z:E n)+s • u+r • v = ((z+r • p : Perp u):E n)+(s+r*a) • u := by
    rw [hp]
    change (z:E n)+s • u+r • ((p:E n)+a • u) = _
    push_cast
    module
  constructor
  · intro hy
    change (y:E n)+t • u ∈ tube B v l at hy
    obtain ⟨b,hb,r,hr,heq⟩ := hy
    obtain ⟨z,hz⟩ := coord_repr hu b
    rw [hplane b hb] at hz
    have hzmem : z ∈ slice B u s := by change (z:E n)+s • u ∈ B; rwa [← hz]
    rw [hz,hdecomp z r] at heq
    obtain ⟨hyz,ht⟩ := coord_unique hu heq
    change t=s+r*a at ht
    have htr : (t-s)/a = r := by
      apply (div_eq_iff ha.ne').mpr
      linarith
    refine ⟨⟨?_,?_⟩,⟨z,hzmem,?_⟩⟩
    · change s≤t
      rw [ht]
      exact le_add_of_nonneg_right (mul_nonneg hr.1 ha.le)
    · change t≤s+l*a
      rw [ht]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hr.2 ha.le) _
    · change z+((t-s)/a) • p=y
      rw [htr]
      exact hyz.symm
  · rintro ⟨ht,⟨z,hz,rfl⟩⟩
    let r := (t-s)/a
    have hr : r∈Icc 0 l := by
      refine ⟨div_nonneg (sub_nonneg.mpr ht.1) ha.le,?_⟩
      change (t-s)/a≤l
      apply (div_le_iff₀ ha).mpr
      have hh := ht.2
      change t≤s+l*a at hh
      linarith
    have htr : t=s+r*a := by
      dsimp only [r]
      rw [div_mul_cancel₀ _ ha.ne']
      ring
    change (↑(z+r • p):E n)+t • u ∈ tube B v l
    refine ⟨(z:E n)+s • u,hz,r,hr,?_⟩
    rw [hdecomp z r, ← htr]

theorem tube_slice_eq {n : ℕ} (B : Set (E n)) {u v : E n} {s l : ℝ}
    (hu : ‖u‖=1) (ha : 0 < inner ℝ u v)
    (hplane : ∀ b∈B, inner ℝ u b=s)
    (p : Perp u) (hp : v=(p:E n)+(inner ℝ u v) • u)
    (t : ℝ) :
    slice (tube B v l) u t =
      if t ∈ Icc s (s+l*inner ℝ u v) then
        (fun z : Perp u => z+((t-s)/inner ℝ u v) • p) '' slice B u s
      else ∅ := by
  classical
  ext y
  rw [tube_slice_mem B hu ha hplane p hp]
  by_cases ht : t∈Icc s (s+l*inner ℝ u v) <;> simp [ht]

theorem tube_area_eq {n : ℕ} (B : Set (E n)) {u v : E n} {s l : ℝ}
    (hu : ‖u‖=1) (ha : 0 < inner ℝ u v)
    (hplane : ∀ b∈B, inner ℝ u b=s) :
    (fun t => area (tube B v l) u t) =
       (Icc s (s+l*inner ℝ u v)).indicator (fun _ => area B u s) := by
  classical
  obtain ⟨p,hp⟩ := coord_repr hu v
  funext t
  unfold area
  rw [tube_slice_eq B hu ha hplane p hp]
  by_cases ht : t∈Icc s (s+l*inner ℝ u v)
  · simp only [ht, ite_true, indicator_of_mem]
    rw [vol, image_add_right, measureReal_def, measure_preimage_add_right]
    rfl
  · simp [ht,vol]

theorem vol_tube_oblique {n : ℕ} (B : Set (E n)) (u v : E n) (s l : ℝ)
    (hB : IsCompact B) (hu : ‖u‖=1) (ha : 0 < inner ℝ u v) (hl : 0≤l)
    (hplane : ∀ b∈B, inner ℝ u b=s) :
    vol (tube B v l)=l*inner ℝ u v*area B u s := by
  rw [vol_slices (tube_compact hB v l) hu, tube_area_eq B hu ha hplane]
  rw [integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (le_add_of_nonneg_right (mul_nonneg hl ha.le)),smul_eq_mul]
  ring

theorem vol_tube_right_slice {n : ℕ} (Q : Set (E n)) (u : E n) (s l : ℝ)
    (hQ : IsCompact Q) (hu : ‖u‖=1) (hl : 0≤l) :
    vol (tube {x | x∈Q ∧ inner ℝ u x=s} u l)=l*area Q u s := by
  let B : Set (E n) := {x | x∈Q ∧ inner ℝ u x=s}
  have hB : IsCompact B := hQ.inter_right
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hplane : ∀ b∈B, inner ℝ u b=s := fun _ hb => hb.2
  have hau : inner ℝ u u=1 := unit_inner_self hu
  have hs : slice B u s = slice Q u s := by
    ext y
    change ((y:E n)+s • u ∈ Q ∧ inner ℝ u ((y:E n)+s • u)=s) ↔ _
    rw [height_coord hu]
    simp [slice]
  rw [show {x | x∈Q ∧ inner ℝ u x=s}=B from rfl,
    vol_tube_oblique B u u s l hB hu (by rw [hau]; exact zero_lt_one) hl hplane,
    hau,mul_one,area,hs]
  rfl

end
end MelzakCylinder
