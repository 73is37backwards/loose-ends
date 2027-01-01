module

public import problems.kpz_busemann_petty_ovr.lean.HighMass
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

open scoped ENNReal
open Set MeasureTheory

namespace KPZ

theorem mass_high_le_one_given_volume {n : ℕ}
    (hcv : volume (cube n 1) = ENNReal.ofReal ((2:ℝ)^n)) :
    mass (high n) (cube n 1) ≤ 1 := by
  unfold mass
  calc
    _ ≤ ∫⁻ _ : E n in cube n 1, ENNReal.ofReal (1/(2:ℝ)^n) :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (high_le x))
    _ = ENNReal.ofReal (1/(2:ℝ)^n) * volume (cube n 1) := setLIntegral_const _ _
    _ = 1 := by rw [hcv, ← ENNReal.ofReal_mul (by positivity)]; simp

theorem mass_congr {n : ℕ} {S : Set (E n)} (hS : MeasurableSet S)
    {f g : E n → ℝ} (h : ∀ x ∈ S, f x = g x) :
    mass f S = mass g S := by
  unfold mass
  exact setLIntegral_congr_fun hS (fun x hx => congrArg ENNReal.ofReal (h x hx))

theorem sectionMass_congr {n : ℕ} {S : Set (E n)} (hS : MeasurableSet S)
    {f g : E n → ℝ} (h : ∀ x ∈ S, f x = g x) (u : E n) :
    sectionMass f S u = sectionMass g S u := by
  unfold sectionMass
  exact setLIntegral_congr_fun (hS.preimage continuous_subtype_val.measurable)
    (fun x hx => congrArg ENNReal.ofReal (h x hx))

theorem mass_scale {n : ℕ} (f : E n → ℝ) (hf : Measurable f) (S : Set (E n)) {c : ℝ} (hc : 0 ≤ c) :
    mass (fun x => c * f x) S = ENNReal.ofReal c * mass f S := by
  unfold mass
  simp_rw [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul _ hf.ennreal_ofReal

theorem sectionMass_scale {n : ℕ} (f : E n → ℝ) (hf : Measurable f) (S : Set (E n))
    (u : E n) {c : ℝ} (hc : 0 ≤ c) :
    sectionMass (fun x => c * f x) S u = ENNReal.ofReal c * sectionMass f S u := by
  unfold sectionMass
  simp_rw [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul _ ((hf.comp continuous_subtype_val.measurable).ennreal_ofReal)

theorem glue {n : ℕ} (hn : 2 ≤ n) (hs : BallCubeSlicing)
    (hHigh : ENNReal.ofReal (1/2) ≤ mass (high n) (cube n 1))
    (hHigh' : mass (high n) (cube n 1) ≤ 1)
    {h : E n → ℝ} (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x) (hu : Unconditional h)
    (hK : ∀ x ∈ cube n 1, h x = 0) (hOutside : ∀ x ∉ ball n 3, h x = 0)
    (hL0 : 0 < mass h (ball n 3)) (hL1 : mass h (ball n 3) ≤ 1)
    {a : ℝ} (ha : 0 < a)
    (hSec : ∀ u : E n, ‖u‖ = 1 → ENNReal.ofReal a ≤ sectionMass h (ball n 3) u) :
    ∃ f : E n → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ Unconditional f ∧
      (∀ x, f (-x) = f x) ∧
      (∀ x ∉ cube n 1 ∪ ball n 3, f x = 0) ∧
      (∀ u : E n, ‖u‖ = 1 → sectionMass f (cube n 1) u ≤ sectionMass f (ball n 3) u) ∧
      ENNReal.ofReal (1/2) ≤ mass f (cube n 1) ∧ mass f (cube n 1) ≤ 1 ∧
      0 < mass f (ball n 3) ∧ mass f (ball n 3) ≤ ENNReal.ofReal (1/a) ∧
      ENNReal.ofReal (a/2) * mass f (ball n 3) ≤ mass f (cube n 1) := by
  let f : E n → ℝ := fun x => high n x + (1/a) * h x
  have ha0 : 0 ≤ (1/a : ℝ) := by positivity
  have hfc : Continuous f := (high_continuous n).add (continuous_const.mul hc)
  have hf0 : ∀ x, 0 ≤ f x := fun x => add_nonneg (high_nonneg x) (mul_nonneg ha0 (h0 x))
  have hfu : Unconditional f := by
    intro x y he
    dsimp [f]
    rw [high_unconditional n x y he, hu x y he]
  have hfe : ∀ x, f (-x) = f x := by
    intro x
    exact hfu (-x) x (by intro i; simp)
  have hfOutside : ∀ x ∉ cube n 1 ∪ ball n 3, f x = 0 := by
    intro x hx
    have hxK : x ∉ cube n 1 := fun hh => hx (Or.inl hh)
    have hxL : x ∉ ball n 3 := fun hh => hx (Or.inr hh)
    dsimp [f]
    rw [high_zero_off_cube hxK, hOutside x hxL]
    ring
  have hfK : ∀ x ∈ cube n 1, f x = high n x := by
    intro x hx
    dsimp [f]
    rw [hK x hx]
    ring
  have hfL : ∀ x ∈ ball n 3, f x = (1/a) * h x := by
    intro x hx
    dsimp [f]
    rw [high_zero_on_ball hx, zero_add]
  have hLmeas : MeasurableSet (ball n 3) := measurableSet_closedBall
  have hmK : mass f (cube n 1) = mass (high n) (cube n 1) :=
    mass_congr (measurableSet_cube n 1) hfK
  have hmL : mass f (ball n 3) = ENNReal.ofReal (1/a) * mass h (ball n 3) := by
    rw [mass_congr hLmeas hfL, mass_scale h hc.measurable _ ha0]
  have hsecF : ∀ u : E n, ‖u‖ = 1 → sectionMass f (cube n 1) u ≤ sectionMass f (ball n 3) u := by
    intro u hu1
    rw [sectionMass_congr (measurableSet_cube n 1) hfK u,
      sectionMass_congr hLmeas hfL u,
      sectionMass_scale h hc.measurable _ u ha0]
    refine (section_high_le_one hs hn hu1).trans ?_
    calc
      _ = ENNReal.ofReal (1/a) * ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_mul ha0]
        simp [ha.ne']
      _ ≤ _ := by gcongr; exact hSec u hu1
  have hmfL0 : 0 < mass f (ball n 3) := by
    rw [hmL]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity), hL0⟩
  have hmfL1 : mass f (ball n 3) ≤ ENNReal.ofReal (1/a) := by
    rw [hmL]
    calc
      _ ≤ ENNReal.ofReal (1/a) * 1 := by gcongr
      _ = _ := mul_one _
  have hratio : ENNReal.ofReal (a/2) * mass f (ball n 3) ≤ mass f (cube n 1) := by
    calc
      _ ≤ ENNReal.ofReal (a/2) * ENNReal.ofReal (1/a) := by gcongr
      _ = ENNReal.ofReal (1/2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      _ ≤ _ := hmK ▸ hHigh
  exact ⟨f, hfc, hf0, hfu, hfe, hfOutside, hsecF, hmK ▸ hHigh, hmK ▸ hHigh', hmfL0, hmfL1, hratio⟩

end KPZ
