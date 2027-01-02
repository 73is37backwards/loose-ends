module

public import problems.vasilyev_harmonic_hyperplanes.lean.Waves
public import problems.vasilyev_harmonic_hyperplanes.lean.RegularPatch
public import problems.vasilyev_harmonic_hyperplanes.lean.RankNecessity

@[expose] public section

noncomputable section

namespace VasilyevReflection

/-- The three classical analytic inputs: harmonic Schwarz reflection across a hyperplane;
harmonic analytic Cauchy uniqueness (zero Cauchy data imply the function is zero);
and Liouville's theorem for bounded entire harmonic functions. The critical new geometric
conclusions and the regular-patch and full-rank boundedness steps are proved in Lean. -/
structure AnalyticFacts (d : ℕ) : Prop where
  schwarz : ∀ (f : Point d → ℝ) (H : NormalPlane d),
    EntireHarmonic f → VanishesOn f H → ∀ x, f (H.mirror x) = - f x
  cauchy_unique : ∀ (f : Point d → ℝ) (H : NormalPlane d),
    EntireHarmonic f → VanishesOn f H →
    (∀ p ∈ H.points, fderiv ℝ f p H.normal = 0) → f = 0
  liouville : ∀ (f : Point d → ℝ), EntireHarmonic f →
    (∃ M : ℝ, ∀ x, |f x| ≤ M) → ∀ x y, f x = f y

def AdmitsHarmonic {d m : ℕ} (H : Fin m → NormalPlane d) : Prop :=
  ∃ f : Point d → ℝ, EntireHarmonic f ∧ f ≠ 0 ∧ ∀ i, VanishesOn f (H i)

theorem translation_span_ne_top_empty {d : ℕ} (hd : 0 < d)
    (H : Fin 0 → NormalPlane d) :
    Submodule.span ℝ (translationVectors (reflectionGroup H)) ≠ ⊤ := by
  intro hfull
  have hn : normalSpan H = ⊥ := by
    apply Submodule.span_eq_bot.mpr
    intro x hx
    obtain ⟨i, _⟩ := hx
    exact Fin.elim0 i
  have hs : Submodule.span ℝ (translationVectors (reflectionGroup H)) ≤ normalSpan H := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨g, hg, ht⟩ := hv
    have hh := displacement_mem_span H hg 0
    simpa [ht] using hh
  rw [hfull, hn] at hs
  have hh : basisVec (⟨0, hd⟩ : Fin d) ∈ (⊥ : Submodule ℝ (Point d)) :=
    hs (Submodule.mem_top)
  rw [Submodule.mem_bot] at hh
  have hz := congrArg (fun x : Point d => x (⟨0, hd⟩ : Fin d)) hh
  simp [basisVec] at hz

/-- Necessity in every positive dimension for actual globally harmonic functions.
All three analytic facts are explicit hypotheses, with no additional axioms. -/
theorem harmonic_necessity {d m : ℕ} (hd : 0 < d) (A : AnalyticFacts d)
    (H : Fin m → NormalPlane d) (h : AdmitsHarmonic H) :
    IdentityIsolated (reflectionGroup H) ∧
      Submodule.span ℝ (translationVectors (reflectionGroup H)) ≠ ⊤ := by
  obtain ⟨f, hf, hnon, hvan⟩ := h
  have hreflect : ∀ i x, f ((H i).mirror x) = - f x :=
    fun i => A.schwarz f (H i) hf (hvan i)
  have hlocal : ∀ i, LocalZeroPatch f (H i) := by
    intro i
    have hreg : ∃ p ∈ (H i).points, fderiv ℝ f p (H i).normal ≠ 0 := by
      by_contra! hnr
      exact hnon (A.cauchy_unique f (H i) hf (hvan i) hnr)
    obtain ⟨p, hp, hn⟩ := hreg
    exact local_patch_of_normal_derivative (H i) f (hf.1.of_le (by norm_num)) (hvan i) hp hn
  refine ⟨identity_isolated_of_patches H f hvan hreflect hlocal, ?_⟩
  by_cases hm : m = 0
  · subst m
    exact translation_span_ne_top_empty hd H
  intro hfull
  have hb := bounded_of_full_translation_span H f hf.1.continuous hreflect hfull
  have hconst := A.liouville f hf hb
  let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let p := (H i).offset • (H i).normal
  have hp : p ∈ (H i).points := by
    change inner ℝ (H i).normal ((H i).offset • (H i).normal) = (H i).offset
    rw [real_inner_smul_right, (H i).normal_self, mul_one]
  apply hnon
  funext x
  exact (hconst x p).trans (hvan i p hp)

end VasilyevReflection
