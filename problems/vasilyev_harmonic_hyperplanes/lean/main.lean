module

public import problems.vasilyev_harmonic_hyperplanes.lean.OneDimensional
public import problems.vasilyev_harmonic_hyperplanes.lean.Regular
public import problems.vasilyev_harmonic_hyperplanes.lean.GroupBridge

@[expose] public section

noncomputable section

namespace VasilyevReflection

/-- Sufficiency for any finite Euclidean hyperplane arrangement in positive dimension.
The only external group-theoretic input is the published structure theorem for arbitrary
discrete Euclidean isometry groups (the reflection-specific bridge is proved internally). -/
theorem harmonic_sufficiency {d m : ℕ} (hd : 0 < d) (P : SchmidtSteinbachPremise d)
    (H : Fin m → NormalPlane d) (hi : IdentityIsolated (reflectionGroup H))
    (ht : Submodule.span ℝ (translationVectors (reflectionGroup H)) ≠ ⊤) :
    AdmitsHarmonic H := by
  by_cases hdim : d = 1
  · subst d
    exact one_dimensional_sufficiency H ht
  have hd2 : 2 ≤ d := by omega
  let G := reflectionGroup H
  let : Finite (PointGroup G) := finite_point_group_of_discrete_reflections H hi P
  let : Fintype (PointGroup G) := Fintype.ofFinite _
  obtain ⟨r, B, hB⟩ := translation_basis G hi
  obtain ⟨a, b, hn, ho, hr, hp⟩ := exists_regular_period_pair hd2 (PointGroup G)
    (translationSpan G) ht B (translationVectors G) hB
  exact exists_harmonic_of_regular_pair H a b hn ho hr hp

/-- Vasilyev's classification question for finite affine hyperplane arrangements.
A nonzero globally harmonic function vanishes on all given hyperplanes exactly when
their affine-reflection group is discrete and its actual translation vectors do not
span the whole ambient Euclidean space.
The only external premises are the three explicitly stated classical harmonic
facts and the published discrete Euclidean group structure theorem. -/
theorem harmonic_arrangement_classification {d m : ℕ} (hd : 0 < d)
    (A : AnalyticFacts d) (P : SchmidtSteinbachPremise d)
    (H : Fin m → NormalPlane d) :
    AdmitsHarmonic H ↔ IdentityIsolated (reflectionGroup H) ∧
      Submodule.span ℝ (translationVectors (reflectionGroup H)) ≠ ⊤ :=
  ⟨harmonic_necessity hd A H, fun h => harmonic_sufficiency hd P H h.1 h.2⟩

/-- Equivalent headline directly in the standard operator norm plus translation norm
topology of Euclidean motions. -/
theorem harmonic_arrangement_classification_operator {d m : ℕ} (hd : 0 < d)
    (A : AnalyticFacts d) (P : SchmidtSteinbachPremise d)
    (H : Fin m → NormalPlane d) :
    AdmitsHarmonic H ↔ OperatorIdentityIsolated (reflectionGroup H) ∧
      Submodule.span ℝ (translationVectors (reflectionGroup H)) ≠ ⊤ := by
  rw [← identityIsolated_iff_operator]
  exact harmonic_arrangement_classification hd A P H

end VasilyevReflection
