module
public import problems.melzak_right_cylinder.lean.LowerBridge
public import problems.melzak_right_cylinder.lean.Lower
public import problems.melzak_right_cylinder.lean.Normalization
public import problems.melzak_right_cylinder.lean.UpperBridge
public import problems.melzak_right_cylinder.lean.Published
public import problems.melzak_right_cylinder.lean.SimplexMoments
public import problems.melzak_right_cylinder.lean.Genuine
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
noncomputable section

/-- Melzak's 1965 Problem 38, affirmative with exponent 1/2.
The only external assumption is the published isotropic inball theorem. -/
theorem melzak38_lower {n : ℕ} (hn : 2≤n) (inball : PublishedInball n)
    {K : Set (E n)} (hK : Body K) :
    ∃ C : Set (E n), RightCylinder C ∧ C ⊆ K ∧
      vol K / (32*Real.sqrt (n:ℝ)) ≤ vol C := by
  obtain ⟨N⟩ := exists_normalizedBody hK
  obtain ⟨i,B,l,s,hl,hBc,hBv,hplane,hsub,hvol⟩ :=
    lower_isotropic (lowerFacts_of_inball inball) hn N.body N.moment
  exact transfer_normalized_lower N i B hl hBc hBv hplane hsub hvol

/-- Sharp upper order from the published marginal bound and a verified
regular-simplex covariance, with all geometric/linear/measure steps internal. -/
theorem melzak38_upper_of_moments {n : ℕ} (hn : 2≤n) (P : PublishedMarginalBound n)
    (moments : ∀ f : FlatFrame n, CenteredSecondMoment (simplex f.ν) ((n:ℝ)/(n+2:ℝ))) :
    ∃ K : Set (E n), Body K ∧
      ∀ C : Set (E n), RightCylinder C → C⊆K →
        vol C ≤ (384*Real.sqrt 2/Real.sqrt (n:ℝ))*vol K := by
  exact melzak_upper_from_sections hn (upperMeasureFacts n)
    (fun f => flat_simplex_sections hn P f (moments f))

/-- The matching upper exponent, with only the classical marginal bound as an
external premise. The simplex covariance is established internally. -/
theorem melzak38_upper {n : ℕ} (hn : 2≤n) (P : PublishedMarginalBound n) :
    ∃ K : Set (E n), Body K ∧
      ∀ C : Set (E n), RightCylinder C → C⊆K →
        vol C ≤ (384*Real.sqrt 2/Real.sqrt (n:ℝ))*vol K :=
  melzak38_upper_of_moments hn P (fun f => simplex_centered_second_moment f (by omega))

/-- The lower cylinder is genuine, with an (n−1)-dimensional base and positive
n-dimensional volume, as required in the original statement. -/
theorem melzak38_genuine_lower {n : ℕ} (hn : 2≤n) (I : PublishedInball n)
    {K : Set (E n)} (hK : Body K) :
    ∃ C : Set (E n), GenuineRightCylinder C ∧ Body C ∧ C⊆K ∧
      vol K/(32*Real.sqrt (n:ℝ))≤vol C := by
  obtain ⟨C,hC,hsub,hvol⟩ := melzak38_lower hn I hK
  have hpos : 0 < vol C := (div_pos (vol_pos hK) (by positivity)).trans_le hvol
  exact ⟨C, positive_right_is_genuine hC hpos, positive_right_body hC hpos, hsub,hvol⟩

/-- Sharp order n^(-1/2) for the universal maximal-volume right-cylinder ratio. -/
theorem melzak38_sharp_order {n : ℕ} (hn : 2≤n) (I : PublishedInball n)
    (P : PublishedMarginalBound n) :
    (∀ K : Set (E n), Body K → ∃ C : Set (E n), GenuineRightCylinder C ∧ Body C ∧ C⊆K ∧
      vol K/(32*Real.sqrt (n:ℝ))≤vol C) ∧
    (∃ K : Set (E n), Body K ∧ ∀ C : Set (E n), RightCylinder C → C⊆K →
      vol C≤(384*Real.sqrt 2/Real.sqrt (n:ℝ))*vol K) :=
  ⟨fun _ hK => melzak38_genuine_lower hn I hK, melzak38_upper hn P⟩

end
end MelzakCylinder
