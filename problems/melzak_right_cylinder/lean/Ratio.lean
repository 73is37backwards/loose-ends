module
public import problems.melzak_right_cylinder.lean.Core
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set

noncomputable section

/-- All volume ratios of genuine right cylinders contained in the given body. -/
def cylinderRatios {n : ℕ} (K : Set (E n)) : Set ℝ :=
  {r | ∃ C : Set (E n), GenuineRightCylinder C ∧ C ⊆ K ∧ r = vol C / vol K}

/-- Supremum over cylinder volume ratios; no attainment is assumed. -/
def CylinderRatio {n : ℕ} (K : Set (E n)) : ℝ := sSup (cylinderRatios K)

def allBodyRatios (n : ℕ) : Set ℝ :=
  {r | ∃ K : Set (E n), Body K ∧ r = CylinderRatio K}

/-- The worst-case normalized volume ratio over all n-dimensional convex bodies. -/
def universalRatio (n : ℕ) : ℝ := sInf (allBodyRatios n)

theorem cylinderRatios_bddAbove {n : ℕ} {K : Set (E n)} (hK : Body K) :
    BddAbove (cylinderRatios K) := by
  refine ⟨1,?_⟩
  rintro r ⟨C,hC,hsub,rfl⟩
  exact (div_le_iff₀ (vol_pos hK)).mpr (by simpa using vol_mono_compact hK.1 hsub)

theorem cylinderRatio_lower_of_witness {n : ℕ} {K : Set (E n)} (hK : Body K)
    {a : ℝ} (h : ∃ C : Set (E n), GenuineRightCylinder C ∧ C⊆K ∧
      a ≤ vol C / vol K) : a ≤ CylinderRatio K := by
  obtain ⟨C,hC,hsub,hvol⟩ := h
  exact hvol.trans (le_csSup (cylinderRatios_bddAbove hK) ⟨C,hC,hsub,rfl⟩)

theorem cylinderRatio_upper_of_bound {n : ℕ} {K : Set (E n)}
    (hne : (cylinderRatios K).Nonempty) {b : ℝ}
    (h : ∀ C : Set (E n), GenuineRightCylinder C → C⊆K → vol C / vol K ≤ b) :
    CylinderRatio K ≤ b := by
  apply csSup_le hne
  rintro r ⟨C,hC,hsub,rfl⟩
  exact h C hC hsub

/-- Translate geometric cylinder bounds into the literal worst-case extremal ratio. -/
theorem universalRatio_bounds {n : ℕ} {a b : ℝ}
    (lower : ∀ K : Set (E n), Body K → ∃ C : Set (E n),
      GenuineRightCylinder C ∧ C⊆K ∧ a ≤ vol C / vol K)
    (upper : ∃ K : Set (E n), Body K ∧
      ∀ C : Set (E n), GenuineRightCylinder C → C⊆K → vol C / vol K ≤ b) :
    a ≤ universalRatio n ∧ universalRatio n ≤ b := by
  obtain ⟨K,hK,hub⟩ := upper
  have hn : (allBodyRatios n).Nonempty := ⟨CylinderRatio K, K,hK,rfl⟩
  have hlow : ∀ r ∈ allBodyRatios n, a ≤ r := by
    rintro r ⟨L,hL,rfl⟩
    exact cylinderRatio_lower_of_witness hL (lower L hL)
  have hbounded : BddBelow (allBodyRatios n) := ⟨a,hlow⟩
  obtain ⟨C,hC,hsub,_⟩ := lower K hK
  have hc : (cylinderRatios K).Nonempty := ⟨_,C,hC,hsub,rfl⟩
  refine ⟨le_csInf hn hlow,?_⟩
  exact (csInf_le hbounded ⟨K,hK,rfl⟩).trans (cylinderRatio_upper_of_bound hc hub)

/-- The worst-case extremal ratio of genuine right cylinders is of exact
order n^(-1/2), with explicit constants and only the two published premises. -/
theorem melzak38_ratio_bounds {n : ℕ} (hn : 2≤n) (I : PublishedInball n)
    (P : PublishedMarginalBound n) :
    1/(32*Real.sqrt (n:ℝ)) ≤ universalRatio n ∧
      universalRatio n ≤ 384*Real.sqrt 2/Real.sqrt (n:ℝ) := by
  apply universalRatio_bounds
  · intro K hK
    obtain ⟨C,hC,_,hsub,hvol⟩ := melzak38_genuine_lower hn I hK
    refine ⟨C,hC,hsub,(le_div_iff₀ (vol_pos hK)).mpr ?_⟩
    convert hvol using 1; ring
  · obtain ⟨K,hK,hub⟩ := melzak38_upper hn P
    refine ⟨K,hK,?_⟩
    intro C hC hsub
    exact (div_le_iff₀ (vol_pos hK)).mpr (hub C (genuine_is_right hC) hsub)


end
end MelzakCylinder
