module
public import problems.ulam_schreier_symmetric_subgroups.lean.Selection
public import problems.ulam_schreier_symmetric_subgroups.lean.Cyclic
public import Mathlib.Data.Finsupp.Encodable
@[expose] public section

namespace UlamSchreier
open Set MeasurableSpace Cardinal

/-- The portion recorded with bin sums `q` up to common sign, and with its
reconstructed vector (using `q`) lying in `S`. -/
def piece {α : Type*} (c : α → ℕ → Bool) (k : ℕ) (d : α) (q : Bin k →₀ ℚ)
    (S : Set (α →₀ ℚ)) : Set (goodShell c k) :=
  {v | (binSum c k v.val = q ∨ binSum c k v.val = -q) ∧
    Finsupp.mapDomain (fun s => selectBin c k d v.val s) q ∈ S}

theorem measurable_piece {α : Type} [Infinite α] (hK : Kunen α)
    (c : α → ℕ → Bool) (hc : Function.Injective c) (k : ℕ) (d : α) (q : Bin k →₀ ℚ)
    (S : Set (α →₀ ℚ)) :
    @MeasurableSet _ (subgroupSigma (α →₀ ℚ)) (Subtype.val '' piece c k d q S) := by
  let : MeasurableSpace (α →₀ ℚ) := subgroupSigma (α →₀ ℚ)
  let : MeasurableSpace (Bin k →₀ ℚ) := subgroupSigma (Bin k →₀ ℚ)
  have hs : MeasurableSet (goodShell c k) := measurable_goodShell c hc k
  apply MeasurableSet.subtype_image hs
  have h1 : MeasurableSet {v : goodShell c k | binSum c k v.val = q ∨ binSum c k v.val = -q} :=
    ((subgroupSigma_measurable_addHom (binSum c k)).comp measurable_subtype_coe) (measurable_signPair q)
  have hm : @MeasurableSet (Bin k → α) (tupleSigma (Bin k) α)
      {b | Finsupp.mapDomain b q ∈ S} := by
    rw [tupleSigma_eq_top hK]
    exact measurableSet_top
  have h2 : MeasurableSet {v : goodShell c k | Finsupp.mapDomain (fun s => selectBin c k d v.val s) q ∈ S} :=
    measurable_binTuple c k d hm
  exact h1.inter h2

/-- The Kunen property suffices to generate every negation-invariant subset of
the direct sum of rational copies indexed by `α` of cardinality at most continuum. -/
theorem allSymmetricGenerated_of_kunen {α : Type} [Infinite α]
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hK : Kunen α) :
    AllSymmetricGenerated (α →₀ ℚ) := by
  classical
  obtain ⟨c, hc⟩ := boolCode_exists hα
  let d : α := Classical.choice (inferInstance : Nonempty α)
  intro S hS
  have he : S = ⋃ k : ℕ, ⋃ q : Bin k →₀ ℚ, Subtype.val '' piece c k d q S := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := goodShell_cover c hc x
      let v : goodShell c k := ⟨x, hk⟩
      refine ⟨k, binSum c k x, v, ⟨Or.inl rfl, ?_⟩, rfl⟩
      rw [← show v.val = x from rfl, reconstruct c k d v]
      exact hx
    · rintro ⟨k, q, v, hv, rfl⟩
      have hr := reconstruct c k d v
      rcases hv with ⟨hh | hh, hz⟩
      · rw [hh] at hr
        rw [← hr]
        exact hz
      · rw [hh] at hr
        have hneg : Finsupp.mapDomain (fun s => selectBin c k d v.val s) (-q) =
            -Finsupp.mapDomain (fun s => selectBin c k d v.val s) q :=
          (Finsupp.mapDomain.addMonoidHom (fun s => selectBin c k d v.val s)).map_neg q
        rw [hneg] at hr
        rw [← hr]
        exact (hS _).mp hz
  rw [he]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun q =>
    measurable_piece hK c hc k d q S

end UlamSchreier
