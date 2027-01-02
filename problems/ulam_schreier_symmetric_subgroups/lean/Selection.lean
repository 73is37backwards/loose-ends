module
public import problems.ulam_schreier_symmetric_subgroups.lean.Support
public import problems.ulam_schreier_symmetric_subgroups.lean.FiniteProduct
@[expose] public section

namespace UlamSchreier
open Set MeasurableSpace

/-- Select the unique support point in a bin on the good shell, or a default if empty. -/
noncomputable def selectBin {α : Type*} (c : α → ℕ → Bool) (k : ℕ) (d : α)
    (v : α →₀ ℚ) (s : Bin k) : α := by
  classical
  exact if h : v ∈ hit (binSet c k s) then Classical.choose h else d

theorem selectBin_eq {α : Type*} (c : α → ℕ → Bool) (k : ℕ) (d : α)
    (v : α →₀ ℚ) (hv : v ∈ goodShell c k) (a : α) (ha : a ∈ v.support) :
    selectBin c k d v (binCode c k a) = a := by
  classical
  have hex : v ∈ hit (binSet c k (binCode c k a)) := ⟨a, ha, rfl⟩
  simp only [selectBin, dite_eq_left hex]
  exact hv _ (Classical.choose_spec hex).1 a ha (Classical.choose_spec hex).2

theorem measurable_selectBin {α : Type*} (c : α → ℕ → Bool) (k : ℕ) (d : α) (s : Bin k) :
    @Measurable (goodShell c k) α
      ((subgroupSigma (α →₀ ℚ)).comap Subtype.val) ⊤
      (fun v => selectBin c k d v.val s) := by
  classical
  let : MeasurableSpace (α →₀ ℚ) := subgroupSigma (α →₀ ℚ)
  let : MeasurableSpace α := ⊤
  intro A _
  have he : (fun v : goodShell c k => selectBin c k d v.val s) ⁻¹' A =
      Subtype.val ⁻¹' (hit (binSet c k s ∩ A) ∪
        (if d ∈ A then (hit (binSet c k s))ᶜ else ∅)) := by
    ext v
    simp only [Set.mem_preimage]
    by_cases h : v.val ∈ hit (binSet c k s)
    · have hspec := Classical.choose_spec h
      rw [selectBin, dite_eq_left h]
      have heq : Classical.choose h ∈ A ↔ v.val ∈ hit (binSet c k s ∩ A) := by
        constructor
        · intro hA
          exact ⟨_, hspec.1, hspec.2, hA⟩
        · rintro ⟨a, ha, has, hA⟩
          have hsame : Classical.choose h = a := v.property _ hspec.1 a ha
            (hspec.2.trans has.symm)
          simpa only [hsame] using hA
      rw [heq]
      by_cases hd : d ∈ A <;> simp [hd, h]
    · rw [selectBin, dite_eq_right h]
      have hno : v.val ∉ hit (binSet c k s ∩ A) := by
        rintro ⟨a, ha, has, _⟩
        exact h ⟨a, ha, has⟩
      by_cases hd : d ∈ A <;> simp [hd, h, hno]
  rw [he]
  apply measurable_subtype_coe
  apply MeasurableSet.union (measurable_hit _)
  split_ifs
  · exact (measurable_hit _).compl
  · exact MeasurableSet.empty

theorem measurable_binTuple {α : Type*} (c : α → ℕ → Bool) (k : ℕ) (d : α) :
    @Measurable (goodShell c k) (Bin k → α)
      ((subgroupSigma (α →₀ ℚ)).comap Subtype.val) (tupleSigma (Bin k) α)
      (fun v s => selectBin c k d v.val s) := by
  let : MeasurableSpace (α →₀ ℚ) := subgroupSigma (α →₀ ℚ)
  let : MeasurableSpace α := ⊤
  exact measurable_pi_iff.mpr (fun s => measurable_selectBin c k d s)

/-- The sum of rational coefficients in each bin, as an additive map. -/
noncomputable def binSum {α : Type*} (c : α → ℕ → Bool) (k : ℕ) :
    (α →₀ ℚ) →+ (Bin k →₀ ℚ) := Finsupp.mapDomain.addMonoidHom (binCode c k)

/-- On the good shell, the bin sums and selected support points recover the vector. -/
theorem reconstruct {α : Type*} (c : α → ℕ → Bool) (k : ℕ) (d : α)
    (v : goodShell c k) :
    Finsupp.mapDomain (fun s => selectBin c k d v.val s) (binSum c k v.val) = v.val := by
  change Finsupp.mapDomain (fun s => selectBin c k d v.val s)
      (Finsupp.mapDomain (binCode c k) v.val) = v.val
  rw [← Finsupp.mapDomain_comp]
  calc
    _ = Finsupp.mapDomain id v.val := by
      apply Finsupp.mapDomain_congr
      intro a ha
      exact selectBin_eq c k d v.val v.property a ha
    _ = v.val := Finsupp.mapDomain_id

end UlamSchreier
