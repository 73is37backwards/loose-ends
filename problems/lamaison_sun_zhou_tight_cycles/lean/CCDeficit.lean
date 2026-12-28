module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCDeficit
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCArithmetic
@[expose] public section

namespace LSZTightCycles.ShortCycle

open scoped BigOperators

variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- Independently charge a missing slot in one of the nonfinal coordinates.
The missing box may overlap another missing box. -/
theorem cc_missing_one {w : C → ℝ} (hw : weightOK w)
    (T K : Finset (Tuple k C)) (i last : Fin k) (hi : i ≠ last)
    (A D : Finset C) (ε : ℝ) (hDA : Disjoint D A)
    (hK : ∀ t ∈ K, t i ∉ D)
    (hε : ∀ c, fiberMass w i c (T \ K) ≤ ε)
    (hGood : ∀ t ∈ T, t last ∈ A → ∀ j, j ≠ last → t j ∉ A) :
    colorMass w D * (colorMass w A * (1 - colorMass w A) ^ (k - 2) - ε) ≤
      mass w (mainBox last A) - mass w (T.filter fun t => t last ∈ A) := by
  classical
  let G := T.filter (fun t => t last ∈ A)
  let B := mainBox last A
  let M := deficitBox i last A D
  have hGB : G ⊆ B := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht,hl⟩
    change t ∈ mainBox last A
    rw [mainBox, mem_box]
    intro j
    by_cases hj : j = last
    · simpa [hj] using hl
    · simp [hj,hGood t ht hl j hj]
  have hMB : M ⊆ B := deficitBox_subset i last A D hDA
  have hMi : ∀ t ∈ M, t i ∈ D := by
    intro t ht
    change t ∈ deficitBox i last A D at ht
    rw [deficitBox, mem_box] at ht
    simpa [hi] using ht i
  have hMG : M ∩ G ⊆ T \ K := by
    intro t ht
    rcases Finset.mem_inter.mp ht with ⟨hm,hg⟩
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hg).1,
      fun hk => hK t hk (hMi t hm)⟩
  have hcharge : mass w (M ∩ G) ≤ colorMass w D * ε :=
    mass_le_fiber_charge hw _ _ i D ε hMG
      (fun t ht => hMi t (Finset.mem_inter.mp ht).1) hε
  have hmiss : mass w M - colorMass w D * ε ≤ mass w B - mass w G := by
    have hsub : M \ (M ∩ G) ⊆ B \ G := by
      intro t ht
      rcases Finset.mem_sdiff.mp ht with ⟨ht,hn⟩
      exact Finset.mem_sdiff.mpr ⟨hMB ht, fun hg => hn (Finset.mem_inter.mpr ⟨ht,hg⟩)⟩
    have hh := mass_mono hw hsub
    rw [mass_sdiff w (Finset.inter_subset_left : M ∩ G ⊆ M), mass_sdiff w hGB] at hh
    linarith
  have hMmass : mass w M =
      colorMass w D * (colorMass w A * (1 - colorMass w A) ^ (k - 2)) :=
    mass_deficitBox hw i last hi A D
  change _ ≤ mass w B - mass w G
  linarith [hmiss, hMmass]

/-- Charge three exterior alternatives and the two possibly overlapping
missing sub-boxes, using their independent lower bounds on the same deficit. -/
theorem cc_deficit_payment {w : C → ℝ} (hw : weightOK w)
    (T K : Finset (Tuple k C)) (first second last : Fin k)
    (hfl : first ≠ last) (hsl : second ≠ last)
    (A D E : Finset C) (ε : ℝ)
    (hDA : Disjoint D A) (hEA : Disjoint E A)
    (hK : ∀ t ∈ K, t first ∉ D ∧ t second ∉ E ∧ t last ∈ A)
    (hε : ∀ i c, fiberMass w i c (T \ K) ≤ ε)
    (hGood : ∀ t ∈ T, t last ∈ A → ∀ j, j ≠ last → t j ∉ A)
    (hBad : ∀ t ∈ T, t last ∉ A → t first ∈ D ∨ t last ∈ D ∨ t second ∈ E) :
    mass w T ≤ colorMass w A * (1 - colorMass w A) ^ (k - 1) -
      (colorMass w D + colorMass w E)/2 *
        (colorMass w A * (1 - colorMass w A) ^ (k - 2) - ε) +
      (2*colorMass w D + colorMass w E)*ε := by
  classical
  let G := T.filter (fun t => t last ∈ A)
  let U := T.filter (fun t => t last ∉ A)
  let B := mainBox last A
  have hM1 := cc_missing_one hw T K first last hfl A D ε hDA
    (fun t ht => (hK t ht).1) (hε first) hGood
  have hM2 := cc_missing_one hw T K second last hsl A E ε hEA
    (fun t ht => (hK t ht).2.1) (hε second) hGood
  change _ ≤ mass w B - mass w G at hM1 hM2
  have hmiss : (colorMass w D + colorMass w E)/2 *
      (colorMass w A * (1 - colorMass w A) ^ (k - 2) - ε) ≤ mass w B - mass w G := by
    linarith
  have hU : U ⊆ T \ K := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht,hn⟩
    exact Finset.mem_sdiff.mpr ⟨ht, fun hk => hn (hK t hk).2.2⟩
  let U₁ := U.filter (fun t => t first ∈ D)
  let U₂ := U.filter (fun t => t last ∈ D)
  let U₃ := U.filter (fun t => t second ∈ E)
  have hCover : U ⊆ (U₁ ∪ U₂) ∪ U₃ := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htT,hn⟩
    rcases hBad t htT hn with hf | hl | hs
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨ht,hf⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨ht,hl⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht,hs⟩))
  have hU₁ : mass w U₁ ≤ colorMass w D * ε :=
    mass_le_fiber_charge hw _ _ first D ε
      (fun t ht => hU (Finset.mem_filter.mp ht).1)
      (fun t ht => (Finset.mem_filter.mp ht).2) (hε first)
  have hU₂ : mass w U₂ ≤ colorMass w D * ε :=
    mass_le_fiber_charge hw _ _ last D ε
      (fun t ht => hU (Finset.mem_filter.mp ht).1)
      (fun t ht => (Finset.mem_filter.mp ht).2) (hε last)
  have hU₃ : mass w U₃ ≤ colorMass w E * ε :=
    mass_le_fiber_charge hw _ _ second E ε
      (fun t ht => hU (Finset.mem_filter.mp ht).1)
      (fun t ht => (Finset.mem_filter.mp ht).2) (hε second)
  have hExtra : mass w U ≤ (2*colorMass w D + colorMass w E)*ε := by
    have h12 := mass_union_le hw U₁ U₂
    have h123 := (mass_mono hw hCover).trans (mass_union_le hw (U₁ ∪ U₂) U₃)
    linarith
  have hpart : mass w T = mass w G + mass w U :=
    mass_partition w T _
  have hBmass : mass w B = colorMass w A * (1 - colorMass w A) ^ (k - 1) :=
    mass_mainBox hw last A
  linarith

theorem cc_deficit_delta_upper {w : C → ℝ} (hw : weightOK w)
    (hk : 1321≤k) (T K : Finset (Tuple k C)) (first second last : Fin k)
    (hfl : first ≠ last) (hsl : second ≠ last)
    (A D E : Finset C) (hDA : Disjoint D A) (hEA : Disjoint E A)
    (hK : ∀ t ∈ K, t first ∉ D ∧ t second ∉ E ∧ t last ∈ A)
    (hε : ∀ i c, fiberMass w i c (T \ K) ≤ ccEps k)
    (hGood : ∀ t ∈ T, t last ∈ A → ∀ j, j ≠ last → t j ∉ A)
    (hBad : ∀ t ∈ T, t last ∉ A → t first ∈ D ∨ t last ∈ D ∨ t second ∈ E)
    (hlt : (3/5:ℝ) < (k:ℝ) * colorMass w A)
    (hgt : (k:ℝ) * colorMass w A < 3) :
    mass w T ≤ tcDelta k := by
  have ha := colorMass_nonneg hw A
  have ha1 := colorMass_le_one hw A
  have hmargin := cc_deficit_margin k hk (colorMass w A) ha ha1 hlt hgt
  have hpen : 0 ≤ (colorMass w D + colorMass w E)/2 *
      (colorMass w A * (1 - colorMass w A) ^ (k - 2) - 5 * ccEps k) :=
    mul_nonneg (by positivity [colorMass_nonneg hw D, colorMass_nonneg hw E]) (by linarith)
  have hEeps : 0 ≤ colorMass w E * ccEps k :=
    mul_nonneg (colorMass_nonneg hw E) (by unfold ccEps ccEta; positivity)
  have hdef := cc_deficit_payment hw T K first second last hfl hsl A D E (ccEps k)
    hDA hEA hK hε hGood hBad
  have hb : mass w T ≤ colorMass w A * (1-colorMass w A)^(k-1) := by linarith
  exact hb.trans (tc_delta_upper k (by omega) _ ha ha1)

end LSZTightCycles.ShortCycle
