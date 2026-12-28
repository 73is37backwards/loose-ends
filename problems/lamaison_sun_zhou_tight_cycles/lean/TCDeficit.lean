module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCMass
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCArithmetic
@[expose] public section

namespace LSZTightCycles.ShortCycle

open scoped BigOperators

variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- A set of exceptional tuples supported on colors in D in a specified coordinate
is charged at most the mass of D times the uniform conditional loss. -/
theorem mass_le_fiber_charge {w : C → ℝ} (hw : weightOK w)
    (S R : Finset (Tuple k C)) (i : Fin k) (D : Finset C) (ε : ℝ)
    (hSR : S ⊆ R) (hD : ∀ t ∈ S, t i ∈ D)
    (hε : ∀ c, fiberMass w i c R ≤ ε) :
    mass w S ≤ colorMass w D * ε := by
  classical
  rw [mass_eq_sum_fiber w S i]
  have hzero (c : C) (hc : c ∉ D) : fiberMass w i c S = 0 := by
    apply fiberMass_eq_zero_of_notMem_projection
    intro hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, he⟩
    exact hc (he ▸ hD t ht)
  calc
    _ = ∑ c ∈ D, w c * fiberMass w i c S := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      simp [hzero c hc]
    _ ≤ ∑ c ∈ D, w c * ε := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left ((fiberMass_mono hw hSR i c).trans (hε c)) (hw.1 c)
    _ = colorMass w D * ε := by rw [colorMass, Finset.sum_mul]

omit [Fintype C] [DecidableEq C] in
theorem mass_partition (w : C → ℝ) (S : Finset (Tuple k C))
    (p : Tuple k C → Prop) [DecidablePred p] :
    mass w S = mass w (S.filter p) + mass w (S.filter (fun t => ¬ p t)) := by
  unfold mass
  exact (Finset.sum_filter_add_sum_filter_not S p _).symm

/-- Product box with the final coordinate in A and all other coordinates outside A. -/
def mainBox (last : Fin k) (A : Finset C) : Finset (Tuple k C) :=
  box (fun i => if i = last then A else Finset.univ \ A)

/-- The sub-box of mainBox with the first coordinate in D. -/
def deficitBox (first last : Fin k) (A D : Finset C) : Finset (Tuple k C) :=
  box (fun i => if i = last then A else if i = first then D else Finset.univ \ A)

theorem mass_mainBox {w : C → ℝ} (hw : weightOK w) (last : Fin k) (A : Finset C) :
    mass w (mainBox last A) = colorMass w A * (1 - colorMass w A) ^ (k - 1) := by
  unfold mainBox
  rw [mass_box, ← Finset.mul_prod_erase Finset.univ
    (fun i : Fin k => colorMass w (if i = last then A else Finset.univ \ A))
    (Finset.mem_univ last)]
  rw [show (if last = last then A else Finset.univ \ A) = A by simp]
  congr 1
  calc
    _ = ∏ i ∈ Finset.univ.erase last, (1 - colorMass w A) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [Finset.ne_of_mem_erase hi, colorMass_compl hw]
    _ = _ := by simp

theorem mass_deficitBox {w : C → ℝ} (hw : weightOK w) (first last : Fin k)
    (hne : first ≠ last) (A D : Finset C) :
    mass w (deficitBox first last A D) =
      colorMass w D * (colorMass w A * (1 - colorMass w A) ^ (k - 2)) := by
  unfold deficitBox
  rw [mass_box, ← Finset.mul_prod_erase Finset.univ
    (fun i : Fin k => colorMass w (if i = last then A else if i = first then D else Finset.univ \ A))
    (Finset.mem_univ last)]
  have hf : first ∈ Finset.univ.erase last := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hf]
  simp only [ite_true, ite_eq_right hne]
  have hp : (∏ i ∈ (Finset.univ.erase last).erase first,
      colorMass w (if i = last then A else if i = first then D else Finset.univ \ A)) =
      (1 - colorMass w A) ^ (k - 2) := by
    calc
      _ = ∏ i ∈ (Finset.univ.erase last).erase first, (1 - colorMass w A) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [Finset.ne_of_mem_erase hi,
          Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi), colorMass_compl hw]
      _ = _ := by
        rw [Finset.prod_const, Finset.card_erase_of_mem hf]
        simp only [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ,
          Fintype.card_fin]
        congr 1
  rw [hp]
  ring

theorem deficitBox_subset (first last : Fin k) (A D : Finset C)
    (hD : Disjoint D A) : deficitBox first last A D ⊆ mainBox last A := by
  intro t ht
  rw [deficitBox, mem_box] at ht
  rw [mainBox, mem_box]
  intro i
  by_cases hi : i = last
  · simpa [hi] using ht i
  · by_cases hf : i = first
    · subst i
      have hDi : t first ∈ D := by simpa [hi] using ht first
      simpa [hi] using (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hAi =>
        (Finset.disjoint_left.mp hD) hDi hAi⟩ : t first ∈ Finset.univ \ A)
    · simpa [hi,hf] using ht i

/-- Missing-vs-extra payment inequality. All structural hypotheses are finite
membership statements, not numerical approximations. -/
theorem deficit_payment {w : C → ℝ} (hw : weightOK w)
    (T K : Finset (Tuple k C)) (first last : Fin k) (hne : first ≠ last)
    (A X D : Finset C) (ε : ℝ) (_hKT : K ⊆ T)
    (hDA : Disjoint D A) (hDX : Disjoint D X)
    (hK : ∀ t ∈ K, t first ∈ X ∧ t last ∈ A)
    (hε : ∀ i c, fiberMass w i c (T \ K) ≤ ε)
    (hGood : ∀ t ∈ T, t last ∈ A → ∀ i, i ≠ last → t i ∉ A)
    (hBad : ∀ t ∈ T, t last ∉ A → t first ∈ D ∨ t last ∈ D) :
    mass w T ≤ colorMass w A * (1 - colorMass w A) ^ (k - 1) -
      colorMass w D * (colorMass w A * (1 - colorMass w A) ^ (k - 2) - 3 * ε) := by
  classical
  let G := T.filter (fun t => t last ∈ A)
  let E := T.filter (fun t => t last ∉ A)
  let B := mainBox last A
  let M := deficitBox first last A D
  have hGB : G ⊆ B := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht,hl⟩
    change t ∈ mainBox last A
    rw [mainBox, mem_box]
    intro i
    by_cases hi : i = last
    · simpa [hi] using hl
    · simp [hi,hGood t ht hl i hi]
  have hMB : M ⊆ B := deficitBox_subset first last A D hDA
  have hMfirst : ∀ t ∈ M, t first ∈ D := by
    intro t ht
    change t ∈ deficitBox first last A D at ht
    rw [deficitBox,mem_box] at ht
    simpa [hne] using ht first
  have hMG : M ∩ G ⊆ T \ K := by
    intro t ht
    rcases Finset.mem_inter.mp ht with ⟨hm,hg⟩
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hg).1,
      fun hk => (Finset.disjoint_left.mp hDX) (hMfirst t hm) (hK t hk).1⟩
  have hcharge : mass w (M ∩ G) ≤ colorMass w D * ε :=
    mass_le_fiber_charge hw _ _ first D ε hMG
      (fun t ht => hMfirst t (Finset.mem_inter.mp ht).1) (hε first)
  have hmiss : mass w M - colorMass w D * ε ≤ mass w B - mass w G := by
    have hsub : M \ (M ∩ G) ⊆ B \ G := by
      intro t ht
      rcases Finset.mem_sdiff.mp ht with ⟨ht,hn⟩
      exact Finset.mem_sdiff.mpr ⟨hMB ht, fun hg => hn (Finset.mem_inter.mpr ⟨ht,hg⟩)⟩
    have hh := mass_mono hw hsub
    rw [mass_sdiff w (Finset.inter_subset_left : M ∩ G ⊆ M), mass_sdiff w hGB] at hh
    linarith
  have hE : E ⊆ T \ K := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht,hn⟩
    exact Finset.mem_sdiff.mpr ⟨ht, fun hk => hn (hK t hk).2⟩
  let E₁ := E.filter (fun t => t first ∈ D)
  let E₂ := E.filter (fun t => t last ∈ D)
  have hEcover : E ⊆ E₁ ∪ E₂ := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htT,hn⟩
    rcases hBad t htT hn with hf | hl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht,hf⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht,hl⟩))
  have hE₁ : mass w E₁ ≤ colorMass w D * ε :=
    mass_le_fiber_charge hw _ _ first D ε
      (fun t ht => hE (Finset.mem_filter.mp ht).1)
      (fun t ht => (Finset.mem_filter.mp ht).2) (hε first)
  have hE₂ : mass w E₂ ≤ colorMass w D * ε :=
    mass_le_fiber_charge hw _ _ last D ε
      (fun t ht => hE (Finset.mem_filter.mp ht).1)
      (fun t ht => (Finset.mem_filter.mp ht).2) (hε last)
  have hExtra : mass w E ≤ 2 * (colorMass w D * ε) := by
    have h := (mass_mono hw hEcover).trans (mass_union_le hw E₁ E₂)
    linarith
  have hpart : mass w T = mass w G + mass w E :=
    mass_partition w T _
  have hBmass : mass w B = colorMass w A * (1 - colorMass w A) ^ (k - 1) :=
    mass_mainBox hw last A
  have hMmass : mass w M =
      colorMass w D * (colorMass w A * (1 - colorMass w A) ^ (k - 2)) :=
    mass_deficitBox hw first last hne A D
  calc
    mass w T ≤ mass w B - mass w M + 3 * (colorMass w D * ε) := by linarith
    _ = _ := by rw [hBmass,hMmass]; ring

/-- The arithmetic margin and the finite charge inequality together give the
sharp upper bound, once the structural transition conclusions hold. -/
theorem deficit_delta_upper {w : C → ℝ} (hw : weightOK w)
    (hk : 601 ≤ k) (T K : Finset (Tuple k C)) (first last : Fin k)
    (hne : first ≠ last) (A X D : Finset C)
    (hKT : K ⊆ T) (hDA : Disjoint D A) (hDX : Disjoint D X)
    (hK : ∀ t ∈ K, t first ∈ X ∧ t last ∈ A)
    (hε : ∀ i c, fiberMass w i c (T \ K) ≤ tcEps k)
    (hGood : ∀ t ∈ T, t last ∈ A → ∀ i, i ≠ last → t i ∉ A)
    (hBad : ∀ t ∈ T, t last ∉ A → t first ∈ D ∨ t last ∈ D)
    (hlt : (3/5:ℝ) < (k:ℝ) * colorMass w A)
    (hgt : (k:ℝ) * colorMass w A < 3) :
    mass w T ≤ tcDelta k := by
  have ha := colorMass_nonneg hw A
  have ha1 := colorMass_le_one hw A
  have hmargin := tc_deficit_margin k hk (colorMass w A) ha ha1 hlt hgt
  have hpen : 0 ≤ colorMass w D *
      (colorMass w A * (1 - colorMass w A) ^ (k - 2) - 3 * tcEps k) :=
    mul_nonneg (colorMass_nonneg hw D) (by linarith)
  have hdef := deficit_payment hw T K first last hne A X D (tcEps k)
    hKT hDA hDX hK hε hGood hBad
  exact (hdef.trans (sub_le_self _ hpen)).trans
    (tc_delta_upper k (by omega) _ ha ha1)

end LSZTightCycles.ShortCycle
