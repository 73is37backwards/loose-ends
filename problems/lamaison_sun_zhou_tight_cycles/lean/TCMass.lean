module
public import Mathlib
@[expose] public section

namespace LSZTightCycles.ShortCycle

open scoped BigOperators

abbrev Tuple (k : ℕ) (C : Type*) := Fin k → C

variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

def weightOK (w : C → ℝ) : Prop := (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1

def colorMass (w : C → ℝ) (A : Finset C) : ℝ := ∑ c ∈ A, w c

def mass (w : C → ℝ) (S : Finset (Tuple k C)) : ℝ :=
  ∑ t ∈ S, ∏ i : Fin k, w (t i)

def fiberMass (w : C → ℝ) (i : Fin k) (c : C) (S : Finset (Tuple k C)) : ℝ :=
  ∑ t ∈ S.filter (fun t => t i = c), ∏ j ∈ Finset.univ.erase i, w (t j)

def projection (S : Finset (Tuple k C)) (i : Fin k) : Finset C := S.image (fun t => t i)

def box (A : Fin k → Finset C) : Finset (Tuple k C) := Fintype.piFinset A

omit [Fintype C] [DecidableEq C] in
theorem mem_box {A : Fin k → Finset C} {t : Tuple k C} :
    t ∈ box A ↔ ∀ i, t i ∈ A i := by
  exact Fintype.mem_piFinset

omit [DecidableEq C] in
theorem colorMass_nonneg {w : C → ℝ} (hw : weightOK w) (A : Finset C) :
    0 ≤ colorMass w A := Finset.sum_nonneg (fun _ _ => hw.1 _)

omit [DecidableEq C] in
theorem colorMass_mono {w : C → ℝ} (hw : weightOK w) {A B : Finset C}
    (h : A ⊆ B) : colorMass w A ≤ colorMass w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hw.1 _)

omit [DecidableEq C] in
theorem colorMass_le_one {w : C → ℝ} (hw : weightOK w) (A : Finset C) :
    colorMass w A ≤ 1 := by
  calc
    colorMass w A ≤ colorMass w Finset.univ :=
      colorMass_mono hw (Finset.subset_univ _)
    _ = 1 := hw.2

theorem colorMass_compl {w : C → ℝ} (hw : weightOK w) (A : Finset C) :
    colorMass w (Finset.univ \ A) = 1 - colorMass w A := by
  unfold colorMass
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ A), hw.2]

omit [DecidableEq C] in
theorem tupleWeight_nonneg {w : C → ℝ} (hw : weightOK w) (t : Tuple k C) :
    0 ≤ ∏ i : Fin k, w (t i) := Finset.prod_nonneg (fun _ _ => hw.1 _)

omit [DecidableEq C] in
theorem fiberWeight_nonneg {w : C → ℝ} (hw : weightOK w) (i : Fin k) (t : Tuple k C) :
    0 ≤ ∏ j ∈ Finset.univ.erase i, w (t j) := Finset.prod_nonneg (fun _ _ => hw.1 _)

omit [DecidableEq C] in
theorem mass_nonneg {w : C → ℝ} (hw : weightOK w) (S : Finset (Tuple k C)) :
    0 ≤ mass w S := Finset.sum_nonneg (fun _ _ => tupleWeight_nonneg hw _)

theorem fiberMass_nonneg {w : C → ℝ} (hw : weightOK w) (i : Fin k) (c : C)
    (S : Finset (Tuple k C)) : 0 ≤ fiberMass w i c S :=
  Finset.sum_nonneg (fun _ _ => fiberWeight_nonneg hw i _)

omit [DecidableEq C] in
theorem mass_mono {w : C → ℝ} (hw : weightOK w) {S T : Finset (Tuple k C)}
    (h : S ⊆ T) : mass w S ≤ mass w T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => tupleWeight_nonneg hw _)

theorem fiberMass_mono {w : C → ℝ} (hw : weightOK w) {S T : Finset (Tuple k C)}
    (h : S ⊆ T) (i : Fin k) (c : C) : fiberMass w i c S ≤ fiberMass w i c T := by
  unfold fiberMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h)
    (fun _ _ _ => fiberWeight_nonneg hw i _)

omit [Fintype C] in
theorem mass_sdiff (w : C → ℝ) {S T : Finset (Tuple k C)} (h : S ⊆ T) :
    mass w (T \ S) = mass w T - mass w S := by
  unfold mass
  rw [Finset.sum_sdiff_eq_sub h]

omit [Fintype C] in
theorem fiberMass_sdiff (w : C → ℝ) (i : Fin k) (c : C)
    {S T : Finset (Tuple k C)} (h : S ⊆ T) :
    fiberMass w i c (T \ S) = fiberMass w i c T - fiberMass w i c S := by
  unfold fiberMass
  have he : (T \ S).filter (fun t => t i = c) =
      T.filter (fun t => t i = c) \ S.filter (fun t => t i = c) := by
    ext t
    simp
    tauto
  rw [he, Finset.sum_sdiff_eq_sub (Finset.filter_subset_filter _ h)]

omit [Fintype C] [DecidableEq C] in
theorem mass_empty (w : C → ℝ) : mass w (∅ : Finset (Tuple k C)) = 0 := by
  simp [mass]

omit [Fintype C] in
theorem fiberMass_empty (w : C → ℝ) (i : Fin k) (c : C) :
    fiberMass w i c (∅ : Finset (Tuple k C)) = 0 := by
  simp [fiberMass]

theorem mass_union_le {w : C → ℝ} (hw : weightOK w) (S T : Finset (Tuple k C)) :
    mass w (S ∪ T) ≤ mass w S + mass w T := by
  unfold mass
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (mass_nonneg hw (S ∩ T))

theorem fiberMass_union_le {w : C → ℝ} (hw : weightOK w) (i : Fin k) (c : C)
    (S T : Finset (Tuple k C)) :
    fiberMass w i c (S ∪ T) ≤ fiberMass w i c S + fiberMass w i c T := by
  unfold fiberMass
  rw [Finset.filter_union, ← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => fiberWeight_nonneg hw i _))

theorem fiberMass_biUnion_le {ι : Type*} [DecidableEq ι] {w : C → ℝ}
    (hw : weightOK w) (i : Fin k) (c : C) (U : Finset ι) (F : ι → Finset (Tuple k C)) :
    fiberMass w i c (U.biUnion F) ≤ ∑ j ∈ U, fiberMass w i c (F j) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [fiberMass_empty]
  | insert j U hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    exact (fiberMass_union_le hw i c (F j) (U.biUnion F)).trans (add_le_add_right ih _)

theorem mass_eq_sum_fiber (w : C → ℝ) (S : Finset (Tuple k C)) (i : Fin k) :
    mass w S = ∑ c, w c * fiberMass w i c S := by
  unfold mass fiberMass
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_eq_single (t i)]
  · rw [ite_eq_left rfl, ← Finset.mul_prod_erase Finset.univ (fun j => w (t j)) (Finset.mem_univ i)]
  · intro c _ hc
    simp [hc.symm]
  · simp

omit [Fintype C] [DecidableEq C] in
theorem mass_box (w : C → ℝ) (A : Fin k → Finset C) :
    mass w (box A) = ∏ i, colorMass w (A i) := by
  exact (Finset.prod_univ_sum A (fun _ c => w c)).symm

omit [Fintype C] in
theorem fiberMass_box (w : C → ℝ) (A : Fin k → Finset C) (i : Fin k) (c : C) :
    fiberMass w i c (box A) =
      if c ∈ A i then ∏ j ∈ Finset.univ.erase i, colorMass w (A j) else 0 := by
  classical
  by_cases hc : c ∈ A i
  · rw [ite_eq_left hc]
    let B : Fin k → Finset C := fun j => if j = i then {c} else A j
    let f : Fin k → C → ℝ := fun j x => if j = i then 1 else w x
    have hfilter : (box A).filter (fun t => t i = c) = box B := by
      ext t
      simp only [Finset.mem_filter, mem_box, B]
      constructor
      · rintro ⟨ht, hti⟩ j
        by_cases hj : j = i
        · subst j
          simp [hti]
        · simpa [hj] using ht j
      · intro ht
        have hti : t i = c := by simpa using ht i
        refine ⟨?_,hti⟩
        intro j
        by_cases hj : j = i
        · subst j
          simpa [hti] using hc
        · simpa [hj] using ht j
    unfold fiberMass
    rw [hfilter]
    calc
      ∑ t ∈ box B, ∏ j ∈ Finset.univ.erase i, w (t j) =
          ∑ t ∈ box B, ∏ j : Fin k, f j (t j) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (t j)) (Finset.mem_univ i)]
        simp only [f, ite_eq_left rfl, one_mul]
        apply Finset.prod_congr rfl
        intro j hj
        simp [Finset.ne_of_mem_erase hj]
      _ = ∏ j, ∑ x ∈ B j, f j x := (Finset.prod_univ_sum B f).symm
      _ = ∏ j ∈ Finset.univ.erase i, colorMass w (A j) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ x ∈ B j, f j x) (Finset.mem_univ i)]
        simp only [B, f, ite_eq_left rfl, Finset.sum_singleton, one_mul]
        apply Finset.prod_congr rfl
        intro j hj
        simp [Finset.ne_of_mem_erase hj, colorMass]
  · rw [ite_eq_right hc]
    have hfilter : (box A).filter (fun t => t i = c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht,htc⟩
      exact hc (htc ▸ (mem_box.mp ht i))
    simp [fiberMass, hfilter]

omit [DecidableEq C] in
theorem mass_univ {w : C → ℝ} (hw : weightOK w) :
    mass w (Finset.univ : Finset (Tuple k C)) = 1 := by
  have h : box (fun _ : Fin k => (Finset.univ : Finset C)) = Finset.univ := by
    ext t
    simp [mem_box]
  rw [← h, mass_box]
  simp [colorMass, hw.2]

omit [Fintype C] in
theorem projection_mem {S : Finset (Tuple k C)} {t : Tuple k C} (ht : t ∈ S)
    (i : Fin k) : t i ∈ projection S i := Finset.mem_image_of_mem _ ht

omit [Fintype C] in
theorem subset_box_projection (S : Finset (Tuple k C)) : S ⊆ box (projection S) :=
  fun _ ht => mem_box.mpr (projection_mem ht)

omit [Fintype C] in
theorem fiberMass_eq_zero_of_notMem_projection (w : C → ℝ) (i : Fin k) (c : C)
    (S : Finset (Tuple k C)) (hc : c ∉ projection S i) :
    fiberMass w i c S = 0 := by
  have h : S.filter (fun t => t i = c) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht,htc⟩
    exact hc (htc ▸ projection_mem ht i)
  simp [fiberMass,h]

theorem mass_le_projection_prod {w : C → ℝ} (hw : weightOK w) (S : Finset (Tuple k C)) :
    mass w S ≤ ∏ i, colorMass w (projection S i) :=
  (mass_mono hw (subset_box_projection S)).trans_eq (mass_box w _)


omit [DecidableEq C] in
theorem mass_le_restricted_prod {w : C → ℝ} (hw : weightOK w)
    (S : Finset (Tuple k C)) (J : Finset (Fin k)) (A : Fin k → Finset C)
    (h : ∀ t ∈ S, ∀ j ∈ J, t j ∈ A j) :
    mass w S ≤ ∏ j ∈ J, colorMass w (A j) := by
  let B : Fin k → Finset C := fun j => if j ∈ J then A j else Finset.univ
  have hs : S ⊆ box B := by
    intro t ht
    apply mem_box.mpr
    intro j
    by_cases hj : j ∈ J
    · simpa [B,hj] using h t ht j hj
    · simp [B,hj]
  have hp : (∏ j : Fin k, colorMass w (B j)) = ∏ j ∈ J, colorMass w (A j) := by
    calc
      _ = ∏ j ∈ J, colorMass w (B j) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro j _ hj
        simp [B,hj,colorMass,hw.2]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [B,hj]
  exact (mass_mono hw hs).trans_eq ((mass_box w B).trans hp)

theorem fiberMass_le_restricted_prod {w : C → ℝ} (hw : weightOK w)
    (S : Finset (Tuple k C)) (J : Finset (Fin k)) (A : Fin k → Finset C)
    (i : Fin k) (c : C) (hi : i ∉ J)
    (h : ∀ t ∈ S, ∀ j ∈ J, t j ∈ A j) :
    fiberMass w i c S ≤ ∏ j ∈ J, colorMass w (A j) := by
  let B : Fin k → Finset C := fun j => if j ∈ J then A j else Finset.univ
  have hs : S ⊆ box B := by
    intro t ht
    apply mem_box.mpr
    intro j
    by_cases hj : j ∈ J
    · simpa [B,hj] using h t ht j hj
    · simp [B,hj]
  have hc : c ∈ B i := by simp [B,hi]
  have hp : (∏ j ∈ Finset.univ.erase i, colorMass w (B j)) =
      ∏ j ∈ J, colorMass w (A j) := by
    have hJ : J ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact fun he => hi (he ▸ hj)
    calc
      _ = ∏ j ∈ J, colorMass w (B j) := by
        symm
        apply Finset.prod_subset hJ
        intro j _ hj
        simp [B,hj,colorMass,hw.2]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [B,hj]
  exact (fiberMass_mono hw hs i c).trans_eq (by rw [fiberMass_box, ite_eq_left hc, hp])

end LSZTightCycles.ShortCycle
