module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace SimplexShadow.Chart
open Set MeasureTheory MeasureTheory.Measure Finset
open scoped BigOperators ENNReal

abbrev X (n : ℕ) := Fin n → ℝ
def bary {n : ℕ} (x : X n) : Fin (n+1) → ℝ := Fin.cons (1 - ∑ i, x i) x

private lemma sum_update {n : ℕ} (x : X n) (i : Fin n) (p : ℝ) :
    ∑ j, Function.update x i p j = (∑ j, x j) - x i + p := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
  rw [Finset.sdiff_singleton_eq_erase]
  have H := Finset.sum_erase_add (s := Finset.univ) x (Finset.mem_univ i)
  linarith

private def flip {n : ℕ} (k : Fin n) : X n →ₗ[ℝ] X n where
  toFun x := Function.update x k (-∑ j,x j)
  map_add' x y := by
    funext j
    by_cases h : j = k
    · subst j; simp [sum_add_distrib, add_comm]
    · simp [Function.update_of_ne h]
  map_smul' c x := by
    funext j
    by_cases h : j = k
    · subst j; simp [Finset.mul_sum]
    · simp [Function.update_of_ne h]

private lemma flip_sq {n : ℕ} (k : Fin n) :
    (flip k).comp (flip k) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext j
  change Function.update (Function.update x k _) k (-∑ l, Function.update x k _ l) j = x j
  by_cases h : j = k
  · subst j; simp only [Function.update_self, sum_update]; ring
  · simp [Function.update_of_ne h]

private lemma abs_det_flip {n : ℕ} (k : Fin n) : |LinearMap.det (flip k)| = 1 := by
  have H := congrArg LinearMap.det (flip_sq k)
  rw [LinearMap.det_comp, LinearMap.det_id] at H
  have A := congrArg abs H
  rw [abs_mul, abs_one] at A
  nlinarith [abs_nonneg (LinearMap.det (flip k))]

def swapZero {n : ℕ} (k : Fin n) (x : X n) : X n := Function.update x k (1 - ∑ j, x j)

theorem bary_swapZero {n : ℕ} (k : Fin n) (x : X n) (i : Fin (n+1)) :
    bary (swapZero k x) i = bary x (Equiv.swap 0 k.succ i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [bary, Fin.cons_zero, Equiv.swap_apply_left, Fin.cons_succ, swapZero, sum_update]
    ring
  · by_cases h : j = k
    · subst j; simp [bary, swapZero]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using h)]
      simp [bary, swapZero, Function.update_of_ne h]

theorem measurePreserving_swapZero {n : ℕ} (k : Fin n) :
    MeasurePreserving (swapZero k) (volume : Measure (X n)) volume := by
  have hD := abs_det_flip k
  have hD0 : LinearMap.det (flip k) ≠ 0 := by
    intro ht; simp [ht] at hD
  have hl : MeasurePreserving (flip k) (volume : Measure (X n)) volume := by
    refine ⟨(flip k).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hD0, abs_inv, hD]
    simp
  have h : swapZero k = (· + Pi.single k (1 : ℝ)) ∘ (flip k) := by
    funext x j
    by_cases hj : j = k
    · subst j; simp [swapZero, flip]; ring
    · simp [swapZero, flip, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [h]
  exact (measurePreserving_add_right volume _).comp hl

/-- The model body in the chart which omits barycentric coordinate zero. -/
def body (n : ℕ) (a c : ℝ) : Set (X n) := {x | (∀ i, -a ≤ bary x i) ∧
  ∀ i j, i ≠ j → 2*c ≤ bary x i + bary x j}

def cap (n : ℕ) (a c : ℝ) (i : Fin (n+1)) : Set (X n) :=
  body n a c ∩ {x | bary x i < c}
def core (n : ℕ) (c : ℝ) : Set (X n) := {x | ∀ i, c ≤ bary x i}

lemma bary_sum {n : ℕ} (x : X n) : ∑ i, bary x i = 1 := by
  rw [Fin.sum_univ_succ]; simp [bary]

private lemma measurable_bary {n : ℕ} (i : Fin (n+1)) : Measurable fun x : X n ↦ bary x i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [bary, Fin.cons_zero]; fun_prop
  · simp only [bary, Fin.cons_succ]; exact measurable_pi_apply j

theorem measurable_body (n : ℕ) (a c : ℝ) : MeasurableSet (body n a c) := by
  rw [body, Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_bary i)
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases h : i = j
    · subst j; simp
    · simpa [h] using (measurableSet_le measurable_const ((measurable_bary i).add (measurable_bary j)) :
        MeasurableSet {x : X n | 2*c ≤ bary x i + bary x j})

theorem measurable_cap {n : ℕ} (a c : ℝ) (i : Fin (n+1)) : MeasurableSet (cap n a c i) :=
  (measurable_body n a c).inter (measurableSet_lt (measurable_bary i) measurable_const)

private lemma swap_body_forward {n : ℕ} {a c : ℝ} (k : Fin n) (x : X n) (hx : x ∈ body n a c) :
    swapZero k x ∈ body n a c := by
  constructor
  · intro i; rw [bary_swapZero]; exact hx.1 _
  · intro i j hij; rw [bary_swapZero, bary_swapZero]
    exact hx.2 _ _ ((Equiv.swap 0 k.succ).injective.ne hij)

theorem swapZero_involutive {n : ℕ} (k : Fin n) : Function.Involutive (swapZero k) := by
  intro x; funext j
  calc
    _ = bary (swapZero k x) (Equiv.swap 0 k.succ j.succ) := bary_swapZero k (swapZero k x) j.succ
    _ = bary x (Equiv.swap 0 k.succ (Equiv.swap 0 k.succ j.succ)) := bary_swapZero k x _
    _ = _ := by simp [bary]

theorem volume_cap_eq {n : ℕ} (a c : ℝ) (i : Fin (n+1)) :
    volume (cap n a c i) = volume (cap n a c 0) := by
  refine Fin.cases rfl (fun k ↦ ?_) i
  have h : (swapZero k) ⁻¹' cap n a c 0 = cap n a c k.succ := by
    ext x; change (swapZero k x ∈ body n a c ∧ _) ↔ (x ∈ body n a c ∧ _)
    change (swapZero k x ∈ body n a c ∧ bary (swapZero k x) 0 < c) ↔ _
    rw [bary_swapZero, Equiv.swap_apply_left]
    constructor
    · intro hx; exact ⟨by simpa [swapZero_involutive k x] using
                            swap_body_forward k (swapZero k x) hx.1, hx.2⟩
    · intro hx; exact ⟨swap_body_forward k x hx.1, hx.2⟩
  rw [← h]
  exact (measurePreserving_swapZero k).measure_preimage (measurable_cap a c 0).nullMeasurableSet

theorem body_finite (n : ℕ) (a c : ℝ) : volume (body n a c) ≠ ⊤ := by
  apply measure_ne_top_of_subset (s := Icc (fun _ : Fin n ↦ -a) (fun _ ↦ 1 + (n:ℝ)*a)) _
    isCompact_Icc.measure_ne_top
  intro x hx
  constructor
  · intro i; exact hx.1 i.succ
  · intro i
    have H := Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ bary x j + a)
      (fun j _ ↦ by linarith [hx.1 j]) (Finset.mem_univ i.succ)
    rw [Finset.sum_add_distrib, bary_sum] at H
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, bary, Fin.cons_succ] at H
    change x i ≤ 1 + (n:ℝ)*a
    nlinarith

theorem cap_zero_set (n : ℕ) (a c : ℝ) (hac : -a ≤ c) :
    cap n a c 0 = {x | -a ≤ 1 - ∑ j,x j ∧ 1 - ∑ j,x j < c ∧
      ∀ j, 2*c ≤ (1-∑ k,x k)+x j} := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1.1 0, hx.2, fun j ↦ hx.1.2 0 j.succ (Fin.succ_ne_zero _).symm⟩
  · rintro ⟨h0,ht,hp⟩
    have hg : ∀ j, c ≤ x j := by intro j; linarith [hp j]
    refine ⟨⟨?_, ?_⟩, ht⟩
    · exact Fin.cases h0 (fun j ↦ hac.trans (hg j))
    · intro i j
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · refine Fin.cases ?_ (fun l _ ↦ hp l) j
        intro h; exact (h rfl).elim
      · refine Fin.cases ?_ (fun l _ ↦ ?_) j
        · intro _; simpa [add_comm, bary] using hp k
        · change 2*c ≤ x k + x l
          linarith [hg k, hg l]

theorem core_set (n : ℕ) (c : ℝ) : core n c =
    {x | c ≤ 1 - ∑ j,x j ∧ ∀ j, c ≤ x j} := by
  ext x; constructor
  · intro hx; exact ⟨hx 0, fun j ↦ hx j.succ⟩
  · rintro ⟨h0,hs⟩; exact Fin.cases h0 hs


private lemma core_subset_body {n : ℕ} {a c : ℝ} (hac : -a ≤ c) :
    core n c ⊆ body n a c := by
  intro x hx
  exact ⟨fun i ↦ hac.trans (hx i), fun i j _ ↦ by linarith [hx i, hx j]⟩

private lemma body_partition (n : ℕ) (a c : ℝ) (hac : -a ≤ c) :
    body n a c = core n c ∪ ⋃ i, cap n a c i := by
  ext x; constructor
  · intro hx
    by_cases h : x ∈ core n c
    · exact Or.inl h
    · change ¬∀ i, c ≤ bary x i at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨i,hx,hi⟩)
  · rintro (hc | hu)
    · exact core_subset_body hac hc
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hu
      exact hi.1

private lemma pairwise_caps (n : ℕ) (a c : ℝ) : Pairwise (fun i j ↦ Disjoint (cap n a c i) (cap n a c j)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
  have hi := hxi.2; have hj := hxj.2
  change bary x i < c at hi
  change bary x j < c at hj
  linarith [hxi.1.2 i j hij]

private lemma core_disjoint_caps (n : ℕ) (a c : ℝ) :
    Disjoint (core n c) (⋃ i, cap n a c i) := by
  refine Set.disjoint_left.2 fun x hx hu ↦ ?_
  obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hu
  exact (not_lt_of_ge (hx i)) hi.2

/-- Decomposition into a central homothetic simplex and n+1 equal caps, in actual chart volume. -/
theorem body_real (n : ℕ) (a c : ℝ) (hac : -a ≤ c) :
    volume.real (body n a c) = volume.real {x : X n | c ≤ 1 - ∑ j,x j ∧ ∀ j, c ≤ x j} +
    ((n:ℝ)+1) * volume.real {x : X n | -a ≤ 1 - ∑ j,x j ∧ 1 - ∑ j,x j < c ∧
        ∀j,2*c ≤ (1-∑k,x k)+x j} := by
  have hc : ∀ i, cap n a c i ⊆ body n a c := fun _ ↦ Set.inter_subset_left
  have hf := body_finite n a c
  have hcf : ∀ i, volume (cap n a c i) ≠ ⊤ := fun i ↦ measure_ne_top_of_subset (hc i) hf
  have hf₁ := measure_ne_top_of_subset (core_subset_body (n := n) hac) hf
  have hf₂ := measure_ne_top_of_subset (Set.iUnion_subset hc) hf
  have hV : ∀ i, volume.real (cap n a c i) = volume.real (cap n a c 0) :=
    fun i ↦ congrArg ENNReal.toReal (volume_cap_eq a c i)
  rw [body_partition n a c hac, measureReal_union (core_disjoint_caps n a c)
    (MeasurableSet.iUnion (measurable_cap a c)) hf₁ hf₂,
    measureReal_iUnion_fintype (pairwise_caps n a c) (measurable_cap a c) hcf]
  simp only [hV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, core_set, cap_zero_set n a c hac]

#print axioms measurePreserving_swapZero
#print axioms body_real

/-- Barycentric chart changes by the tail translation under every translation parallel to H. -/
theorem bary_add_tangent {n : ℕ} (x : X n) (v : Fin (n+1) → ℝ) (hv : ∑ i, v i = 0) :
    bary (x + (fun j ↦ v j.succ)) = bary x + v := by
  funext i
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  rw [Fin.sum_univ_succ] at hv
  change 1 - ∑ j, (x j + v j.succ) = 1 - ∑ j, x j + v 0
  rw [Finset.sum_add_distrib]
  linarith

/-- Translating a set within its affine hyperplane preserves chart volume, even for an
arbitrary (not necessarily measurable) set. -/
theorem volume_translate {n : ℕ} (K : Set (Fin (n+1) → ℝ)) (v : Fin (n+1) → ℝ)
    (hv : ∑ i, v i = 0) :
    volume (bary ⁻¹' ((· + v) '' K)) = volume (bary ⁻¹' K) := by
  let d : X n := fun i ↦ v i.succ
  have he : bary ⁻¹' ((· + v) '' K) = (fun x : X n ↦ x + -d) ⁻¹' (bary ⁻¹' K) := by
    ext x; constructor
    · rintro ⟨y,hy,hyx⟩
      change bary (x + -d) ∈ K
      have hh := bary_add_tangent (x + -d) v hv
      change bary (x + -d + d) = bary (x + -d) + v at hh
      rw [neg_add_cancel_right] at hh
      rw [← hyx] at hh
      exact add_right_cancel hh ▸ hy
    · intro hx
      refine ⟨bary (x + -d), hx, ?_⟩
      have hh := bary_add_tangent (x + -d) v hv
      change bary (x + -d + d) = bary (x + -d) + v at hh
      simpa using hh.symm
  rw [he, measure_preimage_add_right]

/-- Monotonicity of actual real chart volume under containment up to translation. -/
theorem real_le_of_translate_subset {n : ℕ} {K L : Set (Fin (n+1) → ℝ)}
    (v : Fin (n+1) → ℝ) (hv : ∑ i, v i = 0) (hKL : ∀ x ∈ K, x + v ∈ L)
    (hfin : volume (bary ⁻¹' L) ≠ ⊤) :
    volume.real (bary ⁻¹' K) ≤ volume.real (bary ⁻¹' L) := by
  rw [measureReal_def, ← volume_translate K v hv]
  exact measureReal_mono (Set.preimage_mono (Set.image_subset_iff.mpr hKL)) hfin

/-- Coordinate swapping preserves the measure of preimages of even nonmeasurable sets. -/
theorem volume_preimage_swapZero {n : ℕ} (k : Fin n) (S : Set (X n)) :
    volume (swapZero k ⁻¹' S) = volume S := by
  let e : X n ≃ᵐ X n := {
    toFun := swapZero k
    invFun := swapZero k
    left_inv := swapZero_involutive k
    right_inv := swapZero_involutive k
    measurable_toFun := (measurePreserving_swapZero k).measurable
    measurable_invFun := (measurePreserving_swapZero k).measurable }
  calc
    _ = Measure.map e volume S := (e.map_apply S).symm
    _ = _ := congrArg (· S) (measurePreserving_swapZero k).map_eq

#print axioms volume_preimage_swapZero
#print axioms real_le_of_translate_subset

end SimplexShadow.Chart

