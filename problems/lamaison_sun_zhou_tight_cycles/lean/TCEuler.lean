module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCMass
@[expose] public section

namespace LSZTightCycles.ShortCycle

open scoped BigOperators
open Filter Set

variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
theorem continuous_mass (T : Finset (Tuple k C)) :
    Continuous (fun w : C → ℝ => mass w T) := by
  unfold mass
  exact continuous_finsetSum _ (fun t _ =>
    continuous_finsetProd _ (fun i _ => continuous_apply (t i)))

omit [DecidableEq C] in
theorem isCompact_weights : IsCompact {w : C → ℝ | weightOK w} := by
  have he : {w : C → ℝ | weightOK w} =
      (⋂ c : C, {w : C → ℝ | 0 ≤ w c}) ∩ {w : C → ℝ | ∑ c, w c = 1} := by
    ext w
    simp [weightOK]
  have hc : IsClosed {w : C → ℝ | weightOK w} := by
    rw [he]
    exact (isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)).inter
      (isClosed_eq (continuous_finsetSum _ (fun c _ => continuous_apply c)) continuous_const)
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : C → ℝ) 1) isCompact_Icc hc
  intro w hw
  change weightOK w at hw
  constructor
  · exact hw.1
  · intro c
    have hc : w c ≤ colorMass w {c} := by simp [colorMass]
    exact hc.trans (colorMass_le_one hw _)

theorem exists_maximizer (T : Finset (Tuple k C)) [Nonempty C] :
    ∃ w : C → ℝ, weightOK w ∧ ∀ v, weightOK v → mass v T ≤ mass w T := by
  let c : C := Classical.choice inferInstance
  have hn : {w : C → ℝ | weightOK w}.Nonempty := by
    refine ⟨fun d => if d = c then 1 else 0, ?_⟩
    constructor
    · intro d
      change 0 ≤ (if d = c then (1 : ℝ) else 0)
      split <;> norm_num
    · simp
  obtain ⟨w, hw, hmax⟩ := (isCompact_weights (C := C)).exists_isMaxOn hn
    (continuous_mass T).continuousOn
  exact ⟨w,hw,fun v hv => hmax hv⟩

noncomputable def positiveTuples (w : C → ℝ) (T : Finset (Tuple k C)) : Finset (Tuple k C) :=
  T.filter (fun t => ∀ i, 0 < w (t i))

omit [Fintype C] [DecidableEq C] in
theorem positiveTuples_subset (w : C → ℝ) (T : Finset (Tuple k C)) :
    positiveTuples w T ⊆ T := Finset.filter_subset _ _

omit [Fintype C] [DecidableEq C] in
theorem positiveTuples_positive {w : C → ℝ} {T : Finset (Tuple k C)} {t : Tuple k C}
    (ht : t ∈ positiveTuples w T) (i : Fin k) : 0 < w (t i) :=
  (Finset.mem_filter.mp ht).2 i

omit [DecidableEq C] in
theorem mass_positiveTuples {w : C → ℝ} (hw : weightOK w) (T : Finset (Tuple k C)) :
    mass w (positiveTuples w T) = mass w T := by
  unfold positiveTuples mass
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro t ht hn
  have hn' : ¬ ∀ i : Fin k, 0 < w (t i) := fun h => hn (Finset.mem_filter.mpr ⟨ht,h⟩)
  push Not at hn'
  obtain ⟨i,hi⟩ := hn'
  have hz : w (t i) = 0 := le_antisymm hi (hw.1 _)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => w (t j)) (Finset.mem_univ i), hz, zero_mul]

omit [DecidableEq C] in
theorem positiveTuples_max {w : C → ℝ} {T : Finset (Tuple k C)}
    (hw : weightOK w) (hmax : ∀ v, weightOK v → mass v T ≤ mass w T) :
    ∀ v, weightOK v → mass v (positiveTuples w T) ≤ mass w (positiveTuples w T) := by
  intro v hv
  rw [mass_positiveTuples hw]
  exact (mass_mono hv (positiveTuples_subset w T)).trans (hmax v hv)

def direction (c d x : C) : ℝ := (if x = c then 1 else 0) - (if x = d then 1 else 0)

def perturb (w : C → ℝ) (c d : C) (z : ℝ) : C → ℝ :=
  fun x => w x + z * direction c d x

omit [Fintype C] in
theorem perturb_zero (w : C → ℝ) (c d : C) : perturb w c d 0 = w := by
  funext x
  simp [perturb]

theorem weightOK_perturb {w : C → ℝ} (hw : weightOK w) {c d : C} (hcd : c ≠ d)
    {z : ℝ} (hl : -w c ≤ z) (hu : z ≤ w d) : weightOK (perturb w c d z) := by
  constructor
  · intro x
    by_cases hxc : x = c
    · subst x
      simp [perturb, direction, hcd]
      linarith
    · by_cases hxd : x = d
      · subst x
        simp [perturb, direction, hxc]
        linarith
      · simp [perturb, direction, hxc, hxd, hw.1]
  · simp only [perturb, Finset.sum_add_distrib, ← Finset.mul_sum, direction,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, mul_zero,
      add_zero, hw.2]

omit [Fintype C] in
theorem perturb_hasDerivAt (w : C → ℝ) (c d x : C) :
    HasDerivAt (fun z : ℝ => perturb w c d z x) (direction c d x) 0 := by
  unfold perturb
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (direction c d x)).const_add (w x)

omit [Fintype C] in
theorem mass_perturb_hasDerivAt (w : C → ℝ) (T : Finset (Tuple k C)) (c d : C) :
    HasDerivAt (fun z : ℝ => mass (perturb w c d z) T)
      ((∑ i : Fin k, fiberMass w i c T) - (∑ i : Fin k, fiberMass w i d T)) 0 := by
  unfold mass
  have h (t : Tuple k C) :
      HasDerivAt (fun z : ℝ => ∏ i : Fin k, perturb w c d z (t i))
        (∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, w (t j)) * direction c d (t i)) 0 := by
    simpa [perturb_zero, smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin k)))
        fun i _ => perturb_hasDerivAt w c d (t i))
  have hs := HasDerivAt.fun_sum (u := T) (fun t _ => h t)
  convert hs using 1
  unfold fiberMass direction
  simp_rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> ring

theorem euler_fiberSum_equal {w : C → ℝ} {T : Finset (Tuple k C)}
    (hw : weightOK w) (hmax : ∀ v, weightOK v → mass v T ≤ mass w T)
    {c d : C} (hc : 0 < w c) (hd : 0 < w d) :
    ∑ i : Fin k, fiberMass w i c T = ∑ i : Fin k, fiberMass w i d T := by
  by_cases hcd : c = d
  · simp [hcd]
  have hl : IsLocalMax (fun z : ℝ => mass (perturb w c d z) T) 0 := by
    apply Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hc) hd)
    intro z hz
    change mass (perturb w c d z) T ≤ mass (perturb w c d 0) T
    rw [perturb_zero]
    exact hmax _ (weightOK_perturb hw hcd (le_of_lt hz.1) (le_of_lt hz.2))
  have h0 := hl.hasDerivAt_eq_zero (mass_perturb_hasDerivAt w T c d)
  linarith

theorem weighted_fiberSum (w : C → ℝ) (T : Finset (Tuple k C)) :
    ∑ c, w c * (∑ i : Fin k, fiberMass w i c T) = (k : ℝ) * mass w T := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mass_eq_sum_fiber w T]
  simp

theorem euler_fiberSum {w : C → ℝ} {T : Finset (Tuple k C)}
    (hw : weightOK w) (hmax : ∀ v, weightOK v → mass v T ≤ mass w T)
    {c : C} (hc : 0 < w c) :
    ∑ i : Fin k, fiberMass w i c T = (k : ℝ) * mass w T := by
  calc
    _ = (∑ d, w d) * (∑ i : Fin k, fiberMass w i c T) := by rw [hw.2, one_mul]
    _ = ∑ d, w d * (∑ i : Fin k, fiberMass w i d T) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hdp : 0 < w d
      · rw [euler_fiberSum_equal hw hmax hc hdp]
      · have hz : w d = 0 := le_antisymm (le_of_not_gt hdp) (hw.1 _)
        simp [hz]
    _ = _ := weighted_fiberSum w T

end LSZTightCycles.ShortCycle
