module

public import problems.stable_maximal_variation.lean.EnvelopeFlow
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section


set_option warningAsError true

open Set Filter Topology
namespace StableMaximal

noncomputable def tailSup (u : ℝ → ℝ → ℝ) (a x : ℝ) : ℝ :=
  sSup ((fun t => u t x) '' Ici a)

noncomputable def fullSup (u : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun t => u t x) '' Ioi 0)

theorem tailSup_bddAbove (u : ℝ → ℝ → ℝ) (a x U : ℝ)
    (hU : ∀ t≥a, ∀ x, u t x≤U) : BddAbove ((fun t => u t x) '' Ici a) :=
  ⟨U, by rintro _ ⟨t,ht,rfl⟩; exact hU t ht x⟩

theorem le_tailSup (u : ℝ → ℝ → ℝ) (a x t U : ℝ) (ht : a≤t)
    (hU : ∀ t≥a, ∀ x, u t x≤U) : u t x≤tailSup u a x :=
  le_csSup (tailSup_bddAbove u a x U hU) ⟨t,ht,rfl⟩

theorem tailSup_le (u : ℝ → ℝ → ℝ) (a x M : ℝ)
    (hM : ∀ t≥a, u t x≤M) : tailSup u a x≤M :=
  csSup_le ⟨u a x, a, mem_Ici.mpr le_rfl, rfl⟩ (by rintro _ ⟨t,ht,rfl⟩; exact hM t ht)

theorem tailSup_ge_limit (u : ℝ → ℝ → ℝ) (a x m U : ℝ)
    (hU : ∀ t≥a, ∀ x, u t x≤U) (hm : Tendsto (fun t => u t x) atTop (𝓝 m)) :
    m≤tailSup u a x := by
  apply le_of_tendsto hm
  filter_upwards [eventually_ge_atTop a] with t ht
  exact le_tailSup u a x t U ht hU

theorem tailSup_continuous (u : ℝ → ℝ → ℝ) (a U : ℝ)
    (hU : ∀ t≥a, ∀ x, u t x≤U) (L : NNReal)
    (hL : ∀ t≥a, LipschitzWith L (u t)) : Continuous (tailSup u a) := by
  apply LipschitzWith.continuous (K := L)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, abs_le]
  have h (x y : ℝ) : tailSup u a x≤tailSup u a y+(L:ℝ)*dist x y := by
    apply tailSup_le
    intro t ht
    have hh := (hL t ht).dist_le_mul x y
    rw [Real.dist_eq] at hh
    linarith [le_abs_self (u t x-u t y),le_tailSup u a y t U ht hU]
  constructor
  · have hy := h y x; rw [dist_comm y x] at hy; linarith
  · linarith [h x y]

theorem tailSup_attained (u : ℝ → ℝ → ℝ) (a x m U : ℝ)
    (hU : ∀ t≥a, ∀ x, u t x≤U)
    (hcont : ContinuousOn (fun t => u t x) (Ici a))
    (hm : Tendsto (fun t => u t x) atTop (𝓝 m))
    (hdet : u a x<tailSup u a x) :
    tailSup u a x=m ∨ ∃ t>a, u t x=tailSup u a x := by
  have hmle := tailSup_ge_limit u a x m U hU hm
  rcases hmle.eq_or_lt with he | hmgt
  · exact Or.inl he.symm
  right
  let M := (m+tailSup u a x)/2
  have hmM : m<M := by dsimp [M]; linarith
  have hMG : M<tailSup u a x := by dsimp [M]; linarith
  obtain ⟨T0,hT0⟩ := eventually_atTop.mp (hm.eventually (gt_mem_nhds hmM))
  let T := max T0 a
  have haT : a≤T := le_max_right _ _
  obtain ⟨t,ht,htmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr haT) (hcont.mono Icc_subset_Ici_self)
  have hh : tailSup u a x≤max M (u t x) := by
    apply tailSup_le
    intro s hs
    by_cases h : s≤T
    · exact (htmax ⟨hs,h⟩).trans (le_max_right _ _)
    · exact (hT0 s ((le_max_left T0 a).trans (le_of_not_ge h))).le.trans (le_max_left _ _)
  have htge : tailSup u a x≤u t x := by
    rcases le_max_iff.mp hh with h|h
    · exact False.elim (not_le_of_gt hMG h)
    · exact h
  have hta : a<t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro e
    rw [← e] at htge
    linarith
  exact ⟨t,hta,le_antisymm (le_tailSup u a x t U ht.1 hU) htge⟩

theorem fullSup_bddAbove (u : ℝ → ℝ → ℝ) (x U : ℝ)
    (hU : ∀ t>0, ∀ x, u t x≤U) : BddAbove ((fun t => u t x) '' Ioi 0) :=
  ⟨U, by rintro _ ⟨t,ht,rfl⟩; exact hU t ht x⟩

theorem tailSup_le_fullSup (u : ℝ → ℝ → ℝ) (a x U : ℝ) (ha : 0<a)
    (hU : ∀ t>0, ∀ x, u t x≤U) : tailSup u a x≤fullSup u x := by
  apply tailSup_le
  intro t ht
  exact le_csSup (fullSup_bddAbove u x U hU) ⟨t,ha.trans_le ht,rfl⟩

theorem tendsto_tailSup (u : ℝ → ℝ → ℝ) (x U : ℝ)
    (hU : ∀ t>0, ∀ x, u t x≤U) :
    Tendsto (fun a => tailSup u a x) (𝓝[>] 0) (𝓝 (fullSup u x)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hnonempty : ((fun t => u t x) '' Ioi 0).Nonempty :=
    ⟨u 1 x,1,by norm_num,rfl⟩
  obtain ⟨z,hz,hval⟩ := exists_lt_of_lt_csSup hnonempty (show fullSup u x-δ < fullSup u x by linarith)
  obtain ⟨t,ht,rfl⟩ := hz
  have ht' : 0<t := ht
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht')] with a ha hat
  have ha' : 0<a := ha
  have hlow := le_tailSup u a x t U hat.le (fun s hs => hU s (ha'.trans_le hs))
  have hhigh := tailSup_le_fullSup u a x U ha' hU
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hhigh)]
  linarith

theorem pathCost_tendsto (u : ℝ → ℝ → ℝ) (x U : ℝ) (l : List ℝ)
    (hU : ∀ t>0, ∀ x, u t x≤U) :
    Tendsto (fun a => pathCost (tailSup u a) x l) (𝓝[>] 0)
      (𝓝 (pathCost (fullSup u) x l)) := by
  induction l generalizing x with
  | nil => simp [pathCost]
  | cons y l ih =>
    simp only [pathCost]
    exact ((tendsto_tailSup u y U hU).sub (tendsto_tailSup u x U hU)).abs.add (ih y)

end StableMaximal
