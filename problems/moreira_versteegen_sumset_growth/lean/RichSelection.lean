module
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace MoreiraVersteegenGrowth
noncomputable section
open Finset Filter Topology
open scoped BigOperators

/-- The number of points of a finite set lost under one positive or negative shift. -/
def shiftLoss (F : Finset ℤ) (t : ℤ) : ℕ := (F.filter fun x => x + t ∉ F).card

/-- Følner sets in honest positive prefixes, with arbitrarily large prescribed relative size. -/
structure RichSequence (h : ℕ → ℕ) (F : ℕ → Finset ℤ) (M : ℕ → ℕ) : Prop where
  endpoint_mono : StrictMono M
  nonempty : ∀ n, (F n).Nonempty
  subset_prefix : ∀ n, F n ⊆ Icc 1 (M n : ℤ)
  boundary : ∀ t : ℤ, Tendsto (fun n => (shiftLoss (F n) t : ℝ) / (F n).card) atTop (𝓝 0)
  rate : ∀ L : ℕ, ∀ᶠ n in atTop, L * h (M n) ≤ (F n).card

lemma RichSequence.comp {h : ℕ → ℕ} {F : ℕ → Finset ℤ} {M : ℕ → ℕ}
    (hr : RichSequence h F M) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    RichSequence h (F ∘ σ) (M ∘ σ) := by
  refine ⟨hr.endpoint_mono.comp hσ, fun n => hr.nonempty (σ n),
    fun n => hr.subset_prefix (σ n), ?_, ?_⟩
  · intro t
    exact (hr.boundary t).comp hσ.tendsto_atTop
  · intro L
    exact hσ.tendsto_atTop.eventually (hr.rate L)

/-- A forward integer block of length L. -/
def block (L : ℕ) (s : ℤ) : Finset ℤ := Icc s (s + (L : ℤ) - 1)

lemma mem_block {L : ℕ} {s x : ℤ} : x ∈ block L s ↔ s ≤ x ∧ x < s + (L : ℤ) := by
  rw [block, mem_Icc]
  omega

lemma card_block (L : ℕ) (s : ℤ) : (block L s).card = L := by
  rw [block, Int.card_Icc]
  have he : s + (L : ℤ) - 1 + 1 - s = (L : ℤ) := by ring
  rw [he]
  simp

lemma self_mem_block {L : ℕ} (hL : 0 < L) (s : ℤ) : s ∈ block L s := by
  rw [mem_block]
  omega

lemma block_disjoint_of_le {L : ℕ} {s t : ℤ} (h : s + (L : ℤ) ≤ t) :
    Disjoint (block L s) (block L t) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_block] at hx hy
  omega

/-- Greedy smallest-start packing.  Its disjoint blocks cover every original start. -/
theorem pack_blocks (L : ℕ) (hL : 0 < L) (S : Finset ℤ) :
    ∃ K : Finset ℤ, K ⊆ S ∧ (↑K : Set ℤ).PairwiseDisjoint (block L) ∧
      S ⊆ K.biUnion (block L) := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S IH
  by_cases hS : S.Nonempty
  · let s := S.min' hS
    have hs : s ∈ S := min'_mem S hS
    let R := S.filter fun t => s + (L : ℤ) ≤ t
    have hRs : R ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
      intro he
      have hsR : s ∈ R := he ▸ hs
      have hn : s + (L : ℤ) ≤ s := (mem_filter.mp hsR).2
      omega
    obtain ⟨K, hKR, hKd, hcov⟩ := IH R hRs
    refine ⟨insert s K, ?_, ?_, ?_⟩
    · exact insert_subset hs (hKR.trans (filter_subset _ _))
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hKd, ?_⟩
      intro t ht _
      exact block_disjoint_of_le (mem_filter.mp (hKR ht)).2
    · intro t ht
      have hst : s ≤ t := min'_le S t ht
      by_cases hR : s + (L : ℤ) ≤ t
      · have htR : t ∈ R := mem_filter.mpr ⟨ht, hR⟩
        exact mem_biUnion.mpr (by
          obtain ⟨u, hu, hut⟩ := mem_biUnion.mp (hcov htR)
          exact ⟨u, mem_insert_of_mem hu, hut⟩)
      · exact mem_biUnion.mpr ⟨s, mem_insert_self _ _, mem_block.mpr ⟨hst, lt_of_not_ge hR⟩⟩
  · have hEmpty : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    subst S
    exact ⟨∅, by simp, by simp, by simp⟩

/-- Mean of a real function on a finite integer set. -/
def avg (F : Finset ℤ) (v : ℤ → ℝ) : ℝ := (∑ t ∈ F, v t) / (F.card : ℝ)

lemma shiftLoss_block (L : ℕ) (s t : ℤ) : shiftLoss (block L s) t ≤ t.natAbs := by
  classical
  by_cases ht : 0 ≤ t
  · have hset : (block L s).filter (fun x => x+t ∉ block L s) ⊆
        Icc (s + (L : ℤ)-t) (s + (L : ℤ)-1) := by
      intro x hx
      have hx1 := (mem_filter.mp hx).1
      have hx2 := (mem_filter.mp hx).2
      rw [mem_block] at hx1 hx2
      rw [mem_Icc]
      omega
    calc
      _ ≤ (Icc (s+(L:ℤ)-t) (s+(L:ℤ)-1)).card := card_le_card hset
      _ = t.natAbs := by
        rw [Int.card_Icc]
        have he : s+(L:ℤ)-1+1-(s+(L:ℤ)-t) = t := by ring
        rw [he]
        omega
  · have hset : (block L s).filter (fun x => x+t ∉ block L s) ⊆
        Icc s (s-t-1) := by
      intro x hx
      have hx1 := (mem_filter.mp hx).1
      have hx2 := (mem_filter.mp hx).2
      rw [mem_block] at hx1 hx2
      rw [mem_Icc]
      omega
    calc
      _ ≤ (Icc s (s-t-1)).card := card_le_card hset
      _ = t.natAbs := by
        rw [Int.card_Icc]
        have he : s-t-1+1-s = -t := by ring
        rw [he]
        omega

lemma shiftLoss_biUnion (K : Finset ℤ) (L : ℕ) (t : ℤ) :
    shiftLoss (K.biUnion (block L)) t ≤ K.card * t.natAbs := by
  classical
  let G := K.biUnion (block L)
  have hsub : G.filter (fun x => x+t ∉ G) ⊆
      K.biUnion (fun s => (block L s).filter fun x => x+t ∉ block L s) := by
    intro x hx
    obtain ⟨hxG, hxn⟩ := mem_filter.mp hx
    obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hxG
    refine mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨hxs, ?_⟩⟩
    intro hxt
    exact hxn (mem_biUnion.mpr ⟨s, hs, hxt⟩)
  calc
    _ ≤ (K.biUnion (fun s => (block L s).filter fun x => x+t ∉ block L s)).card := card_le_card hsub
    _ ≤ ∑ s ∈ K, shiftLoss (block L s) t := card_biUnion_le
    _ ≤ ∑ _s ∈ K, t.natAbs := sum_le_sum fun s _ => shiftLoss_block L s t
    _ = _ := by simp

lemma card_packed_blocks {K : Finset ℤ} {L : ℕ}
    (hd : (↑K : Set ℤ).PairwiseDisjoint (block L)) :
    (K.biUnion (block L)).card = K.card * L := by
  rw [card_biUnion hd]
  simp [card_block]

lemma packed_shiftLoss_mul {K : Finset ℤ} {L : ℕ} (t : ℤ)
    (hd : (↑K : Set ℤ).PairwiseDisjoint (block L)) :
    shiftLoss (K.biUnion (block L)) t * L ≤ (K.biUnion (block L)).card * t.natAbs := by
  rw [card_packed_blocks hd]
  calc
    _ ≤ (K.card * t.natAbs) * L := Nat.mul_le_mul_right L (shiftLoss_biUnion K L t)
    _ = _ := by ring

/-- Starts whose length-L block is not wholly contained in the original set. -/
def invalidStarts (F : Finset ℤ) (L : ℕ) : Finset ℤ :=
  F.filter fun s => ¬ block L s ⊆ F

lemma card_invalidStarts_le (F : Finset ℤ) (L : ℕ) :
    (invalidStarts F L).card ≤ ∑ j ∈ range L, shiftLoss F (j : ℤ) := by
  classical
  have hsub : invalidStarts F L ⊆
      (range L).biUnion (fun j => F.filter fun s => s+(j:ℤ) ∉ F) := by
    intro s hs
    obtain ⟨hsF, hbad⟩ := mem_filter.mp hs
    have hex : ∃ x ∈ block L s, x ∉ F := by
      by_contra hn
      apply hbad
      intro x hx
      by_contra hxf
      exact hn ⟨x,hx,hxf⟩
    obtain ⟨x, hx, hxF⟩ := hex
    rw [mem_block] at hx
    let j := (x-s).toNat
    have hj : j < L := by omega
    have he : s+(j:ℤ) = x := by omega
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨hsF, he ▸ hxF⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

/-- Along a Følner sequence, only a vanishing fraction of starts lose a point of a fixed block. -/
lemma RichSequence.invalid_tendsto {h F M} (hr : RichSequence h F M) (L : ℕ) :
    Tendsto (fun n => ((invalidStarts (F n) L).card : ℝ) / (F n).card) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ j ∈ range L, (shiftLoss (F n) (j:ℤ) : ℝ) / (F n).card)
      atTop (𝓝 (∑ _j ∈ range L, (0:ℝ))) :=
    tendsto_finsetSum _ (fun j _ => hr.boundary (j:ℤ))
  simp at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum ?_ ?_
  · intro n
    positivity
  · intro n
    change ((invalidStarts (F n) L).card : ℝ) / (F n).card ≤ ∑ j ∈ range L, (shiftLoss (F n) (j:ℤ) : ℝ)/(F n).card
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_invalidStarts_le (F n) L) (by positivity)

/-- Test-good starts before imposing the containment of their forward block. -/
def goodWindowStarts (F : Finset ℤ) (v : ℕ → ℤ → ℝ) (a : ℕ → ℝ) (r L : ℕ) : Finset ℤ :=
  F.filter fun t => ∀ j < r, |avg (block L t) (v j) - a j| ≤ 1 / (r+1 : ℝ)

/-- Test-good starts whose full block is contained in the current Følner set. -/
def validGoodStarts (F : Finset ℤ) (v : ℕ → ℤ → ℝ) (a : ℕ → ℝ) (r L : ℕ) : Finset ℤ :=
  (goodWindowStarts F v a r L).filter fun t => block L t ⊆ F

lemma good_card_le_valid_add_invalid (F : Finset ℤ) (v : ℕ → ℤ → ℝ) (a : ℕ → ℝ) (r L : ℕ) :
    (goodWindowStarts F v a r L).card ≤ (validGoodStarts F v a r L).card + (invalidStarts F L).card := by
  classical
  have hsub : goodWindowStarts F v a r L ⊆ validGoodStarts F v a r L ∪ invalidStarts F L := by
    intro t ht
    rw [mem_union]
    by_cases h : block L t ⊆ F
    · exact Or.inl (mem_filter.mpr ⟨ht,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨(mem_filter.mp ht).1,h⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

lemma avg_packed_close {K : Finset ℤ} {L : ℕ} (hL : 0 < L) (hK : K.Nonempty)
    (hd : (↑K : Set ℤ).PairwiseDisjoint (block L)) (v : ℤ → ℝ) (a e : ℝ)
    (ha : ∀ s ∈ K, |avg (block L s) v - a| ≤ e) :
    |avg (K.biUnion (block L)) v - a| ≤ e := by
  classical
  let G := K.biUnion (block L)
  have hLp : (0:ℝ) < L := by exact_mod_cast hL
  have hGp : (0:ℝ) < G.card := by
    rw [card_packed_blocks hd]
    positivity [card_pos.mpr hK]
  have hsum : ∑ x ∈ G, v x = ∑ s ∈ K, ∑ x ∈ block L s, v x := sum_biUnion hd
  have hb (s : ℤ) (hs : s ∈ K) :
      (a-e)*(L:ℝ) ≤ ∑ x ∈ block L s, v x ∧ ∑ x ∈ block L s, v x ≤ (a+e)*(L:ℝ) := by
    have h := abs_le.mp (ha s hs)
    simp [avg, card_block] at h
    constructor
    · apply (le_div_iff₀ hLp).mp
      linarith [h.1]
    · apply (div_le_iff₀ hLp).mp
      linarith [h.2]
  have hlo : (a-e)*(G.card:ℝ) ≤ ∑ x ∈ G, v x := by
    rw [card_packed_blocks hd, Nat.cast_mul, hsum]
    calc
      _ = ∑ s ∈ K, (a-e)*(L:ℝ) := by simp; ring
      _ ≤ _ := sum_le_sum fun s hs => (hb s hs).1
  have hhi : ∑ x ∈ G, v x ≤ (a+e)*(G.card:ℝ) := by
    rw [card_packed_blocks hd, Nat.cast_mul, hsum]
    calc
      _ ≤ ∑ s ∈ K, (a+e)*(L:ℝ) := sum_le_sum fun s hs => (hb s hs).2
      _ = _ := by simp; ring
  rw [avg, abs_le]
  constructor
  · have := (le_div_iff₀ hGp).mpr hlo
    linarith
  · have := (div_le_iff₀ hGp).mpr hhi
    linarith

lemma RichSequence.validGood_large {h F M} (hr : RichSequence h F M)
    {v : ℕ → ℤ → ℝ} {a : ℕ → ℝ} {r L : ℕ} {c : ℝ} (hc : 0 < c)
    (hgood : ∀ᶠ n in atTop, c * (F n).card ≤ (goodWindowStarts (F n) v a r L).card) :
    ∀ᶠ n in atTop, (c/2) * (F n).card ≤ (validGoodStarts (F n) v a r L).card := by
  have hsmall : ∀ᶠ n in atTop,
      ((invalidStarts (F n) L).card:ℝ)/(F n).card < c/2 :=
    (hr.invalid_tendsto L).eventually (gt_mem_nhds (half_pos hc))
  filter_upwards [hgood,hsmall] with n hn hs
  have hFp : (0:ℝ) < (F n).card := by exact_mod_cast card_pos.mpr (hr.nonempty n)
  have hb := (div_lt_iff₀ hFp).mp hs
  have hcard : ((goodWindowStarts (F n) v a r L).card:ℝ) ≤
      (validGoodStarts (F n) v a r L).card + (invalidStarts (F n) L).card := by
    exact_mod_cast good_card_le_valid_add_invalid (F n) v a r L
  linarith

/-- The nonquantitative local-good-window consequence of the ergodic decomposition.
The selection theorem below does not assume any prefix-rich Følner conclusion. -/
def LocalGoodWindows (F : ℕ → Finset ℤ) (v : ℕ → ℤ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ r : ℕ, ∃ L ≥ r+1, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, c * (F n).card ≤ (goodWindowStarts (F n) v a r L).card

/-- A quantitative packed stage: enough points, small boundary, and convergence for the first r tests. -/
structure PackedStage (h : ℕ → ℕ) (F : ℕ → Finset ℤ) (M : ℕ → ℕ)
    (v : ℕ → ℤ → ℝ) (a : ℕ → ℝ) (r n : ℕ) (G : Finset ℤ) : Prop where
  contained : G ⊆ F n
  nonempty : G.Nonempty
  count : (r+1) * h (M n) ≤ G.card
  smallBoundary : ∀ t : ℤ, shiftLoss G t * (r+1) ≤ G.card * t.natAbs
  close : ∀ j < r, |avg G (v j) - a j| ≤ 1/(r+1:ℝ)

lemma eventually_packedStage {h F M} (hr : RichSequence h F M) (hh : ∀ n, 0 < h n)
    {v : ℕ → ℤ → ℝ} {a : ℕ → ℝ} (hloc : LocalGoodWindows F v a) (r : ℕ) :
    ∀ᶠ n in atTop, ∃ G, PackedStage h F M v a r n G := by
  classical
  obtain ⟨L,hL,c,hc,hgood⟩ := hloc r
  obtain ⟨K,hK⟩ := exists_nat_gt ((r+1:ℝ)/(c/2))
  have hhalf : 0 < c/2 := half_pos hc
  have hKm : (r+1:ℝ) ≤ (c/2)*K := by
    have := (div_lt_iff₀ hhalf).mp hK
    linarith
  filter_upwards [hr.validGood_large hc hgood,hr.rate K] with n hV hF
  let S := validGoodStarts (F n) v a r L
  have hV' : (r+1) * h (M n) ≤ S.card := by
    have hF' : (K:ℝ) * h (M n) ≤ (F n).card := by exact_mod_cast hF
    have hbound : (r+1:ℝ) * h (M n) ≤ (S.card:ℝ) := calc
      _ ≤ ((c/2)*K) * h (M n) := mul_le_mul_of_nonneg_right hKm (by positivity)
      _ = (c/2)*((K:ℝ) * h (M n)) := by ring
      _ ≤ (c/2)*(F n).card := mul_le_mul_of_nonneg_left hF' hhalf.le
      _ ≤ _ := hV
    exact_mod_cast hbound
  have hposL : 0 < L := by omega
  obtain ⟨P,hPS,hd,hcov⟩ := pack_blocks L hposL S
  let G := P.biUnion (block L)
  have hcount : (r+1) * h (M n) ≤ G.card := hV'.trans (card_le_card hcov)
  have hGpos : 0 < G.card := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos r) (hh _)) hcount
  have hPe : P.Nonempty := by
    by_contra hn
    have hz : P = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp [G,hz] at hGpos
  refine ⟨G, ?_,card_pos.mp hGpos,hcount,?_,?_⟩
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hPS hs)).2 hxs
  · intro t
    calc
      _ ≤ shiftLoss G t * L := Nat.mul_le_mul_left _ hL
      _ ≤ _ := packed_shiftLoss_mul t hd
  · intro j hj
    apply avg_packed_close hposL hPe hd
    intro s hs
    exact (mem_filter.mp (mem_filter.mp (hPS hs)).1).2 j hj

/-- Prefix-rich generic selection: quantitative extraction and all rate/boundary estimates.
The local-input hypothesis contains only fixed-length block averages at positive frequency. -/
theorem select_generic_tests {h F M} (hr : RichSequence h F M) (hh : ∀ n, 0 < h n)
    {v : ℕ → ℤ → ℝ} {a : ℕ → ℝ} (hloc : LocalGoodWindows F v a) :
    ∃ (σ : ℕ → ℕ) (G : ℕ → Finset ℤ), StrictMono σ ∧
      (∀ n, G n ⊆ F (σ n)) ∧ RichSequence h G (M ∘ σ) ∧
      ∀ j, Tendsto (fun n => avg (G n) (v j)) atTop (𝓝 (a j)) := by
  classical
  obtain ⟨σ,hσ,hstage⟩ := extraction_forall_of_eventually
    (fun r => eventually_packedStage hr hh hloc r)
  choose G hG using hstage
  refine ⟨σ,G,hσ,fun n => (hG n).contained,?_,?_⟩
  · refine ⟨hr.endpoint_mono.comp hσ,fun n => (hG n).nonempty,
      fun n => (hG n).contained.trans (hr.subset_prefix (σ n)),?_,?_⟩
    · intro t
      have hb (n : ℕ) : ((shiftLoss (G n) t : ℝ)/(G n).card) ≤
          (t.natAbs:ℝ)/(n+1:ℝ) := by
        have hn : (0:ℝ)<(G n).card := by exact_mod_cast card_pos.mpr (hG n).nonempty
        have hn1 : (0:ℝ)<(n+1:ℝ) := by positivity
        apply (div_le_div_iff₀ hn hn1).mpr
        have hcnt := (hG n).smallBoundary t
        rw [Nat.mul_comm (G n).card t.natAbs] at hcnt
        exact_mod_cast hcnt
      have hlim0 : Tendsto (fun n : ℕ => (1:ℝ)/(n+1:ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim : Tendsto (fun n : ℕ => (t.natAbs:ℝ)/(n+1:ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hlim0.const_mul (t.natAbs:ℝ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n => by positivity) hb
    · intro L
      filter_upwards [eventually_ge_atTop L] with n hn
      exact (Nat.mul_le_mul_right _ (by omega : L ≤ n+1)).trans (hG n).count
  · intro j
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hlim0 : Tendsto (fun n : ℕ => (1:ℝ)/(n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop j, hlim0.eventually (gt_mem_nhds hε)] with n hn hsmall
    rw [Real.dist_eq]
    exact lt_of_le_of_lt ((hG n).close j hn) hsmall

/-- Translation of a finite integer set. -/
def shiftImage (F : Finset ℤ) (t : ℤ) : Finset ℤ := F.image fun x => x+t

lemma mem_shiftImage {F : Finset ℤ} {t x : ℤ} : x ∈ shiftImage F t ↔ x-t ∈ F := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    have he' : x-t=y := by omega
    rwa [he']
  · intro hx
    exact mem_image.mpr ⟨x-t,hx,by omega⟩

lemma sdiff_shiftImage (F : Finset ℤ) (t : ℤ) : F \ shiftImage F t =
    F.filter (fun x => x+(-t) ∉ F) := by
  ext x
  simp [mem_shiftImage,sub_eq_add_neg]

lemma shiftImage_sdiff (F : Finset ℤ) (t : ℤ) : shiftImage F t \ F =
    (F.filter fun x => x+t ∉ F).image (fun x => x+t) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxS,hxF⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hxS
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by rwa [he]⟩,he⟩
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    obtain ⟨hyF,hyN⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨y,hyF,he⟩,by rwa [← he]⟩

open scoped symmDiff in
lemma card_symmDiff_shiftImage (F : Finset ℤ) (t : ℤ) :
    (F ∆ shiftImage F t).card = shiftLoss F (-t) + shiftLoss F t := by
  rw [Finset.symmDiff_def,card_union_of_disjoint]
  · rw [sdiff_shiftImage,shiftImage_sdiff,card_image_of_injective]
    · rfl
    · intro a b h
      exact add_right_cancel h
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1

open scoped symmDiff in
theorem RichSequence.folner_symmDiff {h F M} (hr : RichSequence h F M) (t : ℤ) :
    Tendsto (fun n => (((F n) ∆ shiftImage (F n) t).card : ℝ)/(F n).card) atTop (𝓝 0) := by
  have ht := (hr.boundary (-t)).add (hr.boundary t)
  simp at ht
  refine ht.congr' ?_
  filter_upwards [] with n
  simp [card_symmDiff_shiftImage,Nat.cast_add,add_div]

/-- The equivalent intersection formulation of the usual Følner condition. -/
theorem RichSequence.folner_inter {h F M} (hr : RichSequence h F M) (t : ℤ) :
    Tendsto (fun n => (((F n) ∩ shiftImage (F n) t).card : ℝ)/(F n).card) atTop (𝓝 1) := by
  have hconst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := hconst.sub (hr.boundary (-t))
  simp only [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [] with n
  have hcard := card_sdiff_add_card_inter (F n) (shiftImage (F n) t)
  rw [sdiff_shiftImage] at hcard
  have h' : (shiftLoss (F n) (-t):ℝ) + (((F n) ∩ shiftImage (F n) t).card:ℝ) = (F n).card := by
    exact_mod_cast hcard
  have hp : (0:ℝ) < (F n).card := by exact_mod_cast card_pos.mpr (hr.nonempty n)
  field_simp [hp.ne']
  linarith

#print axioms RichSequence.folner_symmDiff
#print axioms RichSequence.folner_inter
#print axioms pack_blocks
#print axioms shiftLoss_block
#print axioms packed_shiftLoss_mul
#print axioms RichSequence.invalid_tendsto
#print axioms avg_packed_close
#print axioms eventually_packedStage
#print axioms select_generic_tests

end
end MoreiraVersteegenGrowth
