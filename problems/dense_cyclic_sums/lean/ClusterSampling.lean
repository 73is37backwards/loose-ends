module

public import problems.dense_cyclic_sums.lean.BirkhoffSampling
public import problems.dense_cyclic_sums.lean.FiniteProbability
public import problems.dense_cyclic_sums.lean.RoundingPartition

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset FinLaw
open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

abbrev ClusterPermutation (G : Type*) := Equiv.Perm (G ⊕ G)
abbrev ClusterOutcome (G : Type*) := G → ClusterPermutation G

/-- The nonzero heavy matrix has all its mass within clusters. -/
def clusterMatrix (p : G → G → ℝ) (cls : G → G) (c y z : G) : ℝ :=
  if cls y = c then p y z else 0

def chosenPair (p : G → G → ℝ) (cls : G → G) (ω : ClusterOutcome G) (y z : G) : Prop :=
  sampledEdge p (ω (cls y)) y z

noncomputable instance chosenPairDecidable (p : G → G → ℝ) (cls : G → G)
    (ω : ClusterOutcome G) (y z : G) : Decidable (chosenPair p cls ω y z) := Classical.propDecidable _

def pairIndicator (p : G → G → ℝ) (cls : G → G) (ω : ClusterOutcome G) (y z : G) : ℝ :=
  if chosenPair p cls ω y z then 1 else 0

def freeY (p : G → G → ℝ) (cls : G → G) (ω : ClusterOutcome G) (y : G) : ℝ :=
  1 - ∑ z, pairIndicator p cls ω y z

def freeZ (p : G → G → ℝ) (cls : G → G) (ω : ClusterOutcome G) (z : G) : ℝ :=
  1 - ∑ y, pairIndicator p cls ω y z

def survivalY (p : G → G → ℝ) (y : G) : ℝ := 1 - ∑ z, p y z

def survivalZ (p : G → G → ℝ) (z : G) : ℝ := 1 - ∑ y, p y z

/-- Each cluster law samples a partial matching with exact heavy edge marginals. -/
structure ClusterLaw (p : G → G → ℝ) (cls : G → G) where
  localLaw : G → FinLaw (ClusterPermutation G)
  marginal : ∀ c y z, (localLaw c).expect
      (fun σ => if sampledEdge (clusterMatrix p cls c) σ y z then 1 else 0) = clusterMatrix p cls c y z

omit [Fintype G] in
lemma clusterMatrix_nonneg {p : G → G → ℝ} (hp : ∀ y z, 0 ≤ p y z) (cls : G → G) (c y z : G) :
    0 ≤ clusterMatrix p cls c y z := by
  unfold clusterMatrix
  split <;> simp [hp]

omit [Fintype G] in
lemma clusterMatrix_le {p : G → G → ℝ} (hp : ∀ y z, 0 ≤ p y z) (cls : G → G) (c y z : G) :
    clusterMatrix p cls c y z ≤ p y z := by
  unfold clusterMatrix
  split <;> simp [hp]

theorem exists_clusterLaw (p : G → G → ℝ) (cls : G → G)
    (hp : ∀ y z, 0 ≤ p y z) (hr : ∀ y, ∑ z, p y z ≤ 1) (hc : ∀ z, ∑ y, p y z ≤ 1) :
    Nonempty (ClusterLaw p cls) := by
  classical
  have h (c : G) := bipartite_sampling (clusterMatrix p cls c)
    (clusterMatrix_nonneg hp cls c)
    (fun y => (sum_le_sum (fun z _ => clusterMatrix_le hp cls c y z)).trans (hr y))
    (fun z => (sum_le_sum (fun y _ => clusterMatrix_le hp cls c y z)).trans (hc z))
  choose q hq hq1 hqm using h
  exact ⟨⟨fun c => ⟨q c, hq c, hq1 c⟩, hqm⟩⟩

omit [Fintype G] [DecidableEq G] in
lemma chosenPair_pos {p : G → G → ℝ} {cls : G → G} {ω : ClusterOutcome G} {y z : G}
    (h : chosenPair p cls ω y z) : 0 < p y z := h.1

omit [Fintype G] [DecidableEq G] in
lemma chosenPair_left_unique {p : G → G → ℝ} {cls : G → G} {ω : ClusterOutcome G}
    {y z z' : G} (h : chosenPair p cls ω y z) (h' : chosenPair p cls ω y z') : z=z' :=
  sampledEdge_left_unique h h'

omit [Fintype G] [DecidableEq G] in
lemma chosenPair_right_unique {p : G → G → ℝ} {cls : G → G} {ω : ClusterOutcome G}
    (hs : ∀ y z, 0 < p y z → cls y = cls z) {y y' z : G}
    (h : chosenPair p cls ω y z) (h' : chosenPair p cls ω y' z) : y=y' := by
  have hc : cls y = cls y' := (hs _ _ h.1).trans (hs _ _ h'.1).symm
  apply sampledEdge_right_unique (σ := ω (cls y)) h
  unfold chosenPair at h'
  rwa [hc]

omit [Fintype G] [DecidableEq G] in
lemma pairIndicator_nonneg (p : G → G → ℝ) (cls : G → G) (ω : ClusterOutcome G) (y z : G) :
    0 ≤ pairIndicator p cls ω y z := by unfold pairIndicator; split <;> norm_num

omit [Fintype G] [DecidableEq G] in
lemma pairIndicator_le_one (p : G → G → ℝ) (cls : G → G) (ω : ClusterOutcome G) (y z : G) :
    pairIndicator p cls ω y z ≤ 1 := by unfold pairIndicator; split <;> norm_num

lemma pairIndicator_expect {p : G → G → ℝ} {cls : G → G} (L : ClusterLaw p cls) (y z : G) :
    (productLaw L.localLaw).expect (fun ω => pairIndicator p cls ω y z) = p y z := by
  let f : ClusterPermutation G → ℝ := fun σ => if sampledEdge (clusterMatrix p cls (cls y)) σ y z then 1 else 0
  have hfun : (fun ω : ClusterOutcome G => pairIndicator p cls ω y z) = fun ω => f (ω (cls y)) := by
    funext ω
    by_cases h : 0 < p y z ∧ (ω (cls y)) (.inl y) = .inr z <;>
      simp [pairIndicator, chosenPair, f, sampledEdge, clusterMatrix, h]
  rw [hfun, expect_coordinate]
  have he := L.marginal (cls y) y z
  simpa [f, clusterMatrix] using he

lemma freeY_cases (p : G → G → ℝ) (cls : G → G) (ω : ClusterOutcome G) (y : G) :
    freeY p cls ω y = 0 ∨ freeY p cls ω y = 1 := by
  classical
  by_cases h : ∃ z, chosenPair p cls ω y z
  · obtain ⟨z,hz⟩ := h
    left
    have hs : ∑ a, pairIndicator p cls ω y a = 1 := by
      calc
        _ = ∑ a : G, if a=z then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro a _
          by_cases ha : a=z
          · subst a; simp [pairIndicator, hz]
          · have hn : ¬chosenPair p cls ω y a := fun h' => ha (chosenPair_left_unique h' hz)
            simp [pairIndicator, hn, ha]
        _ = _ := by simp
    simp [freeY, hs]
  · right
    simp [freeY, pairIndicator, not_exists.mp h]

lemma freeZ_cases (p : G → G → ℝ) (cls : G → G) (ω : ClusterOutcome G)
    (hs : ∀ y z, 0 < p y z → cls y = cls z) (z : G) :
    freeZ p cls ω z = 0 ∨ freeZ p cls ω z = 1 := by
  classical
  by_cases h : ∃ y, chosenPair p cls ω y z
  · obtain ⟨y,hy⟩ := h
    left
    have ht : ∑ a, pairIndicator p cls ω a z = 1 := by
      calc
        _ = ∑ a : G, if a=y then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro a _
          by_cases ha : a=y
          · subst a; simp [pairIndicator, hy]
          · have hn : ¬chosenPair p cls ω a z := fun h' => ha (chosenPair_right_unique hs h' hy)
            simp [pairIndicator, hn, ha]
        _ = _ := by simp
    simp [freeZ, ht]
  · right
    simp [freeZ, pairIndicator, not_exists.mp h]

lemma freeY_expect {p : G → G → ℝ} {cls : G → G} (L : ClusterLaw p cls) (y : G) :
    (productLaw L.localLaw).expect (fun ω => freeY p cls ω y) = survivalY p y := by
  simp only [freeY, survivalY, expect_sub, FinLaw.expect_const, expect_sum, pairIndicator_expect]

lemma freeZ_expect {p : G → G → ℝ} {cls : G → G} (L : ClusterLaw p cls) (z : G) :
    (productLaw L.localLaw).expect (fun ω => freeZ p cls ω z) = survivalZ p z := by
  simp only [freeZ, survivalZ, expect_sub, FinLaw.expect_const, expect_sum, pairIndicator_expect]

omit [DecidableEq G] in
lemma freeY_depends (p : G → G → ℝ) (cls : G → G) (y : G) :
    dependsOn ({cls y}:Finset G) (fun ω => freeY p cls ω y) := by
  intro ω ω' h
  have hh := h (cls y) (mem_singleton_self _)
  unfold freeY
  apply congrArg (fun r : ℝ => 1-r)
  apply sum_congr rfl
  intro z _
  by_cases h' : sampledEdge p (ω' (cls y)) y z <;> simp [pairIndicator, chosenPair, hh, h']

omit [DecidableEq G] in
lemma freeZ_depends (p : G → G → ℝ) (cls : G → G)
    (hs : ∀ y z, 0 < p y z → cls y = cls z) (z : G) :
    dependsOn ({cls z}:Finset G) (fun ω => freeZ p cls ω z) := by
  intro ω ω' h
  have hh := h (cls z) (mem_singleton_self _)
  unfold freeZ
  apply congrArg (fun r : ℝ => 1-r)
  apply sum_congr rfl
  intro y _
  by_cases hp : 0 < p y z
  · simp [pairIndicator, chosenPair, hs _ _ hp, hh]
  · simp [pairIndicator, chosenPair, sampledEdge, hp]

lemma chosenPair_freeY_zero {p : G → G → ℝ} {cls : G → G} {ω : ClusterOutcome G} {y z : G}
    (h : chosenPair p cls ω y z) : freeY p cls ω y = 0 := by
  have he := freeY_cases p cls ω y
  have hn : 1 ≤ ∑ a, pairIndicator p cls ω y a := by
    rw [← show pairIndicator p cls ω y z = 1 by simp [pairIndicator, h]]
    exact single_le_sum (f := fun a => pairIndicator p cls ω y a)
      (fun a _ => pairIndicator_nonneg p cls ω y a) (mem_univ z)
  rcases he with he | he
  · exact he
  · unfold freeY at he
    linarith

lemma chosenPair_freeZ_zero {p : G → G → ℝ} {cls : G → G} {ω : ClusterOutcome G}
    (hs : ∀ y z, 0 < p y z → cls y=cls z) {y z : G} (h : chosenPair p cls ω y z) : freeZ p cls ω z = 0 := by
  have he := freeZ_cases p cls ω hs z
  have hn : 1 ≤ ∑ a, pairIndicator p cls ω a z := by
    rw [← show pairIndicator p cls ω y z = 1 by simp [pairIndicator, h]]
    exact single_le_sum (f := fun a => pairIndicator p cls ω a z)
      (fun a _ => pairIndicator_nonneg p cls ω a z) (mem_univ y)
  rcases he with he | he
  · exact he
  · unfold freeZ at he
    linarith

end DenseCyclicSums
