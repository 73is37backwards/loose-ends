module
public import problems.dense_cyclic_sums.lean.ClusterSampling

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset FinLaw
open scoped BigOperators

variable {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C] [AddCommGroup G]

/-- Sampled pairs of a given label are indexed by their Y endpoint. -/
def heavySites (p : G → G → ℝ) (cls : G → G) (ω : ClusterOutcome G) (a : G) : Finset G :=
  univ.filter (fun y => chosenPair p cls ω y (a+y))

def heavyCount (p : G → G → ℝ) (cls : G → G) (a : G) (ω : ClusterOutcome G) : ℝ :=
  ((heavySites p cls ω a).card : ℝ)

def heavyClusterCount (p : G → G → ℝ) (cls : G → G) (a c : G) (ω : ClusterOutcome G) : ℝ :=
  ∑ y ∈ univ.filter (fun y => cls y=c), pairIndicator p cls ω y (a+y)

omit [Fintype C] [DecidableEq C] [DecidableEq G] in
lemma heavyCount_sum (p : G → G → ℝ) (cls : G → G) (a : G) (ω : ClusterOutcome G) :
    heavyCount p cls a ω = ∑ y, pairIndicator p cls ω y (a+y) := by
  simp [heavyCount,heavySites,pairIndicator]

omit [Fintype C] [DecidableEq C] in
lemma heavyCount_expect {p : G → G → ℝ} {cls : G → G} (L : ClusterLaw p cls) (a : G) :
    (productLaw L.localLaw).expect (heavyCount p cls a) = ∑ y, p y (a+y) := by
  simp only [show heavyCount p cls a = fun ω => ∑ y, pairIndicator p cls ω y (a+y) from
    funext (heavyCount_sum p cls a), expect_sum, pairIndicator_expect]

omit [Fintype C] [DecidableEq C] in
lemma heavyCount_cluster_sum (p : G → G → ℝ) (cls : G → G) (a : G) :
    heavyCount p cls a = fun ω => ∑ c, heavyClusterCount p cls a c ω := by
  funext ω
  rw [heavyCount_sum]
  simp only [heavyClusterCount,sum_filter]
  rw [sum_comm]
  simp

omit [Fintype C] [DecidableEq C] in
lemma heavyClusterCount_depends (p : G → G → ℝ) (cls : G → G) (a c : G) :
    dependsOn ({c}:Finset G) (heavyClusterCount p cls a c) := by
  intro ω ω' h
  have hc := h c (mem_singleton_self _)
  unfold heavyClusterCount
  apply sum_congr rfl
  intro y hy
  have hh := (mem_filter.mp hy).2
  simp only [pairIndicator,chosenPair,hh,hc]

omit [Fintype C] [DecidableEq C] in
lemma heavyClusterCount_bound (p : G → G → ℝ) (cls : G → G) (a c : G) (ω : ClusterOutcome G)
    (B : ℕ) (hB : ∀ c, (univ.filter (fun y => cls y=c)).card≤B) :
    0 ≤ heavyClusterCount p cls a c ω ∧ heavyClusterCount p cls a c ω ≤ B := by
  constructor
  · exact sum_nonneg fun y _ => pairIndicator_nonneg p cls ω y (a+y)
  · calc
      _ ≤ ∑ _y ∈ univ.filter (fun y => cls y=c), (1:ℝ) :=
        sum_le_sum fun y _ => pairIndicator_le_one p cls ω y (a+y)
      _ ≤ B := by simp; exact_mod_cast hB c

omit [Fintype C] [DecidableEq C] in
lemma heavyCount_variance {p : G → G → ℝ} {cls : G → G} (L : ClusterLaw p cls) (a : G)
    (B : ℕ) (hB : ∀ c, (univ.filter (fun y => cls y=c)).card≤B) :
    (productLaw L.localLaw).variance (heavyCount p cls a) ≤ (B:ℝ)*Fintype.card G := by
  let P := productLaw L.localLaw
  have hcov : ∀ c ∈ (univ:Finset G), ∀ d ∈ (univ:Finset G), c≠d →
      P.covariance (heavyClusterCount p cls a c) (heavyClusterCount p cls a d)=0 := by
    intro c _ d _ hcd
    exact covariance_of_disjoint L.localLaw (heavyClusterCount_depends p cls a c)
      (heavyClusterCount_depends p cls a d) (by simp [hcd])
  have hv := P.variance_sum_le_of_uncorrelated univ (heavyClusterCount p cls a) B hcov
    (fun c _ ω => (heavyClusterCount_bound p cls a c ω B hB).1)
    (fun c _ ω => (heavyClusterCount_bound p cls a c ω B hB).2)
  rw [← heavyCount_cluster_sum] at hv
  have hn : P.expect (heavyCount p cls a) ≤ (Fintype.card G:ℝ) := by
    calc
      _ ≤ P.expect (fun _ => (Fintype.card G:ℝ)) := P.expect_mono (fun ω => by
        unfold heavyCount
        exact_mod_cast card_le_univ (heavySites p cls ω a))
      _ = _ := P.expect_const _
  exact hv.trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))

omit [Fintype G] in
lemma heavy_pair_supported (I : DenseInstance G C) {w : Edge G C → ℝ} {H : Finset G}
    (hoff : ∀ e ∉ I.edges, w e=0) (hlabel : ∀ e, I.label e.1∉H → w e=0)
    {y z : G} (hp : 0 < pairMass w y z) : y∈I.Y ∧ z∈I.Z ∧ z-y∈H := by
  by_contra hn
  have hzero : pairMass w y z=0 := by
    unfold pairMass
    apply sum_eq_zero
    intro x _
    by_cases he : (x,y,z)∈I.edges
    · have h := (I.mem_edges _).mp he
      have hl : I.label x∉H := by
        intro hh
        exact hn ⟨h.2.1,h.2.2.1,by rw [← eq_sub_iff_add_eq.mpr h.2.2.2]; exact hh⟩
      exact hlabel (x,y,z) hl
    · exact hoff _ he
  linarith

omit [Fintype G] [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma heavy_pair_cluster {w : Edge G C → ℝ} {cls : G → G}
    (hcluster : ∀ y z, cls y≠cls z → ∀ x, w (x,y,z)=0) {y z : G}
    (hp : 0 < pairMass w y z) : cls y=cls z := by
  by_contra h
  have hzero : pairMass w y z=0 := sum_eq_zero (fun x _ => hcluster y z h x)
  linarith

omit [Fintype G] in
lemma heavy_label_pairMass (I : DenseInstance G C) {w : Edge G C → ℝ}
    (hoff : ∀ e∉I.edges, w e=0) (a y z : G) :
    pairMass (keepWeight w (fun e => I.label e.1∈({a}:Finset G))) y z =
      if z=a+y then pairMass w y z else 0 := by
  classical
  by_cases h : z=a+y
  · subst z
    simp only [ite_true]
    apply sum_congr rfl
    intro x _
    by_cases he : (x,y,a+y)∈I.edges
    · have hh := (I.mem_edges _).mp he
      have hl : I.label x=a := add_right_cancel hh.2.2.2
      simp [keepWeight,hl]
    · simp [keepWeight,hoff _ he]
  · simp only [h,ite_false]
    apply sum_eq_zero
    intro x _
    by_cases he : (x,y,z)∈I.edges
    · have hh := (I.mem_edges _).mp he
      have hl : I.label x≠a := fun ha => h (ha ▸ hh.2.2.2.symm)
      simp [keepWeight,hl]
    · simp [keepWeight,hoff _ he]

lemma heavyCount_expect_le (I : DenseInstance G C) {w : Edge G C → ℝ} {cls : G → G}
    (L : ClusterLaw (pairMass w) cls) (hn : ∀ e, 0≤w e) (hoff : ∀ e∉I.edges, w e=0)
    (hcap : ∀ x, loadX w x≤1) (a : G) :
    (productLaw L.localLaw).expect (heavyCount (pairMass w) cls a) ≤ I.multiplicity a := by
  have hs : mass (keepWeight w (fun e => I.label e.1∈({a}:Finset G))) =
      ∑ y : G, pairMass w y (a+y) := by
    rw [← pairMass_sum]
    simp only [heavy_label_pairMass I hoff]
    simp
  rw [heavyCount_expect,← hs]
  simpa using mass_label_cut I hn hoff hcap ({a}:Finset G)

lemma heavyCount_expect_sum (I : DenseInstance G C) {w : Edge G C → ℝ} {cls : G → G}
    (L : ClusterLaw (pairMass w) cls) (H : Finset G)
    (hoff : ∀ e∉I.edges, w e=0) (hlabel : ∀ e, I.label e.1∉H → w e=0) :
    ∑ a∈H, (productLaw L.localLaw).expect (heavyCount (pairMass w) cls a) = mass w := by
  classical
  simp only [heavyCount_expect]
  rw [sum_comm,← pairMass_sum]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ a : G, pairMass w y (a+y) := by
      apply sum_subset (subset_univ H)
      intro a _ ha
      unfold pairMass
      apply sum_eq_zero
      intro x _
      by_cases he : (x,y,a+y)∈I.edges
      · have hh := (I.mem_edges _).mp he
        have hl : I.label x=a := add_right_cancel hh.2.2.2
        exact hlabel (x,y,a+y) (by simpa [hl] using ha)
      · exact hoff _ he
    _ = _ := Equiv.sum_comp (Equiv.addRight y) (fun z => pairMass w y z)

lemma heavyCount_expected_overrun (I : DenseInstance G C) {w : Edge G C → ℝ} {cls : G → G}
    (L : ClusterLaw (pairMass w) cls) (hn : ∀ e, 0≤w e) (hoff : ∀ e∉I.edges, w e=0)
    (hcap : ∀ x, loadX w x≤1) (B : ℕ) (hB : ∀ c, (univ.filter (fun y => cls y=c)).card≤B)
    (a : G) :
    (productLaw L.localLaw).expect (fun ω => max (heavyCount (pairMass w) cls a ω - I.multiplicity a) 0)
      ≤ Real.sqrt ((B:ℝ)*Fintype.card G) :=
  ((productLaw L.localLaw).expect_overrun_le_sqrt _ _
    (heavyCount_expect_le I L hn hoff hcap a)).trans (Real.sqrt_le_sqrt (heavyCount_variance L a B hB))

end DenseCyclicSums
