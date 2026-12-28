module
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open Set
namespace HardyIFS

variable {E ι : Type*}

/-- One step of the finite iterated-function system. -/
def step (S : ι → E → E) (K : Set E) : Set E := ⋃ i, S i '' K

/-- The compact approximations generated from the root prism. -/
def level (S : ι → E → E) (P : Set E) : ℕ → Set E
  | 0 => P
  | n+1 => step S (level S P n)

/-- The set-theoretic attractor of the nested compact approximations. -/
def attractor (S : ι → E → E) (P : Set E) : Set E := ⋂ n, level S P n

theorem step_mono (S : ι → E → E) : Monotone (step S) := by
  intro A B h x hx
  simp only [step, mem_iUnion, mem_image] at hx ⊢
  obtain ⟨i, y, hy, rfl⟩ := hx
  exact ⟨i,y,h hy,rfl⟩

theorem step_subset_root (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) : step S P ⊆ P := by
  intro x hx
  simp only [step, mem_iUnion, mem_image] at hx
  obtain ⟨i,y,hy,rfl⟩ := hx
  exact hmap i hy

theorem level_succ_subset (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) (n : ℕ) : level S P (n+1) ⊆ level S P n := by
  induction n with
  | zero => exact step_subset_root S P hmap
  | succ n ih => exact step_mono S ih

theorem level_antitone (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) : Antitone (level S P) :=
  antitone_nat_of_succ_le (level_succ_subset S P hmap)

theorem step_nonempty [Nonempty ι] (S : ι → E → E) {K : Set E}
    (hK : K.Nonempty) : (step S K).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨y,hy⟩ := hK
  exact ⟨S i y, mem_iUnion.mpr ⟨i,mem_image_of_mem _ hy⟩⟩

theorem level_nonempty [Nonempty ι] (S : ι → E → E) (P : Set E)
    (hP : P.Nonempty) (n : ℕ) : (level S P n).Nonempty := by
  induction n with
  | zero => exact hP
  | succ n ih => exact step_nonempty S ih

theorem attractor_subset_root (S : ι → E → E) (P : Set E) : attractor S P ⊆ P :=
  iInter_subset (level S P) 0

section Topology
variable [TopologicalSpace E]

theorem step_compact [Finite ι] (S : ι → E → E) {K : Set E}
    (hS : ∀ i, Continuous (S i)) (hK : IsCompact K) : IsCompact (step S K) := by
  unfold step
  exact isCompact_iUnion (fun i => hK.image (hS i))

theorem level_compact [Finite ι] (S : ι → E → E) (P : Set E)
    (hS : ∀ i, Continuous (S i)) (hP : IsCompact P) (n : ℕ) : IsCompact (level S P n) := by
  induction n with
  | zero => exact hP
  | succ n ih => exact step_compact S hS ih


variable [T2Space E]

theorem attractor_compact [Finite ι] (S : ι → E → E) (P : Set E)
    (hS : ∀ i, Continuous (S i)) (hP : IsCompact P) : IsCompact (attractor S P) := by
  apply hP.of_isClosed_subset (isClosed_iInter fun n => (level_compact S P hS hP n).isClosed)
  exact attractor_subset_root S P

theorem attractor_nonempty [Finite ι] [Nonempty ι] (S : ι → E → E) (P : Set E)
    (hS : ∀ i, Continuous (S i)) (hP : IsCompact P) (hne : P.Nonempty)
    (hmap : ∀ i, MapsTo (S i) P P) : (attractor S P).Nonempty := by
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (level S P)
    (level_succ_subset S P hmap) (level_nonempty S P hne) hP
    (fun n => (level_compact S P hS hP n).isClosed)

end Topology

/-- The decreasing intersection is mapped into itself. -/
theorem step_attractor_subset (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) : step S (attractor S P) ⊆ attractor S P := by
  intro x hx
  rw [attractor, mem_iInter]
  intro n
  cases n with
  | zero => exact step_subset_root S P hmap (step_mono S (attractor_subset_root S P) hx)
  | succ n => exact step_mono S (iInter_subset (level S P) n) hx

/-- A finite family of labels cannot all eventually disappear from nested levels. -/
theorem finite_nested_labels [Fintype ι] (Q : ι → ℕ → Prop)
    (hmono : ∀ i a b, a ≤ b → Q i b → Q i a)
    (hne : ∀ n, ∃ i, Q i n) : ∃ i, ∀ n, Q i n := by
  classical
  by_contra h
  simp only [not_exists, not_forall] at h
  choose n hn using h
  let N := Finset.univ.sup n
  obtain ⟨i, hi⟩ := hne N
  exact hn i (hmono i (n i) N (Finset.le_sup (f := n) (Finset.mem_univ i)) hi)

/-- Injectivity yields equality rather than mere inclusion for the attractor. -/
theorem attractor_subset_step [Fintype ι] (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) (hinj : ∀ i, Function.Injective (S i)) :
    attractor S P ⊆ step S (attractor S P) := by
  intro x hx
  have hlevels : ∀ n, x ∈ level S P n := mem_iInter.mp hx
  have hlabels : ∀ n, ∃ i, x ∈ S i '' level S P n := by
    intro n
    have h : x ∈ step S (level S P n) := hlevels (n+1)
    exact mem_iUnion.mp h
  obtain ⟨i, hi⟩ := finite_nested_labels (fun i n => x ∈ S i '' level S P n)
    (fun i a b hab hi => image_mono (level_antitone S P hmap hab) hi) hlabels
  obtain ⟨y, hy0, heq⟩ := hi 0
  have hy : y ∈ attractor S P := by
    apply mem_iInter.mpr
    intro n
    obtain ⟨z,hz,hz'⟩ := hi n
    have hzy : z = y := hinj i (hz'.trans heq.symm)
    rwa [hzy] at hz
  exact mem_iUnion.mpr ⟨i, ⟨y,hy,heq⟩⟩

theorem attractor_invariant [Fintype ι] (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) (hinj : ∀ i, Function.Injective (S i)) :
    attractor S P = step S (attractor S P) :=
  Subset.antisymm (attractor_subset_step S P hmap hinj) (step_attractor_subset S P hmap)

/-- The prism indexed by a finite word, in outer-to-inner order. -/
def prism (S : ι → E → E) (P : Set E) : List ι → Set E
  | [] => P
  | i::w => S i '' prism S P w

theorem prism_mono (S : ι → E → E) {P Q : Set E} (hPQ : P ⊆ Q) (w : List ι) :
    prism S P w ⊆ prism S Q w := by
  induction w with
  | nil => exact hPQ
  | cons i w ih => exact image_mono ih

theorem prism_nonempty (S : ι → E → E) {P : Set E} (hP : P.Nonempty) (w : List ι) :
    (prism S P w).Nonempty := by
  induction w with
  | nil => exact hP
  | cons i w ih => exact ih.image _

theorem prism_attractor_subset (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) (w : List ι) :
    prism S (attractor S P) w ⊆ attractor S P := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih =>
    intro x hx
    have hx' : x ∈ S i '' attractor S P := image_mono ih hx
    exact step_attractor_subset S P hmap (mem_iUnion.mpr ⟨i,hx'⟩)

theorem every_prism_meets_attractor (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) (hne : (attractor S P).Nonempty) (w : List ι) :
    (prism S P w ∩ attractor S P).Nonempty := by
  obtain ⟨x,hx⟩ := prism_nonempty S hne w
  exact ⟨x, ⟨prism_mono S (attractor_subset_root S P) w hx,
    prism_attractor_subset S P hmap w hx⟩⟩

/-- The nested intersection constructs an invariant compact attractor and places
an attractor point inside each finite-word prism. -/
theorem finite_ifs_attractor [TopologicalSpace E] [T2Space E] [Fintype ι] [Nonempty ι]
    (S : ι → E → E) (P : Set E) (hS : ∀ i, Continuous (S i))
    (hinj : ∀ i, Function.Injective (S i)) (hP : IsCompact P) (hne : P.Nonempty)
    (hmap : ∀ i, MapsTo (S i) P P) :
    ∃ F : Set E, IsCompact F ∧ F.Nonempty ∧ F ⊆ P ∧ F = step S F ∧
      ∀ w : List ι, (prism S P w ∩ F).Nonempty := by
  have hF := attractor_nonempty S P hS hP hne hmap
  exact ⟨attractor S P, attractor_compact S P hS hP, hF, attractor_subset_root S P,
    attractor_invariant S P hmap hinj, every_prism_meets_attractor S P hmap hF⟩

/-- Each finite-word prism is contained in the root. -/
theorem prism_subset_root (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) (w : List ι) : prism S P w ⊆ P := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih =>
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact hmap i (ih hy)

/-- The levels consist exactly of the finite-word prisms of the specified length. -/
theorem mem_level_iff (S : ι → E → E) (P : Set E) (n : ℕ) (x : E) :
    x ∈ level S P n ↔ ∃ w : List ι, w.length = n ∧ x ∈ prism S P w := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro hx
      exact ⟨[], rfl, hx⟩
    · rintro ⟨w, hw, hx⟩
      rw [List.length_eq_zero_iff.mp hw] at hx
      exact hx
  | succ n ih =>
    constructor
    · intro hx
      change x ∈ step S (level S P n) at hx
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
      obtain ⟨w, hw, hyw⟩ := (ih y).mp hy
      exact ⟨i::w, by simp [hw], mem_image_of_mem _ hyw⟩
    · rintro ⟨w, hw, hx⟩
      cases w with
      | nil => simp at hw
      | cons i w =>
        obtain ⟨y,hy,rfl⟩ := hx
        have hw' : w.length = n := by simpa using hw
        have hyl : y ∈ level S P n := (ih y).mpr ⟨w,hw',hy⟩
        exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ hyl⟩

/-- Strong separation at the first level gives disjoint unequal words of equal length. -/
theorem prism_disjoint_same_length (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) (hinj : ∀ i, Function.Injective (S i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i '' P) (S j '' P))
    (w v : List ι) (hlen : w.length = v.length) (hne : w ≠ v) :
    Disjoint (prism S P w) (prism S P v) := by
  induction w generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    exact (hne hv.symm).elim
  | cons i w ih =>
    cases v with
    | nil => simp at hlen
    | cons j v =>
      by_cases hij : i = j
      · subst j
        have hlen' : w.length = v.length := by simpa using hlen
        have hne' : w ≠ v := fun h => hne (by rw [h])
        have hd := ih v hlen' hne'
        apply Set.disjoint_left.mpr
        intro x hx hx'
        obtain ⟨y,hy,hyx⟩ := hx
        obtain ⟨z,hz,hzx⟩ := hx'
        have hyz : y = z := hinj i (hyx.trans hzx.symm)
        exact Set.disjoint_left.mp hd hy (hyz.symm ▸ hz)
      · exact (hdisj i j hij).mono (image_mono (prism_subset_root S P hmap w))
          (image_mono (prism_subset_root S P hmap v))

/-- Every attractor point has exactly one prism at every finite level. -/
theorem unique_prism_at_level (S : ι → E → E) (P : Set E)
    (hmap : ∀ i, MapsTo (S i) P P) (hinj : ∀ i, Function.Injective (S i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i '' P) (S j '' P))
    (x : E) (hx : x ∈ attractor S P) (n : ℕ) :
    ∃! w : List ι, w.length = n ∧ x ∈ prism S P w := by
  have hlevel : x ∈ level S P n := mem_iInter.mp hx n
  obtain ⟨w, hw, hxw⟩ := (mem_level_iff S P n x).mp hlevel
  refine ⟨w, ⟨hw,hxw⟩, ?_⟩
  rintro v ⟨hv,hxv⟩
  by_contra hne
  have hd := prism_disjoint_same_length S P hmap hinj hdisj v w (hv.trans hw.symm) hne
  exact Set.disjoint_left.mp hd hxv hxw

/-- The composition corresponding to a word. -/
def wordMap (S : ι → E → E) : List ι → E → E
  | [], x => x
  | i::w, x => S i (wordMap S w x)

theorem prism_eq_image (S : ι → E → E) (P : Set E) (w : List ι) :
    prism S P w = wordMap S w '' P := by
  induction w with
  | nil => simp [prism, wordMap, image_id']
  | cons i w ih =>
    change S i '' prism S P w = _
    rw [ih, image_image]
    rfl

section Metric
variable [MetricSpace E]

theorem wordMap_similarity (S : ι → E → E) (a : ℝ)
    (hs : ∀ i x y, dist (S i x) (S i y) = a * dist x y)
    (w : List ι) (x y : E) :
    dist (wordMap S w x) (wordMap S w y) = a^w.length * dist x y := by
  induction w with
  | nil => simp [wordMap]
  | cons i w ih => simp [wordMap, hs, ih, pow_succ, mul_comm, mul_left_comm]

/-- The distance bound within each word prism decays by the common ratio per level. -/
theorem prism_distance_bound (S : ι → E → E) (P : Set E) (a D : ℝ) (ha : 0 ≤ a)
    (hs : ∀ i x y, dist (S i x) (S i y) = a * dist x y)
    (hD : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ D) (w : List ι)
    (x y : E) (hx : x ∈ prism S P w) (hy : y ∈ prism S P w) :
    dist x y ≤ a^w.length * D := by
  rw [prism_eq_image] at hx hy
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rw [wordMap_similarity S a hs]
  exact mul_le_mul_of_nonneg_left (hD u hu v hv) (pow_nonneg ha _)

/-- Positive-ratio similarities are continuous and injective. -/
theorem similarity_continuous_injective (S : ι → E → E) (a : ℝ) (ha : 0 < a)
    (hs : ∀ i x y, dist (S i x) (S i y) = a * dist x y) :
    (∀ i, Continuous (S i)) ∧ ∀ i, Function.Injective (S i) := by
  constructor
  · intro i
    let L : NNReal := ⟨a,le_of_lt ha⟩
    have hl : LipschitzWith L (S i) := LipschitzWith.of_dist_le_mul fun x y => (hs i x y).le
    exact hl.continuous
  · intro i x y h
    have hzero : a * dist x y = 0 := by rw [← hs i x y, h, dist_self]
    exact dist_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (ne_of_gt ha))

/-- Specialization of the finite attractor theorem to common-ratio similarities. -/
theorem finite_similarity_attractor [Fintype ι] [Nonempty ι]
    (S : ι → E → E) (P : Set E) (a : ℝ) (ha : 0 < a)
    (hs : ∀ i x y, dist (S i x) (S i y) = a * dist x y)
    (hP : IsCompact P) (hne : P.Nonempty) (hmap : ∀ i, MapsTo (S i) P P) :
    ∃ F : Set E, IsCompact F ∧ F.Nonempty ∧ F ⊆ P ∧ F = step S F ∧
      ∀ w : List ι, (prism S P w ∩ F).Nonempty := by
  obtain ⟨hcont,hinj⟩ := similarity_continuous_injective S a ha hs
  exact finite_ifs_attractor S P hcont hinj hP hne hmap

end Metric

end HardyIFS

#print axioms HardyIFS.attractor_nonempty
#print axioms HardyIFS.attractor_invariant
#print axioms HardyIFS.every_prism_meets_attractor
#print axioms HardyIFS.finite_ifs_attractor

#print axioms HardyIFS.prism_subset_root
#print axioms HardyIFS.mem_level_iff
#print axioms HardyIFS.prism_disjoint_same_length
#print axioms HardyIFS.unique_prism_at_level
#print axioms HardyIFS.wordMap_similarity
#print axioms HardyIFS.prism_distance_bound
#print axioms HardyIFS.finite_similarity_attractor

end AvkhadievHardyProblem8
