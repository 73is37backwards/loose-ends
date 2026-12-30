module
public import Mathlib.Topology.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open Set Finset

namespace MoreiraVersteegenGrowth

/-- Arbitrarily large growth ratios at arbitrarily late positive endpoints. -/
def PrefixRich (h : ℕ → ℕ) (B : Set ℕ) : Prop :=
  ∀ r L : ℕ, ∃ M ≥ L, ∃ S : Finset ℕ,
    S ⊆ Finset.Icc 1 M ∧ (↑S : Set ℕ) ⊆ B ∧ r * max 1 (h M) ≤ S.card

theorem prefixRich_avoid (h : ℕ → ℕ) (B : Set ℕ) (hr : PrefixRich h B)
    (F : Finset ℕ) (r L : ℕ) :
    ∃ M ≥ L, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 M ∧ (↑S : Set ℕ) ⊆ B ∧
      Disjoint S F ∧ r * max 1 (h M) ≤ S.card := by
  obtain ⟨M, hML, S, hSI, hSB, hcard⟩ := hr (r + F.card) L
  refine ⟨M, hML, S \ F, Finset.sdiff_subset.trans hSI, ?_, ?_, ?_⟩
  · intro x hx
    exact hSB (Finset.mem_sdiff.mp hx).1
  · exact Finset.sdiff_disjoint
  · have hfac : 1 ≤ max 1 (h M) := le_max_left _ _
    have hF : F.card ≤ F.card * max 1 (h M) := by
      simpa using Nat.mul_le_mul_left F.card hfac
    rw [Nat.add_mul] at hcard
    have hc := Finset.card_le_card_sdiff_add_card (s := S) (t := F)
    omega

/-- The enriched cube hypothesis, using zero-digit subsets of the Boolean cube as vertices. -/
def RichCube {X : Type*} [TopologicalSpace X] {k : ℕ} (h : ℕ → ℕ)
    (T : ℕ → X → X) (y : Finset (Fin k) → X) : Prop :=
  ∀ (i : Fin k) (U : Finset (Fin k) → Set X),
    (∀ Z, i ∈ Z → IsOpen (U Z) ∧ y (Z.erase i) ∈ U Z) →
    PrefixRich h {b | ∀ Z, i ∈ Z → T b (y Z) ∈ U Z}

/-- All sums over the specified finite sets of choices at the zero coordinates. -/
def ChoiceSums {k : ℕ} (B : Fin k → Finset ℕ) (Z : Finset (Fin k)) : Set ℕ :=
  {n | ∃ b : Fin k → ℕ, (∀ j ∈ Z, b j ∈ B j) ∧ n = ∑ j ∈ Z, b j}

theorem finite_choiceSums {k : ℕ} (B : Fin k → Finset ℕ) (Z : Finset (Fin k)) :
    (ChoiceSums B Z).Finite := by
  classical
  refine (Set.finite_le_nat (∑ j ∈ Z, ∑ x ∈ B j, x)).subset ?_
  rintro n ⟨b, hb, rfl⟩
  exact Finset.sum_le_sum fun j hj =>
    Finset.single_le_sum (fun x hx => Nat.zero_le x) (hb j hj)

/-- Every cube vertex with a finite choice at each zero digit returns to the target. -/
def Acceptable {X : Type*} {k : ℕ} (T : ℕ → X → X) (y : Finset (Fin k) → X)
    (E : Set X) (B : Fin k → Finset ℕ) : Prop :=
  ∀ Z : Finset (Fin k), ∀ b : Fin k → ℕ,
    (∀ j ∈ Z, b j ∈ B j) → T (∑ j ∈ Z, b j) (y Z) ∈ E

def PositiveFamily {k : ℕ} (B : Fin k → Finset ℕ) : Prop :=
  ∀ i x, x ∈ B i → 0 < x

def DisjointFamily {k : ℕ} (B : Fin k → Finset ℕ) : Prop :=
  ∀ i j, i ≠ j → Disjoint (B i) (B j)

/-- Simultaneous finite-batch extension in a single cube direction. -/
theorem grow_one {X : Type*} [TopologicalSpace X] {k : ℕ}
    (h : ℕ → ℕ) (T : ℕ → X → X) (y : Finset (Fin k) → X) (E : Set X)
    (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (hcont : ∀ a, Continuous (T a)) (hE : IsOpen E)
    (hy : RichCube h T y) (B : Fin k → Finset ℕ)
    (hB : Acceptable T y E B) (hpos : PositiveFamily B) (hdisj : DisjointFamily B)
    (i : Fin k) (r L : ℕ) :
    ∃ B' : Fin k → Finset ℕ, Acceptable T y E B' ∧ PositiveFamily B' ∧
      DisjointFamily B' ∧ (∀ j, B j ⊆ B' j) ∧
      ∃ M ≥ L, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 M ∧ S ⊆ B' i ∧ r * max 1 (h M) ≤ S.card := by
  classical
  let U : Finset (Fin k) → Set X := fun Z =>
    ⋂ n ∈ ChoiceSums B (Z.erase i), (T n) ⁻¹' E
  have hU : ∀ Z, i ∈ Z → IsOpen (U Z) ∧ y (Z.erase i) ∈ U Z := by
    intro Z hZi
    constructor
    · exact (finite_choiceSums B (Z.erase i)).isOpen_biInter
        (fun n _ => hE.preimage (hcont n))
    · simp only [U, Set.mem_iInter, Set.mem_preimage]
      intro n hn
      rcases hn with ⟨b, hb, rfl⟩
      exact hB (Z.erase i) b hb
  obtain ⟨M, hML, S, hSI, hSr, hSF, hcard⟩ :=
    prefixRich_avoid h _ (hy i U hU) (Finset.univ.biUnion B) r L
  let B' : Fin k → Finset ℕ := fun j => if j = i then B j ∪ S else B j
  have hmono : ∀ j, B j ⊆ B' j := by
    intro j
    by_cases hj : j = i <;> simp [B', hj]
  refine ⟨B', ?_, ?_, ?_, hmono, M, hML, S, hSI, ?_, hcard⟩
  · intro Z b hb
    by_cases hiZ : i ∈ Z
    · by_cases hib : b i ∈ B i
      · apply hB Z b
        intro j hj
        by_cases hji : j = i
        · simpa [hji] using hib
        · simpa [B', hji] using hb j hj
      · have hbS : b i ∈ S := by
          have ht : b i ∈ B i ∪ S := by simpa [B'] using hb i hiZ
          rcases Finset.mem_union.mp ht with h | h
          · exact (hib h).elim
          · exact h
        have hclose : T (b i) (y Z) ∈ U Z := hSr hbS Z hiZ
        have hs : (∑ j ∈ Z.erase i, b j) ∈ ChoiceSums B (Z.erase i) := by
          refine ⟨b, ?_, rfl⟩
          intro j hj
          have hji := (Finset.mem_erase.mp hj).1
          have hjZ := (Finset.mem_erase.mp hj).2
          simpa [B', hji] using hb j hjZ
        have he : T (∑ j ∈ Z.erase i, b j) (T (b i) (y Z)) ∈ E := by
          simp only [U, Set.mem_iInter, Set.mem_preimage] at hclose
          exact hclose _ hs
        rw [← hadd, Finset.sum_erase_add _ _ hiZ] at he
        exact he
    · apply hB Z b
      intro j hj
      have hji : j ≠ i := fun h => hiZ (h ▸ hj)
      simpa [B', hji] using hb j hj
  · intro j x hx
    by_cases hji : j = i
    · have h : x ∈ B j ∪ S := by simpa [B', hji] using hx
      rcases Finset.mem_union.mp h with h | h
      · exact hpos j x h
      · exact (Finset.mem_Icc.mp (hSI h)).1
    · exact hpos j x (by simpa [B', hji] using hx)
  · intro j l hjl
    rw [Finset.disjoint_left]
    intro x hxj hxl
    by_cases hji : j = i
    · have hli : l ≠ i := fun hl => hjl (hji.trans hl.symm)
      have hxB : x ∈ B l := by simpa [B', hli] using hxl
      rcases Finset.mem_union.mp (by simpa [B', hji] using hxj : x ∈ B j ∪ S) with h | h
      · exact (Finset.disjoint_left.mp (hdisj j l hjl)) h hxB
      · exact (Finset.disjoint_left.mp hSF) h (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hxB⟩)
    · by_cases hli : l = i
      · have hxB : x ∈ B j := by simpa [B', hji] using hxj
        rcases Finset.mem_union.mp (by simpa [B', hli] using hxl : x ∈ B l ∪ S) with h | h
        · exact (Finset.disjoint_left.mp (hdisj j l hjl)) hxB h
        · exact (Finset.disjoint_left.mp hSF) h (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxB⟩)
      · exact Finset.disjoint_left.mp (hdisj j l hjl)
          (by simpa [B', hji] using hxj) (by simpa [B', hli] using hxl)
  · simp [B']


/-- Growth witnessed by a finite block at one endpoint (different directions may
    have different endpoints). -/
def FiniteGrowth (h : ℕ → ℕ) (B : Finset ℕ) (r L : ℕ) : Prop :=
  ∃ M ≥ L, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 M ∧ S ⊆ B ∧
    r * max 1 (h M) ≤ S.card

theorem finiteGrowth_mono (h : ℕ → ℕ) {B C : Finset ℕ} (hBC : B ⊆ C)
    (r L : ℕ) (hG : FiniteGrowth h B r L) : FiniteGrowth h C r L := by
  obtain ⟨M, hML, S, hSI, hSB, hc⟩ := hG
  exact ⟨M, hML, S, hSI, hSB.trans hBC, hc⟩

theorem grow_all {X : Type*} [TopologicalSpace X] {k : ℕ}
    (h : ℕ → ℕ) (T : ℕ → X → X) (y : Finset (Fin k) → X) (E : Set X)
    (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (hcont : ∀ a, Continuous (T a)) (hE : IsOpen E)
    (hy : RichCube h T y) (B : Fin k → Finset ℕ)
    (hB : Acceptable T y E B) (hpos : PositiveFamily B) (hdisj : DisjointFamily B)
    (r L : ℕ) (s : Finset (Fin k)) :
    ∃ B' : Fin k → Finset ℕ, Acceptable T y E B' ∧ PositiveFamily B' ∧
      DisjointFamily B' ∧ (∀ j, B j ⊆ B' j) ∧
      ∀ i ∈ s, FiniteGrowth h (B' i) r L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨B, hB, hpos, hdisj, fun _ => subset_rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C, hC, hCpos, hCdisj, hBC, hCg⟩ := ih
    obtain ⟨D, hD, hDpos, hDdisj, hCD, hDg⟩ :=
      grow_one h T y E hadd hcont hE hy C hC hCpos hCdisj i r L
    refine ⟨D, hD, hDpos, hDdisj, fun j => (hBC j).trans (hCD j), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hjs
    · simpa [hji, FiniteGrowth] using hDg
    · exact finiteGrowth_mono h (hCD j) r L (hCg j hjs)

theorem prefixRich_infinite (h : ℕ → ℕ) (B : Set ℕ) (hB : PrefixRich h B) :
    B.Infinite := by
  classical
  intro hf
  obtain ⟨M, -, S, -, hSB, hc⟩ := hB (hf.toFinset.card+1) 1
  have hSc : S ⊆ hf.toFinset := by
    intro x hx
    exact hf.mem_toFinset.mpr (hSB hx)
  have hcard := Finset.card_mono hSc
  have hge : hf.toFinset.card+1 ≤ (hf.toFinset.card+1)*max 1 (h M) := by
    calc
      hf.toFinset.card+1 = (hf.toFinset.card+1) * 1 := by simp
      _ ≤ (hf.toFinset.card+1)*max 1 (h M) := Nat.mul_le_mul_left _ (le_max_left 1 (h M))
  omega

/-- A rich cube gives pairwise disjoint positive infinite summands, each with
    unbounded prefix-growth ratio at arbitrarily late endpoints. -/
theorem richCube_sumsets {X : Type*} [TopologicalSpace X] {k : ℕ}
    (h : ℕ → ℕ) (T : ℕ → X → X) (y : Finset (Fin k) → X) (E : Set X)
    (hzero : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (hcont : ∀ a, Continuous (T a)) (hE : IsOpen E)
    (htop : y ∅ ∈ E) (hy : RichCube h T y) :
    ∃ B : Fin k → Set ℕ,
      (∀ i, PrefixRich h (B i)) ∧ (∀ i, (B i).Infinite) ∧
      (∀ i x, x ∈ B i → 0 < x) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ b : Fin k → ℕ, (∀ i, b i ∈ B i) → T (∑ i, b i) (y Finset.univ) ∈ E := by
  classical
  let Good := {B : Fin k → Finset ℕ // Acceptable T y E B ∧
    PositiveFamily B ∧ DisjointFamily B}
  have h0 : Acceptable T y E (fun _ => ∅) := by
    intro Z b hb
    by_cases hz : Z = ∅
    · simpa [hz, hzero] using htop
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hz
      exact False.elim (Finset.notMem_empty (b j) (hb j hj))
  let C0 : Good := ⟨fun _ => ∅, h0, by simp [PositiveFamily], by simp [DisjointFamily]⟩
  have step (n : ℕ) (C : Good) : ∃ D : Good, (∀ i, C.val i ⊆ D.val i) ∧
      ∀ i, FiniteGrowth h (D.val i) n n := by
    obtain ⟨D, hD, hDp, hDd, hCD, hg⟩ :=
      grow_all h T y E hadd hcont hE hy C.val C.property.1 C.property.2.1 C.property.2.2
        n n Finset.univ
    exact ⟨⟨D,hD,hDp,hDd⟩,hCD,fun i => hg i (Finset.mem_univ _)⟩
  let C : ℕ → Good := Nat.rec C0 (fun n g => (step (n+1) g).choose)
  have hcstep (n : ℕ) : (∀ i, (C n).val i ⊆ (C (n+1)).val i) ∧
      ∀ i, FiniteGrowth h ((C (n+1)).val i) (n+1) (n+1) := by
    exact (step (n+1) (C n)).choose_spec
  have hcmono (i : Fin k) : Monotone fun n => (C n).val i :=
    monotone_nat_of_le_succ (fun n => (hcstep n).1 i)
  let B : Fin k → Set ℕ := fun i => {x | ∃ n, x ∈ (C n).val i}
  have hrich (i : Fin k) : PrefixRich h (B i) := by
    intro r L
    let n := max r L
    obtain ⟨M, hML, S, hSI, hSB, hcard⟩ := (hcstep n).2 i
    refine ⟨M, (le_max_right r L).trans (Nat.le_succ n) |>.trans hML, S, hSI, ?_, ?_⟩
    · intro x hx
      exact ⟨n+1, hSB hx⟩
    · exact (Nat.mul_le_mul_right _ ((le_max_left r L).trans (Nat.le_succ n))).trans hcard
  refine ⟨B, hrich, fun i => prefixRich_infinite h _ (hrich i), ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨n, hn⟩ := hx
    exact (C n).property.2.1 i x hn
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨n, hn⟩ := hxi
    obtain ⟨m, hm⟩ := hxj
    have hiN := (hcmono i) (le_max_left n m)
    have hjN := (hcmono j) (le_max_right n m)
    exact Finset.disjoint_left.mp ((C (max n m)).property.2.2 i j hij) (hiN hn) (hjN hm)
  · intro b hb
    have hex : ∀ i, ∃ n, b i ∈ (C n).val i := hb
    choose N hN using hex
    let m : ℕ := ∑ i, N i
    apply (C m).property.1 Finset.univ b
    intro i hi
    have hNm : N i ≤ m := Finset.single_le_sum (fun j hj => Nat.zero_le _) hi
    exact (hcmono i hNm) (hN i)

end MoreiraVersteegenGrowth
