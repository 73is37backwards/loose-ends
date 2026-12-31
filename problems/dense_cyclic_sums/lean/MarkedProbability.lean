module
public import problems.dense_cyclic_sums.lean.FiniteProbability
public import Mathlib.Data.Fintype.Option
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

namespace FinLaw

variable {Ω : Type*} [Fintype Ω]

/-- Indicator of a finite event. -/
def eventIndicator (E : Ω → Prop) (ω : Ω) : ℝ := by classical exact if E ω then 1 else 0

def eventProb (P : FinLaw Ω) (E : Ω → Prop) : ℝ := P.expect (eventIndicator E)

omit [Fintype Ω] in
theorem eventIndicator_nonneg (E : Ω → Prop) (ω : Ω) : 0 ≤ eventIndicator E ω := by
  classical
  unfold eventIndicator
  split_ifs <;> norm_num

theorem eventProb_mono (P : FinLaw Ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    P.eventProb E ≤ P.eventProb F := by
  classical
  apply P.expect_mono
  intro ω
  unfold eventIndicator
  by_cases he : E ω
  · simp [he,h ω he]
  · simp [he]
    split_ifs <;> norm_num

theorem eventProb_or_le (P : FinLaw Ω) (E F : Ω → Prop) :
    P.eventProb (fun ω => E ω ∨ F ω) ≤ P.eventProb E + P.eventProb F := by
  classical
  rw [eventProb,eventProb,eventProb,← P.expect_add]
  apply P.expect_mono
  intro ω
  unfold eventIndicator
  by_cases he : E ω <;> by_cases hf : F ω <;> simp [he,hf]

theorem eventProb_exists_le {J : Type*} [Fintype J] (P : FinLaw Ω) (E : J → Ω → Prop) :
    P.eventProb (fun ω => ∃ j, E j ω) ≤ ∑ j : J, P.eventProb (E j) := by
  classical
  unfold eventProb
  rw [← P.expect_sum]
  apply P.expect_mono
  intro ω
  by_cases h : ∃ j, E j ω
  · obtain ⟨j,hj⟩ := h
    have h1 : eventIndicator (fun ω => ∃ j, E j ω) ω = eventIndicator (E j) ω := by
      simp [eventIndicator,hj,show ∃ j, E j ω from ⟨j,hj⟩]
    rw [h1]
    exact Finset.single_le_sum (f := fun j => eventIndicator (E j) ω)
      (fun i _ => eventIndicator_nonneg _ _) (Finset.mem_univ j)
  · rw [show eventIndicator (fun ω => ∃ j, E j ω) ω = 0 by simp [eventIndicator,h]]
    exact Finset.sum_nonneg fun j _ => eventIndicator_nonneg _ _

theorem eventProb_true (P : FinLaw Ω) (E : Ω → Prop) (h : ∀ ω, E ω) : P.eventProb E = 1 := by
  have he : eventIndicator E = fun _ => 1 := by
    funext ω
    simp [eventIndicator,h ω]
  rw [eventProb,he,expect_const]

theorem exists_of_eventProb_lt_one (P : FinLaw Ω) (E : Ω → Prop) (h : P.eventProb E < 1) : ∃ ω, ¬E ω := by
  classical
  by_contra hn
  push Not at hn
  rw [P.eventProb_true E hn] at h
  exact (lt_irrefl _ h)

/-- Markov's inequality for real nonnegative variables, by direct finite summation. -/
theorem eventProb_large (P : FinLaw Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    P.eventProb (fun ω => t < f ω) ≤ P.expect f / t := by
  apply (le_div_iff₀ ht).2
  rw [eventProb,← P.expect_mul_const]
  apply P.expect_mono
  intro ω
  unfold eventIndicator
  split_ifs with h
  · simpa using h.le
  · simpa using hf ω

/-- Count of successful events in an indexed finite family. -/
def eventCount {J : Type*} (s : Finset J) (E : J → Ω → Prop) (ω : Ω) : ℕ := by
  classical
  exact (s.filter (fun j => E j ω)).card

/-- Expected cardinality of a finite set filtered by random events. -/
theorem expect_filter_card {J : Type*} (P : FinLaw Ω) (s : Finset J) (E : J → Ω → Prop) :
    P.expect (fun ω => (eventCount s E ω : ℝ)) = ∑ j ∈ s, P.eventProb (E j) := by
  classical
  have hc (ω : Ω) : (eventCount s E ω : ℝ) = ∑ j ∈ s, eventIndicator (E j) ω := by
    unfold eventIndicator eventCount
    rw [← Finset.sum_filter]
    simp
  simp_rw [hc, P.expect_sum, eventProb]

end FinLaw

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- A marking assigns one index and one ordered sign, or no mark. -/
abbrev Marking (V ι : Type*) := V → Option (ι × Bool)

/-- Independent mark law: each of the two marks for each index has mass beta. -/
def markingLaw (β : ℝ) (hβ : 0 ≤ β) (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1) : FinLaw (Option (ι × Bool)) where
  prob := fun m => match m with
    | none => 1-2*(Fintype.card ι : ℝ)*β
    | some _ => β
  nonneg := by intro m; cases m <;> simp [hβ,sub_nonneg.mpr hmass]
  sum_one := by
    rw [Fintype.sum_option]
    simp [Fintype.card_prod]
    ring

def markings (β : ℝ) (hβ : 0 ≤ β) (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1) : FinLaw (Marking V ι) :=
  FinLaw.productLaw (fun _ : V => markingLaw β hβ hmass)

@[simp] theorem markingLaw_some (β : ℝ) (hβ : 0 ≤ β) (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1) (m : ι×Bool) :
    (markingLaw β hβ hmass).eventProb (fun a => a = some m) = β := by
  classical
  unfold FinLaw.eventProb FinLaw.expect FinLaw.eventIndicator
  calc
    _ = ∑ a : Option (ι×Bool), if a = some m then (markingLaw β hβ hmass).prob a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a = some m <;> simp [h]
    _ = _ := by simp [markingLaw]

/-- A local object's distinct vertices and their prescribed marks. -/
structure LocalMark (V ι : Type*) where
  vertices : Finset V
  mark : V → ι × Bool

def goodLocal (ω : Marking V ι) (A : LocalMark V ι) : Prop :=
  ∀ v ∈ A.vertices, ω v = some (A.mark v)

private theorem single_mark_prob (β : ℝ) (hβ : 0 ≤ β)
    (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1) (v : V) (m : ι×Bool) :
    (markings β hβ hmass).eventProb (fun ω : Marking V ι => ω v = some m) = β := by
  unfold markings FinLaw.eventProb
  have he : FinLaw.eventIndicator (fun w : Marking V ι => w v = some m) =
      (fun ω : Marking V ι => FinLaw.eventIndicator (fun a : Option (ι×Bool) => a = some m) (ω v)) := by
    classical
    funext ω
    by_cases h : ω v = some m <;> simp [FinLaw.eventIndicator,h]
  rw [he]
  rw [FinLaw.expect_coordinate]
  exact markingLaw_some β hβ hmass m

/-- Every distinct prescribed vertex mark contributes exactly one factor beta. -/
theorem local_mark_prob (β : ℝ) (hβ : 0 ≤ β) (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1)
    (A : LocalMark V ι) :
    (markings β hβ hmass).eventProb (fun ω => goodLocal ω A) = β^A.vertices.card := by
  classical
  obtain ⟨S,τ⟩ := A
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero]
    exact (markings β hβ hmass).eventProb_true _ (by simp [goodLocal])
  | @insert v S hv ih =>
    let P : FinLaw (Marking V ι) := markings β hβ hmass
    let f : Marking V ι → ℝ := FinLaw.eventIndicator (fun ω => ω v = some (τ v))
    let g : Marking V ι → ℝ := FinLaw.eventIndicator (fun ω => ∀ u∈S, ω u = some (τ u))
    have he : FinLaw.eventIndicator (fun ω => goodLocal ω ⟨insert v S,τ⟩) = fun ω => f ω*g ω := by
      funext ω
      by_cases h1 : ω v = some (τ v) <;> by_cases h2 : ∀ u∈S, ω u = some (τ u) <;>
        simp [goodLocal,f,g,FinLaw.eventIndicator,h1,h2]
    have hf : FinLaw.dependsOn ({v}:Finset V) f := by
      intro ω ω' h
      have hh := h v (by simp)
      simp [f,FinLaw.eventIndicator,hh]
    have hg : FinLaw.dependsOn S g := by
      intro ω ω' h
      have hh : (∀ u∈S, ω u = some (τ u)) ↔ (∀ u∈S, ω' u = some (τ u)) := by
        constructor <;> intro H u hu
        · rw [← h u hu]; exact H u hu
        · rw [h u hu]; exact H u hu
      simp [g,FinLaw.eventIndicator,hh]
    have hd : Disjoint ({v}:Finset V) S := by simpa using hv
    change P.expect (FinLaw.eventIndicator (fun ω => goodLocal ω ⟨insert v S,τ⟩)) = _
    rw [he]
    have H := FinLaw.expect_mul_of_disjoint (fun _ : V => markingLaw β hβ hmass) hf hg hd
    change P.expect (fun ω => f ω*g ω) = P.expect f * P.expect g at H
    rw [H]
    have hs : P.expect f = β := single_mark_prob β hβ hmass v (τ v)
    have hr : P.expect g = β^S.card := ih
    rw [hs,hr,Finset.card_insert_of_notMem hv,pow_succ']

/-- Retention checks both ends of an oriented pair using opposite signs. -/
def retainedPairs (ω : Marking V ι) (i : ι) (P : Finset (V×V)) : Finset (V×V) :=
  P.filter (fun ab => ω ab.1 = some (i,true) ∧ ω ab.2 = some (i,false))

omit [Fintype V] [DecidableEq V] [Fintype ι] in
@[simp] theorem mem_retainedPairs {ω : Marking V ι} {i : ι} {P : Finset (V×V)} {ab : V×V} :
    ab ∈ retainedPairs ω i P ↔ ab∈P ∧ ω ab.1=some (i,true) ∧ ω ab.2=some (i,false) := by
  simp [retainedPairs]

omit [Fintype V] [DecidableEq V] [Fintype ι] in
/-- A compatible prescribed pair belongs to the retained family whenever its local object is good. -/
theorem retain_of_goodLocal {ω : Marking V ι} {A : LocalMark V ι} {i : ι} {P : Finset (V×V)} {ab : V×V}
    (h : goodLocal ω A) (hab : ab∈P) (ha : ab.1∈A.vertices) (hb : ab.2∈A.vertices)
    (hma : A.mark ab.1 = (i,true)) (hmb : A.mark ab.2 = (i,false)) : ab∈retainedPairs ω i P := by
  exact mem_retainedPairs.mpr ⟨hab,by rw [h _ ha,hma],by rw [h _ hb,hmb]⟩

private theorem pair_mark_prob (β : ℝ) (hβ : 0 ≤ β) (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1)
    (i : ι) (ab : V×V) (hab : ab.1≠ab.2) :
    (markings β hβ hmass).eventProb (fun ω : Marking V ι =>
      ω ab.1=some (i,true) ∧ ω ab.2=some (i,false)) = β^2 := by
  let A : LocalMark V ι := ⟨{ab.1,ab.2}, fun v => if v=ab.1 then (i,true) else (i,false)⟩
  have he : (fun ω : Marking V ι => ω ab.1=some (i,true) ∧ ω ab.2=some (i,false)) = fun ω => goodLocal ω A := by
    funext ω
    simp [A,goodLocal,hab.symm]
  rw [he,local_mark_prob]
  simp [A,hab]

/-- Linearity of expectation; distinct pairs may overlap. -/
theorem retainedPairs_expect (β : ℝ) (hβ : 0 ≤ β) (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1)
    (i : ι) (P : Finset (V×V)) (hP : ∀ ab∈P, ab.1≠ab.2) :
    (markings β hβ hmass).expect (fun ω => ((retainedPairs ω i P).card : ℝ)) =
      (P.card : ℝ)*β^2 := by
  classical
  have hE : (fun ω : Marking V ι => ((retainedPairs ω i P).card : ℝ)) = fun ω =>
      (FinLaw.eventCount P (fun ab w => w ab.1=some (i,true) ∧ w ab.2=some (i,false)) ω : ℝ) := by
    funext ω
    unfold FinLaw.eventCount retainedPairs
    apply congrArg (fun T : Finset (V×V) => (T.card : ℝ))
    ext ab
    simp
  rw [hE, FinLaw.expect_filter_card]
  have h (ab : V×V) (ha : ab∈P) := pair_mark_prob β hβ hmass i ab (hP ab ha)
  rw [Finset.sum_congr rfl h]
  simp

end DenseCyclicSums
