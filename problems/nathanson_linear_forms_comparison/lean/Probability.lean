module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace NathansonComparison
open Finset
open scoped BigOperators

noncomputable section

/-- Uniform real probability and expectation on a finite sample space. -/
def expectation {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) : ℝ :=
  (∑ ω, X ω) / (Fintype.card Ω : ℝ)

def indicator {Ω : Type*} (P : Ω → Prop) [DecidablePred P] (ω : Ω) : ℝ :=
  if P ω then 1 else 0

def prob {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] : ℝ :=
  expectation (indicator P)

theorem expectation_nonneg {Ω : Type*} [Fintype Ω] (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) : 0 ≤ expectation X := by
  exact div_nonneg (sum_nonneg fun ω _ => hX ω) (Nat.cast_nonneg _)

theorem expectation_mono {Ω : Type*} [Fintype Ω] (X Y : Ω → ℝ)
    (hXY : ∀ ω, X ω ≤ Y ω) : expectation X ≤ expectation Y := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun ω _ => hXY ω) (Nat.cast_nonneg _)

theorem expectation_add {Ω : Type*} [Fintype Ω] (X Y : Ω → ℝ) :
    expectation (fun ω => X ω + Y ω) = expectation X + expectation Y := by
  simp [expectation, sum_add_distrib, add_div]

theorem expectation_smul {Ω : Type*} [Fintype Ω] (c : ℝ) (X : Ω → ℝ) :
    expectation (fun ω => c * X ω) = c * expectation X := by
  rw [expectation, expectation, ← mul_sum, mul_div_assoc]

theorem expectation_sum {Ω ι : Type*} [Fintype Ω]
    (s : Finset ι) (X : ι → Ω → ℝ) :
    expectation (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, expectation (X i) := by
  simp only [expectation, sum_div]
  rw [sum_comm]

theorem prob_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    0 ≤ prob P := by
  exact expectation_nonneg _ (fun ω => by simp [indicator]; split <;> norm_num)

theorem prob_eq_card {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  simp [prob, expectation, indicator]

theorem prob_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] : prob (fun ω => ¬P ω) = 1 - prob P := by
  rw [prob_eq_card, prob_eq_card]
  have hc : (univ.filter (fun ω => ¬P ω)).card + (univ.filter P).card =
      Fintype.card Ω := by
    simpa [Nat.add_comm] using (card_filter_add_card_filter_not (s := (univ : Finset Ω)) P)
  have hpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hc' : (((univ.filter (fun ω => ¬P ω)).card : ℕ) : ℝ) +
    ((univ.filter P).card : ℝ) = Fintype.card Ω := by exact_mod_cast hc
  field_simp
  linarith

/-- Finite union bound in a form allowing a proposed numerical budget. -/
theorem prob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred (fun ω => ∃ i, P i ω)] :
    prob (fun ω => ∃ i, P i ω) ≤ ∑ i, prob (P i) := by
  change expectation (indicator (fun ω => ∃ i, P i ω)) ≤ ∑ i, expectation (indicator (P i))
  rw [← expectation_sum]
  apply expectation_mono
  intro ω
  by_cases h : ∃ i, P i ω
  · obtain ⟨i,hi⟩ := h
    have hw : (∃ i, P i ω) := ⟨i,hi⟩
    change (if (∃ i, P i ω) then (1:ℝ) else 0) ≤ _
    simp only [hw, ite_true]
    have hn : ∀ j ∈ (univ : Finset ι), 0 ≤ indicator (P j) ω := by
      intro j _
      simp [indicator]
      split <;> norm_num
    have := single_le_sum hn (mem_univ i)
    have hi' : indicator (P i) ω = 1 := by simp [indicator, hi]
    rw [hi'] at this
    exact this
  · change (if (∃ i, P i ω) then (1:ℝ) else 0) ≤ _
    simp only [h, ite_false]
    exact sum_nonneg fun j _ => by by_cases hj : P j ω <;> simp [indicator,hj]

/-- Second moment from Cauchy-Schwarz, with indicator for positive count. -/
theorem second_moment {Ω : Type*} [Fintype Ω] (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) :
    (expectation X)^2 ≤ prob (fun ω => X ω > 0) * expectation (fun ω => (X ω)^2) := by
  classical
  let I : Ω → ℝ := indicator (fun ω => X ω > 0)
  have hI2 : ∀ ω, (I ω)^2 = I ω := by
    intro ω
    by_cases h : X ω > 0 <;> simp [I,indicator,h]
  have hIX : ∀ ω, I ω * X ω = X ω := by
    intro ω
    by_cases h : X ω > 0
    · simp [I,indicator,h]
    · have h0 : X ω = 0 := le_antisymm (le_of_not_gt h) (hX ω)
      simp [I,indicator,h0]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset Ω) I X
  simp_rw [hI2,hIX] at h
  change (expectation X)^2 ≤ expectation I * expectation (fun ω => (X ω)^2)
  unfold expectation
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem second_moment_lower {Ω : Type*} [Fintype Ω] (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) (c : ℝ) (hc : 0 ≤ c)
    (hmean : c ≤ expectation X)
    (hsecond : expectation (fun ω => (X ω)^2) ≤ 3) :
    c^2/3 ≤ prob (fun ω => X ω > 0) := by
  classical
  have h := second_moment X hX
  have hp := prob_nonneg (fun ω => X ω > 0)
  have hmul := mul_le_mul_of_nonneg_left hsecond hp
  have hsq : c^2 ≤ (expectation X)^2 := by gcongr
  linarith

/-- Independent coordinate events in a finite product sample space. -/
theorem prob_all {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred (fun ω : ι → Ω => ∀ i, P i (ω i))] :
    prob (fun ω : ι → Ω => ∀ i, P i (ω i)) = ∏ i, prob (P i) := by
  classical
  let S : ι → Finset Ω := fun i => univ.filter (P i)
  have heq : (univ.filter (fun ω : ι → Ω => ∀ i, P i (ω i))) =
      Fintype.piFinset S := by
    ext ω
    simp [Fintype.mem_piFinset,S]
  simp_rw [prob_eq_card]
  rw [heq, Fintype.card_piFinset, Fintype.card_pi, prod_div_distrib]
  push_cast
  rfl

/-- Independent repeated trials: exact probability that no trial succeeds. -/
theorem prob_no_round {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] (K : ℕ) :
    prob (fun ω : Fin K → Ω => ∀ t, ¬P (ω t)) = (1-prob P)^K := by
  rw [prob_all (fun (_ : Fin K) ω => ¬P ω)]
  simp [prob_compl]

theorem prob_no_round_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] (K : ℕ) (c : ℝ)
    (hc : c ≤ prob P) (h1 : prob P ≤ 1) :
    prob (fun ω : Fin K → Ω => ∀ t, ¬P (ω t)) ≤ (1-c)^K := by
  rw [prob_no_round]
  exact pow_le_pow_left₀ (sub_nonneg.mpr h1) (by linarith) K

/-- Probability transported through a bijection of finite sample spaces. -/
theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (P : Ω' → Prop) [DecidablePred P]
    [DecidablePred (fun ω : Ω => P (e ω))] :
    prob (fun ω : Ω => P (e ω)) = prob P := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 1
  apply congrArg (fun n : ℕ => (n : ℝ))
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr
  refine {
    toFun := fun x => ⟨e x, by exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp x.property).2⟩⟩
    invFun := fun x => ⟨e.symm x, by exact mem_filter.mpr ⟨mem_univ _, by simpa only [e.apply_symm_apply] using (mem_filter.mp x.property).2⟩⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x)
  }

/-- Inclusion probability in one independent sample, on any specified vertex set. -/
theorem prob_contains {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] (S : Finset V) :
    prob (fun ω : V → Ω => ∀ v ∈ S, P (ω v)) = (prob P)^S.card := by
  classical
  let Q : V → Ω → Prop := fun v ω => v ∈ S → P ω
  change prob (fun ω : V → Ω => ∀ v, Q v (ω v)) = _
  rw [prob_all Q]
  have hQ : ∀ v : V, prob (Q v) = if v ∈ S then prob P else 1 := by
    intro v
    by_cases hv : v ∈ S
    · simp [Q,hv]
    · have hpos : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [Q,hv,prob_eq_card,hpos]
  simp_rw [hQ]
  rw [prod_ite_mem_eq, prod_const]

/-- Probability at least one of K independent repetitions succeeds. -/
theorem prob_some_round {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] (K : ℕ) :
    prob (fun ω : Fin K → Ω => ∃ t, P (ω t)) = 1 - (1-prob P)^K := by
  classical
  have h' := prob_no_round P K
  have hprob : prob (fun ω : Fin K → Ω => ∀ t, ¬P (ω t)) =
      prob (fun ω : Fin K → Ω => ¬∃ t, P (ω t)) := by
    rw [prob_eq_card, prob_eq_card]
    have hset : (univ.filter (fun ω : Fin K → Ω => ∀ t, ¬P (ω t))) =
        (univ.filter (fun ω : Fin K → Ω => ¬∃ t, P (ω t))) := by
      ext ω
      simp
    rw [hset]
  rw [hprob, prob_compl] at h'
  linarith

/-- Union sample: events for distinct vertices depend on disjoint coordinates,
even after taking the union over independent rounds. -/
theorem prob_union_contains {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] (K : ℕ) (S : Finset V) :
    prob (fun ω : Fin K → V → Ω => ∀ v ∈ S, ∃ t, P (ω t v)) =
      (1-(1-prob P)^K)^S.card := by
  classical
  let e : (Fin K → V → Ω) ≃ (V → Fin K → Ω) := {
    toFun := fun ω v t => ω t v
    invFun := fun ω t v => ω v t
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have h := prob_equiv e (fun ω : V → Fin K → Ω => ∀ v ∈ S, ∃ t, P (ω v t))
  rw [prob_contains (fun ω : Fin K → Ω => ∃ t, P (ω t)) S,
      prob_some_round] at h
  exact h

/-- Expected number of edge events and exact second moment. -/
def eventCount {Ω ι : Type*} (H : Finset ι) (P : ι → Ω → Prop)
    [∀ i, DecidablePred (P i)] (ω : Ω) : ℝ :=
  ∑ i ∈ H, indicator (P i) ω

theorem expectation_eventCount {Ω ι : Type*} [Fintype Ω]
    (H : Finset ι) (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)] :
    expectation (eventCount H P) = ∑ i ∈ H, prob (P i) := by
  exact expectation_sum H (fun i => indicator (P i))

theorem expectation_eventCount_sq {Ω ι : Type*} [Fintype Ω]
    (H : Finset ι) (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)] :
    expectation (fun ω => (eventCount H P ω)^2) =
      ∑ i ∈ H, ∑ j ∈ H, prob (fun ω => P i ω ∧ P j ω) := by
  classical
  have hpoint : ∀ ω, (eventCount H P ω)^2 =
      ∑ i ∈ H, ∑ j ∈ H, indicator (fun ω => P i ω ∧ P j ω) ω := by
    intro ω
    rw [eventCount,pow_two,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    by_cases h₁ : P i ω <;> by_cases h₂ : P j ω <;> simp [indicator,h₁,h₂]
  simp_rw [hpoint]
  rw [expectation_sum]
  apply sum_congr rfl
  intro i hi
  exact expectation_sum H _
  
theorem eventCount_pos_iff {Ω ι : Type*}
    (H : Finset ι) (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    (ω : Ω) : eventCount H P ω > 0 ↔ ∃ i ∈ H, P i ω := by
  classical
  unfold eventCount
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hz : ∀ i ∈ H, indicator (P i) ω = 0 := by
      intro i hi
      simp [indicator,hn i hi]
    rw [sum_eq_zero hz] at h
    exact (lt_irrefl 0 h)
  · rintro ⟨i,hi,hpi⟩
    have hn : ∀ j ∈ H, 0 ≤ indicator (P j) ω := by
      intro j _
      by_cases hp : P j ω <;> simp [indicator,hp]
    have h := single_le_sum hn hi
    have hi' : indicator (P i) ω = 1 := by simp [indicator,hpi]
    rw [hi'] at h
    linarith

/-- A rational Bernoulli event with exactly m favorable outcomes among M. -/
theorem prob_fin_lt (m M : ℕ) (hm : m ≤ M) :
    prob (fun ω : Fin M => ω.val < m) = (m : ℝ) / M := by
  classical
  have hc : (univ.filter (fun ω : Fin M => ω.val < m)).card = m := by
    rw [← Fintype.card_coe, ← Fintype.card_fin m]
    apply Fintype.card_congr
    refine {
      toFun := fun x => ⟨x.val.val, by simpa using x.property⟩
      invFun := fun x => ⟨⟨x.val, lt_of_lt_of_le x.isLt hm⟩, by simp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  rw [prob_eq_card,hc,Fintype.card_fin]

/-- A finite family of failure events with total probability less than one
admits a sample avoiding every failure. -/
theorem exists_no_failure {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    (hbudget : (∑ i, prob (P i)) < 1) :
    ∃ ω, ∀ i, ¬P i ω := by
  classical
  by_contra h
  push Not at h
  have hp := prob_exists_le P
  have hfull : prob (fun ω => ∃ i, P i ω) = 1 := by
    rw [prob_eq_card]
    simp [h]
  linarith

/-- Specialize the event-count identities to the family of subsets H under
independent vertex inclusion. No independence between overlapping edges is assumed. -/
theorem expectation_edges {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] [Nonempty Ω]
    (H : Finset (Finset V)) (P : Ω → Prop) [DecidablePred P] :
    expectation (eventCount H (fun S (ω : V → Ω) => ∀ v ∈ S, P (ω v))) =
      ∑ S ∈ H, (prob P)^S.card := by
  classical
  rw [expectation_eventCount]
  exact sum_congr rfl fun S _ => prob_contains P S

theorem expectation_edges_sq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] [Nonempty Ω]
    (H : Finset (Finset V)) (P : Ω → Prop) [DecidablePred P] :
    expectation (fun ω : V → Ω =>
      (eventCount H (fun S (ω : V → Ω) => ∀ v ∈ S, P (ω v)) ω)^2) =
      ∑ S ∈ H, ∑ T ∈ H, (prob P)^(S ∪ T).card := by
  classical
  rw [expectation_eventCount_sq]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro T hT
  have hprob : prob (fun ω : V → Ω => (∀ v ∈ S, P (ω v)) ∧ (∀ v ∈ T, P (ω v))) =
      prob (fun ω : V → Ω => ∀ v ∈ S ∪ T, P (ω v)) := by
    rw [prob_eq_card, prob_eq_card]
    have hset : (univ.filter (fun ω : V → Ω => (∀ v ∈ S, P (ω v)) ∧ (∀ v ∈ T, P (ω v)))) =
        (univ.filter (fun ω : V → Ω => ∀ v ∈ S ∪ T, P (ω v))) := by
      ext ω
      simp [or_imp,forall_and]
    rw [hset]
  rw [hprob]
  exact prob_contains P (S ∪ T)

/-- Bernoulli bound for the union of K rounds. -/
theorem one_sub_pow_le (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (K : ℕ) :
    1 - (1-q)^K ≤ K*q := by
  induction K with
  | zero => simp
  | succ K IH =>
    have hpow : 0 ≤ (1-q)^K := pow_nonneg (sub_nonneg.mpr hq1) _
    have hpow1 : (1-q)^K ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)
    have hm : q*(1-q)^K ≤ q := by
      simpa using mul_le_mul_of_nonneg_left hpow1 hq
    push_cast
    rw [pow_succ]
    nlinarith

theorem prob_le_one {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] : prob P ≤ 1 := by
  rw [prob_eq_card]
  have hcard : (univ.filter P).card ≤ Fintype.card Ω := by
    simpa using card_le_card (filter_subset P (univ : Finset Ω))
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast h
    apply (div_le_iff₀ hp).mpr
    simpa using (show (((univ.filter P).card : ℕ) : ℝ) ≤ Fintype.card Ω by exact_mod_cast hcard)

/-- Uniform probability upper bound for any fixed bad pattern consisting of
a specified collection of vertices, in the union sample. -/
theorem prob_union_contains_le {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] (K : ℕ) (S : Finset V) :
    prob (fun ω : Fin K → V → Ω => ∀ v ∈ S, ∃ t, P (ω t v)) ≤
      ((K : ℝ)*(prob P))^S.card := by
  rw [prob_union_contains]
  have hq := prob_nonneg P
  have hq1 := prob_le_one P
  have hp : 0 ≤ 1-(1-prob P)^K := by
    apply sub_nonneg.mpr
    exact pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)
  exact pow_le_pow_left₀ hp (one_sub_pow_le _ hq hq1 K) _
  
#print axioms second_moment_lower
#print axioms prob_exists_le
#print axioms prob_no_round
#print axioms prob_union_contains
#print axioms prob_union_contains_le
#print axioms prob_fin_lt
#print axioms expectation_edges
#print axioms expectation_edges_sq
#print axioms exists_no_failure
end
end NathansonComparison
