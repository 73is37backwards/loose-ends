module
public import problems.erdos_nathanson_squarefree_oscillation.lean.PartitionTarget
public import problems.erdos_nathanson_squarefree_oscillation.lean.Results
@[expose] public section

namespace SquarefreeOscillation
namespace PartitionAssembly
open scoped BigOperators
open Finset
noncomputable section

private theorem tuple_le {h n : ℕ} {a : Fin h → ℕ} (hs : ∑ i, a i = n) (i : Fin h) :
    a i ≤ n := by
  rw [← hs]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem mem_reps {h n : ℕ} {X : Set ℕ} {r : Finset ℕ} :
    r ∈ reps h X n ↔ (∀ x ∈ r, x ∈ X ∧ x ≤ n) ∧ r.card = h ∧ ∑ x ∈ r, x = n := by
  classical
  simp [reps, initialSegment, Finset.subset_iff, and_assoc, and_comm, and_left_comm]

private theorem tuple_rep {h n : ℕ} {X : Set ℕ} {a : Fin h → ℕ}
    (hi : Function.Injective a) (hm : ∀ i, a i ∈ X) (hs : ∑ i, a i = n) :
    Finset.univ.image a ∈ reps h X n := by
  apply mem_reps.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hm i, tuple_le hs i⟩
  · simpa using Finset.card_image_of_injective Finset.univ hi
  · rw [Finset.sum_image hi.injOn]; exact hs

private theorem finset_rep {h n : ℕ} {A : Set ℕ} {r : Finset ℕ}
    (hc : r.card = h) (hs : ∑ x ∈ r, x = n) (hm : ∀ x ∈ r, x ∈ A) :
    Represents h A n := by
  let e : Fin h ≃ r := (finCongr hc.symm).trans r.equivFin.symm
  refine ⟨fun i => (e i).val, fun i => hm _ (e i).property, ?_⟩
  rw [Equiv.sum_comp e]
  change ∑ i ∈ r.attach, i.val = n
  exact (Finset.sum_attach r (fun x : ℕ => x)).trans hs

private theorem support_mem {h n : ℕ} {X : Set ℕ} {r : Finset ℕ} {x : ℕ}
    (hr : r ∈ reps h X n) (hx : x ∈ r) : x ∈ support h X n := by
  exact Finset.mem_biUnion.mpr ⟨r, hr, hx⟩

private theorem support_le {h n : ℕ} {X : Set ℕ} {x : ℕ}
    (hx : x ∈ support h X n) : x ≤ n := by
  obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
  exact ((mem_reps.mp hr).1 x hx).2


private def score (c : Bool) : ℕ := if c then 1 else 0

private def schedule (i : ℕ) : Bool × Finset ℕ × Finset ℕ :=
  (Encodable.decode (Nat.unpair i).1).getD (false,∅,∅)

private theorem schedule_fair (c : Bool) (I J : Finset ℕ) (N : ℕ) :
    ∃ i ≥ N, schedule i = (c,I,J) := by
  let k := Encodable.encode (c,I,J)
  refine ⟨Nat.pair k N, ?_, ?_⟩
  · unfold Nat.pair
    split <;> nlinarith
  · simp [schedule, Nat.unpair_pair, k, Encodable.encodek]

private def eligible {E : Set ℕ} {X : Bool → Set ℕ} (st : PartState E X)
    (c : Bool) (I J : Finset ℕ) : Prop :=
  I ⊆ st.part c ∧ (∀ x ∈ J, x ∉ st.part c ∧ x ≤ st.last) ∧ I.card = J.card + score c

private def test {E : Set ℕ} {X : Bool → Set ℕ} (st : PartState E X) (a i : ℕ) :
    Finset ℕ × Finset ℕ := by
  classical
  exact if eligible st (schedule i).1 (schedule i).2.1 (schedule i).2.2 then (schedule i).2
    else (if (schedule i).1 then {a} else ∅,∅)

private theorem test_eligible {E : Set ℕ} {X : Bool → Set ℕ} (st : PartState E X)
    {a : ℕ} (ha : a ∈ st.part true) (i : ℕ) :
    eligible st (schedule i).1 (test st a i).1 (test st a i).2 := by
  classical
  unfold test
  split
  · assumption
  · cases h : (schedule i).1
    · simp [eligible, score]
    · simp [eligible, score, ha]

private def labels {E : Set ℕ} {X : Bool → Set ℕ} (st : PartState E X) (a i : ℕ) :
    Finset ℕ := (test st a i).1 ∪
      (((Finset.range (st.last+1)) \ st.part (schedule i).1) \ (test st a i).2)

private theorem labels_subset {E : Set ℕ} {X : Bool → Set ℕ} (st : PartState E X)
    {a i : ℕ} (he : eligible st (schedule i).1 (test st a i).1 (test st a i).2) :
    labels st a i ⊆ Finset.range (st.last+1) := by
  intro x hx
  simp only [labels,Finset.mem_union,Finset.mem_sdiff,Finset.mem_range] at hx ⊢
  rcases hx with hx | hx
  · have := (st.mem_spec (he.1 hx)).2
    omega
  · exact hx.1.1

private structure State (E : Set ℕ) (X : Bool → Set ℕ) (a : ℕ) where
  base : PartState E X
  anchor : a ∈ base.part true

private structure Step {E : Set ℕ} {X : Bool → Set ℕ} {a : ℕ}
    (h : ℕ) (cost : Bool → ℕ) (i : ℕ) (st : State E X a) where
  p : PartStep h st.base (schedule i).1 (labels st.base a i)
  cap : i ≤ p.B
  plenty : ∀ c n, p.B ≤ n → (cost c+1)*(i+1) ≤ (reps h (X c) n).card

private def Step.next {E : Set ℕ} {X : Bool → Set ℕ} {a h i : ℕ}
    {cost : Bool → ℕ} {st : State E X a} (p : Step h cost i st)
    (hXE : ∀ c, X c ⊆ E) (hDisj : ∀ c, Disjoint (X c) (X (!c))) : State E X a where
  base := p.p.next hXE hDisj
  anchor := p.p.next_part_mono hXE hDisj true st.anchor

private def initial {E : Set ℕ} {X : Bool → Set ℕ} {a : ℕ}
    (ha : a ∈ X true) (hXE : ∀ c, X c ⊆ E) (hDisj : ∀ c, Disjoint (X c) (X (!c))) :
    State E X a where
  base := partInitial E X a hXE hDisj
  anchor := (partInitial E X a hXE hDisj).reservoir true a ha le_rfl (by simp [partInitial])

private def chooseStep {E : Set ℕ} {X : Bool → Set ℕ} {a h : ℕ}
    {cost : Bool → ℕ} (hh : 1 ≤ h)
    (hr : ∀ c (K : ℕ), ∃ N, ∀ n ≥ N, K ≤ (reps h (X c) n).card)
    (hp : ∀ (c : Bool) (V T : Finset ℕ) (B : ℕ), T ⊆ V →
      ∃ w > h*B, Nonempty (Packet h (E \ X (!c)) (X c) V T w B))
    (i : ℕ) (st : State E X a) : Step h cost i st := by
  let N (c : Bool) := (hr c ((cost c+1)*(i+1))).choose
  let B := max (max (N false) (N true)) (max st.base.last i)
  have hlo : labels st.base a i ⊆ Finset.range (st.base.last+1) :=
    labels_subset st.base (test_eligible st.base st.anchor i)
  have aux := hp (schedule i).1 (Finset.range (st.base.last+1)) (labels st.base a i) B hlo
  let w := aux.choose
  have hw : h*B < w := aux.choose_spec.1
  have hB : B ≤ h*B := by
    calc B = 1*B := by simp
      _ ≤ h*B := Nat.mul_le_mul_right _ hh
  refine ⟨⟨B,w,by simp [B],hw,lt_of_le_of_lt hB hw,Classical.choice aux.choose_spec.2⟩,
    by simp [B], ?_⟩
  intro c n hn
  have hN : N c ≤ B := by cases c <;> simp [B]
  exact (hr c ((cost c+1)*(i+1))).choose_spec n (le_trans hN hn)

private def snapshots {E : Set ℕ} {X : Bool → Set ℕ} {a h : ℕ}
    {cost : Bool → ℕ} (hh : 1 ≤ h) (ha : a ∈ X true)
    (hXE : ∀ c, X c ⊆ E) (hDisj : ∀ c, Disjoint (X c) (X (!c)))
    (hr : ∀ c (K : ℕ), ∃ N, ∀ n ≥ N, K ≤ (reps h (X c) n).card)
    (hp : ∀ (c : Bool) (V T : Finset ℕ) (B : ℕ), T ⊆ V →
      ∃ w > h*B, Nonempty (Packet h (E \ X (!c)) (X c) V T w B)) :
    ℕ → State E X a
  | 0 => initial ha hXE hDisj
  | i+1 => (chooseStep (cost:=cost) hh hr hp i (snapshots (cost:=cost) hh ha hXE hDisj hr hp i)).next hXE hDisj

private structure Assembly (E : Set ℕ) (X : Bool → Set ℕ) (a h : ℕ)
    (cost : Bool → ℕ) (hXE : ∀ c, X c ⊆ E) (hDisj : ∀ c, Disjoint (X c) (X (!c))) where
  state : ℕ → State E X a
  step : ∀ i, Step h cost i (state i)
  zero : (state 0).base.deleted = fun _ => ∅
  succ : ∀ i, state (i+1) = (step i).next hXE hDisj

private def assembly {E : Set ℕ} {X : Bool → Set ℕ} {a h : ℕ}
    {cost : Bool → ℕ} (hh : 1 ≤ h) (ha : a ∈ X true)
    (hXE : ∀ c, X c ⊆ E) (hDisj : ∀ c, Disjoint (X c) (X (!c)))
    (hr : ∀ c (K : ℕ), ∃ N, ∀ n ≥ N, K ≤ (reps h (X c) n).card)
    (hp : ∀ (c : Bool) (V T : Finset ℕ) (B : ℕ), T ⊆ V →
      ∃ w > h*B, Nonempty (Packet h (E \ X (!c)) (X c) V T w B)) :
    Assembly E X a h cost hXE hDisj where
  state := snapshots (cost:=cost) hh ha hXE hDisj hr hp
  step i := chooseStep hh hr hp i (snapshots (cost:=cost) hh ha hXE hDisj hr hp i)
  zero := by rfl
  succ := by intro i; rfl

variable {E : Set ℕ} {X : Bool → Set ℕ} {a h : ℕ} {cost : Bool → ℕ}
  {hXE : ∀ c, X c ⊆ E} {hDisj : ∀ c, Disjoint (X c) (X (!c))}

private theorem Assembly.next_last (q : Assembly E X a h cost hXE hDisj) (i : ℕ) :
    (q.state (i+1)).base.last = (q.step i).p.w := congrArg (fun st => st.base.last) (q.succ i)

private theorem Assembly.next_deleted (q : Assembly E X a h cost hXE hDisj) (i : ℕ) (c : Bool) :
    (q.state (i+1)).base.deleted c = (q.state i).base.deleted c ∪
      (if c = (schedule i).1 then (q.step i).p.del else ∅) :=
  (congrArg (fun st => st.base.deleted c) (q.succ i)).trans ((q.step i).p.next_del_eq hXE hDisj c)

private theorem Assembly.last_lt (q : Assembly E X a h cost hXE hDisj) (i : ℕ) :
    (q.state i).base.last < (q.state (i+1)).base.last := by
  rw [q.next_last]
  exact lt_of_le_of_lt (q.step i).p.Bprev (q.step i).p.after

private theorem Assembly.last_mono (q : Assembly E X a h cost hXE hDisj) :
    Monotone (fun i => (q.state i).base.last) :=
  monotone_nat_of_le_succ (fun i => (q.last_lt i).le)

private theorem Assembly.last_ge (q : Assembly E X a h cost hXE hDisj) (i : ℕ) :
    i ≤ (q.state i).base.last := by
  induction i with
  | zero => omega
  | succ i ih => have := q.last_lt i; omega

private theorem Assembly.Bmono (q : Assembly E X a h cost hXE hDisj) :
    Monotone (fun i => (q.step i).p.B) := by
  apply monotone_nat_of_le_succ
  intro i
  exact le_trans (q.step i).p.after.le
    (le_trans (le_of_eq (q.next_last i).symm) (q.step (i+1)).p.Bprev)

private theorem Assembly.wmono (q : Assembly E X a h cost hXE hDisj) :
    Monotone (fun i => (q.step i).p.w) := by
  apply monotone_nat_of_le_succ
  intro i
  exact le_trans (le_of_eq (q.next_last i).symm)
    (le_trans (q.step (i+1)).p.Bprev (q.step (i+1)).p.after.le)

private theorem Assembly.part_mono (q : Assembly E X a h cost hXE hDisj) (c : Bool) :
    Monotone (fun i => (q.state i).base.part c) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [q.succ]
  exact (q.step i).p.next_part_mono hXE hDisj c

private theorem Assembly.stable (q : Assembly E X a h cost hXE hDisj)
    (c : Bool) {i j x : ℕ} (hij : i ≤ j) (hx : x ≤ (q.state i).base.last) :
    x ∈ (q.state j).base.part c ↔ x ∈ (q.state i).base.part c := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [q.succ]
    change x ∈ ((q.step j).p.next hXE hDisj).part c ↔ _
    rw [(q.step j).p.next_part_le hXE hDisj c (le_trans hx (q.last_mono hij)), ih]

private def Assembly.limit (q : Assembly E X a h cost hXE hDisj) (c : Bool) :
    Set ℕ := {x | ∃ i, x ∈ (q.state i).base.part c}

private theorem Assembly.limit_eq (q : Assembly E X a h cost hXE hDisj) (c : Bool)
    {i x : ℕ} (hx : x ≤ (q.state i).base.last) : x ∈ q.limit c ↔ x ∈ (q.state i).base.part c := by
  constructor
  · rintro ⟨j,hj⟩
    exact (q.stable c (le_max_left i j) hx).mp (q.part_mono c (le_max_right i j) hj)
  · intro hm
    exact ⟨i,hm⟩

private theorem Assembly.next_eq (q : Assembly E X a h cost hXE hDisj) (c : Bool)
    {i x : ℕ} (hx : x ≤ (q.step i).p.w) :
    x ∈ q.limit c ↔ x ∈ ((q.step i).p.next hXE hDisj).part c := by
  have hx' : x ≤ (q.state (i+1)).base.last := le_trans hx (le_of_eq (q.next_last i).symm)
  simpa only [q.succ,Step.next] using q.limit_eq c hx'

private theorem Assembly.cover (q : Assembly E X a h cost hXE hDisj) :
    q.limit true ∪ q.limit false = E := by
  classical
  ext x
  constructor
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ((q.state i).base.mem_spec hi).1
    · exact ((q.state i).base.mem_spec hi).1
  · intro hx
    have hm : x ∈ initialSegment E (q.state x).base.last :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := q.last_ge x; omega),hx⟩
    rw [← (q.state x).base.cover] at hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact Or.inr ⟨x,hm⟩
    · exact Or.inl ⟨x,hm⟩

private theorem Assembly.disjoint (q : Assembly E X a h cost hXE hDisj) :
    Disjoint (q.limit true) (q.limit false) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i,hi⟩ ⟨j,hj⟩
  exact Finset.disjoint_left.mp (q.state (max i j)).base.disjoint
    (q.part_mono false (le_max_right i j) hj) (q.part_mono true (le_max_left i j) hi)

private def bad (h : ℕ) (X : Set ℕ) (n : ℕ) (D : Finset ℕ) : Finset (Finset ℕ) :=
  (reps h X n).filter (fun t => ∃ x ∈ D, x ∈ t)

private theorem bad_union_le {h n : ℕ} {X : Set ℕ} (D F : Finset ℕ) :
    (bad h X n (D ∪ F)).card ≤ (bad h X n D).card + (bad h X n F).card := by
  calc
    _ ≤ ((bad h X n D) ∪ (bad h X n F)).card := by
      apply Finset.card_le_card
      intro t ht
      simp only [bad, Finset.mem_filter, Finset.mem_union] at ht ⊢
      obtain ⟨hr,x,hx,ht⟩ := ht
      exact hx.elim (fun h => Or.inl ⟨hr,x,h,ht⟩) (fun h => Or.inr ⟨hr,x,h,ht⟩)
    _ ≤ _ := Finset.card_union_le _ _

private theorem bad_card {h c n : ℕ} {X : Set ℕ} (hc : ∀ n a, (incident h X n a).card ≤ c)
    (D : Finset ℕ) : (bad h X n D).card ≤ (D ∩ support h X n).card*c := by
  calc
    _ ≤ ((D ∩ support h X n).biUnion (incident h X n)).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨hr,x,hx,ht⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_inter.mpr ⟨hx,support_mem hr ht⟩,Finset.mem_filter.mpr ⟨hr,ht⟩⟩
    _ ≤ ∑ x ∈ D ∩ support h X n, (incident h X n x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ D ∩ support h X n, c := Finset.sum_le_sum (fun x _ => hc n x)
    _ = _ := by simp


private theorem Assembly.target (q : Assembly E X a h cost hXE hDisj) (hh : 1 ≤ h) (i : ℕ)
    (F G : Finset ℕ) (hF : ∀ x ∈ F, x ≤ (q.state i).base.last)
    (hG : ∀ x ∈ G, x ≤ (q.state i).base.last)
    (hG' : ∀ x ∈ G, x ∉ q.limit (schedule i).1) :
    Represents h ((q.limit (schedule i).1 \ (↑F : Set ℕ)) ∪ ↑G) (q.step i).p.w ↔
      (∃ x ∈ (test (q.state i).base a i).1, x ∉ F) ∨ ∃ x ∈ G, x ∉ (test (q.state i).base a i).2 := by
  have he := test_eligible (q.state i).base (q.state i).anchor i
  have hdis : Disjoint G ((q.state i).base.part (schedule i).1) :=
    Finset.disjoint_left.mpr (fun x hx hm => hG' x hx ⟨i,hm⟩)
  have ht := (q.step i).p.target hh hXE hDisj he.1 F G hF hG hdis
  rw [← ht]
  constructor <;> rintro ⟨f,hm,hsum⟩ <;> refine ⟨f,?_,hsum⟩
  · intro j
    rcases hm j with hx | hx
    · exact Or.inl ⟨(q.next_eq (schedule i).1 (tuple_le hsum j)).mp hx.1,hx.2⟩
    · exact Or.inr hx
  · intro j
    rcases hm j with hx | hx
    · exact Or.inl ⟨(q.next_eq (schedule i).1 (tuple_le hsum j)).mpr hx.1,hx.2⟩
    · exact Or.inr hx

private theorem Assembly.bad_total (q : Assembly E X a h cost hXE hDisj)
    (cc dd : Bool → ℕ) (hcost : ∀ c, cost c = cc c * dd c)
    (hc : ∀ c n x, (incident h (X c) n x).card ≤ cc c)
    (hd : ∀ c m n, m ≠ n → ((support h (X c) m) ∩ (support h (X c) n)).card ≤ dd c)
    (c : Bool) {n : ℕ} (hn : ∀ i, (schedule i).1 = c → (q.step i).p.w ≠ n) (j : ℕ) :
    (bad h (X c) n ((q.state j).base.deleted c)).card ≤ cost c*j := by
  induction j with
  | zero => simp [q.zero, bad]
  | succ j ih =>
    rw [q.next_deleted]
    by_cases hcol : c = (schedule j).1
    · rw [ite_eq_left hcol]
      have hdel : (bad h (X c) n (q.step j).p.del).card ≤ cost c := by
        have hsubset : (q.step j).p.del ∩ support h (X c) n ⊆
            support h (X c) (q.step j).p.w ∩ support h (X c) n := by
          intro x hx
          have hd' := ((q.step j).p.del_spec (Finset.mem_inter.mp hx).1).1
          exact Finset.mem_inter.mpr ⟨by simpa only [hcol] using hd', (Finset.mem_inter.mp hx).2⟩
        calc
          _ ≤ ((q.step j).p.del ∩ support h (X c) n).card*cc c := bad_card (hc c) _
          _ ≤ dd c * cc c := Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hsubset)
            (hd c _ _ (hn j hcol.symm)))
          _ = cost c := by rw [hcost, Nat.mul_comm]
      -- Using the equality to simplify only the conditional, not the dependent color.
      have hle := Nat.add_le_add ih hdel
      -- The conditional was rewritten above; color congruence is immediate.
      have hle' := (bad_union_le (h:=h) (X:=X c) (n:=n) ((q.state j).base.deleted c) (q.step j).p.del)
      calc
        _ ≤ cost c*j+cost c := by
          exact le_trans hle' hle
        _ = _ := by rw [Nat.mul_add]; simp
    · rw [ite_eq_right hcol,Finset.union_empty]
      exact le_trans ih (Nat.mul_le_mul_left _ (Nat.le_succ _))

private theorem Assembly.off_target (q : Assembly E X a h cost hXE hDisj)
    (cc dd : Bool → ℕ) (hcost : ∀ c, cost c = cc c * dd c)
    (hc : ∀ c n x, (incident h (X c) n x).card ≤ cc c)
    (hd : ∀ c m n, m ≠ n → ((support h (X c) m) ∩ (support h (X c) n)).card ≤ dd c)
    (c : Bool) (F G : Finset ℕ) {n : ℕ}
    (hn : ∀ i, (schedule i).1 = c → (q.step i).p.w ≠ n)
    (hbig : (q.step (cc c*F.card)).p.B ≤ n) :
    Represents h ((q.limit c \ (↑F : Set ℕ)) ∪ ↑G) n := by
  classical
  have existsj : ∃ j, n < (q.step j).p.B := ⟨n+1,lt_of_lt_of_le (by omega) (q.step (n+1)).cap⟩
  let j := Nat.find existsj
  have hj : n < (q.step j).p.B := Nat.find_spec existsj
  have hjlarge : cc c*F.card < j := by
    by_contra! hle
    have hle' : (q.step j).p.B ≤ (q.step (cc c*F.card)).p.B := q.Bmono hle
    exact (not_lt_of_ge (le_trans hle' hbig)) hj
  have hrep : (cost c+1)*j ≤ (reps h (X c) n).card := by
    have hj0 : 0 < j := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
    have hk' : k < Nat.find existsj := by change k < j; omega
    have hb : (q.step k).p.B ≤ n := Nat.le_of_not_gt (Nat.find_min existsj hk')
    rw [hk]
    exact (q.step k).plenty c n hb
  have hbadD := q.bad_total cc dd hcost hc hd c hn j
  have hbadF : (bad h (X c) n F).card ≤ cc c*F.card := by
    calc
      _ ≤ (F ∩ support h (X c) n).card*cc c := bad_card (hc c) _
      _ ≤ F.card*cc c := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_left)
      _ = _ := Nat.mul_comm _ _
  have hbad : (bad h (X c) n ((q.state j).base.deleted c ∪ F)).card < (reps h (X c) n).card := by
    have hle := le_trans (bad_union_le (h:=h) (X:=X c) (n:=n) ((q.state j).base.deleted c) F)
      (Nat.add_le_add hbadD hbadF)
    rw [Nat.add_mul, one_mul] at hrep
    omega
  have hdiff : ((reps h (X c) n) \ (bad h (X c) n ((q.state j).base.deleted c ∪ F))).Nonempty := by
    by_contra! hh
    have hsub : reps h (X c) n ⊆ bad h (X c) n ((q.state j).base.deleted c ∪ F) := by
      intro r hr
      by_contra hnot
      have hm : r ∈ (reps h (X c) n) \ (bad h (X c) n ((q.state j).base.deleted c ∪ F)) :=
        Finset.mem_sdiff.mpr ⟨hr,hnot⟩
      rw [hh] at hm
      exact Finset.notMem_empty _ hm
    exact (not_le_of_gt hbad) (Finset.card_le_card hsub)
  obtain ⟨r,hr⟩ := hdiff
  obtain ⟨hrr,hrbad⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hrmem,hrcard,hrsum⟩ := mem_reps.mp hrr
  apply finset_rep hrcard hrsum
  intro x hx
  have hnot : x ∉ (q.state j).base.deleted c ∪ F := by
    intro hxx
    exact hrbad (Finset.mem_filter.mpr ⟨hrr,⟨x,hxx,hx⟩⟩)
  have hD : x ∉ (q.state j).base.deleted c := fun hx => hnot (Finset.mem_union_left _ hx)
  have hxF : x ∉ F := fun hx => hnot (Finset.mem_union_right _ hx)
  have hxle : x ≤ (q.step j).p.B := le_trans (hrmem x hx).2 hj.le
  have hDnew : x ∉ (q.state (j+1)).base.deleted c := by
    rw [q.next_deleted]
    intro hx'
    rcases Finset.mem_union.mp hx' with hx' | hx'
    · exact hD hx'
    · by_cases hcol : c = (schedule j).1
      · rw [ite_eq_left hcol] at hx'
        exact (not_lt_of_ge hxle) ((q.step j).p.del_spec hx').2.1
      · rw [ite_eq_right hcol] at hx'
        exact Finset.notMem_empty _ hx'
  refine Or.inl ⟨⟨j+1,?_⟩,hxF⟩
  apply (q.state (j+1)).base.reservoir c x (hrmem x hx).1 _ hDnew
  rw [q.next_last]
  exact le_trans hxle (q.step j).p.after.le

private theorem Assembly.fair (q : Assembly E X a h cost hXE hDisj)
    (c : Bool) (I J : Finset ℕ) (hI : ∀ x ∈ I, x ∈ q.limit c)
    (hJ : ∀ x ∈ J, x ∉ q.limit c) (hc : I.card = J.card + score c) (N : ℕ) :
    ∃ i ≥ N, (schedule i).1 = c ∧ test (q.state i).base a i = (I,J) := by
  classical
  obtain ⟨i,hi,ht⟩ := schedule_fair c I J (max N (max (I.sup id) (J.sup id)))
  have hiI : ∀ x ∈ I, x ≤ (q.state i).base.last := by
    intro x hx
    exact le_trans (Finset.le_sup (f:=id) hx) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans hi (q.last_ge i))))
  have hiJ : ∀ x ∈ J, x ≤ (q.state i).base.last := by
    intro x hx
    exact le_trans (Finset.le_sup (f:=id) hx) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans hi (q.last_ge i))))
  have he : eligible (q.state i).base c I J :=
    ⟨fun x hx => (q.limit_eq c (hiI x hx)).mp (hI x hx),
      fun x hx => ⟨fun hm => hJ x hx ⟨i,hm⟩,hiJ x hx⟩,hc⟩
  refine ⟨i,le_trans (le_max_left _ _) hi,congrArg Prod.fst ht,?_⟩
  simp [test,ht,he]

private theorem Assembly.oscillation (q : Assembly E X a h cost hXE hDisj)
    (hh : 1 ≤ h) (cc dd : Bool → ℕ) (hcost : ∀ c, cost c = cc c * dd c)
    (hc : ∀ c n x, (incident h (X c) n x).card ≤ cc c)
    (hd : ∀ c m n, m ≠ n → ((support h (X c) m) ∩ (support h (X c) n)).card ≤ dd c)
    (c : Bool) : Oscillation h (score c) (q.limit c) := by
  classical
  intro F G hF hG
  have hG' : ∀ x ∈ G, x ∉ q.limit c :=
    fun x hx hx' => Set.disjoint_left.mp hG hx hx'
  let C := max (F.sup id) (G.sup id)
  have hFsmall : ∀ i ≥ C, ∀ x ∈ F, x ≤ (q.state i).base.last := by
    intro i hi x hx
    exact le_trans (Finset.le_sup (f:=id) hx) (le_trans (le_max_left _ _) (le_trans hi (q.last_ge i)))
  have hGsmall : ∀ i ≥ C, ∀ x ∈ G, x ≤ (q.state i).base.last := by
    intro i hi x hx
    exact le_trans (Finset.le_sup (f:=id) hx) (le_trans (le_max_right _ _) (le_trans hi (q.last_ge i)))
  constructor
  · rintro ⟨M,hM⟩
    by_contra! hcard
    obtain ⟨I,hIF,hIc⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨i,hi,hcolor,ht⟩ := q.fair c I G (fun x hx => hF (hIF hx)) hG' hIc (max C M)
    have hiC : C ≤ i := le_trans (le_max_left _ _) hi
    have hwM : M ≤ (q.step i).p.w := le_trans (le_max_right _ _) (le_trans hi
      (le_trans (q.step i).cap (q.step i).p.after.le))
    have hg : ∀ x∈G, x∉q.limit (schedule i).1 := by rw [hcolor]; exact hG'
    have hrep : Represents h ((q.limit (schedule i).1 \ (↑F : Set ℕ)) ∪ ↑G) (q.step i).p.w := by
      rw [congrArg q.limit hcolor]
      exact hM _ hwM
    have hbad := (q.target hh i F G (hFsmall i hiC) (hGsmall i hiC) hg).mp hrep
    rw [ht] at hbad
    rcases hbad with ⟨x,hx,hxF⟩ | ⟨x,hx,hxG⟩
    · exact hxF (hIF hx)
    · exact hxG hx
  · intro hcard
    refine ⟨max ((q.step C).p.w+1) ((q.step (cc c*F.card)).p.B),?_⟩
    intro n hn
    by_cases hw : ∃ i, (schedule i).1 = c ∧ (q.step i).p.w = n
    · obtain ⟨i, hcolor, rfl⟩ := hw
      have hi : C ≤ i := by
        by_contra! hi
        have hle : (q.step i).p.w ≤ (q.step C).p.w := q.wmono hi.le
        have hn' := le_trans (le_max_left ((q.step C).p.w+1) ((q.step (cc c*F.card)).p.B)) hn
        omega
      have hg : ∀ x∈G, x∉q.limit (schedule i).1 := by rw [hcolor]; exact hG'
      have hrep : Represents h ((q.limit (schedule i).1 \ (↑F : Set ℕ)) ∪ ↑G) (q.step i).p.w := by
        apply (q.target hh i F G (hFsmall i hi) (hGsmall i hi) hg).mpr
        by_contra! hbad
        have hI : (test (q.state i).base a i).1 ⊆ F := hbad.1
        have hJ : G ⊆ (test (q.state i).base a i).2 := hbad.2
        have hc' := (test_eligible (q.state i).base (q.state i).anchor i).2.2
        rw [hcolor] at hc'
        have hI' := Finset.card_le_card hI
        have hJ' := Finset.card_le_card hJ
        omega
      rw [congrArg q.limit hcolor] at hrep
      exact hrep
    · apply q.off_target cc dd hcost hc hd c F G (fun i hi hwi => hw ⟨i,hi,hwi⟩)
      exact le_trans (le_max_right _ _) hn

end
end PartitionAssembly

noncomputable section

/-- Two-reservoir deterministic construction of a simultaneous absolutely
    oscillating partition of the host, conditional on the packet lemma. -/
theorem partition_of_packets {E : Set ℕ} {X : Bool → Set ℕ} {h : ℕ}
    (hh : 3≤h) (hXE : ∀ c, X c ⊆ E) (hDisj : ∀ c, Disjoint (X c) (X (!c)))
    (hr : ∀ c, Reservoir h (X c))
    (hp : ∀ (c : Bool) (V T : Finset ℕ) (B : ℕ), T ⊆ V →
      ∃ w > h*B, Nonempty (Packet h (E \ X (!c)) (X c) V T w B)) :
    ∃ A B : Set ℕ, A∪B=E ∧ Disjoint A B ∧ Oscillation h 1 A ∧ Oscillation h 0 B := by
  classical
  let hr' (c : Bool) := (hr c).1
  let cc (c : Bool) := (hr c).2.1.choose
  let dd (c : Bool) := (hr c).2.2.1.choose
  let cost (c : Bool) := cc c * dd c
  have hc : ∀ c n x, (incident h (X c) n x).card ≤ cc c :=
    fun c => (hr c).2.1.choose_spec
  have hd : ∀ c m n, m ≠ n → ((support h (X c) m) ∩ (support h (X c) n)).card ≤ dd c :=
    fun c => (hr c).2.2.1.choose_spec
  obtain ⟨N,hN⟩ := hr' true 1
  have hN' := hN N le_rfl
  obtain ⟨r,hr'⟩ := Finset.card_pos.mp (by omega : 0 < (reps h (X true) N).card)
  obtain ⟨hrm,hrc,_⟩ := PartitionAssembly.mem_reps.mp hr'
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < r.card)
  have haX := (hrm a ha).1
  let q : PartitionAssembly.Assembly E X a h cost hXE hDisj :=
    PartitionAssembly.assembly (by omega) haX hXE hDisj (fun c => (hr c).1) hp
  refine ⟨q.limit true,q.limit false,q.cover,q.disjoint,?_,?_⟩
  · simpa [PartitionAssembly.score] using q.oscillation (by omega) cc dd (fun _ => rfl) hc hd true
  · simpa [PartitionAssembly.score] using q.oscillation (by omega) cc dd (fun _ => rfl) hc hd false

end
end SquarefreeOscillation
