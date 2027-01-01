module
public import problems.erdos_nathanson_squarefree_oscillation.lean.PacketAssemble
@[expose] public section

namespace SquarefreeOscillation
open scoped BigOperators
noncomputable section

/-- A finite colored prefix with protected sparse reservoirs. -/
structure PartState (E : Set ℕ) (X : Bool → Set ℕ) where
  last : ℕ
  part : Bool → Finset ℕ
  deleted : Bool → Finset ℕ
  cover : part false ∪ part true = initialSegment E last
  disjoint : Disjoint (part false) (part true)
  reservoir : ∀ c x, x∈X c → x≤last → x∉deleted c → x∈part c
  dbound : ∀ c x, x∈deleted c → x≤last

theorem PartState.mem_spec {E : Set ℕ} {X : Bool → Set ℕ} (st : PartState E X)
    {c x} (hx : x∈st.part c) : x∈E ∧ x≤ st.last := by
  have H : x∈st.part false ∪ st.part true := by
    cases c with
    | false => exact Finset.mem_union.mpr (Or.inl hx)
    | true => exact Finset.mem_union.mpr (Or.inr hx)
  rw [st.cover] at H
  simp only [initialSegment,Finset.mem_filter,Finset.mem_range] at H
  exact ⟨H.2,by omega⟩

theorem PartState.other {E : Set ℕ} {X : Bool → Set ℕ} (st : PartState E X)
    {c x} (hx : x∈E) (hl : x≤ st.last) (hn : x∉st.part c) :
    x∈st.part (!c) := by
  have H : x∈initialSegment E st.last := by
    simp [initialSegment,hx, Nat.lt_succ_of_le hl]
  rw [← st.cover] at H
  have hu := Finset.mem_union.mp H
  cases c <;> simp_all

def partInitial (E : Set ℕ) (X : Bool → Set ℕ) (L : ℕ)
    (hXE : ∀ c, X c ⊆ E) (hDisj : ∀ c, Disjoint (X c) (X (!c))) :
    PartState E X := by
  classical
  let R := initialSegment E L
  let S := initialSegment (X true) L
  have hsub : S⊆R := by
    intro x hx
    simp only [S,R,initialSegment,Finset.mem_filter] at hx ⊢
    exact ⟨hx.1,hXE true hx.2⟩
  refine {
    last := L
    part := fun c => if c then S else R \ S
    deleted := fun _ => ∅
    cover := ?_
    disjoint := ?_
    reservoir := ?_
    dbound := by simp
  }
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hh|hh)
      · exact hh.1
      · exact hsub hh
    · intro hx
      by_cases hs : x∈S
      · exact Or.inr hs
      · exact Or.inl ⟨hx,hs⟩
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    exact Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp hx).2 hy)
  · intro c x hx hl _
    cases c with
    | true => simpa [S, initialSegment,Nat.lt_succ_of_le hl] using hx
    | false =>
      simp only [Bool.false_eq_true,ite_false,Finset.mem_sdiff]
      have hR : x∈R := by simp [R,initialSegment, hXE false hx,Nat.lt_succ_of_le hl]
      refine ⟨hR,?_⟩
      intro hS
      have hX : x∈X true := (Finset.mem_filter.mp hS).2
      exact Set.disjoint_left.mp (hDisj false) hx hX

/-- A target stage has a packet relative to the opposite-reservoir-free host. -/
structure PartStep (h : ℕ) {E : Set ℕ} {X : Bool → Set ℕ}
    (st : PartState E X) (c : Bool) (T : Finset ℕ) where
  B : ℕ
  w : ℕ
  Bprev : st.last≤B
  large : h*B<w
  after : B<w
  pkt : Packet h (E \ X (!c)) (X c) (Finset.range (st.last+1)) T w B

namespace PartStep
variable {h : ℕ} {E : Set ℕ} {X : Bool → Set ℕ}
  {st : PartState E X} {c : Bool} {T : Finset ℕ}

def add (p : PartStep h st c T) : Finset ℕ := Finset.univ.biUnion p.pkt.block

def del (p : PartStep h st c T) : Finset ℕ := (support h (X c) p.w).filter (p.B < ·)

def newOwn (p : PartStep h st c T) : Finset ℕ :=
  (((initialSegment (X c) p.w).filter (st.last < ·)) \ p.del) ∪ p.add

def whole (p : PartStep h st c T) : Finset ℕ :=
  (initialSegment E p.w).filter (st.last < ·)

def fill (p : PartStep h st c T) : Finset ℕ := p.whole \ p.newOwn

theorem add_spec (p : PartStep h st c T) {x : ℕ} (hx : x∈p.add) :
    x∈E ∧ x∉X c ∧ x∉X (!c) ∧ p.B<x ∧ x≤p.w := by
  obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨he,hX,_,hB⟩ := p.pkt.fresh b x hb
  have hsum := p.pkt.sum_block b
  have hle : x ≤ ∑ y∈p.pkt.block b,y :=
    Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hb
  exact ⟨he.1,hX,he.2,hB,by omega⟩

theorem del_spec (p : PartStep h st c T) {x : ℕ} (hx : x∈p.del) :
    x∈support h (X c) p.w ∧ p.B<x ∧ x≤p.w := by
  obtain ⟨hh,hB⟩ := Finset.mem_filter.mp hx
  obtain ⟨t,ht,hxt⟩ := Finset.mem_biUnion.mp hh
  have hinit := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1 hxt
  simp only [initialSegment,Finset.mem_filter,Finset.mem_range] at hinit
  exact ⟨hh,hB,by omega⟩

theorem mem_newOwn (p : PartStep h st c T) {x : ℕ} :
    x∈p.newOwn ↔ ((x∈X c ∧ st.last<x ∧ x≤p.w ∧ x∉p.del) ∨ x∈p.add) := by
  simp [newOwn,initialSegment,and_assoc,and_comm,and_left_comm]

theorem newOwn_gt (p : PartStep h st c T) {x : ℕ} (hx : x∈p.newOwn) :
    st.last<x := by
  rcases p.mem_newOwn.mp hx with hh|ha
  · exact hh.2.1
  · exact p.Bprev.trans_lt (p.add_spec ha).2.2.2.1

theorem fill_gt (p : PartStep h st c T) {x : ℕ} (hx : x∈p.fill) :
    st.last<x := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2

theorem newOwn_sub (p : PartStep h st c T) (hXE : ∀ c, X c⊆E) :
    p.newOwn ⊆ p.whole := by
  intro x hx
  have hlast := p.newOwn_gt hx
  have ex : x∈E ∧ x≤p.w := by
    rcases p.mem_newOwn.mp hx with hh|ha
    · exact ⟨hXE c hh.1,hh.2.2.1⟩
    · exact ⟨(p.add_spec ha).1,(p.add_spec ha).2.2.2.2⟩
  simp [whole,initialSegment,ex.1,Nat.lt_succ_of_le ex.2,hlast]

def nextPart (p : PartStep h st c T) (d : Bool) : Finset ℕ :=
  st.part d ∪ (if d=c then p.newOwn else p.fill)

def nextDel (p : PartStep h st c T) (d : Bool) : Finset ℕ :=
  st.deleted d ∪ (if d=c then p.del else ∅)

theorem nextPart_le (p : PartStep h st c T) (d : Bool) {x : ℕ} (hx : x≤ st.last) :
    x∈p.nextPart d ↔ x∈st.part d := by
  have hn : x∉p.newOwn := fun h => (Nat.not_lt_of_ge hx) (p.newOwn_gt h)
  have hf : x∉p.fill := fun h => (Nat.not_lt_of_ge hx) (p.fill_gt h)
  by_cases hd : d=c <;> simp [nextPart,hd,hn,hf]

/-- Assign the target color only its surviving own reservoir and fresh packets
in the new interval; assign every remaining host element to the other color. -/
def next (p : PartStep h st c T) (hXE : ∀ d, X d⊆E)
    (hDisj : ∀ d, Disjoint (X d) (X (!d))) : PartState E X := by
  classical
  refine {
    last := p.w
    part := p.nextPart
    deleted := p.nextDel
    cover := ?_
    disjoint := ?_
    reservoir := ?_
    dbound := ?_
  }
  · have Hnf : p.newOwn ∪ p.fill = p.whole := by
      ext x
      simp only [fill,Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (hh|hh)
        · exact p.newOwn_sub hXE hh
        · exact hh.1
      · intro hh
        by_cases hx : x∈p.newOwn
        · exact Or.inl hx
        · exact Or.inr ⟨hh,hx⟩
    have Hwhole : initialSegment E st.last ∪ p.whole = initialSegment E p.w := by
      ext x
      simp only [whole,Finset.mem_union,initialSegment,Finset.mem_filter,Finset.mem_range]
      have hle := p.Bprev.trans (Nat.le_of_lt p.after)
      constructor
      · rintro (hh|hh)
        · exact ⟨by omega,hh.2⟩
        · exact hh.1
      · intro hh
        by_cases hx : x≤ st.last
        · exact Or.inl ⟨by omega,hh.2⟩
        · exact Or.inr ⟨hh,by omega⟩
    have He : p.nextPart false ∪ p.nextPart true =
        (st.part false ∪ st.part true) ∪ (p.newOwn ∪ p.fill) := by
      cases c <;> simp [nextPart,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
    rw [He,st.cover,Hnf,Hwhole]
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    by_cases hle : x≤ st.last
    · exact Finset.disjoint_left.mp st.disjoint
        ((p.nextPart_le false hle).mp hx) ((p.nextPart_le true hle).mp hy)
    · have hnot (d) : x∉st.part d := fun hh => hle (st.mem_spec hh).2
      cases c
      · simp [nextPart,hnot] at hx hy
        exact (Finset.mem_sdiff.mp hy).2 hx
      · simp [nextPart,hnot] at hx hy
        exact (Finset.mem_sdiff.mp hx).2 hy
  · intro d x hx hxw hnd
    by_cases hxold : x≤ st.last
    · apply Finset.mem_union.mpr
      left
      exact st.reservoir d x hx hxold
        (fun h => hnd (Finset.mem_union.mpr (Or.inl h)))
    · have hxgt : st.last<x := by omega
      apply Finset.mem_union.mpr
      right
      by_cases hdc : d=c
      · subst d
        rw [ite_eq_left rfl]
        apply p.mem_newOwn.mpr
        exact Or.inl ⟨hx,hxgt,hxw,fun h => hnd
          (Finset.mem_union.mpr (Or.inr (by simpa using h)))⟩
      · rw [ite_eq_right hdc]
        have he : d= !c := by cases d <;> cases c <;> simp_all
        apply Finset.mem_sdiff.mpr
        refine ⟨?_,?_⟩
        · simp [whole,initialSegment,hXE d hx,Nat.lt_succ_of_le hxw,hxgt]
        · intro hn
          rcases p.mem_newOwn.mp hn with hh|hh
          · exact Set.disjoint_left.mp (hDisj c) hh.1 (he ▸ hx)
          · exact (p.add_spec hh).2.2.1 (he ▸ hx)
  · intro d x hx
    rcases Finset.mem_union.mp hx with hh|hh
    · exact (st.dbound d x hh).trans (p.Bprev.trans (Nat.le_of_lt p.after))
    · have hdel : x∈p.del := by
        by_cases hdc : d=c <;> simp_all
      exact (p.del_spec hdel).2.2

theorem next_part_le (p : PartStep h st c T) (hXE : ∀d,X d⊆E)
    (hDisj : ∀d,Disjoint (X d) (X (!d))) (d : Bool) {x : ℕ} (hx : x≤ st.last) :
    x∈(p.next hXE hDisj).part d ↔ x∈st.part d := p.nextPart_le d hx

theorem next_part_mono (p : PartStep h st c T) (hXE : ∀d,X d⊆E)
    (hDisj : ∀d,Disjoint (X d) (X (!d))) (d : Bool) :
    st.part d ⊆ (p.next hXE hDisj).part d := by
  intro x hx
  exact Finset.mem_union.mpr (Or.inl hx)

theorem next_del_eq (p : PartStep h st c T) (hXE : ∀d,X d⊆E)
    (hDisj : ∀d,Disjoint (X d) (X (!d))) (d : Bool) :
    (p.next hXE hDisj).deleted d = st.deleted d ∪ (if d=c then p.del else ∅) := rfl

theorem next_del_mono (p : PartStep h st c T) (hXE : ∀d,X d⊆E)
    (hDisj : ∀d,Disjoint (X d) (X (!d))) (d : Bool) :
    st.deleted d ⊆ (p.next hXE hDisj).deleted d := by
  intro x hx
  exact Finset.mem_union.mpr (Or.inl hx)

theorem next_own_new (p : PartStep h st c T) (hXE : ∀d,X d⊆E)
    (hDisj : ∀d,Disjoint (X d) (X (!d))) {x : ℕ} (hx : st.last<x) :
    x∈(p.next hXE hDisj).part c ↔
      ((x∈X c ∧ x≤p.w ∧ x∉p.del) ∨ x∈p.add) := by
  have hprev : x∉st.part c := fun hm => (Nat.not_le_of_lt hx) (st.mem_spec hm).2
  change x∈p.nextPart c ↔ _
  simp [nextPart,hprev,p.mem_newOwn,hx]

end PartStep
end
end SquarefreeOscillation
