module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import problems.zarankiewicz_rl_14x4.lean.reduction

/-!
# Grounding a matching in an admissible order

An active matching is represented by its used cells, with mates supplied
by the board. The order condition on a single addition is tested before
the new pair becomes active. Only a genuine complementary rectangle may
activate two pairs at once. We prove that carrying out this process to
saturation is exact, with the final orthogonality test still required.
-/

@[expose] public section

namespace ZarankiewiczRL

open Finset
variable {m : ℕ}

abbrev Used (m : ℕ) := Finset (Cell m)
abbrev Rows (m : ℕ) := Finset (Fin m)

def ends (d : Board m) : Used m := univ.filter fun x => 1 < d x

/-- Connectivity to the grounded symbol using only currently active pairs.
Neither future pair endpoints nor dots are holes in this test. -/
inductive Reach (d : Board m) (U : Used m) : Cell m → Cell m → Prop where
  | line {x y : Cell m} : Line x y → Reach d U x y
  | symm {x y : Cell m} : Reach d U x y → Reach d U y x
  | flip {x y : Cell m} : Reach d U (corner x y) (corner y x) → Reach d U x y
  | active {x y : Cell m} : Pair d x y → x ∈ U → y ∈ U → Reach d U x y
  | push {x y z : Cell m} : Pair d x y → x ∈ U → y ∈ U →
      Reach d U x z → Reach d U y z

/-- The diagonal xy, together with the other diagonal if b is true. -/
def put (U : Used m) (x y : Cell m) (b : Bool) : Used m :=
  insert x (insert y (if b then insert (corner x y) (insert (corner y x) U) else U))

structure Move (d : Board m) (U : Used m) (x y : Cell m) (b : Bool) : Prop where
  selected : Pair d x y
  left : x ∉ U
  right : y ∉ U
  rule : if b then ¬Line x y ∧ Pair d (corner x y) (corner y x) ∧
    corner x y ∉ U ∧ corner y x ∉ U else Reach d U x y

inductive History (d : Board m) : Used m → Prop where
  | start : History d ∅
  | step {U : Used m} {x y : Cell m} {b : Bool} :
      History d U → Move d U x y b → History d (put U x y b)

variable {d : Board m} {U V : Used m} {x y : Cell m} {b : Bool}

theorem mem_put {z : Cell m} :
    z ∈ put U x y b ↔ z = x ∨ z = y ∨
      (b = true ∧ (z = corner x y ∨ z = corner y x)) ∨ z ∈ U := by
  cases b <;> simp [put, or_assoc]

theorem subset_put (U : Used m) (x y : Cell m) (b : Bool) : U ⊆ put U x y b :=
  fun _ h => mem_put.mpr (Or.inr (Or.inr (Or.inr h)))

theorem Move.strict (h : Move d U x y b) : U ⊂ put U x y b :=
  (ssubset_iff_of_subset (subset_put U x y b)).mpr ⟨x,mem_put.mpr (.inl rfl),h.left⟩

theorem Move.card (h : Move d U x y b) :
    (put U x y b).card = U.card + (if b then 4 else 2) := by
  have n := h.selected.2.2
  have a := h.left
  have c := h.right
  cases b with
  | false => simp [put, n, a, c, card_insert_of_notMem]
  | true =>
    obtain ⟨l,p,hu,hv⟩ := h.rule
    have xr : x.1 ≠ y.1 := fun e => l (.inl e)
    have xc : x.2 ≠ y.2 := fun e => l (.inr e)
    have ex : x ≠ corner x y := fun e => by have h1 := congrArg Prod.snd e; exact xc h1
    have ey : y ≠ corner y x := fun e => by have h1 := congrArg Prod.snd e.symm; exact xc h1
    have fx : x ≠ corner y x := fun e => by have h1 := congrArg Prod.fst e; exact xr h1
    have fy : y ≠ corner x y := fun e => by have h1 := congrArg Prod.fst e.symm; exact xr h1
    have pv := p.2.2
    simp [put, n, a, c, ex, ey, fx, fy, pv, hu, hv, card_insert_of_notMem]

theorem Reach.mono (h : Reach d U x y) (e : U ⊆ V) : Reach d V x y := by
  induction h with
  | line l => exact .line l
  | symm _ ih => exact .symm ih
  | flip _ ih => exact .flip ih
  | active p a c => exact .active p (e a) (e c)
  | push p a c _ ih => exact .push p (e a) (e c) ih

/-- Every used cell is one end of a legitimately certified active pair. -/
def Justified (d : Board m) (U : Used m) : Prop :=
  ∀ x ∈ U, ∃ y ∈ U, Pair d x y ∧ Ground d x y

theorem Justified.closed (h : Justified d U) (s : Simple d)
    (p : Pair d x y) (a : x ∈ U) : y ∈ U ∧ Ground d x y := by
  obtain ⟨z,hz,q,g⟩ := h x a
  obtain rfl := s.unique p q
  exact ⟨hz,g⟩

theorem Reach.sound (r : Reach d U x y) (s : Simple d) (h : Justified d U) :
    Ground d x y := by
  induction r with
  | line l => exact .line l
  | symm _ ih => exact .symm ih
  | flip _ ih => exact .flip ih
  | active p a _ => exact (h.closed s p a).2
  | push p a _ _ ih => exact .subst p (h.closed s p a).2 ih

theorem History.justified (h : History d U) (s : Simple d) : Justified d U := by
  induction h with
  | start => simp [Justified]
  | @step U x y b _ a ih =>
    have g : Ground d x y := by
      cases b
      · exact Reach.sound a.rule s ih
      · exact .block a.selected a.rule.2.1
    intro z hmem
    rcases mem_put.mp hmem with rfl | rfl | ⟨rfl,hz⟩ | prior
    · exact ⟨y,mem_put.mpr (.inr (.inl rfl)),a.selected,g⟩
    · exact ⟨x,mem_put.mpr (.inl rfl),a.selected.symm,g.symm⟩
    · have p := a.rule.2.1
      rcases hz with rfl | rfl
      · exact ⟨_,mem_put.mpr (.inr (.inr (.inl ⟨rfl,.inr rfl⟩))),p,g.other⟩
      · exact ⟨_,mem_put.mpr (.inr (.inr (.inl ⟨rfl,.inl rfl⟩))),p.symm,g.other.symm⟩
    · obtain ⟨w,hw,q,f⟩ := ih z prior
      exact ⟨w,subset_put U _ _ _ hw,q,f⟩

def Stopped (d : Board m) (U : Used m) : Prop := ∀ x y b, ¬Move d U x y b

theorem exists_stopped (d : Board m) : ∃ U, History d U ∧ Stopped d U := by
  classical
  let L := (univ : Used m).powerset.filter (History d)
  have incl (W : Used m) (h : History d W) : W ∈ L :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩
  obtain ⟨U,hu,hmax⟩ := exists_max_image L Finset.card ⟨∅,incl _ .start⟩
  have history := (mem_filter.mp hu).2
  refine ⟨U,history,?_⟩
  intro x y b step
  exact (card_lt_card step.strict).not_ge (hmax _ (incl _ (.step history step)))

theorem Stopped.includes (stop : Stopped d U) (s : Simple d) (h : History d U)
    (p : Pair d x y) (g : Reach d U x y) : x ∈ U := by
  by_contra hx
  have hy : y ∉ U := fun a => hx ((h.justified s).closed s p.symm a).1
  exact stop x y false ⟨p,hx,hy,g⟩

theorem Stopped.block (stop : Stopped d U) (s : Simple d) (h : History d U)
    (p : Pair d x y) (q : Pair d (corner x y) (corner y x)) : Reach d U x y := by
  by_cases a : Line x y
  · exact .line a
  by_cases hx : x ∈ U
  · exact .active p hx ((h.justified s).closed s p hx).1
  have hy : y ∉ U := fun c => hx ((h.justified s).closed s p.symm c).1
  by_cases hc : corner x y ∈ U
  · exact .flip (.active q hc ((h.justified s).closed s q hc).1)
  have hd : corner y x ∉ U := fun c => hc ((h.justified s).closed s q.symm c).1
  exact (stop x y true ⟨p,hx,hy,a,q,hc,hd⟩).elim

theorem Ground.reach (g : Ground d x y) (f : Full d) (s : Simple d)
    (h : History d U) (stop : Stopped d U) : Reach d U x y := by
  induction g with
  | line l => exact .line l
  | hole hx => exact (f _ hx).elim
  | symm _ ih => exact .symm ih
  | flip _ ih => exact .flip ih
  | block p q => exact stop.block s h p q
  | subst p _ _ i j =>
    exact .push p (stop.includes s h p i) (stop.includes s h p.symm i.symm) j

theorem activation_iff (s : Simple d) (f : Full d) :
    Grounded d ↔ History d (ends d) ∧ ∀ x y, Reach d (ends d) x y := by
  constructor
  · intro g
    obtain ⟨U,h,stop⟩ := exists_stopped d
    have r := fun x y => (g x y).reach f s h stop
    have e : U = ends d := by
      ext x
      constructor
      · intro a
        obtain ⟨_,_,p,_⟩ := h.justified s x a
        exact mem_filter.mpr ⟨mem_univ _,p.1⟩
      · intro a
        obtain ⟨y,p,_⟩ := s.mate (mem_filter.mp a).2
        exact stop.includes s h p (r x y)
    rw [← e]
    exact ⟨h,r⟩
  · rintro ⟨h,r⟩ x y
    exact (r x y).sound s (h.justified s)

end ZarankiewiczRL
