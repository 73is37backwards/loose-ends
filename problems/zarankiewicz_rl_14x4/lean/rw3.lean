module

public import problems.zarankiewicz_rl_14x4.lean.defs

/-!
# Grounded rectangles and the two certification relations

A literal two-relation formulation of the least closure. The tag true is
identification, false is orthogonality. The value of the opposite diagonal
is not copied: rectangle transfer certifies the prescribed value on its
own diagonal. We prove that all rectangle facts are grounded if and only
if the strengthened admissibility conditions hold.
-/

@[expose] public section

namespace ZarankiewiczRL

variable {m : ℕ}

def prescribed (d : Board m) (x y : Cell m) : Bool := decide (Same d x y)

/-- The inductive type enforces the least, not an arbitrary, fixed point. -/
inductive Derives (d : Board m) : Bool → Cell m → Cell m → Prop where
  | refl {x : Cell m} : d x ≠ 0 → Derives d true x x
  | symm {b : Bool} {x y : Cell m} : Derives d b x y → Derives d b y x
  | trans {x y z : Cell m} :
      Derives d true x y → Derives d true y z → Derives d true x z
  | saturate {x y u v : Cell m} :
      Derives d true x u → Derives d true y v → Derives d false u v → Derives d false x y
  | line {x y : Cell m} : d x ≠ 0 → d y ≠ 0 → Line x y → Derives d (prescribed d x y) x y
  | empty {x y : Cell m} : d x ≠ 0 → d y ≠ 0 → ¬Line x y →
      (d (corner x y) = 0 ∨ d (corner y x) = 0) → Derives d (prescribed d x y) x y
  | rect {x y : Cell m} : d x ≠ 0 → d y ≠ 0 → ¬Line x y →
      Derives d (prescribed d (corner x y) (corner y x)) (corner x y) (corner y x) →
      Derives d (prescribed d x y) x y
  | block {x y : Cell m} : ¬Line x y → Pair d x y →
      Pair d (corner x y) (corner y x) → Derives d true x y

/-- All two-edges merge, distinct selected edges stay distinct, and for
each two different selected edges some representatives are orthogonal. -/
structure RW3 (d : Board m) : Prop where
  merged : ∀ {x y}, Pair d x y → Derives d true x y
  separate : ∀ {x y}, Derives d true x y → Same d x y
  orthogonal : ∀ {x y}, d x ≠ 0 → d y ≠ 0 → ¬Same d x y →
    ∃ u v, Same d x u ∧ Same d y v ∧ Derives d false u v

variable {d : Board m} {x y z : Cell m} {b : Bool}

private theorem replacement (s : Same d x y) (f : Ground d x y)
    (g : Ground d y z) : Ground d x z := by
  rcases s with rfl | p
  · exact g
  · exact .subst p.symm f.symm g

theorem Derives.sound (h : Derives d b x y) :
    Ground d x y ∧ (b = true ↔ Same d x y) := by
  induction h with
  | refl _ => exact ⟨.line (.inl rfl), iff_of_true rfl (.inl rfl)⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.trans ⟨Same.symm, Same.symm⟩⟩
  | trans _ _ i j =>
    have a := i.2.mp rfl
    have c := j.2.mp rfl
    exact ⟨replacement a i.1 j.1, iff_of_true rfl (a.trans c)⟩
  | saturate _ _ _ i j k =>
    have a := i.2.mp rfl
    have c := j.2.mp rfl
    refine ⟨(replacement c j.1 (replacement a i.1 k.1).symm).symm, ?_⟩
    exact ⟨by simp, fun t => k.2.mpr (a.symm.trans (t.trans c))⟩
  | line _ _ l => exact ⟨.line l, by simp [prescribed]⟩
  | empty _ _ _ e =>
    refine ⟨.flip ?_, by simp [prescribed]⟩
    exact e.elim Ground.hole (fun hz => (Ground.hole hz).symm)
  | rect _ _ _ _ i => exact ⟨.flip i.1, by simp [prescribed]⟩
  | block _ p q => exact ⟨.block p q, iff_of_true rfl (Or.inr p)⟩

private theorem eq_tag (s : Same d x y) : prescribed d x y = true := by
  simp [prescribed, s]

private theorem ortho_tag (s : ¬Same d x y) : prescribed d x y = false := by
  simp [prescribed, s]

theorem Ground.derives (h : Ground d x y) :
    d x ≠ 0 → d y ≠ 0 → Derives d (prescribed d x y) x y := by
  induction h with
  | line l => exact fun hx hy => .line hx hy l
  | hole hx => exact fun hh => (hh hx).elim
  | @symm x y _ ih =>
    intro hy hx
    have eq : Same d y x ↔ Same d x y := ⟨Same.symm, Same.symm⟩
    have val : prescribed d y x = prescribed d x y := by simp [prescribed, eq]
    rw [val]
    exact (ih hx hy).symm
  | @flip x y _ ih =>
    intro hx hy
    by_cases l : Line x y
    · exact .line hx hy l
    by_cases a : d (corner x y) = 0
    · exact .empty hx hy l (.inl a)
    by_cases c : d (corner y x) = 0
    · exact .empty hx hy l (.inr c)
    exact .rect hx hy l (ih a c)
  | @block x y p q =>
    intro hx hy
    by_cases l : Line x y
    · exact .line hx hy l
    rw [eq_tag (Or.inr p : Same d x y)]
    exact .block l p q
  | @subst x y z p _ _ i j =>
    intro hy hz
    have a : Same d x y := Or.inr p
    have f := i p.left hy
    rw [eq_tag a] at f
    have g := j p.left hz
    by_cases e : Same d x z
    · rw [eq_tag e] at g
      rw [eq_tag (a.symm.trans e)]
      exact .trans f.symm g
    · rw [ortho_tag e] at g
      rw [ortho_tag (show ¬Same d y z from fun t => e (a.trans t))]
      exact .saturate f.symm (.refl hz) g

theorem RW3.identify (h : RW3 d) (hx : d x ≠ 0) (p : Same d x y) :
    Derives d true x y := by
  rcases p with rfl | q
  · exact .refl hx
  · exact h.merged q

theorem rw3_iff_grounded : RW3 d ↔ Grounded d := by
  constructor
  · intro h x y
    by_cases a : d x = 0
    · exact .hole a
    by_cases c : d y = 0
    · exact (Ground.hole c).symm
    by_cases s : Same d x y
    · exact (h.identify a s).sound.1
    obtain ⟨u,v,p,q,f⟩ := h.orthogonal a c s
    exact (Derives.saturate (h.identify a p) (h.identify c q) f).sound.1
  · intro g
    constructor
    · intro x y p
      have f := (g x y).derives p.left p.right
      rwa [eq_tag (Or.inr p : Same d x y)] at f
    · exact fun f => f.sound.2.mp rfl
    · intro x y hx hy s
      refine ⟨x,y,.inl rfl,.inl rfl,?_⟩
      have f := (g x y).derives hx hy
      rwa [ortho_tag s] at f

/-- Simple limited configurations satisfying the strengthened rules. -/
structure Admissible (d : Board m) : Prop where
  simple : Simple d
  free : C4Free d
  limited : Limited d
  closure : RW3 d

def Attains (m t : ℕ) : Prop := ∃ d : Board m, Admissible d ∧ edgeCount d = t

/-- The maximum is specified by attainment and universal optimality,
without assuming any bound on it. -/
def Exact (m t : ℕ) : Prop := Attains m t ∧ ∀ u, Attains m u → u ≤ t

end ZarankiewiczRL
