module

public import problems.zarankiewicz_rl_14x4.lean.rw3

/-!
# Residual obstructions, and deletion of complete selected edges

A trap prevents any first grounded fact in it. The complement of the least
closure is itself a trap, so the criterion is exact. The image of a trap
under a restriction retaining whole edges remains a trap. This proves
admissibility is hereditary, without assuming that either display is limited.
-/

@[expose] public section

namespace ZarankiewiczRL

variable {m n : ℕ}

structure Trap (d : Board m) (U : Cell m → Cell m → Prop) : Prop where
  line : ∀ {x y}, U x y → ¬Line x y
  occupied : ∀ {x y}, U x y → d x ≠ 0
  symm : ∀ {x y}, U x y → U y x
  flip : ∀ {x y}, U x y → U (corner x y) (corner y x)
  block : ∀ {x y}, U x y → Pair d x y → ¬Pair d (corner x y) (corner y x)
  subst : ∀ {x y z}, U y z → Pair d x y → U x y ∨ U x z

variable {d : Board m} {U : Cell m → Cell m → Prop} {x y : Cell m}

theorem Trap.not_ground (h : Trap d U) (t : U x y) : ¬ Ground d x y := by
  intro g
  induction g with
  | line l => exact h.line t l
  | hole hx => exact h.occupied t hx
  | symm _ ih => exact ih (h.symm t)
  | flip _ ih => exact ih (h.flip t)
  | block p q => exact h.block t p q
  | subst p _ _ i j => exact (h.subst t p).elim i j

theorem Trap.not_rw3 (h : Trap d U) (t : U x y) : ¬ RW3 d :=
  fun a => h.not_ground t (rw3_iff_grounded.mp a x y)

theorem residual_trap (d : Board m) :
    Trap d (fun x y => ¬Ground d x y) where
  line h l := h (.line l)
  occupied h e := h (.hole e)
  symm h g := h g.symm
  flip h g := h (.flip g)
  block h p q := h (.block p q)
  subst := by
    intro x y z h p
    by_cases g : Ground d x y
    · exact .inr (fun q => h (.subst p g q))
    · exact .inl g

theorem rw3_iff_no_trap : RW3 d ↔
    ∀ U, Trap d U → ∀ x y, ¬ U x y := by
  constructor
  · exact fun a _ h _ _ t => h.not_rw3 t a
  · intro h
    apply rw3_iff_grounded.mpr
    exact fun x y => Classical.byContradiction (h _ (residual_trap d) x y)

/-- An embedding of the retained display into the original board. Nonzero
labels are retained unchanged, and the mate of each retained pair endpoint
is also retained. Subdisplays need not be limited. -/
structure Retains (d : Board m) (e : Board n) (ι : Cell n → Cell m) : Prop where
  injective : Function.Injective ι
  reflects : ∀ {x y}, Line (ι x) (ι y) → Line x y
  corners : ∀ x y, ι (corner x y) = corner (ι x) (ι y)
  keep : ∀ {x}, e x ≠ 0 → e x = d (ι x)
  whole : ∀ {x z}, e x ≠ 0 → Pair d (ι x) z → ∃ y, ι y = z ∧ e y ≠ 0

variable {e : Board n} {ι : Cell n → Cell m}

theorem Retains.pair (r : Retains d e ι) {x y : Cell n}
    (a : e x ≠ 0) (b : e y ≠ 0) (p : Pair d (ι x) (ι y)) : Pair e x y :=
  ⟨by rw [r.keep a]; exact p.1, by rw [r.keep a, r.keep b]; exact p.2.1,
    fun eq => p.2.2 (congrArg ι eq)⟩

def imageRel (ι : Cell n → Cell m) (U : Cell n → Cell n → Prop) (x y : Cell m) : Prop :=
  ∃ u v, ι u = x ∧ ι v = y ∧ U u v

theorem Trap.image {T : Cell n → Cell n → Prop}
    (h : Trap e T) (r : Retains d e ι) : Trap d (imageRel ι T) := by
  constructor
  · rintro _ _ ⟨x,y,rfl,rfl,t⟩ l
    exact h.line t (r.reflects l)
  · rintro _ _ ⟨x,y,rfl,rfl,t⟩
    rw [← r.keep (h.occupied t)]
    exact h.occupied t
  · rintro _ _ ⟨x,y,rfl,rfl,t⟩
    exact ⟨y,x,rfl,rfl,h.symm t⟩
  · rintro _ _ ⟨x,y,rfl,rfl,t⟩
    exact ⟨_,_,r.corners x y,r.corners y x,h.flip t⟩
  · rintro _ _ ⟨x,y,rfl,rfl,t⟩ p q
    apply h.block t (r.pair (h.occupied t) (h.occupied (h.symm t)) p)
    apply r.pair (h.occupied (h.flip t)) (h.occupied (h.symm (h.flip t)))
    rwa [r.corners, r.corners]
  · rintro x _ _ ⟨y,z,rfl,rfl,t⟩ p
    obtain ⟨u,rfl,hu⟩ := r.whole (h.occupied t) p.symm
    rcases h.subst t (r.pair hu (h.occupied t) p) with a | b
    · exact .inl ⟨u,y,rfl,rfl,a⟩
    · exact .inr ⟨u,z,rfl,rfl,b⟩

theorem RW3.restrict (a : RW3 d) (r : Retains d e ι) : RW3 e := by
  apply rw3_iff_no_trap.mpr
  intro T t x y h
  exact (t.image r).not_rw3 ⟨x,y,rfl,rfl,h⟩ a

/-- Deleting any set of whole edges preserves the recursive closure. -/
theorem RW3.delete (a : RW3 d) {f : Board m}
    (keep : ∀ {x}, f x ≠ 0 → f x = d x)
    (whole : ∀ {x y}, f x ≠ 0 → Pair d x y → f y ≠ 0) : RW3 f := by
  apply a.restrict (ι := id)
  exact ⟨Function.injective_id, fun h => h, fun _ _ => rfl,
    keep, fun hx p => ⟨_,rfl,whole hx p⟩⟩

end ZarankiewiczRL
