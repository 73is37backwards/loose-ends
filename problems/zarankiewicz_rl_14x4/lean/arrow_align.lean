module

public import problems.zarankiewicz_rl_14x4.lean.arrow

/-!
# Propagation of vanishing determinants

For a known diagonal with different endpoint columns, the minor on
the other two columns vanishes. A sign change under a transfer cannot
affect this condition. The implementation uses only coordinate equalities.
-/

@[expose] public section

namespace ZarankiewiczRL


noncomputable section

open Finset
variable {m : ℕ} {d : Board m} {U : Used m} {F : Arrow m} {x y z : Cell m}

def Aligned (F : Arrow m) (x y : Cell m) : Prop :=
  x.2 ≠ y.2 → ∀ c e, c ≠ x.2 → c ≠ y.2 → e ≠ x.2 → e ≠ y.2 →
    F (x.1,c) * F (y.1,e) = F (x.1,e) * F (y.1,c)

theorem Aligned.line (l : Line x y) : Aligned F x y := by
  intro ne c e _ _ _ _
  rw [l.resolve_right ne, mul_comm]

theorem Aligned.symm (p : Aligned F x y) : Aligned F y x := by
  intro ne c e cy cx ey ex
  rw [mul_comm, p (Ne.symm ne) e c ex ey cx cy, mul_comm]

theorem Aligned.flip (p : Aligned F (corner x y) (corner y x)) : Aligned F x y :=
  fun ne c e cx cy ex ey => p (Ne.symm ne) c e cy cx ey ex

theorem Agree.aligned (p : Agree F x y) : Aligned F x y := by
  intro ne c e cx cy ex ey
  rw [p.left ne c cx cy,p.left ne e ex ey,zero_mul,zero_mul]

/-- Transfer the minor through a paired endpoint. If its column changes
from a to b, the moved vector is supported in a,b. Only the case where
the old column is one of the tested coordinates needs the earlier minor. -/
theorem Agree.push (p : Agree F x y) (u : Aligned F x z) : Aligned F y z := by
  intro yz c e cy cz ey ez
  by_cases xy : x.2 = y.2
  · have xz : x.2 ≠ z.2 := xy.symm ▸ yz
    have cx : c ≠ x.2 := xy.symm ▸ cy
    have ex : e ≠ x.2 := xy.symm ▸ ey
    rw [← p.vertical xy c cx, ← p.vertical xy e ex]
    exact u xz c e cx cz ex ez
  have special (l : Fin 4) (xz : x.2 ≠ z.2)
      (lx : l ≠ x.2) (ly : l ≠ y.2) (lz : l ≠ z.2) :
      F (y.1,x.2) * F (z.1,l) = 0 := by
    rw [← p.exchange xy,u xz y.2 l (Ne.symm xy) yz lx lz, p.left xy l lx ly,zero_mul]
  by_cases cx : c = x.2
  · subst c
    by_cases ex : e = x.2
    · rw [ex]
    · rw [special e cz ex ey ez,p.right xy e ex ey,zero_mul]
  by_cases ex : e = x.2
  · subst e
    rw [special c ez cx cy cz,p.right xy c cx cy,zero_mul]
  rw [p.right xy c cx cy,p.right xy e ex ey,zero_mul,zero_mul]

def Compatible (d : Board m) (U : Used m) (F : Arrow m) : Prop :=
  ∀ ⦃x y⦄, Pair d x y → x ∈ U → y ∈ U → Agree F x y

theorem Reach.aligned (w : Reach d U x y) (h : Compatible d U F) : Aligned F x y := by
  induction w with
  | line l => exact .line l
  | symm _ ih => exact ih.symm
  | flip _ ih => exact ih.flip
  | active p a b => exact (h p a b).aligned
  | push p a b _ ih => exact (h p a b).push ih

/-- Two distinct columns always have precisely two other columns. -/
theorem otherColumns (a b : Fin 4) (ab : a ≠ b) :
    ∃ c e : Fin 4, c ≠ a ∧ c ≠ b ∧ e ≠ a ∧ e ≠ b ∧ c ≠ e ∧
       ∀ k, k ≠ a → k ≠ b → k = c ∨ k = e := by
  exact (by decide +kernel : ∀ i j : Fin 4, i ≠ j →
    ∃ c e : Fin 4, c ≠ i ∧ c ≠ j ∧ e ≠ i ∧ e ≠ j ∧ c ≠ e ∧
       ∀ k, k ≠ i → k ≠ j → k = c ∨ k = e) a b ab

theorem Compatible.collinear (h : Compatible d U F) (w : ∀ x y, Reach d U x y) :
    Collinear F := by
  intro i j a b
  by_cases ab : a = b
  · rw [ab]
  obtain ⟨c,e,ca,cb,ea,eb,ce,_⟩ := otherColumns a b ab
  exact (w (i,c) (j,e)).aligned h ce a b (Ne.symm ca) (Ne.symm ea)
    (Ne.symm cb) (Ne.symm eb)

end

end ZarankiewiczRL
