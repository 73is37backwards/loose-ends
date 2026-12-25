module

public import problems.eberhard_nonschurian_cameron.lean.Fusion

@[expose] public section

set_option warningAsError true

open scoped BigOperators
namespace Cameron
variable {α ι R : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] [CommRing R]

/-- Every relabeling of coordinate positions commutes with the simultaneous
alphabet transform, for any base ring and any matrix. -/
theorem transform_invariant_perm (M : Matrix α α R) (u : (ι → α) → R)
    (g : Equiv.Perm ι) (hu : ∀ x, u (x ∘ g) = u x) (x : ι → α) :
    wordTransform M u (x ∘ g) = wordTransform M u x := by
  let E : (ι → α) ≃ (ι → α) :=
    { toFun := fun y => y ∘ g
      invFun := fun y => y ∘ g.symm
      left_inv := by intro y; funext i; simp
      right_inv := by intro y; funext i; simp }
  unfold wordTransform
  symm
  apply Fintype.sum_equiv E
  intro y
  change _ = (∏ i, M (x (g i)) (y (g i))) * u (y ∘ g)
  rw [hu]
  congr 1
  symm
  apply Fintype.prod_equiv g
  intro i
  rfl

/-- A position orbit partition can be supplied via any labeling of its cells. -/
def OrbitLabel {S : Type*} (P : (ι → α) → S) (G : Set (Equiv.Perm ι)) : Prop :=
  ∀ x y, P x = P y ↔ ∃ g ∈ G, y = x ∘ g

theorem transform_orbit_const {S : Type*} (P : (ι → α) → S) (G : Set (Equiv.Perm ι))
    (hP : OrbitLabel P G) (M : Matrix α α R) (u : (ι → α) → R)
    (hu : CellConstant P u) : CellConstant P (wordTransform M u) := by
  intro x y heq
  obtain ⟨g, hg, rfl⟩ := (hP x y).mp heq
  symm
  apply transform_invariant_perm
  intro z
  exact (hu z _ ((hP _ _).mpr ⟨g,hg,rfl⟩)).symm

theorem transform_add_mul (M : Matrix α α R) (u v : (ι → α) → R) (c : R) (x : ι → α) :
    wordTransform M (fun z => u z + c * v z) x =
    wordTransform M u x + c * wordTransform M v x := by
  unfold wordTransform
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

section Fission
variable {W S K : Type*} [Field K] [CharZero K]

/-- Splitting a single cell into the positive and negative values of a sign
function adds exactly one dimension. No finiteness assumption is needed. -/
theorem split_cell_decompose (P : W → S) (f u : W → K) (s : S)
    (supp : ∀ x, f x ≠ 0 ↔ P x = s)
    (rangef : ∀ x, f x ≠ 0 → f x = 1 ∨ f x = -1)
    (xp xm : W) (hp : f xp = 1) (hm : f xm = -1)
    (hu : CellConstant (fun x => (P x, f x)) u) :
    ∃ (v : W → K) (c : K), CellConstant P v ∧ u = fun x => v x + c * f x := by
  let c := (u xp - u xm) / 2
  refine ⟨fun x => u x - c * f x, c, ?_, ?_⟩
  · intro x y hxy
    by_cases h : P x = s
    · have hxp := (supp xp).mp (by simp [hp])
      have hxm := (supp xm).mp (by simp [hm])
      have hy : P y = s := hxy.symm.trans h
      have ux (z : W) (hz : P z = s) :
          u z - c * f z = (u xp + u xm) / 2 := by
        rcases rangef z ((supp z).mpr hz) with hpos | hneg
        · have e := hu z xp (Prod.ext (hz.trans hxp.symm) (hpos.trans hp.symm))
          rw [e, hpos]; dsimp [c]; ring
        · have e := hu z xm (Prod.ext (hz.trans hxm.symm) (hneg.trans hm.symm))
          rw [e, hneg]; dsimp [c]; ring
      exact (ux x h).trans (ux y hy).symm
    · have fx : f x = 0 := by by_contra hn; exact h ((supp x).mp hn)
      have fy : f y = 0 := by by_contra hn; exact h (hxy.trans ((supp y).mp hn))
      simpa only [fx, fy, mul_zero, sub_zero] using hu x y (Prod.ext hxy (fx.trans fy.symm))
  · funext x; ring

/-- An orbit split by a one-dimensional alphabet character stays invariant
under the full simultaneous transform, for arbitrary alphabets and degrees. -/
theorem transform_fission_const {S : Type*} (P : (ι → α) → S) (G : Set (Equiv.Perm ι))
    (hP : OrbitLabel P G) (f : (ι → α) → K) (s : S)
    (supp : ∀ x, f x ≠ 0 ↔ P x = s)
    (rangef : ∀ x, f x ≠ 0 → f x = 1 ∨ f x = -1)
    (xp xm : ι → α) (hp : f xp = 1) (hm : f xm = -1)
    (M : Matrix α α K) (cM : K) (eigen : ∀ x, wordTransform M f x = cM * f x)
    (u : (ι → α) → K) (hu : CellConstant (fun x => (P x, f x)) u) :
    CellConstant (fun x => (P x, f x)) (wordTransform M u) := by
  obtain ⟨v,c,hv,rfl⟩ := split_cell_decompose P f u s supp rangef xp xm hp hm hu
  intro x y hxy
  have he := Prod.mk.inj hxy
  simp only [transform_add_mul, eigen, he.2, transform_orbit_const P G hP M v hv x y he.1]

end Fission

end Cameron

