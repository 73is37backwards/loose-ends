module

public import problems.zarankiewicz_rl_14x4.lean.arrow_align

/-!
# The three-dimensional cost of an activation

For a mixed pair the condition appears to require five linear equations.
The previously certified minor makes two of them redundant. Imposing
A = D and B = -C on the singular two-by-two matrix gives A²+B² = 0
over the rationals. A complementary block is handled separately, by
six equations for its two diagonals, without assuming either active.
-/

@[expose] public section

namespace ZarankiewiczRL


noncomputable section

open Finset Module
variable {m : ℕ} {d : Board m} {U : Used m} {F G : Arrow m} {x y : Cell m}

theorem Agree.add (p : Agree F x y) (q : Agree G x y) : Agree (F + G) x y := by
  constructor
  · intro e c t; simp only [Pi.add_apply, p.vertical e c t,q.vertical e c t]
  · intro e c t u; simp only [Pi.add_apply,p.left e c t u,q.left e c t u,add_zero]
  · intro e c t u; simp only [Pi.add_apply,p.right e c t u,q.right e c t u,add_zero]
  · intro e; simp only [Pi.add_apply,p.exchange e,q.exchange e]

theorem Agree.smul (p : Agree F x y) (t : ℚ) : Agree (t • F) x y := by
  constructor
  · intro e c u; simp only [Pi.smul_apply,p.vertical e c u]
  · intro e c u v; simp only [Pi.smul_apply,p.left e c u v,smul_zero]
  · intro e c u v; simp only [Pi.smul_apply,p.right e c u v,smul_zero]
  · intro e; simp only [Pi.smul_apply,p.exchange e]

def arrows (d : Board m) (U : Used m) : Submodule ℚ (Arrow m) where
  carrier := {F | Compatible d U F}
  zero_mem' := fun _ _ _ _ _ => ⟨by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl⟩
  add_mem' := by
    intro F G a b x y p h k
    exact (a p h k).add (b p h k)
  smul_mem' := by
    intro t F a x y p h k
    exact (a p h k).smul t

theorem mem_arrows : F ∈ arrows d U ↔ Compatible d U F := Iff.rfl

def arrowDim (d : Board m) (U : Used m) := finrank ℚ (arrows d U)

theorem Compatible.insert (h : Compatible d U F) (s : Simple d)
    (p : Pair d x y) (a : Agree F x y) : Compatible d (insert x (insert y U)) F := by
  intro i j ij hi hj
  simp only [mem_insert] at hi hj
  rcases hi with rfl | rfl | hi
  · rw [s.unique ij p]; exact a
  · rw [s.unique ij p.symm]; exact a.symm
  rcases hj with rfl | rfl | hj
  · rw [s.unique ij.symm p]; exact a.symm
  · rw [s.unique ij.symm p.symm]; exact a
  exact h ij hi hj

/-- A rank-nullity estimate with the equations presented as a finite family. -/
theorem arrow_impose {ι : Type} [Fintype ι] {V : Used m}
    (l : ι → Arrow m →ₗ[ℚ] ℚ)
    (ok : ∀ F, Compatible d U F → (∀ i, l i F = 0) → Compatible d V F) :
    arrowDim d U ≤ arrowDim d V + Fintype.card ι := by
  let L : arrows d U →ₗ[ℚ] (ι → ℚ) :=
    (LinearMap.pi l).comp (arrows d U).subtype
  let inc : L.ker →ₗ[ℚ] arrows d V :=
    { toFun := fun f => ⟨f.val.val,ok f.val.val f.val.property
          (fun i => congrFun (LinearMap.mem_ker.mp f.property) i)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective inc := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : arrows d V => z.val) e))
  have a := LinearMap.finrank_le_finrank_of_injective inj
  have b := L.range.finrank_le
  rw [finrank_pi] at b
  unfold arrowDim
  rw [← L.finrank_range_add_finrank_ker]
  omega

def atCol (x : Cell m) (c : Fin 4) : Arrow m →ₗ[ℚ] ℚ :=
  LinearMap.proj (x.1,c)

theorem cost_vertical (s : Simple d) (p : Pair d x y) (e : x.2 = y.2) (U : Used m) :
    arrowDim d U ≤ arrowDim d (insert x (insert y U)) + 3 := by
  let C := (univ : Finset (Fin 4)).erase x.2
  have h := arrow_impose (d := d) (U := U) (V := insert x (insert y U))
    (fun c : C => atCol x c.val - atCol y c.val) (by
      intro F f q
      apply f.insert s p
      refine ⟨?_,fun u => (u e).elim,fun u => (u e).elim,fun u => (u e).elim⟩
      intro _ c z
      exact sub_eq_zero.mp (q ⟨c,mem_erase.mpr ⟨z,mem_univ _⟩⟩))
  simpa [C] using h

/-- The order on the ground field is used only here. -/
theorem minor_zero {A B C D : ℚ} (det : A * D = B * C)
    (ac : A - D = 0) (bc : B + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hD : D = A := (sub_eq_zero.mp ac).symm
  have hC : C = -B := eq_neg_of_add_eq_zero_right bc
  subst D
  subst C
  have sum : A * A + B * B = 0 := by rw [det,mul_neg,neg_add_cancel]
  have z := (add_eq_zero_iff_of_nonneg (mul_self_nonneg A) (mul_self_nonneg B)).mp sum
  have a := mul_self_eq_zero.mp z.1
  have b := mul_self_eq_zero.mp z.2
  simp [a,b]

theorem cost_mixed (s : Simple d) (p : Pair d x y) (e : x.2 ≠ y.2)
    (w : Reach d U x y) :
    arrowDim d U ≤ arrowDim d (insert x (insert y U)) + 3 := by
  obtain ⟨c,k,cx,cy,kx,ky,_,rest⟩ := otherColumns _ _ e
  let eqs : Fin 3 → Arrow m →ₗ[ℚ] ℚ := fun i =>
    if i = 0 then atCol x c - atCol y k
    else if i = 1 then atCol x k + atCol y c
    else atCol x y.2 - atCol y x.2
  rw [← Fintype.card_fin 3]
  apply arrow_impose eqs
  intro F f eq
  have ac : F (x.1,c) - F (y.1,k) = 0 := eq 0
  have bc : F (x.1,k) + F (y.1,c) = 0 := eq 1
  have ex : F (x.1,y.2) - F (y.1,x.2) = 0 := eq 2
  obtain ⟨a,b,t,u⟩ := minor_zero (w.aligned f e c k cx cy kx ky) ac bc
  apply f.insert s p
  refine ⟨fun h => (e h).elim,?_,?_,fun _ => sub_eq_zero.mp ex⟩
  · intro _ j jx jy
    rcases rest j jx jy with h|h
    · exact h.symm ▸ a
    · exact h.symm ▸ b
  · intro _ j jx jy
    rcases rest j jx jy with h|h
    · exact h.symm ▸ t
    · exact h.symm ▸ u

theorem cost_block (s : Simple d) (p : Pair d x y) (e : x.2 ≠ y.2)
    (q : Pair d (corner x y) (corner y x)) (U : Used m) :
    arrowDim d U ≤ arrowDim d (put U x y true) + 6 := by
  obtain ⟨c,k,_,_,_,_,_,rest⟩ := otherColumns _ _ e
  let eqs : Fin 6 → Arrow m →ₗ[ℚ] ℚ := fun i =>
    if i = 0 then atCol x c else if i = 1 then atCol x k
    else if i = 2 then atCol y c else if i = 3 then atCol y k
    else if i = 4 then atCol x y.2 - atCol y x.2
    else atCol x x.2 - atCol y y.2
  rw [← Fintype.card_fin 6]
  apply arrow_impose eqs
  intro F f eq
  have left : ∀ j, j ≠ x.2 → j ≠ y.2 → F (x.1,j) = 0 := by
    intro j jx jy
    rcases rest j jx jy with h|h
    · rw [h]; exact eq 0
    · rw [h]; exact eq 1
  have right : ∀ j, j ≠ x.2 → j ≠ y.2 → F (y.1,j) = 0 := by
    intro j jx jy
    rcases rest j jx jy with h|h
    · rw [h]; exact eq 2
    · rw [h]; exact eq 3
  have ex : F (x.1,y.2) - F (y.1,x.2) = 0 := eq 4
  have ey : F (x.1,x.2) - F (y.1,y.2) = 0 := eq 5
  have one : Agree F x y :=
    ⟨fun h => (e h).elim,fun _ => left,fun _ => right,fun _ => sub_eq_zero.mp ex⟩
  have two : Agree F (corner x y) (corner y x) :=
    ⟨fun h => (e h.symm).elim,fun _ j i l => left j l i,
      fun _ j i l => right j l i,fun _ => sub_eq_zero.mp ey⟩
  exact (f.insert s q two).insert s p one

theorem Move.arrow_cost (a : Move d U x y b) (s : Simple d) :
    arrowDim d U ≤ arrowDim d (put U x y b) + 3*(1+b.toNat) := by
  cases b
  · have w : Reach d U x y := a.rule
    by_cases e : x.2 = y.2
    · exact cost_vertical s a.selected e U
    · exact cost_mixed s a.selected e w
  · exact cost_block s a.selected (fun e => a.rule.1 (.inr e)) a.rule.2.1 U

end

end ZarankiewiczRL
