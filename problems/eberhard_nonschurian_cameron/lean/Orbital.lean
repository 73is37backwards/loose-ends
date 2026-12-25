module

public import problems.eberhard_nonschurian_cameron.lean.Spectral

@[expose] public section

set_option warningAsError true
open scoped BigOperators Function
namespace Cameron.Orbital
variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]

/-- Every pair with a given relation color can be transported to every other,
by a permutation that preserves all colors. -/
def PairHomogeneous (D : V → V → α) : Prop :=
  ∀ x y x' y', D x y = D x' y' → ∃ σ : Equiv.Perm V,
    σ x = x' ∧ σ y = y' ∧ ∀ z w, D (σ z) (σ w) = D z w

def adj (D : V → V → α) (a : α) : Matrix V V ℝ :=
  fun x y => if D x y = a then 1 else 0

def twoCount (D : V → V → α) (a b : α) (x y : V) : ℝ :=
  ∑ z, adj D a x z * adj D b z y

omit [Fintype α] [DecidableEq V] in
theorem twoCount_invariant (D : V → V → α) (hd : PairHomogeneous D)
    (a b : α) (x y x' y' : V) (eq : D x y = D x' y') :
    twoCount D a b x y = twoCount D a b x' y' := by
  obtain ⟨σ,rfl,rfl,hσ⟩ := hd _ _ _ _ eq
  unfold twoCount
  apply Fintype.sum_equiv σ
  intro z; simp only [adj,hσ]

/-- Character matrices exist, with no spectral information assumed, for the
actual intersection numbers of any symmetric pair-homogeneous label structure. -/
theorem characters_of_orbital (D : V → V → α) (hd : PairHomogeneous D)
    (hs : ∀ x y, D x y = D y x) (q : α → V × V)
    (hq : ∀ a, D (q a).1 (q a).2 = a) :
    ∃ M N : Matrix α α ℝ, N * M = 1 ∧ ∀ i a b,
      (∑ j, M i j * twoCount D a b (q j).1 (q j).2) = M i a * M i b := by
  classical
  let p := fun a b j => twoCount D a b (q j).1 (q j).2
  have hp (a b : α) : adj D a * adj D b = ∑ t, p a b t • adj D t := by
    ext x y
    change twoCount D a b x y = (∑ t, p a b t • adj D t) x y
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, adj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact twoCount_invariant D hd a b _ _ _ _ (hq _).symm
  have pc (a b j : α) : p a b j = p b a j := by
    let x := (q j).1
    let y := (q j).2
    change twoCount D a b x y = twoCount D b a x y
    rw [twoCount_invariant D hd a b x y y x (hs _ _)]
    unfold twoCount
    apply Finset.sum_congr rfl
    intro z _
    rw [mul_comm]
    unfold adj
    rw [hs y z, hs z x]
  have hlin : LinearIndependent ℝ (adj D) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f h i
    have hh := congrArg (fun (A : Matrix V V ℝ) => A (q i).1 (q i).2) h
    change (∑ t, f t • adj D t) (q i).1 (q i).2 = 0 at hh
    simpa [Matrix.sum_apply, adj, hq, mul_ite] using hh
  let B := (EuclideanSpace.basisFun V ℝ)
  let Φ := Matrix.toLinAlgEquiv B.toBasis
  let T := fun i => Φ (adj D i)
  refine Spectral.characters_of_symmetric T ?_ ?_ ?_ p ?_
  · intro i
    apply (Matrix.isSymmetric_toLin_iff B).mpr
    ext x y
    simp [Matrix.conjTranspose_apply, adj, hs y x]
  · intro a b _
    apply Commute.map _ Φ.toMonoidHom
    change adj D a * adj D b = adj D b * adj D a
    rw [hp a b,hp b a]
    simp only [pc a b]
  · exact hlin.map' Φ.toLinearMap Φ.toLinearEquiv.ker
  · intro a b
    change Φ (adj D a) * Φ (adj D b) = _
    rw [← map_mul, hp a b, map_sum]
    simp only [map_smul]
    rfl

end Cameron.Orbital

