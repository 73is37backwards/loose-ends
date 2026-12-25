module

public import problems.eberhard_nonschurian_cameron.lean.Johnson
public import problems.eberhard_nonschurian_cameron.lean.StrongAut

@[expose] public section

set_option warningAsError true
open scoped BigOperators
namespace Cameron.VertexCounts
variable {α V ι : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
  [Fintype ι] [DecidableEq ι]

def relWord (D : V → V → α) (x y : ι → V) : ι → α := fun i => D (x i) (y i)

omit [Fintype α] [Fintype V] [DecidableEq V] [DecidableEq ι] in
/-- The adjacency product of coordinate indicators is a single word indicator. -/
theorem prod_adj (D : V → V → α) (a : ι → α) (x z : ι → V) :
    (∏ i, Orbital.adj D (a i) (x i) (z i)) = if relWord D x z = a then 1 else 0 := by
  by_cases h : relWord D x z = a
  · subst a; simp [Orbital.adj,relWord]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Orbital.adj,show D (x i) (z i) ≠ a i from hi]

omit [DecidableEq V] in
/-- Relate the tensor intersection formula to a literal sum over all actual
intermediate product vertices, rather than only over relation labels. -/
theorem tensorConv_actual (D : V → V → α) (p : α → α → α → ℝ)
    (hp : ∀ a b x y, p a b (D x y) = Orbital.twoCount D a b x y)
    (u v : (ι → α) → ℝ) (x y : ι → V) :
    tensorConv p u v (relWord D x y) =
      ∑ z : ι → V, u (relWord D x z) * v (relWord D z y) := by
  classical
  have coeff (a b : ι → α) :
      (∏ i, p (a i) (b i) (D (x i) (y i))) =
        ∑ z : ι → V, (if relWord D x z = a then (1:ℝ) else 0) *
           (if relWord D z y = b then (1:ℝ) else 0) := by
    calc
      _ = ∑ z : ι → V, ∏ i,
            Orbital.adj D (a i) (x i) (z i) * Orbital.adj D (b i) (z i) (y i) := by
              simp_rw [hp,Orbital.twoCount]
              exact Fintype.prod_sum _
      _ = _ := by simp_rw [Finset.prod_mul_distrib,prod_adj]
  unfold tensorConv
  simp only [relWord]
  simp_rw [coeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : ι → α, ∑ z : ι → V, ∑ a : ι → α,
        (if relWord D x z = a then (1:ℝ) else 0) *
        (if relWord D z y = b then (1:ℝ) else 0) * u a * v b := by
          apply Finset.sum_congr rfl
          intro b _; rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      simp [ite_mul, mul_ite]

open Classical in
/-- The palette is the actual group fission, on the full product of actual
k-subsets. Any two pairs of the same output colour have equal counts of all
intermediate vertices with two specified incoming/outgoing colours. -/
theorem johnson_intermediate_count {m k : ℕ} (hm : 2*k ≤ m) (hk : 1 ≤ k)
    (x y x' y' : (Fin 4 × Fin (k+1)) → Johnson.Vertex m k) (u v : Blocks.Wrd (Fin (k+1)))
    (hxy : Blocks.splitLabel ℝ (relWord Johnson.dist x y) =
        Blocks.splitLabel ℝ (relWord Johnson.dist x' y')) :
    let P := fun s t => Blocks.splitLabel ℝ (relWord Johnson.dist s t)
    let counts := fun s t => (Finset.univ.filter (fun z =>
      P s z = Blocks.splitLabel ℝ u ∧ P z t = Blocks.splitLabel ℝ v)).card
    counts x y = counts x' y' := by
  classical
  let D := Johnson.dist (m := m) (k := k)
  let p := Johnson.intersection hm
  obtain ⟨M,N,hM,hp⟩ := Johnson.johnson_characters hm
  let a : Fin (k+1) := ⟨0,by omega⟩
  let b : Fin (k+1) := ⟨1,by omega⟩
  have hne : a ≠ b := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let U := fun z => if Blocks.splitLabel ℝ z = Blocks.splitLabel ℝ u then (1:ℝ) else 0
  let V := fun z => if Blocks.splitLabel ℝ z = Blocks.splitLabel ℝ v then (1:ℝ) else 0
  have eq := Blocks.cameron_four_block_coherent a b hne p M N hM hp
      (relWord D x y) (relWord D x' y') u v hxy
  change tensorConv p U V _ = tensorConv p U V _ at eq
  have hpp (a b : Fin (k+1)) (s t : Johnson.Vertex m k) :
      p a b (D s t) = Orbital.twoCount D a b s t :=
    Orbital.twoCount_invariant D Johnson.pair_homogeneous _ _ _ _ _ _ (Johnson.dist_representative hm _)
  rw [tensorConv_actual D p hpp U V x y,tensorConv_actual D p hpp U V x' y'] at eq
  let P := fun (s t : Fin 4 × Fin (k+1) → Johnson.Vertex m k) => Blocks.splitLabel ℝ (relWord D s t)
  have hc (s t : Fin 4 × Fin (k+1) → Johnson.Vertex m k) :
      (∑ z, U (relWord D s z) * V (relWord D z t)) =
      ((Finset.univ.filter (fun z => P s z = Blocks.splitLabel ℝ u ∧ P z t = Blocks.splitLabel ℝ v)).card : ℝ) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro z _
    change (if P s z = Blocks.splitLabel ℝ u then (1:ℝ) else 0) * (if P z t = Blocks.splitLabel ℝ v then 1 else 0) = _
    by_cases h : P s z = Blocks.splitLabel ℝ u <;> simp [h]
  change (Finset.univ.filter (fun z => P x z = Blocks.splitLabel ℝ u ∧ P z y = Blocks.splitLabel ℝ v)).card =
    (Finset.univ.filter (fun z => P x' z = Blocks.splitLabel ℝ u ∧ P z y' = Blocks.splitLabel ℝ v)).card
  exact_mod_cast (hc x y).symm.trans (eq.trans (hc x' y'))

end Cameron.VertexCounts

