module
public import problems.lew_compound_laplacian.lean.FermionGram
@[expose] public section
open scoped BigOperators
namespace Lew.Fermion
open Bits
noncomputable section

def weight {n} (x : Config n) : ℕ := ∑ i, if x i then 1 else 0
def sector {n} (k : ℕ) (ψ : Wave n ℝ) : Prop := ∀ x, weight x ≠ k → ψ x = 0

theorem weight_comp_add {n} (x : Config n) : weight (comp x) + weight x = n := by
  simp only [weight,← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin n, 1 := Finset.sum_congr rfl fun i _ => by
      cases h : x i <;> simp [comp,h]
    _ = _ := by simp

theorem star_sector {n k} (ψ : Wave n ℝ) (H : sector k ψ) : sector (n-k) (star ψ) := by
  intro x hx
  have hw := weight_comp_add x
  have h : weight (comp x) ≠ k := by omega
  simp [star,H _ h,signed_zero (R:=ℝ) neg_zero]

def unstar {n} (ψ : Wave n ℝ) : Wave n ℝ :=
  fun x => signed (gaugeBit (comp x)) (ψ (comp x))

theorem unstar_star {n} (ψ : Wave n ℝ) : unstar (star ψ) = ψ := by
  funext x; simp only [unstar,star,comp_twice]; cases gaugeBit (comp x) <;> simp [signed]

theorem star_unstar {n} (ψ : Wave n ℝ) : star (unstar ψ) = ψ := by
  funext x; simp only [unstar,star,comp_twice]; cases gaugeBit x <;> simp [signed]

def compEquiv (n : ℕ) : Config n ≃ Config n :=
  ⟨comp, comp, comp_twice, comp_twice⟩

theorem dotF_star {n} (ψ φ : Wave n ℝ) : dotF (star ψ) (star φ) = dotF ψ φ := by
  unfold dotF
  rw [← (compEquiv n).sum_comp (fun x => ψ x * φ x)]
  apply Finset.sum_congr rfl; intro x _
  change signed (gaugeBit x) (ψ (comp x)) * signed (gaugeBit x) (φ (comp x)) = _
  cases gaugeBit x <;> simp [signed,compEquiv]

/-- Off-diagonal term of (2.1) with row x and column obtained by replacing i by j. -/
def entryHop {n} (i j : Fin n) (ψ : Wave n ℝ) (x : Config n) : ℝ :=
  if x i = true ∧ x j = false then
    signed (betweenBit i j x) (ψ (flip j (flip i x))) else 0

theorem entryHop_eq {n} {i j : Fin n} (h : i ≠ j) (ψ : Wave n ℝ) :
    entryHop i j ψ = op true i (op false j ψ) := by
  funext x
  simp only [entryHop,op,flip_off _ (Ne.symm h)]
  by_cases hi : x i = true <;> by_cases hj : x j = false
  · simp [hi,hj,signed_twice (R:=ℝ) neg_neg,hop_sign h x hi hj]
  all_goals simp [hi,hj,signed_zero (R:=ℝ) neg_zero]

def occ {n} (i : Fin n) (x : Config n) : ℝ := if x i then 1 else 0

/-- Lew's (L^[k] - induced-edge diagonal - mI) term from one simple edge:
two unit degrees on its ends, symmetric signed hopping with coefficient -1,
the occupied-pair penalty, and the per-edge unit shift. On a k-sector this is
the literal coordinate action in (2.1). -/
def sourceEdge {n} (i j : Fin n) (ψ : Wave n ℝ) (x : Config n) : ℝ :=
  (occ i x + occ j x) * ψ x - entryHop i j ψ x - entryHop j i ψ x -
    (occ i x * occ j x) * ψ x - ψ x

def holeEdge {n} (i j : Fin n) (ψ : Wave n ℝ) (x : Config n) : ℝ :=
  op true i (op false j ψ) x + op true j (op false i ψ) x -
    (occ i x * occ j x) * ψ x

theorem conjHop {n} {i j : Fin n} (h : i ≠ j) (ψ : Wave n ℝ) (x : Config n) :
    star (entryHop i j ψ) x = -op true j (op false i (star ψ)) x := by
  rw [entryHop_eq h,star_op (R:=ℝ) neg_zero neg_neg]
  have hinner : star (op false j ψ) = op true j (star ψ) := by
    funext y; exact star_op (R:=ℝ) neg_zero neg_neg false j ψ y
  rw [hinner]
  exact op_anti (R:=ℝ) neg_zero neg_neg false true h _ x

theorem star_edge {n} {i j : Fin n} (h : i ≠ j) (ψ : Wave n ℝ) :
    star (sourceEdge i j ψ) = holeEdge i j (star ψ) := by
  funext x
  have hij := conjHop h ψ x
  have hji := conjHop (Ne.symm h) ψ x
  have hi : occ i (comp x) = 1 - occ i x := by cases hx : x i <;> simp [occ,comp,hx]
  have hj : occ j (comp x) = 1 - occ j x := by cases hx : x j <;> simp [occ,comp,hx]
  change signed (gaugeBit x) (entryHop i j ψ (comp x)) = _ at hij
  change signed (gaugeBit x) (entryHop j i ψ (comp x)) = _ at hji
  change signed (gaugeBit x) (sourceEdge i j ψ (comp x)) = _
  unfold sourceEdge holeEdge
  rw [hi,hj]
  have hs : star ψ x = signed (gaugeBit x) (ψ (comp x)) := rfl
  rw [hs]
  cases hg : gaugeBit x <;> simp [signed,hg] at hij hji ⊢ <;>
    linarith only [hij,hji]

/-- The factor 2 counts both symmetric off-diagonal entries; occupation product is joint mass. -/
def joint {n} (ψ : Wave n ℝ) (i j : Fin n) : ℝ :=
  ∑ x, occ i x * occ j x * ψ x ^ 2

theorem holeEdge_energy {n} (i j : Fin n) (ψ : Wave n ℝ) :
    dotF ψ (holeEdge i j ψ) = 2 * density ψ i j - joint ψ i j := by
  have h1 := op_adjoint false i ψ (op false j ψ)
  have h2 := op_adjoint false j ψ (op false i ψ)
  rw [dotF_comm (op false j ψ)] at h2
  simp only [Bool.not_false] at h1 h2
  unfold dotF at h1 h2
  unfold dotF holeEdge density joint
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,← h1,← h2]
  have h3 : (∑ x, ψ x * (occ i x * occ j x * ψ x)) = ∑ x, occ i x * occ j x * ψ x ^ 2 :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h3]; unfold dotF; ring

/-- Any finite oriented list/set of actual edges, with no loops, can be summed. The
identity does not require connectedness or exclude isolated vertices. -/
theorem sourceSum_energy {n I} [Fintype I] (u v : I → Fin n) (h : ∀ a, u a ≠ v a)
    (ψ : Wave n ℝ) :
    (∑ a, dotF ψ (sourceEdge (u a) (v a) ψ)) =
      ∑ a, (2 * density (star ψ) (u a) (v a) - joint (star ψ) (u a) (v a)) := by
  apply Finset.sum_congr rfl; intro a _
  rw [← dotF_star ψ (sourceEdge (u a) (v a) ψ),star_edge (h a),holeEdge_energy]

end
end Lew.Fermion
