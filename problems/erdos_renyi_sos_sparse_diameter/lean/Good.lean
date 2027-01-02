module
public import problems.erdos_renyi_sos_sparse_diameter.lean.Reach
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

namespace ERSGolden
open Finset SimpleGraph

/-- Symmetric nonnegative walk weights admit a one-ended quadratic bound.
The proof is just the arithmetic–geometric mean inequality and reversal. -/
theorem weighted_symmetric_bound {V:Type*} (H:Finset V)
    (w:V→V→ℕ) (a:V→ℕ)
    (hsymm:∀u∈H,∀v∈H,w u v=w v u) :
    (∑ u∈H,∑ v∈H,a u*a v*w u v) ≤
      ∑ u∈H,a u^2*(∑ v∈H,w u v) := by
  have ham (x y:ℕ) : 2*x*y≤x^2+y^2 := by
    have hh : (2:ℤ)*(x:ℤ)*(y:ℤ)≤(x:ℤ)^2+(y:ℤ)^2 := by
      nlinarith [sq_nonneg ((x:ℤ)-(y:ℤ))]
    exact_mod_cast hh
  have hreversal :
      (∑ u∈H,∑ v∈H,a v^2*w u v) =
        ∑ u∈H,a u^2*(∑ v∈H,w u v) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    rw [hsymm v hv u hu]
  have hsum :
      2*(∑ u∈H,∑ v∈H,a u*a v*w u v) ≤
        2*(∑ u∈H,a u^2*(∑ v∈H,w u v)) := by
    calc
      _ = ∑ u∈H,∑ v∈H,(2*a u*a v)*w u v := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro u hu
        apply sum_congr rfl
        intro v hv
        ring
      _ ≤ ∑ u∈H,∑ v∈H,(a u^2+a v^2)*w u v :=
        sum_le_sum (fun u _=>sum_le_sum (fun v _=>Nat.mul_le_mul_right _ (ham (a u) (a v))))
      _ = (∑ u∈H,a u^2*(∑ v∈H,w u v))+(∑ u∈H,∑ v∈H,a v^2*w u v) := by
        simp only [add_mul,sum_add_distrib,mul_sum]
      _ = _ := by rw[hreversal]; omega
  omega

section Actual
variable {V:Type*} [Fintype V] [DecidableEq V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]

/-- Every pair of low endpoints joined by a walk with high internal vertices
is represented among these weighted reachable high-endpoint pairs. -/
noncomputable def goodWeight (H:Finset V) (p:ℕ) : ℕ :=
  ∑ x : {v:V // v∈H}, ∑ y∈reachSet (G.induce (↑H:Set V)) p x,
    lowDegree G H x.val * lowDegree G H y.val

theorem induce_degree_eq_highDegree (H:Finset V) (x:{v:V // v∈H}) :
    (G.induce (↑H:Set V)).degree x = highDegree G H x.val := by
  classical
  let I := G.induce (↑H:Set V)
  let emb : {v:V // v∈H} ↪ V := Function.Embedding.subtype (·∈H)
  have he : (I.neighborFinset x).map emb = G.neighborFinset x.val ∩ H := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,hyz⟩:=mem_map.mp hz
      change y.val=z at hyz
      subst z
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((I.mem_neighborFinset _ _).mp hy),y.property⟩
    · intro hz
      obtain ⟨ha,hb⟩:=mem_inter.mp hz
      let y : {v:V // v∈H} := ⟨z,hb⟩
      exact mem_map.mpr ⟨y,(I.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp ha),rfl⟩
  have hc:=congrArg Finset.card he
  rw [card_map,I.card_neighborFinset_eq_degree] at hc
  exact hc

theorem induce_degreeBound {k:ℕ} (hG:degreeBound G k) (H:Finset V) :
    degreeBound (G.induce (↑H:Set V)) k := by
  intro x
  rw [induce_degree_eq_highDegree G H x]
  unfold highDegree
  have hh : (G.neighborFinset x.val ∩ H).card ≤ (G.neighborFinset x.val).card :=
    card_le_card inter_subset_left
  rw [G.card_neighborFinset_eq_degree] at hh
  exact hh.trans (hG x.val)

/-- AMGM followed by endpoint reversal converts goodWeight to the
quadratically weighted row-size sum. -/
theorem goodWeight_row_bound (H:Finset V) (p:ℕ) :
    goodWeight G H p ≤ ∑ x : {v:V // v∈H},
      (lowDegree G H x.val)^2 * (reachSet (G.induce (↑H:Set V)) p x).card := by
  let I := G.induce (↑H:Set V)
  let a : {v:V // v∈H}→ℕ := fun x=>lowDegree G H x.val
  let w : {v:V // v∈H}→{v:V // v∈H}→ℕ :=
    fun x y=>if y∈reachSet I p x then 1 else 0
  have hsymm : ∀u∈(univ:Finset {v:V // v∈H}),∀v∈(univ:Finset {v:V // v∈H}),
      w u v=w v u := by
    intro u hu v hv
    have hh : v∈reachSet I p u ↔u∈reachSet I p v := reachSet_mem_symm
    by_cases h : v∈reachSet I p u
    · simp only [w,ite_eq_left h,ite_eq_left (hh.mp h)]
    · simp only [w,ite_eq_right h,ite_eq_right (fun h'=>h (hh.mpr h'))]
  have hcard (x:{v:V // v∈H}) : ∑ y:{v:V // v∈H},w x y = (reachSet I p x).card := by
    have he : (univ:Finset {v:V // v∈H}).filter (fun y=>y∈reachSet I p x)=reachSet I p x := by ext; simp
    rw [←he,card_eq_sum_ones,sum_filter]
    rfl
  have hleft : goodWeight G H p = ∑ x:{v:V // v∈H},∑ y:{v:V // v∈H},a x*a y*w x y := by
    unfold goodWeight
    apply sum_congr rfl
    intro x hx
    change (∑ y∈reachSet I p x,a x*a y) = _
    have he : (univ:Finset {v:V // v∈H}).filter (fun y=>y∈reachSet I p x)=reachSet I p x := by ext; simp
    rw [←he,sum_filter]
    apply sum_congr rfl
    intro y hy
    simp [w,mul_ite]
  rw [hleft]
  have hb:=weighted_symmetric_bound (univ:Finset {v:V // v∈H}) w a hsymm
  simp_rw [hcard] at hb
  exact hb

/-- Good pairs have at most the high-degree first-step count, times k^j,
at each high starting vertex. No number-of-walk multiplicity assumption. -/
theorem goodWeight_le {k:ℕ} (hG:degreeBound G k) (H:Finset V) (j:ℕ) :
    goodWeight G H (j+1) ≤ k^j * ∑ x : {v:V // v∈H},
      highDegree G H x.val * (lowDegree G H x.val)^2 := by
  let I := G.induce (↑H:Set V)
  have hI : degreeBound I k := induce_degreeBound G hG H
  calc
    _ ≤ ∑ x : {v:V // v∈H}, (lowDegree G H x.val)^2 *
        (reachSet I (j+1) x).card := goodWeight_row_bound G H (j+1)
    _ ≤ ∑ x : {v:V // v∈H}, (lowDegree G H x.val)^2 *
        (highDegree G H x.val * k^j) := by
      apply sum_le_sum
      intro x hx
      have hh := reachSet_card_le I hI j x
      rw [show I.degree x=highDegree G H x.val from induce_degree_eq_highDegree G H x] at hh
      exact Nat.mul_le_mul_left _ hh
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      ring

end Actual
end ERSGolden
