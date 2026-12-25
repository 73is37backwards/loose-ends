module

public import problems.eberhard_nonschurian_cameron.lean.Universal
public import problems.eberhard_nonschurian_cameron.lean.Construction

@[expose] public section

set_option warningAsError true
open scoped BigOperators
namespace Cameron.Johnson
open VertexCounts Orbital
variable {m k : ℕ}

/-- The diagonal relation gives the genuine base unit identity. -/
theorem intersection_unit (hm : 2*k ≤ m) (a b : Fin (k+1)) :
    intersection hm 0 a b = if a=b then (1:ℝ) else 0 := by
  classical
  let x := (representative hm b).1
  let y := (representative hm b).2
  change (∑ z, adj dist 0 x z * adj dist a z y) = _
  simp only [adj, VertexAut.dist_zero_iff, ite_mul, one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [dist_representative hm b]
  simp [eq_comm]

/-- The valency is the actual number of vertices at the prescribed distance
from a fixed vertex, independent of the chosen vertex by pair homogeneity. -/
noncomputable def valency (hm : 2*k ≤ m) (a : Fin (k+1)) : ℝ :=
  ∑ z : Vertex m k, adj dist a z (representative hm 0).1

theorem valency_pos (hm : 2*k ≤ m) (a : Fin (k+1)) : 0 < valency hm a := by
  classical
  let o := (representative hm 0).1
  obtain ⟨z,hz⟩ := distance_from hm o a
  have hz' : dist z o=a := (dist_symm z o).trans hz
  change 0 < ∑ w : Vertex m k, adj dist a w o
  have h : (1:ℝ) ≤ ∑ w : Vertex m k, adj dist a w o := by
    have hzval : adj dist a z o=1 := by simp [adj,hz']
    rw [← hzval]
    apply Finset.single_le_sum (f := fun w => adj dist a w o) (fun w _ => ?_) (Finset.mem_univ z)
    unfold adj
    positivity
  exact zero_lt_one.trans_le h

/-- Summing over the first base relation counts all neighbors in the second,
with no dependence on the output relation. -/
theorem intersection_valency (hm : 2*k ≤ m) (a b : Fin (k+1)) :
    (∑ z, intersection hm z a b) = valency hm a := by
  classical
  let x := (representative hm b).1
  let y := (representative hm b).2
  let o := (representative hm 0).1
  change (∑ z : Fin (k+1), ∑ w : Vertex m k, adj dist z x w * adj dist a w y) = _
  rw [Finset.sum_comm]
  have he : (∑ w : Vertex m k, ∑ z : Fin (k+1), adj dist z x w * adj dist a w y) = ∑ w : Vertex m k, adj dist a w y := by
    apply Finset.sum_congr rfl
    intro w _
    simp [adj]
  rw [he]
  obtain ⟨σ,hy,_,hσ⟩ := pair_homogeneous y y o o ((VertexAut.dist_zero_iff _ _).mpr rfl |>.trans ((VertexAut.dist_zero_iff _ _).mpr rfl).symm)
  change (∑ w : Vertex m k, adj dist a w y) = ∑ w : Vertex m k, adj dist a w o
  apply Fintype.sum_equiv σ
  intro w
  rw [← hy]
  simp [adj,hσ]

end Cameron.Johnson

namespace Cameron
variable {ι α V S : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- The actual intersection-count property, with ordinary finite cardinalities
of intermediate product vertices, for an arbitrary partition of label words. -/
def ActualCoherent (D : V → V → α) (P : (ι → α) → S) : Prop :=
  ∀ x y x' y' : ι → V, P (VertexCounts.relWord D x y)=P (VertexCounts.relWord D x' y') →
    ∀ A B : S,
      (Finset.univ.filter (fun z => P (VertexCounts.relWord D x z)=A ∧ P (VertexCounts.relWord D z y)=B)).card =
      (Finset.univ.filter (fun z => P (VertexCounts.relWord D x' z)=A ∧ P (VertexCounts.relWord D z y')=B)).card

/-- A cell-constant function can be evaluated at its cell label, choosing an
arbitrary representative for nonempty cells. -/
noncomputable def valueForCell (P : (ι → α) → S) (u : (ι → α) → ℝ) (s : S) : ℝ := by
  classical
  exact if h : ∃ w, P w=s then u h.choose else 0

omit [DecidableEq α] [Fintype S] in
private theorem valueForCell_eq (P : (ι → α) → S) (u : (ι → α) → ℝ) (hu : CellConstant P u)
    (w : ι → α) : u w=valueForCell P u (P w) := by
  classical
  unfold valueForCell
  split
  · rename_i h
    exact hu w h.choose h.choose_spec.symm
  · rename_i h
    exact False.elim (h ⟨w,rfl⟩)

/-- Group a weighted sum by a finite label; used for literal intermediate
counts, with no association-scheme assumption. -/
private theorem sum_by_label {U T : Type*} [Fintype U] [Fintype T] [DecidableEq T]
    (L : U → T) (f : T → ℝ) :
    (∑ z : U, f (L z)) = ∑ s : T, f s * ((Finset.univ.filter (fun z => L z=s)).card : ℝ) := by
  calc
    _ = ∑ z : U, ∑ s : T, if L z=s then f s else 0 := by simp
    _ = ∑ s : T, ∑ z : U, if L z=s then f s else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_boole,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : L z=s <;> simp [h]

omit [DecidableEq V] in
/-- The actual intersection property for all colors implies algebra closure
for all cell-constant functions. Surjectivity of the base labels ensures that
every output word can be tested using genuine product vertices. -/
theorem actual_implies_convClosed (D : V → V → α) (P : (ι → α) → S)
    (p : α → α → α → ℝ) (hp : ∀ a b x y, p a b (D x y)=Orbital.twoCount D a b x y)
    (hrealize : ∀ a, ∃ x y, D x y=a) (ha : ActualCoherent D P) : ConvClosed P p := by
  classical
  intro u v hu hv x y hxy
  obtain ⟨x₀,x₁,hx⟩ : ∃ x₀ x₁ : ι → V, VertexCounts.relWord D x₀ x₁=x := by
    choose s t h using fun i => hrealize (x i)
    exact ⟨s,t,funext h⟩
  obtain ⟨y₀,y₁,hy⟩ : ∃ y₀ y₁ : ι → V, VertexCounts.relWord D y₀ y₁=y := by
    choose s t h using fun i => hrealize (y i)
    exact ⟨s,t,funext h⟩
  rw [← hx,← hy] at hxy ⊢
  rw [VertexCounts.tensorConv_actual D p hp,VertexCounts.tensorConv_actual D p hp]
  let U := valueForCell P u
  let W := valueForCell P v
  have hsum (s t : ι → V) :
      (∑ z : ι → V, u (VertexCounts.relWord D s z)*v (VertexCounts.relWord D z t)) =
        ∑ A : S×S, (U A.1*W A.2) * ((Finset.univ.filter (fun z : ι → V =>
          P (VertexCounts.relWord D s z)=A.1 ∧ P (VertexCounts.relWord D z t)=A.2)).card : ℝ) := by
    calc
      _ = ∑ z : ι → V, U (P (VertexCounts.relWord D s z))*W (P (VertexCounts.relWord D z t)) := by
        apply Finset.sum_congr rfl
        intro z _
        exact congrArg₂ (· * ·) (valueForCell_eq P u hu _) (valueForCell_eq P v hv _)
      _ = _ := by
        have h := sum_by_label (fun z : ι → V => (P (VertexCounts.relWord D s z),P (VertexCounts.relWord D z t)))
          (fun A : S×S => U A.1*W A.2)
        rw [h]
        apply Finset.sum_congr rfl
        rintro ⟨A,B⟩ _
        simp [Prod.mk.injEq]
  rw [hsum,hsum]
  apply Finset.sum_congr rfl
  intro A _
  rw [ha x₀ x₁ y₀ y₁ hxy A.1 A.2]

omit [DecidableEq V] [Fintype S] in
/-- Algebra closure implies the literal intersection property by applying it
to the two relevant cell indicators and reading the product on actual vertices. -/
theorem convClosed_implies_actual (D : V → V → α) (P : (ι → α) → S)
    (p : α → α → α → ℝ) (hp : ∀ a b x y, p a b (D x y)=Orbital.twoCount D a b x y)
    (hc : ConvClosed P p) : ActualCoherent D P := by
  classical
  intro x y x' y' he A B
  let u := fun z : ι → α => if P z=A then (1:ℝ) else 0
  let v := fun z : ι → α => if P z=B then (1:ℝ) else 0
  have hu : CellConstant P u := by intro s t h; simp [u,h]
  have hv : CellConstant P v := by intro s t h; simp [v,h]
  have hh := hc u v hu hv _ _ he
  rw [VertexCounts.tensorConv_actual D p hp,VertexCounts.tensorConv_actual D p hp] at hh
  have hcount (s t : ι → V) :
      (∑ z : ι → V, u (VertexCounts.relWord D s z)*v (VertexCounts.relWord D z t)) =
      ((Finset.univ.filter (fun z : ι → V => P (VertexCounts.relWord D s z)=A ∧ P (VertexCounts.relWord D z t)=B)).card : ℝ) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro z _
    change (if P (VertexCounts.relWord D s z)=A then (1:ℝ) else 0) * (if P (VertexCounts.relWord D z t)=B then 1 else 0) = _
    by_cases h : P (VertexCounts.relWord D s z)=A <;> simp [h]
  exact_mod_cast (hcount x y).symm.trans (hh.trans (hcount x' y'))

end Cameron

namespace Cameron.Johnson
variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
variable {m n k : ℕ}

private theorem intersection_actual (hm : 2*k ≤ m) (a b : Fin (k+1)) (x y : Vertex m k) :
    intersection hm a b (dist x y) = Orbital.twoCount dist a b x y :=
  Orbital.twoCount_invariant dist pair_homogeneous _ _ _ _ _ _ (dist_representative hm _)

/-- **Actual Johnson transfer.** If the partition refines histograms and has
the actual intermediate-vertex intersection property for one admissible Johnson
base, it has that property for every other admissible Johnson base of the same rank.
There is no assumed eigenmatrix, abstract coherence, or large-m threshold. -/
theorem one_johnson_implies_every_johnson (hm : 2*k ≤ m) (hn : 2*k ≤ n)
    (P : (ι → Fin (k+1)) → S) (hh : HistogramRefining P)
    (hcoh : ActualCoherent (dist (m:=m) (k:=k)) P) : ActualCoherent (dist (m:=n) (k:=k)) P := by
  have hc : ConvClosed P (intersection hm) := actual_implies_convClosed dist P _ (intersection_actual hm) (dist_exists hm) hcoh
  obtain ⟨M,N,hM,hchar⟩ := johnson_characters hn
  have hclosed : ConvClosed P (intersection hn) := universal_convolution_transfer P hh _ hc 0 (valency hm)
    (fun a => (valency_pos hm a).ne') (intersection_unit hm) (intersection_valency hm) _ M N hM hchar
  exact convClosed_implies_actual dist P _ (intersection_actual hn) hclosed

/-- The actual Johnson intersection-count condition is equivalent to stability
under every real alphabet matrix, with no spectral premises assumed. -/
theorem johnson_actual_coherent_iff_all_transforms (hm : 2*k ≤ m)
    (P : (ι → Fin (k+1)) → S) (hh : HistogramRefining P) :
    ActualCoherent (dist (m:=m) (k:=k)) P ↔
      ∀ M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ, MatrixStable P M := by
  constructor
  · intro hcoh M
    have hc : ConvClosed P (intersection hm) := actual_implies_convClosed dist P _ (intersection_actual hm) (dist_exists hm) hcoh
    exact convolution_closed_implies_all_transforms P hh (intersection hm) hc 0 (valency hm)
      (fun a => (valency_pos hm a).ne') (intersection_unit hm) (intersection_valency hm) M
  · intro hstable
    obtain ⟨M,N,hM,hchar⟩ := johnson_characters hm
    apply convClosed_implies_actual dist P _ (intersection_actual hm)
    intro u v hu hv
    exact tensorConv_cellConstant P (intersection hm) M N hM hchar (hstable M) (hstable N) u v hu hv

end Cameron.Johnson
