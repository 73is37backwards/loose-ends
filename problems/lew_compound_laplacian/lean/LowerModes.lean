module
public import problems.lew_compound_laplacian.lean.Walsh
public import problems.lew_compound_laplacian.lean.Scales
public import problems.lew_compound_laplacian.lean.LowerAlgebra
import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open Matrix Finset

noncomputable section
namespace LewLower

def modes {j r : ℕ} (b : W j) (v : Vertex j r) (a : Legs b) : ℝ := eig a.val b v

def pivot {j r : ℕ} (b : W j) (a : Legs b) : Vertex j r :=
  Sum.inl (Sum.inr (a.val, ⟨0, by unfold copies; positivity⟩))

theorem modes_pivot {j r : ℕ} (b : W j) (i a : Legs b) :
    modes b (pivot (r:=r) b i) a = if i=a then 1 else 0 := by
  simp [modes,pivot,eig,d,delta,i.property,Subtype.val_inj]

theorem modes_eq {j r : ℕ} (b : W j) (v : Vertex j r) (a : Legs b) :
    ∑ y, A v y * modes b y a = (4:ℝ)^j * modes b v a :=
  congrFun (adjacency_eigen (r:=r) a.val b) v

end LewLower
end
