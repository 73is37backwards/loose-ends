module
public import problems.lew_compound_laplacian.lean.FermionOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
open scoped BigOperators
namespace Lew.Fermion
open Bits
noncomputable section

def dotF {Ω : Type} [Fintype Ω] (x y : Ω → ℝ) : ℝ := ∑ s, x s * y s

theorem dotF_comm {Ω} [Fintype Ω] (x y : Ω → ℝ) : dotF x y = dotF y x := by
  simp only [dotF,mul_comm]

theorem dotF_nonneg {Ω} [Fintype Ω] (x : Ω → ℝ) : 0 ≤ dotF x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dotF_cauchy {Ω} [Fintype Ω] (x y : Ω → ℝ) :
    dotF x y ^ 2 ≤ dotF x x * dotF y y := by
  simpa only [dotF, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

def combo {I Ω} [Fintype I] (c : I → ℝ) (v : I → Ω → ℝ) (s : Ω) : ℝ :=
  ∑ i, c i * v i s

theorem dotF_combo {I Ω} [Fintype I] [Fintype Ω] (x : Ω → ℝ) (c : I → ℝ) (v : I → Ω → ℝ) :
    dotF x (combo c v) = ∑ i, c i * dotF x (v i) := by
  unfold dotF combo
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Finite real Bessel inequality, from expansion of the projection. -/
theorem bessel {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] (v : I → Ω → ℝ)
    (orth : ∀ i j, dotF (v i) (v j) = if i=j then 1 else 0) (x : Ω → ℝ) :
    (∑ i, dotF x (v i) ^ 2) ≤ dotF x x := by
  let c : I → ℝ := fun i => dotF x (v i)
  let w := combo c v
  have hw (i : I) : dotF w (v i) = c i := by
    rw [dotF_comm, dotF_combo]
    simp [orth]
  have hwself : dotF w w = ∑ i, c i ^ 2 := by
    change dotF w (combo c v) = _
    rw [dotF_combo]
    simp only [hw, sq]
  have hxw : dotF x w = ∑ i, c i ^ 2 := by
    change dotF x (combo c v) = _
    rw [dotF_combo]
    simp only [c, sq]
  change (∑ i, c i ^ 2) ≤ dotF x x
  have h := dotF_cauchy x w
  rw [hxw,hwself] at h
  by_contra! hbad
  have hs : 0 < ∑ i, c i ^ 2 := (dotF_nonneg x).trans_lt hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) hs]

def flipEquiv {n} (i : Fin n) : Config n ≃ Config n :=
  ⟨flip i, flip i, flip_twice i, flip_twice i⟩

theorem op_adjoint {n} (b : Bool) (i : Fin n) (ψ φ : Wave n ℝ) :
    dotF (op b i ψ) φ = dotF ψ (op (!b) i φ) := by
  unfold dotF
  rw [← (flipEquiv i).sum_comp (fun x => op b i ψ x * φ x)]
  apply Finset.sum_congr rfl
  intro x _
  change op b i ψ (flip i x) * φ (flip i x) = _
  simp only [op,flip_at,flip_twice,signBit_flip,Fin.lt_irrefl,decide_false,Bool.xor_false]
  cases x i <;> cases b <;> cases signBit i x <;> simp [signed]

def density {n} (ψ : Wave n ℝ) (i j : Fin n) : ℝ := dotF (op false i ψ) (op false j ψ)

def prob {n} (ψ : Wave n ℝ) (i : Fin n) : ℝ := ∑ x, if x i then (ψ x)^2 else 0

theorem density_diag {n} (ψ : Wave n ℝ) (i : Fin n) : density ψ i i = prob ψ i := by
  rw [density,op_adjoint]
  unfold dotF prob
  apply Finset.sum_congr rfl; intro x _
  have h := op_diag (R:=ℝ) neg_neg true i ψ x
  change op true i (op false i ψ) x = _ at h
  simp only [Bool.not_false]; rw [h]; cases x i <;> simp [sq]

/-- Orthogonal complement of the one-body Gram matrix, proved on the signed Boolean basis. -/
theorem gram_car {n} (ψ : Wave n ℝ) (i j : Fin n) :
    density ψ i j + dotF (op true i ψ) (op true j ψ) =
      if i=j then dotF ψ ψ else 0 := by
  unfold density
  rw [dotF_comm (op true i ψ),op_adjoint,op_adjoint]
  simp only [Bool.not_false,Bool.not_true,dotF,← Finset.sum_add_distrib]
  by_cases h : i=j
  · subst j
    simp only [ite_true]
    apply Finset.sum_congr rfl; intro x _
    have h1 := op_diag (R:=ℝ) neg_neg true i ψ x
    have h2 := op_diag (R:=ℝ) neg_neg false i ψ x
    change op true i (op false i ψ) x = _ at h1
    change op false i (op true i ψ) x = _ at h2
    rw [h1,h2]; cases x i <;> simp
  · simp only [h,ite_false]
    apply Finset.sum_eq_zero; intro x _
    have h1 := op_anti (R:=ℝ) (neg_zero) neg_neg true false h ψ x
    rw [h1]; ring

/-- Doubling the configuration space yields orthonormal columns (annihilation, creation). -/
def column {n} (ψ : Wave n ℝ) (i : Fin n) : Config n ⊕ Config n → ℝ :=
  Sum.elim (op false i ψ) (op true i ψ)

def probe {n} (ψ : Wave n ℝ) (i : Fin n) : Config n ⊕ Config n → ℝ :=
  Sum.elim (op false i ψ) (fun _ => 0)

theorem row_contraction {n} (ψ : Wave n ℝ) (H : dotF ψ ψ = 1) (i : Fin n) :
    (∑ j, (density ψ i j)^2) ≤ prob ψ i := by
  have orth (i j : Fin n) : dotF (column ψ i) (column ψ j) = if i=j then 1 else 0 := by
    simpa [dotF,column,Fintype.sum_sum_type,density] using (gram_car ψ i j).trans (by rw [H])
  have hp (j : Fin n) : dotF (probe ψ i) (column ψ j) = density ψ i j := by
    simp [dotF,probe,column,Fintype.sum_sum_type,density]
  have hi : dotF (probe ψ i) (probe ψ i) = prob ψ i := by
    simpa [dotF,probe,density,Fintype.sum_sum_type] using density_diag ψ i
  simpa only [hp,hi] using bessel (column ψ) orth (probe ψ i)

theorem offdiag_row_contraction {n} (ψ : Wave n ℝ) (H : dotF ψ ψ = 1) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, (density ψ i j)^2) ≤ prob ψ i * (1 - prob ψ i) := by
  have hr := row_contraction ψ H i
  have he := Finset.sum_erase_add (s:=Finset.univ) (f:=fun j => (density ψ i j)^2)
    (Finset.mem_univ i)
  rw [density_diag] at he
  linarith

end
end Lew.Fermion
