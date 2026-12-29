module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Finset Matrix

noncomputable section
namespace LewLower

abbrev W (j : ℕ) := Fin j → Fin 4

def base (x y : Fin 4) : ℝ := if x = y then -1 else 1

def H {j : ℕ} (x y : W j) : ℝ := ∏ i, base (x i) (y i)

theorem base_sum (a : Fin 4) : ∑ x, base x a = 2 := by
  fin_cases a <;> norm_num [Fin.sum_univ_succ, base]

theorem base_orth (a b : Fin 4) :
    ∑ x, base x a * base x b = if a = b then 4 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_succ, base]

theorem H_sum {j : ℕ} (a : W j) : ∑ x, H x a = 2 ^ j := by
  classical
  calc
    _ = ∏ i, ∑ z : Fin 4, base z (a i) := (Fintype.prod_sum _).symm
    _ = _ := by simp [base_sum]

theorem H_orth {j : ℕ} (a b : W j) :
    ∑ x, H x a * H x b = if a = b then 4 ^ j else 0 := by
  classical
  calc
    _ = ∑ x : W j, ∏ i, (base (x i) (a i) * base (x i) (b i)) := by
      simp only [H, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ z : Fin 4, base z (a i) * base z (b i) := (Fintype.prod_sum (fun (i : Fin j) (z : Fin 4) => base z (a i) * base z (b i))).symm
    _ = _ := by
      simp only [base_orth]
      by_cases h : a = b
      · simp [h]
      · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (fun h' => h (funext h'))
        rw [ite_eq_right h]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem H_pm {j : ℕ} (a b : W j) : H a b = 1 ∨ H a b = -1 := by
  have hh : H a b * H a b = 1 := by
    rw [H, ← Finset.prod_mul_distrib]
    have h : ∀ i, base (a i) (b i) * base (a i) (b i) = 1 := by
      intro i
      unfold base
      split <;> norm_num
    simp [h]
  exact mul_self_eq_one_iff.mp hh

def B {j : ℕ} (x y : W j) : ℝ := (1 + H x y) / 2

theorem B_binary {j : ℕ} (x y : W j) : B x y = 0 ∨ B x y = 1 := by
  rcases H_pm x y with h | h <;> norm_num [B, h]

def delta {j : ℕ} (a x : W j) : ℝ := if x = a then 1 else 0

def d {j : ℕ} (a b x : W j) : ℝ := delta a x - delta b x

def u {j : ℕ} (a b x : W j) : ℝ := (H x a - H x b) / 2^j

theorem sum_Bd {j : ℕ} (a b x : W j) :
    ∑ y, B x y * d a b y = (H x a - H x b) / 2 := by
  classical
  simp [d, delta, mul_sub, Finset.sum_sub_distrib, mul_ite, B]
  ring

theorem sum_Bu {j : ℕ} (a b x : W j) :
    ∑ y, B y x * u a b y = (4:ℝ)^j / (2 * 2^j) * d a b x := by
  classical
  have he (y : W j) : B y x * u a b y =
      (H y a - H y b + H y x * H y a - H y x * H y b) / (2 * 2^j) := by
    unfold B u
    ring
  simp only [he, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, H_sum, H_orth]
  unfold d delta
  have hi (p : Prop) [Decidable p] : (if p then (4:ℝ)^j else 0) = (4:ℝ)^j * (if p then 1 else 0) := by split <;> simp
  rw [hi (x=a), hi (x=b)]
  ring

def copies (j : ℕ) := 2 * 2^j

abbrev Side (j : ℕ) := W j × Fin (copies j)
abbrev Vertex (j r : ℕ) := (Side j ⊕ Side j) ⊕ Fin r

def A {j r : ℕ} : Matrix (Vertex j r) (Vertex j r) ℝ
  | .inl (.inl (x,_)), .inl (.inr (y,_)) => B x y
  | .inl (.inr (y,_)), .inl (.inl (x,_)) => B x y
  | _, _ => 0

def eig {j r : ℕ} (a b : W j) : Vertex j r → ℝ
  | .inl (.inl (x,_)) => u a b x
  | .inl (.inr (x,_)) => d a b x
  | .inr _ => 0

theorem A_graph (j r : ℕ) : (A (j := j) (r := r)).IsAdjMatrix where
  zero_or_one v w := by
    rcases v with ((⟨x,i⟩|⟨x,i⟩)|i) <;> rcases w with ((⟨y,e⟩|⟨y,e⟩)|e) <;>
      first | exact Or.inl rfl | apply B_binary
  symm := by
    ext v w
    rcases v with ((⟨x,i⟩|⟨x,i⟩)|i) <;> rcases w with ((⟨y,e⟩|⟨y,e⟩)|e) <;> rfl
  apply_diag v := by rcases v with ((⟨x,i⟩|⟨x,i⟩)|i) <;> rfl

theorem pow_four (j : ℕ) : (4:ℝ)^j = (2^j)^2 := by
  calc (4:ℝ)^j = (2^2)^j := by norm_num
       _ = (2^j)^2 := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]

theorem adjacency_eigen {j r : ℕ} (a b : W j) :
    (A (j := j) (r := r)) *ᵥ eig a b = ((4:ℝ)^j) • eig a b := by
  classical
  have hcard : (copies j : ℝ) = 2 * 2^j := by norm_num [copies]
  funext v
  rcases v with ((⟨x,i⟩|⟨x,i⟩)|i)
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      A, eig, ← Finset.mul_sum, sum_Bd, u, pow_four]
    rw [hcard]
    field_simp
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      A, eig, ← Finset.mul_sum, sum_Bu]
    rw [hcard]
    field_simp
  · simp [Matrix.mulVec, dotProduct, A, eig]

abbrev Legs {j : ℕ} (b : W j) := {a : W j // a ≠ b}

theorem eig_independent {j r : ℕ} (b : W j) :
    LinearIndependent ℝ (fun a : Legs b => eig (r := r) a.val b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  let e : Fin (copies j) := ⟨0, by unfold copies; positivity⟩
  let v : Vertex j r := Sum.inl (Sum.inr (a.val, e))
  have hh := congrFun hc v
  simpa [v, eig, d, delta, Finset.sum_apply, a.property, mul_ite, Subtype.val_inj] using hh

theorem card_legs {j : ℕ} (b : W j) : Fintype.card (Legs b) = 4^j - 1 := by
  classical
  simp [Legs, Fintype.card_subtype_compl]

theorem card_vertices (j r : ℕ) : Fintype.card (Vertex j r) = 4 * (2^j)^3 + r := by
  have hh : 4^j = (2^j:ℕ)^2 := by
    calc 4^j = ((2:ℕ)^2)^j := by norm_num
         _ = (2^j)^2 := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun]
  simp only [Fintype.card_fin, hh]
  unfold copies
  ring

end LewLower
end
#print axioms LewLower.H_orth
#print axioms LewLower.A_graph
#print axioms LewLower.adjacency_eigen
#print axioms LewLower.eig_independent
#print axioms LewLower.card_vertices
