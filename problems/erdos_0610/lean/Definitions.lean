module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open Finset
open scoped BigOperators
namespace Clique610

variable {V : Type*}

def Clique (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

def MaxLocalClique (G : SimpleGraph V) (R S : Finset V) : Prop :=
  S.Nonempty ∧ S ⊆ R ∧ Clique G S ∧ ∀ T ⊆ R, S ⊆ T → Clique G T → T = S

def SafeLocal (G : SimpleGraph V) (R S : Finset V) : Prop :=
  ∀ C, MaxLocalClique G R C → ¬ C ⊆ S

def CliqueConstraint (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V)) : Prop :=
  ∅ ∈ F ∧ (∀ A ∈ F, A ⊆ R) ∧ (∀ A ∈ F, ∀ B ⊆ A, B ∈ F) ∧
  (∀ A ⊆ R, (∀ B ⊆ A, Clique G B → B ∈ F) → A ∈ F)

def safeFamily (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V)) : Finset (Finset V) :=
  by classical exact F.filter (SafeLocal G R)

def neighbors (G : SimpleGraph V) (A : Finset V) (x : V) : Finset V :=
  by classical exact A.filter (G.Adj x)

def edgeCount (G : SimpleGraph V) (A : Finset V) : ℕ := ∑ x ∈ A, (neighbors G A x).card

def weight (G : SimpleGraph V) (D : ℝ) (f : V → ℝ) (A : Finset V) : ℝ :=
  (∏ x ∈ A, f x) * ((1 / D) ^ edgeCount G A)

def paramC (t L : ℕ) : ℕ := 2 * ((2*t+1)^2 * (1+6*(1+2*t*(L+1))))^(2*t)

@[simp] theorem mem_neighbors {G : SimpleGraph V} {A : Finset V} {x y : V} :
  y ∈ neighbors G A x ↔ y ∈ A ∧ G.Adj x y := by classical simp [neighbors]

@[simp] theorem mem_safeFamily {G : SimpleGraph V} {R A : Finset V} {F : Finset (Finset V)} :
  A ∈ safeFamily G R F ↔ A ∈ F ∧ SafeLocal G R A := by classical simp [safeFamily]

theorem safeLocal_empty (G : SimpleGraph V) (R : Finset V) : SafeLocal G R ∅ := by
  intro C hC h
  exact hC.1.ne_empty (Finset.eq_empty_iff_forall_notMem.mpr (by intro x hx; exact Finset.notMem_empty x (h hx)))

theorem Clique.mono {G : SimpleGraph V} {A B : Finset V} (h : Clique G B) (hAB : A ⊆ B) : Clique G A := by
  intro x hx y hy hne
  exact h x (hAB hx) y (hAB hy) hne

section
variable [DecidableEq V]

theorem edgeCount_union_disjoint (G : SimpleGraph V) (A B : Finset V) (h : Disjoint A B) :
    edgeCount G (A ∪ B) = edgeCount G A + edgeCount G B +
      2 * (∑ x ∈ B, (neighbors G A x).card) := by
  classical
  have hn (x : V) : neighbors G (A ∪ B) x = neighbors G A x ∪ neighbors G B x := by
    ext y; simp [or_and_right]
  have hd (x : V) : Disjoint (neighbors G A x) (neighbors G B x) :=
    Finset.disjoint_left.mpr (fun x hx hy => Finset.disjoint_left.mp h (mem_neighbors.mp hx).1 (mem_neighbors.mp hy).1)
  have hc (x : V) : (neighbors G (A ∪ B) x).card = (neighbors G A x).card + (neighbors G B x).card := by
    rw [hn, Finset.card_union_of_disjoint (hd x)]
  have cross : (∑ x ∈ A, (neighbors G B x).card) = ∑ x ∈ B, (neighbors G A x).card := by
    simp only [neighbors, Finset.card_filter]
    rw [Finset.sum_comm]
    congr 1
    ext x; congr 1; ext y
    rw [G.adj_comm]
  simp only [edgeCount, hc, Finset.sum_union h, Finset.sum_add_distrib, cross]
  omega

end

theorem weight_pos (G : SimpleGraph V) (D : ℝ) (hD : 0 < D) (f : V → ℝ)
    (hf : ∀ x, 0 < f x) (A : Finset V) : 0 < weight G D f A := by
  unfold weight
  exact mul_pos (Finset.prod_pos (fun x _ => hf x)) (pow_pos (div_pos zero_lt_one hD) _)

theorem weight_le_one (G : SimpleGraph V) (D : ℝ) (hD : 1 ≤ D) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (A : Finset V) : weight G D f A ≤ 1 := by
  have hd0 : 0 ≤ 1/D := by positivity
  have hd1 : 1/D ≤ 1 := (div_le_one (by linarith)).mpr hD
  unfold weight
  have hh : (∏ x ∈ A, f x) ≤ 1 := by
    calc
      _ ≤ ∏ _x ∈ A, (1:ℝ) := Finset.prod_le_prod₀ (fun x hx => (hf x).1) (fun x hx => (hf x).2)
      _ = 1 := by simp
  have hp : (1 / D) ^ edgeCount G A ≤ 1 := pow_le_one₀ hd0 hd1
  nlinarith [mul_le_mul hh hp (pow_nonneg hd0 _) (by norm_num : (0:ℝ) ≤ 1)]

theorem weight_union_disjoint [DecidableEq V] (G : SimpleGraph V) (D : ℝ) (f : V → ℝ)
    (A B : Finset V) (h : Disjoint A B) :
    weight G D f (A ∪ B) = weight G D f A * weight G D f B *
      (1 / D) ^ (2 * ∑ x ∈ B, (neighbors G A x).card) := by
  simp only [weight, Finset.prod_union h, edgeCount_union_disjoint G A B h, pow_add]
  ring

end Clique610
