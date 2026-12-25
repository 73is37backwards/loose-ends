module

public import problems.erdos_0610.lean.Arithmetic
public import problems.erdos_0610.lean.GlobalFinal

@[expose] public section


noncomputable section
open Finset
namespace Clique610
variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem main_local (G : SimpleGraph V) (t L : ℕ) (ht : 1≤t) (_hL : 1≤L)
    (hd : t*Clique610.Arithmetic.localC t L≤maxDeg G) (hdhi : maxDeg G≤2^L) :
    Fintype.card V*t≤4*maxDeg G*maxSafeCard G := by
  have hC : 0<Clique610.Arithmetic.localC t L := by
    unfold Clique610.Arithmetic.localC
    positivity
  have hdpos : 0<maxDeg G := (Nat.mul_pos (by omega) hC).trans_le hd
  exact maxSafeCard_parameter_nat G t L (by omega) hd hdpos hdhi

/-- Independent unconditional logarithmic improvement on the order-√n bound
    for a safe set in any finite graph. The threshold is explicit. -/
theorem erdos610_sqrt_log_bound (G : SimpleGraph V) (hN : 2^16≤Nat.log 2 (Fintype.card V)) :
    (1/256:ℝ)*Real.sqrt ((Fintype.card V:ℝ)*Real.log (Fintype.card V:ℝ)/
      Real.log (Real.log (Fintype.card V:ℝ)))≤maxSafeCard G := by
  exact Clique610.Arithmetic.sqrt_log_bound (Fintype.card V) (maxDeg G) (maxSafeCard G)
    hN (maxDeg_le_card G) (maxDeg_le_maxSafeCard G)
    (card_le_maxSafeCard_mul_deg G _ (hood_le_maxDeg G)) (main_local G)

/-- The uniform quantifiers for the first Erdős–Gallai–Tuza question, including
    graphs with isolated vertices. -/
theorem erdos610_first_question_nat (K : ℕ) : ∃ N : ℕ,
    ∀ (V : Type*) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
      N≤Fintype.card V → (K:ℝ)*Real.sqrt (Fintype.card V:ℝ)≤maxSafeCard G := by
  obtain ⟨N,hN⟩:=Clique610.Arithmetic.ratio_eventually_ge K
  use N
  intro V _ _ G hn
  exact hN _ _ _ hn (maxDeg_le_card G) (maxDeg_le_maxSafeCard G)
    (card_le_maxSafeCard_mul_deg G _ (hood_le_maxDeg G)) (main_local G)

/-- A clique transversal meets all inclusion-maximal cliques of size ≥2. -/
def CliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
    ∀ C, MaxLocalClique G univ C → 2≤C.card → (C ∩ T).Nonempty

theorem safe_complement_transversal (G : SimpleGraph V) (X : Finset V) (hX : SafeGlobal G X) :
    CliqueTransversal G (univ\X) := by
  intro C hC h2
  by_contra hn
  apply hX C hC h2
  intro x hx
  by_contra hxX
  exact hn ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨mem_univ _,hxX⟩⟩⟩


/-- Quantitative statement in the original covering formulation. The set covers every
    inclusion-maximal clique of order at least 2, and leaves the stated number uncovered. -/
theorem erdos610_transversal_sqrt_log_bound (G : SimpleGraph V)
    (hN : 2^16≤Nat.log 2 (Fintype.card V)) :
    ∃ T : Finset V, CliqueTransversal G T ∧
      (1/256:ℝ)*Real.sqrt ((Fintype.card V:ℝ)*Real.log (Fintype.card V:ℝ)/
        Real.log (Real.log (Fintype.card V:ℝ)))≤(Fintype.card V:ℝ)-(T.card:ℝ) := by
  obtain ⟨X,hX,hXe⟩:=maxSafeCard_attained G
  refine ⟨univ\X,safe_complement_transversal G X hX,?_⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _),sub_sub_cancel,hXe]
  exact erdos610_sqrt_log_bound G hN

/-- Original clique-transversal convention: for every real C, sufficiently
    large n guarantees a transversal of size strictly below n−C√n. -/
theorem erdos610_first_question (c : ℝ) : ∃ N : ℕ,
    ∀ (V : Type*) [DecidableEq V] [Fintype V] (G : SimpleGraph V), N≤Fintype.card V →
      ∃ T : Finset V, CliqueTransversal G T ∧ (T.card:ℝ)<(Fintype.card V:ℝ)-c*Real.sqrt (Fintype.card V:ℝ) := by
  obtain ⟨K,hK⟩:=exists_nat_gt c
  obtain ⟨N,hN⟩:=erdos610_first_question_nat K
  use max N 1
  intro V _ _ G hn
  have hmax := hN V G ((le_max_left N 1).trans hn)
  obtain ⟨X,hX,hXe⟩:=maxSafeCard_attained G
  refine ⟨univ\X,safe_complement_transversal G X hX,?_⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
  have hpos : 0<Real.sqrt (Fintype.card V:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0<Fintype.card V from (le_max_right N 1).trans hn))
  have hlt := mul_lt_mul_of_pos_right hK hpos
  rw [← hXe] at hmax
  linarith

set_option exponentiation.threshold 65536 in
/-- The quantitative bound with the threshold written in its literal
paper form. -/
theorem erdos610_transversal_explicit (G : SimpleGraph V)
    (hN : (2 : ℕ)^65536 ≤ Fintype.card V) :
    ∃ T : Finset V, CliqueTransversal G T ∧
      (1/256:ℝ)*Real.sqrt ((Fintype.card V:ℝ)*Real.log (Fintype.card V:ℝ)/
        Real.log (Real.log (Fintype.card V:ℝ))) ≤ (Fintype.card V:ℝ)-(T.card:ℝ) := by
  apply erdos610_transversal_sqrt_log_bound G
  change 65536 ≤ Nat.log 2 (Fintype.card V)
  exact Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) hN

#print axioms erdos610_sqrt_log_bound
#print axioms erdos610_first_question
#print axioms erdos610_transversal_sqrt_log_bound
#print axioms erdos610_transversal_explicit
end Clique610
