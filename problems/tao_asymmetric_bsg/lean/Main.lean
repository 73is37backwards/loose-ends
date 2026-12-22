module

public import problems.tao_asymmetric_bsg.lean.Bridge
public import problems.tao_asymmetric_bsg.lean.Graph
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

open scoped BigOperators Pointwise
open Finset
namespace CrootBSG
noncomputable section

theorem dimension_le_cube (n L:ℕ) (hL:2≤L) : n ≤ L^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos : 1 ≤ L^n := by
      exact Nat.succ_le_of_lt (pow_pos (by omega : 0 < L) _)
    calc
      n+1 ≤ L^n+L^n := Nat.add_le_add ih hpos
      _ = L^n*2 := by ring
      _ ≤ L^n*L := Nat.mul_le_mul_left _ hL

private theorem croot_lev_4_9_aux
    (graph : ℕ → ℕ → Finset (ℤ × ℤ))
    (graph_sub : ∀ n L, graph n L ⊆ (A n L).product (B n L))
    (graph_cnt : ∀ n L, 2≤L → 1≤n →
      L*(graph n L).card=(L-1)*(A n L).card*(B n L).card)
    (graph_sum : ∀ n L, (graph n L).image (fun p => p.1+p.2) ⊆ A n L)
    (δ K c C : ℝ) (_hδ : 0 < δ) (hδ1 : δ < 1)
    (hK : 1 < K) (hc : 0 < c) (_hC : 0 < C) :
    ∃ (A₀ B₀ : Finset ℤ) (G₀ : Finset (ℤ × ℤ)),
      A₀.Nonempty ∧ B₀.Nonempty ∧ B₀.card ≤ A₀.card ∧
      G₀ ⊆ A₀.product B₀ ∧
      (G₀.image (fun p => p.1+p.2) ⊆ A₀) ∧
      δ * A₀.card * B₀.card ≤ (G₀.card : ℝ) ∧
      ((G₀.image (fun p => p.1+p.2)).card : ℝ) < K*A₀.card ∧
      ∀ A' B' : Finset ℤ, A' ⊆ A₀ → B' ⊆ B₀ →
        c*A₀.card ≤ (A'.card : ℝ) → c*B₀.card ≤ (B'.card : ℝ) →
        C*A₀.card < ((A'+B').card : ℝ) := by
  classical
  obtain ⟨L,hLr⟩ := exists_nat_gt (max (2:ℝ) (1/(1-δ)))
  obtain ⟨q,hqr⟩ := exists_nat_gt (max (1:ℝ) (1/c))
  obtain ⟨N,hNr⟩ := exists_nat_gt C
  have hL : 2 ≤ L := by
    have H := lt_of_le_of_lt (le_max_left (2:ℝ) (1/(1-δ))) hLr
    exact_mod_cast H.le
  have hq : 0 < q := by
    have H := lt_of_le_of_lt (le_max_left (1:ℝ) (1/c)) hqr
    exact_mod_cast (lt_trans zero_lt_one H)
  have hδL : δ*(L:ℝ) ≤ L-1 := by
    have H := lt_of_le_of_lt (le_max_right (2:ℝ) (1/(1-δ))) hLr
    have hpos : 0 < 1-δ := by linarith
    have H' := (div_lt_iff₀ hpos).mp H
    nlinarith
  have hqc : 1 ≤ (q:ℝ)*c := by
    have H := lt_of_le_of_lt (le_max_right (1:ℝ) (1/c)) hqr
    exact ((div_lt_iff₀ hc).mp H).le
  let n := 4*L*q^2*(N+1)+2
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hAcard := card_A n L hL
  have hBcard := card_B n L hL
  have hApos : 0 < (A n L).card := by rw [hAcard]; positivity
  have hBpos : 0 < (B n L).card := by rw [hBcard]; omega
  refine ⟨A n L,B n L,graph n L,Finset.card_pos.mp hApos,
    Finset.card_pos.mp hBpos,?_,graph_sub n L,graph_sum n L,?_,?_,?_⟩
  · rw [hBcard,hAcard]
    exact dimension_le_cube n L hL
  · have H := graph_cnt n L hL (by omega)
    have H' : (L:ℝ)*(graph n L).card = ((L-1:ℕ):ℝ)*(A n L).card*(B n L).card := by
      exact_mod_cast H
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at H'
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<L by positivity)
    have H'' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδL (show (0:ℝ)≤(A n L).card by positivity))
      (show (0:ℝ)≤(B n L).card by positivity)
    nlinarith
  · have H := Finset.card_le_card (graph_sum n L)
    have hApos' : 0 < ((A n L).card:ℝ) := by exact_mod_cast hApos
    have H' : ((graph n L |>.image (fun p => p.1+p.2)).card:ℝ) ≤ (A n L).card := by
      exact_mod_cast H
    exact H'.trans_lt (by nlinarith)
  · intro A' B' hA' hB' hAf hBf
    have hAf' : (A n L).card ≤ q*A'.card := by
      have H := mul_le_mul_of_nonneg_left hAf (show (0:ℝ)≤q by positivity)
      have H' := mul_le_mul_of_nonneg_right hqc (show (0:ℝ)≤(A n L).card by positivity)
      exact_mod_cast (show ((A n L).card:ℝ) ≤ q*A'.card by nlinarith)
    have hBf' : (B n L).card ≤ q*B'.card := by
      have H := mul_le_mul_of_nonneg_left hBf (show (0:ℝ)≤q by positivity)
      have H' := mul_le_mul_of_nonneg_right hqc (show (0:ℝ)≤(B n L).card by positivity)
      exact_mod_cast (show ((B n L).card:ℝ) ≤ q*B'.card by nlinarith)
    rw [hAcard] at hAf'
    rw [hBcard] at hBf'
    have hLow := lower_sumset (n:=n) (L:=L) (c:=q) (C:=N) (le_refl n) hL hq A' B' hA' hB' hAf' hBf'
    rw [← hAcard] at hLow
    have hLow' : (N:ℝ)*(A n L).card < (A'+B').card := by exact_mod_cast hLow
    have hApos' : 0 < ((A n L).card:ℝ) := by exact_mod_cast hApos
    exact (mul_lt_mul_of_pos_right hNr hApos').trans hLow'

/-- Croot--Lev Problem 4.9: failure for every fixed density strictly below one,
including arbitrarily dense allowed graphs. The conclusion refers to ordinary
integer sumsets, and the allowed sums are all contained in the larger summand. -/
theorem croot_lev_4_9
    (δ K c C : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hK : 1 < K) (hc : 0 < c) (hC : 0 < C) :
    ∃ (A₀ B₀ : Finset ℤ) (G₀ : Finset (ℤ × ℤ)),
      A₀.Nonempty ∧ B₀.Nonempty ∧ B₀.card ≤ A₀.card ∧
      G₀ ⊆ A₀.product B₀ ∧
      (G₀.image (fun p => p.1+p.2) ⊆ A₀) ∧
      δ * A₀.card * B₀.card ≤ (G₀.card : ℝ) ∧
      ((G₀.image (fun p => p.1+p.2)).card : ℝ) < K*A₀.card ∧
      ∀ A' B' : Finset ℤ, A' ⊆ A₀ → B' ⊆ B₀ →
        c*A₀.card ≤ (A'.card : ℝ) → c*B₀.card ≤ (B'.card : ℝ) →
        C*A₀.card < ((A'+B').card : ℝ) := by
  exact croot_lev_4_9_aux G graph_subset
    (fun n L hL _ => graph_card n L hL) graph_sums_subset δ K c C hδ hδ1 hK hc hC

end
end CrootBSG
