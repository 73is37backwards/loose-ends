module

public import problems.tao_asymmetric_bsg.lean.Moment

@[expose] public section

open scoped BigOperators
open Finset
namespace CrootBSG
theorem exterior_pair_card {n L : ℕ} (U : Finset (Word n L)) (J : Finset (Fin n)) :
    (((U.product J).filter (fun p => (p.1 p.2).val = 0)).card : ℤ) =
      ∑ a ∈ U, zeroCount J a := by
  classical
  rw [← Finset.sum_boole]
  exact Finset.sum_product U J (fun p => if (p.1 p.2).val = 0 then (1:ℤ) else 0)

theorem lower_exterior_counts {n L c C : ℕ}
    (hn : 4*L*c^2*(C+1)+2 ≤ n) (hL : 2 ≤ L) (hc : 0 < c)
    (U : Finset (Word n L)) (J : Finset (Fin n))
    (hU : L^n ≤ c*U.card) (hJ : n ≤ c*J.card) :
    C*L^n < ((U.product J).filter (fun p => (p.1 p.2).val = 0)).card := by
  classical
  let m : ℤ := (L:ℤ)^n
  let b : ℤ := J.card
  let u : ℤ := U.card
  let T : ℤ := ∑ a ∈ U, zeroCount J a
  have hm : 0 < m := by dsimp [m]; positivity
  have hb : 0 < b := by
    dsimp [b]
    have hn0 : 0 < n := by omega
    by_contra hb
    have hz : J.card = 0 := by omega
    simp [hz] at hJ
    omega
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hLi : 2 ≤ (L:ℤ) := by exact_mod_cast hL
  have hci : 0 < (c:ℤ) := by exact_mod_cast hc
  have hUi : m ≤ (c:ℤ)*u := by dsimp [m,u]; exact_mod_cast hU
  have hJi : (n:ℤ) ≤ (c:ℤ)*b := by dsimp [b]; exact_mod_cast hJ
  have hni : (4:ℤ)*L*c^2*(C+1)+2 ≤ n := by exact_mod_cast hn
  have hn2 : 2 ≤ n := by omega
  have Hsquare : ∑ a ∈ U, ((L:ℤ)*zeroCount J a - b)^2 ≤ m*b*(L-1) := by
    calc
      _ ≤ ∑ a : Word n L, ((L:ℤ)*zeroCount J a - b)^2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
        intro a ha hau
        positivity
      _ = _ := by
        simpa [m,b] using variance_bound hn2 (by omega : 0 < L) J
  have Hpt (a : Word n L) :
      b^2 ≤ ((L:ℤ)*zeroCount J a - b)^2 + 2*L*b*zeroCount J a := by
    nlinarith [sq_nonneg ((L:ℤ)*zeroCount J a)]
  have Hsum := Finset.sum_le_sum (s:=U) fun a _ => Hpt a
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at Hsum
  change u*b^2 ≤ (∑ a ∈ U, ((L:ℤ)*zeroCount J a - b)^2) + 2*L*b*T at Hsum
  have Hdiv : u*b ≤ m*(L-1)+2*L*T := by
    apply le_of_mul_le_mul_right _ hb
    nlinarith [Hsum,Hsquare]
  have hB : 2*(c:ℤ)*(L-1) ≤ b := by
    apply le_of_mul_le_mul_left _ hci
    have hC : (0:ℤ) ≤ C := by positivity
    have hc1 : 1 ≤ (c:ℤ) := by omega
    have hrl : 0 ≤ (L:ℤ)*c^2 := by positivity
    nlinarith [hJi,hni, mul_nonneg hrl hC]
  have hAbs : 2*m*(L-1) ≤ u*b := by
    calc
      _ ≤ (2*(c:ℤ)*u)*(L-1) := by
        apply mul_le_mul_of_nonneg_right _ (by omega)
        linarith
      _ = u*(2*(c:ℤ)*(L-1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB hu
  have hT : u*b ≤ 4*L*T := by linarith
  have hMN : m*n ≤ (c:ℤ)^2*(u*b) := by
    calc
      _ ≤ m*((c:ℤ)*b) := mul_le_mul_of_nonneg_left hJi hm.le
      _ ≤ ((c:ℤ)*u)*((c:ℤ)*b) := mul_le_mul_of_nonneg_right hUi (by positivity)
      _ = _ := by ring
  have hBound : m*n ≤ (4*L*(c:ℤ)^2)*T := by
    calc
      _ ≤ (c:ℤ)^2*(u*b) := hMN
      _ ≤ (c:ℤ)^2*(4*L*T) := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by ring
  have hStrict : (C:ℤ)*m < T := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*(L:ℤ)*c^2 by positivity)
    calc
      _ < m*n := by
        have hN : 4*(L:ℤ)*c^2*C < n := by
          nlinarith [hni, show 0 ≤ (L:ℤ)*c^2 by positivity]
        convert mul_lt_mul_of_pos_left hN hm using 1; ring
      _ ≤ _ := hBound
  change (C:ℤ)*(L:ℤ)^n < ∑ a ∈ U, zeroCount J a at hStrict
  rw [← exterior_pair_card U J] at hStrict
  exact_mod_cast hStrict

end CrootBSG
