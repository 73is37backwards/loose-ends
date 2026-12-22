module

public import problems.zelinsky_anti_tau.lean.ZelinskySieve

@[expose] public section

namespace Zelinsky

open Finset
open scoped BigOperators

theorem bad_card_rat (n i : ℕ) :
    ((badSet n i).card:ℚ) ≤ (n:ℚ)/8*(1/((i:ℚ)+1)-1/((i:ℚ)+2))+1/2 := by
  let d := (2*i+3)^2
  have hc : ((badSet n i).card:ℚ) ≤ (((n/d+1)/2:ℕ):ℚ) := by
    exact_mod_cast bad_card_nat n i
  have h1 : (((n/d+1)/2:ℕ):ℚ) ≤ (((n/d:ℕ):ℚ)+1)/2 := by
    exact_mod_cast (Nat.cast_div_le (α:=ℚ) (m:=n/d+1) (n:=2))
  have h2 : ((n/d:ℕ):ℚ) ≤ (n:ℚ)/(d:ℚ) := Nat.cast_div_le
  have he : (d:ℚ) = (2*(i:ℚ)+3)^2 := by dsimp [d]; push_cast; ring
  have h3 : 0 < (d:ℚ) := by rw [he]; positivity
  have h4 : 0 < 4*((i:ℚ)+1)*((i:ℚ)+2) := by positivity
  have h5 : 4*((i:ℚ)+1)*((i:ℚ)+2) ≤ (d:ℚ) := by rw [he]; nlinarith
  have h6 : (n:ℚ)/(d:ℚ) ≤ (n:ℚ)/(4*((i:ℚ)+1)*((i:ℚ)+2)) :=
    div_le_div_of_nonneg_left (by positivity) h4 h5
  have hid : (n:ℚ)/(4*((i:ℚ)+1)*((i:ℚ)+2))/2 =
      (n:ℚ)/8*(1/((i:ℚ)+1)-1/((i:ℚ)+2)) := by
    field_simp
    ring
  linarith

theorem reciprocal_telescopes (m : ℕ) :
    ∑ i ∈ range m, (1/((i:ℚ)+1)-1/((i:ℚ)+2)) = 1-1/((m:ℚ)+1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [sum_range_succ,ih]
      push_cast
      ring

theorem anti_lower (n : ℕ) : (3:ℚ)*n/8-(n.sqrt:ℚ)/2-1/2 ≤ antiCount n := by
  have hu : (oddSet n).card ≤ antiCount n + ∑ i ∈ range n.sqrt, (badSet n i).card := by
    calc
      _ ≤ _ := card_le_card (odd_bad_cover n)
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  have hc : ((oddSet n).card:ℚ) ≤ (antiCount n:ℚ) +
      ∑ i ∈ range n.sqrt, ((badSet n i).card:ℚ) := by exact_mod_cast hu
  have hs : ∑ i ∈ range n.sqrt, ((badSet n i).card:ℚ) ≤ (n:ℚ)/8+(n.sqrt:ℚ)/2 := by
    calc
      _ ≤ ∑ i ∈ range n.sqrt, ((n:ℚ)/8*(1/((i:ℚ)+1)-1/((i:ℚ)+2))+1/2) :=
        sum_le_sum (fun i _ => bad_card_rat n i)
      _ = (n:ℚ)/8*(1-1/((n.sqrt:ℚ)+1))+(n.sqrt:ℚ)/2 := by
        rw [sum_add_distrib,←mul_sum,reciprocal_telescopes]
        simp
        ring
      _ ≤ _ := by
        apply add_le_add_left
        exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hodd : (n:ℚ)/2-1/2 ≤ ((oddSet n).card:ℚ) := by
    rw [oddCount]
    have hn' : n ≤ 2*((n+1)/2)+1 := by omega
    exact_mod_cast (show (n:ℚ)/2-1/2 ≤ (((n+1)/2:ℕ):ℚ) by
      have hh : (n:ℚ) ≤ 2*(((n+1)/2:ℕ):ℚ)+1 := by exact_mod_cast hn'
      linarith)
  linarith

end Zelinsky
