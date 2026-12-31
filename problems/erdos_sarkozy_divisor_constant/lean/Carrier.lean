module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

private theorem floor_half_nat {m c:ℕ} (hc:0<c) (hcm:c≤m) :
    (m:ℝ)/(2*(c:ℝ)) ≤ (↑(m/c):ℝ) := by
  have hp : 0 < m/c := Nat.div_pos hcm hc
  have hmod := Nat.mod_lt m hc
  have heq := Nat.div_add_mod m c
  have hm : m ≤ 2*c*(m/c) := by
    nlinarith
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)*c)).2
  exact_mod_cast (show m ≤ m/c*(2*c) by simpa [mul_assoc, mul_comm, mul_left_comm] using hm)

private theorem gcd_carrier_weight {a q m:ℕ} (ha:0<a) (_hq:0<q) (ham:a≤m) :
    (m:ℝ)*((a.gcd q:ℝ)/(2*a)) ≤ (↑(m/(a/(a.gcd q))):ℝ) := by
  have hg : 0 < a.gcd q := Nat.gcd_pos_of_pos_left q ha
  have hga := Nat.gcd_dvd_left a q
  have hc : 0 < a/(a.gcd q) := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hcm : a/(a.gcd q) ≤ m := (Nat.div_le_self _ _).trans ham
  have hmul := Nat.div_mul_cancel hga
  have hr : (↑(a / a.gcd q):ℝ) * (↑(a.gcd q):ℝ) = a := by exact_mod_cast hmul
  calc
    (m:ℝ)*((a.gcd q:ℝ)/(2*a)) = (m:ℝ)/(2*(↑(a/a.gcd q):ℝ)) := by
      have hapos : (0:ℝ)<a := by exact_mod_cast ha
      have hcpos : (0:ℝ)<(↑(a/a.gcd q):ℝ) := by exact_mod_cast hc
      field_simp
      nlinarith
    _ ≤ _ := floor_half_nat hc hcm

private theorem gcd_carrier_dvd {a q r:ℕ} (hr:a/a.gcd q∣r) : a∣q*r := by
  have h := Nat.mul_dvd_mul (Nat.gcd_dvd_right a q) hr
  rwa [Nat.mul_comm (a.gcd q), Nat.div_mul_cancel (Nat.gcd_dvd_left a q)] at h

theorem carrier_divisor_average_of_mul_le (A:Set ℕ) {q x y:ℕ}
    (hq:0<q) (hqx:q≤x) (hyq:y*q≤x) :
    (∑ a∈(Icc 1 y).filter (·∈A), (a.gcd q:ℝ)/(2*a)) ≤ (D A x:ℝ) := by
  classical
  let m := x/q
  let B := (Icc 1 y).filter (·∈A)
  have hm : 0<m := Nat.div_pos hqx hq
  have hym : y≤m := (Nat.le_div_iff_mul_le hq).2 hyq
  have htotal : (m:ℝ) * (∑ a∈B, (a.gcd q:ℝ)/(2*a)) ≤ (m:ℝ)*(D A x:ℝ) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a∈B, (↑(m/(a/a.gcd q)):ℝ) := by
        apply sum_le_sum
        intro a ha
        have ha' := mem_Icc.mp (mem_filter.mp ha).1
        exact gcd_carrier_weight (by omega) hq (ha'.2.trans hym)
      _ = ∑ a∈B, ∑ r∈Ioc 0 m, (if a/a.gcd q∣r then (1:ℝ) else 0) := by
        apply sum_congr rfl
        intro a _
        rw [← Nat.Ioc_filter_dvd_card_eq_div m (a/a.gcd q)]
        simp
      _ = ∑ r∈Ioc 0 m, ∑ a∈B, (if a/a.gcd q∣r then (1:ℝ) else 0) := sum_comm
      _ ≤ ∑ r∈Ioc 0 m, (D A x:ℝ) := by
        apply sum_le_sum
        intro r hr
        have hr' := mem_Ioc.mp hr
        have hqr : q*r≤x := by
          calc
            q*r ≤ q*m := Nat.mul_le_mul_left q hr'.2
            _ ≤ x := Nat.mul_div_le x q
        have hpos : 0<q*r := Nat.mul_pos hq hr'.1
        have hsub : B.filter (fun a=>a/a.gcd q∣r) ⊆ (q*r).divisors.filter (·∈A) := by
          intro a ha
          obtain ⟨haB, hdiv⟩ := mem_filter.mp ha
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨gcd_carrier_dvd hdiv, by omega⟩, (mem_filter.mp haB).2⟩
        have hcard := card_le_card hsub
        have hd : ((B.filter (fun a=>a/a.gcd q∣r)).card:ℝ) ≤ (d A (q*r):ℝ) := by
          exact_mod_cast hcard
        calc
          _ = ((B.filter (fun a=>a/a.gcd q∣r)).card:ℝ) := by simp
          _ ≤ (d A (q*r):ℝ) := hd
          _ ≤ (D A x:ℝ) := by exact_mod_cast d_le_D (by omega : 1≤q*r) hqr
      _ = _ := by simp
  exact le_of_mul_le_mul_left htotal (by exact_mod_cast hm : 0<(m:ℝ))

theorem carrier_divisor_average (A:Set ℕ) {q x y:ℕ} (hq:0<q)
    (hqx:q^2≤x) (hy:y^4≤x) :
    (∑ a∈(Icc 1 y).filter (·∈A), (a.gcd q:ℝ)/(2*a)) ≤ (D A x:ℝ) := by
  apply carrier_divisor_average_of_mul_le A hq
  · nlinarith
  · have hy2 : y^2≤x := by
      by_cases h : y=0
      · simp [h]
      · have : 1≤y := by omega
        exact (Nat.pow_le_pow_right (by omega : 0<y) (by decide : 2≤4)).trans hy
    rcases le_total q y with h | h
    · exact (Nat.mul_le_mul_left y h).trans (by simpa [pow_two, mul_comm] using hy2) |> fun h => by simpa [mul_comm] using h
    · exact (Nat.mul_le_mul_right q h).trans (by simpa [pow_two] using hqx) |> fun h => by simpa [mul_comm] using h
#print axioms carrier_divisor_average
end ErdosSarkozySharp
