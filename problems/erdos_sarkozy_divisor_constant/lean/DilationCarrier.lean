module
public import problems.erdos_sarkozy_divisor_constant.lean.Carrier
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

private theorem dilation_floor_half_nat {m c:ℕ} (hc:0<c) (hcm:c≤m) :
    (m:ℝ)/(2*(c:ℝ)) ≤ (↑(m/c):ℝ) := by
  have hp : 0 < m/c := Nat.div_pos hcm hc
  have hmod := Nat.mod_lt m hc
  have heq := Nat.div_add_mod m c
  have hm : m ≤ 2*c*(m/c) := by
    nlinarith
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)*c)).2
  exact_mod_cast (show m ≤ m/c*(2*c) by simpa [mul_assoc, mul_comm, mul_left_comm] using hm)

private theorem dilation_gcd_carrier_weight {a q m:ℕ} (ha:0<a) (_hq:0<q) (hcm:a/(a.gcd q)≤m) :
    (m:ℝ)*((a.gcd q:ℝ)/(2*a)) ≤ (↑(m/(a/(a.gcd q))):ℝ) := by
  have hg : 0 < a.gcd q := Nat.gcd_pos_of_pos_left q ha
  have hga := Nat.gcd_dvd_left a q
  have hc : 0 < a/(a.gcd q) := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hmul := Nat.div_mul_cancel hga
  have hr : (↑(a / a.gcd q):ℝ) * (↑(a.gcd q):ℝ) = a := by exact_mod_cast hmul
  calc
    (m:ℝ)*((a.gcd q:ℝ)/(2*a)) = (m:ℝ)/(2*(↑(a/a.gcd q):ℝ)) := by
      have hapos : (0:ℝ)<a := by exact_mod_cast ha
      have hcpos : (0:ℝ)<(↑(a/a.gcd q):ℝ) := by exact_mod_cast hc
      field_simp
      nlinarith
    _ ≤ _ := dilation_floor_half_nat hc hcm

private theorem dilation_gcd_carrier_dvd {a q r:ℕ} (hr:a/a.gcd q∣r) : a∣q*r := by
  have h := Nat.mul_dvd_mul (Nat.gcd_dvd_right a q) hr
  rwa [Nat.mul_comm (a.gcd q), Nat.div_mul_cancel (Nat.gcd_dvd_left a q)] at h

private theorem lcm_eq_div_mul {a q:ℕ} (ha:0<a) :
    a.lcm q=(a/a.gcd q)*q := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left q ha)
  rw [Nat.lcm_mul_gcd, mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left a q)]

theorem dilation_carrier_divisor_average (A:Set ℕ) {q x Y:ℕ}
    (hq:0<q) :
    (∑ a∈(Icc 1 x).filter (fun a=>a∈A ∧ a.lcm q≤Y),
      (a.gcd q:ℝ)/(2*a)) ≤ (D A Y:ℝ) := by
  classical
  by_cases hqx:q≤Y
  · let m := Y/q
    let B := (Icc 1 x).filter (fun a=>a∈A ∧ a.lcm q≤Y)
    have hm : 0<m := Nat.div_pos hqx hq
    have htotal : (m:ℝ) * (∑ a∈B, (a.gcd q:ℝ)/(2*a)) ≤ (m:ℝ)*(D A Y:ℝ) := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ a∈B, (↑(m/(a/a.gcd q)):ℝ) := by
          apply sum_le_sum
          intro a ha
          have ha' := mem_Icc.mp (mem_filter.mp ha).1
          have ha0:0<a := by omega
          have hl := (mem_filter.mp ha).2.2
          have hcm : a/a.gcd q≤m := (Nat.le_div_iff_mul_le hq).mpr (by
            rwa [←lcm_eq_div_mul ha0] )
          exact dilation_gcd_carrier_weight ha0 hq hcm
        _ = ∑ a∈B, ∑ r∈Ioc 0 m, (if a/a.gcd q∣r then (1:ℝ) else 0) := by
          apply sum_congr rfl
          intro a _
          rw [← Nat.Ioc_filter_dvd_card_eq_div m (a/a.gcd q)]
          simp
        _ = ∑ r∈Ioc 0 m, ∑ a∈B, (if a/a.gcd q∣r then (1:ℝ) else 0) := sum_comm
        _ ≤ ∑ r∈Ioc 0 m, (D A Y:ℝ) := by
          apply sum_le_sum
          intro r hr
          have hr' := mem_Ioc.mp hr
          have hqr : q*r≤Y := by
            calc
              q*r ≤ q*m := Nat.mul_le_mul_left q hr'.2
              _ ≤ Y := Nat.mul_div_le Y q
          have hpos : 0<q*r := Nat.mul_pos hq hr'.1
          have hsub : B.filter (fun a=>a/a.gcd q∣r) ⊆ (q*r).divisors.filter (·∈A) := by
            intro a ha
            obtain ⟨haB, hdiv⟩ := mem_filter.mp ha
            exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dilation_gcd_carrier_dvd hdiv, by omega⟩, (mem_filter.mp haB).2.1⟩
          have hcard := card_le_card hsub
          have hd : ((B.filter (fun a=>a/a.gcd q∣r)).card:ℝ) ≤ (d A (q*r):ℝ) := by
            exact_mod_cast hcard
          calc
            _ = ((B.filter (fun a=>a/a.gcd q∣r)).card:ℝ) := by simp
            _ ≤ (d A (q*r):ℝ) := hd
            _ ≤ (D A Y:ℝ) := by exact_mod_cast d_le_D (by omega : 1≤q*r) hqr
        _ = _ := by simp
    exact le_of_mul_le_mul_left htotal (by exact_mod_cast hm : 0<(m:ℝ))

  · have hEmpty : (Icc 1 x).filter (fun a=>a∈A ∧ a.lcm q≤Y)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have ha0:0<a:=by have := (mem_Icc.mp (mem_filter.mp ha).1).1; omega
      exact hqx ((Nat.le_lcm_right q ha0).trans (mem_filter.mp ha).2.2)
    rw [hEmpty,sum_empty]
    positivity

#print axioms dilation_carrier_divisor_average
end ErdosSarkozySharp
