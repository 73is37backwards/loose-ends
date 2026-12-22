module

public import problems.erdos_divisor_gap_ratio_continuity.lean.EnvelopeCopies
public import problems.erdos_divisor_gap_ratio_continuity.lean.Def
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Arithmetic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
open MeasureTheory Set Finset
open Occupancy
namespace GapRatio
noncomputable section
set_option maxHeartbeats 500000

theorem divisorCenters_pow_copies (n p k:ℕ) (hp:p.Prime) :
    divisorCenters (n*p^k)=copyCenters (divisorCenters n) (Real.logb 2 p) (k+1) := by
  classical
  rw [divisorCenters_mul,divisorCenters_prime_pow p k hp]
  unfold sumCenters
  ext x
  rw [mem_copyCenters]
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp hab
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hb
    exact ⟨i,Finset.mem_range.mp hi,a,ha,rfl⟩
  · rintro ⟨i,hi,a,ha,rfl⟩
    exact Finset.mem_image.mpr ⟨(a,(i:ℝ)*Real.logb 2 p),Finset.mem_product.mpr ⟨ha,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩⟩,rfl⟩

theorem ratioDeficit_pow_decreasing (r:ℝ) (hr:0<r) (n p k:ℕ) (hn:0<n) (hp:p.Prime)
    (hc:n.Coprime p) :
    ratioDeficit r (n*p^(k+1))≤ratioDeficit r (n*p^k) := by
  have H:=copyIntegral_normalized_decreasing (r*Real.log 2) (divisorCenters n)
    (Real.logb 2 p) (ratioRate_pos r hr) (k+1) (by omega)
  have hcN : (0:ℝ)<n.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩⟩
  unfold ratioDeficit
  rw [divisorCenters_pow_copies n p (k+1) hp,divisorCenters_pow_copies n p k hp,
    divisor_count_mul (hc.pow_right (k+1)),divisor_count_mul (hc.pow_right k)]
  simp only [Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change (r*Real.log 2)*copyIntegral (r*Real.log 2) (divisorCenters n) (Real.logb 2 p) (k+1+1) /
    ((n.divisors.card:ℝ)*((k:ℝ)+1+1)) ≤
    (r*Real.log 2)*copyIntegral (r*Real.log 2) (divisorCenters n) (Real.logb 2 p) (k+1) /
    ((n.divisors.card:ℝ)*((k:ℝ)+1))
  push_cast at H
  rw [mul_comm (n.divisors.card:ℝ),mul_comm (n.divisors.card:ℝ),←div_div,←div_div]
  simp_rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H hcN.le) (ratioRate_pos r hr).le

theorem ratioDeficit_mul_prime_le (r:ℝ) (hr:0<r) (n p:ℕ) (hn:0<n) (hp:p.Prime) :
    ratioDeficit r (n*p)≤ratioDeficit r n := by
  let m:=ordCompl[p] n
  let k:=n.factorization p
  have hm:0<m := Nat.ordCompl_pos p hn.ne'
  have hc:m.Coprime p := (Nat.coprime_ordCompl hp hn.ne').symm
  have he : m*p^k=n := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have H:=ratioDeficit_pow_decreasing r hr m p k hm hp hc
  rwa [pow_succ,←mul_assoc,he] at H

theorem ratioDeficit_dvd_anti (r:ℝ) (hr:0<r) (a n:ℕ) (ha:0<a) (hn:0<n) (h:a∣n) :
    ratioDeficit r n≤ratioDeficit r a := by
  obtain ⟨k,rfl⟩:=h
  have hk:0<k := Nat.pos_of_mul_pos_left hn
  revert a
  induction k using induction_on_primes with
  | zero => intro a ha hn; omega
  | one => intro a ha hn; simp
  | prime_mul p k hp ih =>
    intro a ha hn
    have hk':0<k := Nat.pos_of_mul_pos_left hk
    have hak:0<a*k := mul_pos ha hk'
    calc
      _ = ratioDeficit r ((a*k)*p) := by congr 1;ac_rfl
      _ ≤ ratioDeficit r (a*k) := ratioDeficit_mul_prime_le r hr _ _ hak hp
      _ ≤ ratioDeficit r a := ih hk' a ha hak

theorem divisorCenters_insert (n p:ℕ) (hp:p.Prime) :
    divisorCenters (n*p)=divisorCenters n ∪ (divisorCenters n).image (fun a=>a+Real.logb 2 p) := by
  classical
  rw [←pow_one p,divisorCenters_pow_copies n p 1 hp]
  ext x
  simp only [mem_copyCenters,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,a,ha,rfl⟩
    have he : i=0 ∨ i=1 := by omega
    rcases he with rfl|rfl
    · exact Or.inl (by simpa using ha)
    · exact Or.inr ⟨a,ha,by norm_num⟩
  · rintro (ha|⟨a,ha,rfl⟩)
    · exact ⟨0,by omega,x,ha,by norm_num⟩
    · exact ⟨1,by omega,a,ha,by norm_num⟩

theorem ratioDeficit_insert_contract (r:ℝ) (hr:0<r) (n p:ℕ) (hn:0<n) (hp:p.Prime)
    (hc:n.Coprime p) :
    ratioDeficit r (n*p)≤(1-Real.exp (-r*Real.log p)/2)*ratioDeficit r n := by
  have hℓ:0≤Real.logb 2 p := by
    unfold Real.logb
    apply div_nonneg
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact Real.log_nonneg (by norm_num)
  have H:=envelope_union_contract (r*Real.log 2) (divisorCenters n) (Real.logb 2 p) (ratioRate_pos r hr) hℓ
  rw [←divisorCenters_insert n p hp] at H
  have hrate : -(r*Real.log 2)*Real.logb 2 p= -r*Real.log p := by
    unfold Real.logb
    field_simp [Real.log_pos (by norm_num : (1:ℝ)<2) |>.ne']
  rw [hrate] at H
  have hcN : (0:ℝ)<n.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩⟩
  have hcardP : p.divisors.card=2 := by rw [←pow_one p,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]
  unfold ratioDeficit
  rw [divisor_count_mul hc,hcardP,Nat.cast_mul,Nat.cast_ofNat]
  have H' := mul_le_mul_of_nonneg_left H (ratioRate_pos r hr).le
  apply (div_le_iff₀ (by positivity)).2
  convert H' using 1
  field_simp [hcN.ne']

theorem ratioDeficit_one (r:ℝ) (hr:0<r) : ratioDeficit r 1=1 := by
  unfold ratioDeficit
  have hcent : divisorCenters 1={0} := by simp [divisorCenters]
  rw [hcent]
  have he : envelope (r*Real.log 2) ({0}:Finset ℝ)=kernel (r*Real.log 2) 0 :=
    funext (fun x=>by rw [show ({0}:Finset ℝ)=insert 0 ∅ by rfl,envelope_insert,envelope_empty,max_eq_left (kernel_nonneg _ _ _)])
  rw [he,integral_kernel _ _ (ratioRate_pos r hr)]
  simp only [Nat.divisors_one,Finset.card_singleton,Nat.cast_one,div_one]
  field_simp [(ratioRate_pos r hr).ne']

theorem ratioDeficit_le_one (r:ℝ) (hr:0<r) (n:ℕ) : ratioDeficit r n≤1 := by
  by_cases hn:0<n
  · rw [←ratioDeficit_one r hr]
    exact ratioDeficit_dvd_anti r hr 1 n (by decide) hn (one_dvd n)
  · have H:n=0 := by omega
    simp [H,ratioDeficit]

#print axioms ratioDeficit_dvd_anti
#print axioms ratioDeficit_insert_contract
end
end GapRatio

