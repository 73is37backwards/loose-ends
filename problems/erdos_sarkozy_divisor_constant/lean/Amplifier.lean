module
public import problems.erdos_sarkozy_divisor_constant.lean.Tilt
public import problems.erdos_sarkozy_divisor_constant.lean.Carrier
@[expose] public section
namespace ErdosSarkozySharp
open Finset Real
open scoped BigOperators Classical

noncomputable def ampFactor (P:Finset ℕ) (w:ℕ→ℝ) (a:ℕ) : ℝ :=
  ∏p∈P∩a.primeFactors,(1+((p:ℝ)-1)*w p)

private theorem prod_pos_of_primes {P:Finset ℕ} (hP:∀p∈P,Nat.Prime p) :
    0<∏p∈P,p := prod_pos (fun p hp=>(hP p hp).pos)

private theorem log_natprod {P:Finset ℕ} (hP:∀p∈P,Nat.Prime p) :
    log ((∏p∈P,p:ℕ):ℝ)=∑p∈P,log (p:ℝ) := by
  rw [Nat.cast_prod,log_prod]
  intro p hp
  exact_mod_cast (hP p hp).ne_zero

private theorem tilted_mean {P F:Finset ℕ} {w:ℕ→ℝ}
    (hP:∀p∈P,Nat.Prime p) (hF:F⊆P) (hw:∀p∈P,0≤w p ∧ w p≤1) :
    ∑p∈P,log (p:ℝ)*tilted F w p ≤
      (∑p∈P,log (p:ℝ)*w p)+∑p∈F,log (p:ℝ) := by
  have H : ∀p∈P,0≤log (p:ℝ) := fun p hp=>log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
  calc
    _ ≤ ∑p∈P,(log (p:ℝ)*w p + if p∈F then log (p:ℝ) else 0) := by
      apply sum_le_sum
      intro p hp
      by_cases h:p∈F
      · simp only [h,ite_true]
        have ht := (tilted_bounds (F:=F) (w:=w) (p:=p) (hP p hp).one_lt.le (hw p hp)).2
        have h1 := mul_le_mul_of_nonneg_left ht (H p hp)
        have h2 := mul_nonneg (H p hp) (hw p hp).1
        linarith
      · simp [tilted,h]
    _ = _ := by
      rw [sum_add_distrib,←sum_filter]
      have heq : P.filter (·∈F)=F := by
        ext p
        simp only [mem_filter]
        exact ⟨fun h=>h.2,fun h=>⟨hF h,h⟩⟩
      rw [heq]

private theorem product_gcd_bound {U F:Finset ℕ} {a:ℕ}
    (_hU:∀p∈U,Nat.Prime p) (hF:F⊆a.primeFactors) (ha:0<a) :
    (∏p∈U∩F,(p:ℝ)) ≤ (a.gcd (∏p∈U,p):ℝ) := by
  have hd1 : (∏p∈U∩F,p)∣a :=
    (prod_dvd_prod_of_subset _ _ _ (inter_subset_right.trans hF)).trans (Nat.prod_primeFactors_dvd a)
  have hd2 : (∏p∈U∩F,p)∣∏p∈U,p := prod_dvd_prod_of_subset _ _ _ inter_subset_left
  have hpos : 0<a.gcd (∏p∈U,p) := Nat.gcd_pos_of_pos_left _ ha
  have H := Nat.le_of_dvd hpos (Nat.dvd_gcd hd1 hd2)
  rw [←Nat.cast_prod]
  exact_mod_cast H

theorem divisor_amplifier {A : Set ℕ} {x y : ℕ} (P : Finset ℕ) (w : ℕ→ℝ)
    (hP : ∀p∈P,Nat.Prime p) (hw : ∀p∈P,0≤w p ∧ w p≤1)
    (hx : 1<x) (hy0 : 1≤y) (hy : y^8≤x)
    (hme : ∑p∈P,log (p:ℝ)*w p≤log (x:ℝ)/8) :
    (1/4:ℝ)*(∑a∈(Icc 1 y).filter (·∈A), ampFactor P w a/a) ≤ (D A x:ℝ) := by
  classical
  let G := P.powerset.filter (fun U : Finset ℕ=>∑p∈U,log (p:ℝ)≤log (x:ℝ)/2)
  let B := (Icc 1 y).filter (·∈A)
  let q : Finset ℕ→ℕ := fun U=>∏p∈U,p
  have lx : 0<log (x:ℝ) := log_pos (by exact_mod_cast hx)
  have ly : log (y:ℝ)≤log (x:ℝ)/8 := by
    have H := log_le_log (by positivity : 0<(y:ℝ)^8) (by exact_mod_cast hy : (y:ℝ)^8≤(x:ℝ))
    rw [log_pow] at H
    norm_num at H
    linarith
  have hy4 : y^4≤x := (Nat.pow_le_pow_right (by omega : 0<y) (by decide : 4≤8)).trans hy
  have hG : ∀U∈G, U⊆P := fun U hU=>mem_powerset.mp (mem_filter.mp hU).1
  have hq : ∀U∈G,0<q U ∧ (q U)^2≤x := by
    intro U hU
    have hp := prod_pos_of_primes (fun p hp=>hP p (hG U hU hp))
    refine ⟨hp,?_⟩
    have hlog := log_natprod (fun p hp=>hP p (hG U hU hp))
    have hh := (mem_filter.mp hU).2
    have hle : log ((q U:ℝ)^2)≤log (x:ℝ) := by
      rw [log_pow]
      change _ * log ((∏p∈U,p:ℕ):ℝ)≤_
      rw [hlog]
      norm_num
      linarith
    have hqR : 0<(q U:ℝ) := by exact_mod_cast hp
    exact_mod_cast (log_le_log_iff (by positivity : 0<(q U:ℝ)^2) (by positivity : 0<(x:ℝ))).mp hle
  have htotal : ∀a∈B,(1/2:ℝ)*ampFactor P w a ≤
      ∑U∈G,(a.gcd (q U):ℝ)*mass P U w := by
    intro a ha
    let F := P∩a.primeFactors
    have ha' := mem_Icc.mp (mem_filter.mp ha).1
    have ha0 : 0<a := by omega
    have hF : F⊆P := inter_subset_left
    have hfp : (∏p∈F,p)∣a :=
      (prod_dvd_prod_of_subset _ _ _ inter_subset_right).trans (Nat.prod_primeFactors_dvd a)
    have hlogF : ∑p∈F,log (p:ℝ)≤log (y:ℝ) := by
      rw [←log_natprod (fun p hp=>hP p (hF hp))]
      exact log_le_log (by exact_mod_cast prod_pos_of_primes (fun p hp=>hP p (hF hp)))
        (by exact_mod_cast (Nat.le_of_dvd ha0 hfp).trans ha'.2)
    have hmean2 : ∑p∈P,log (p:ℝ)*tilted F w p≤log (x:ℝ)/4 := by
      linarith [tilted_mean hP hF hw]
    have hmass : (1/2:ℝ)≤∑U∈G,mass P U (tilted F w) := by
      apply mass_cost_cap P (tilted F w) (fun p=>log (p:ℝ)) (cap:=log (x:ℝ)/2) (by linarith)
      · exact fun p hp=>tilted_bounds (hP p hp).one_lt.le (hw p hp)
      · exact fun p hp=>log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
      · linarith
    have hM : 0≤ampFactor P w a := by
      unfold ampFactor
      apply prod_nonneg
      intro p hp
      have hp1 : (1:ℝ)≤p := by exact_mod_cast (hP p (mem_inter.mp hp).1).one_lt.le
      nlinarith [(hw p (mem_inter.mp hp).1).1]
    calc
      _ ≤ ampFactor P w a * (∑U∈G,mass P U (tilted F w)) := by
        rw [mul_comm (1/2:ℝ)]
        exact mul_le_mul_of_nonneg_left hmass hM
      _ = ∑U∈G,(∏p∈U∩F,(p:ℝ))*mass P U w := by
        rw [mul_sum]
        apply sum_congr rfl
        intro U hU
        exact (tilt_identity (hG U hU) hF (fun p hp=>(hP p hp).one_lt.le) hw).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro U hU
        exact mul_le_mul_of_nonneg_right
          (product_gcd_bound (fun p hp=>hP p (hG U hU hp)) (show F⊆a.primeFactors from inter_subset_right) ha0)
          (mass_nonneg (hG U hU) hw)
  have hD : ∀U∈G, (∑a∈B,(a.gcd (q U):ℝ)/(2*a))≤(D A x:ℝ) :=
    fun U hU=>carrier_divisor_average A (hq U hU).1 (hq U hU).2 hy4
  calc
    _ = ∑a∈B,((1/2:ℝ)*ampFactor P w a)/(2*a) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      ring
    _ ≤ ∑a∈B, (∑U∈G,(a.gcd (q U):ℝ)*mass P U w)/(2*a) := by
      apply sum_le_sum
      intro a ha
      exact div_le_div_of_nonneg_right (htotal a ha) (by positivity)
    _ = ∑U∈G, (∑a∈B,(a.gcd (q U):ℝ)/(2*a))*mass P U w := by
      simp_rw [sum_div]
      rw [sum_comm]
      apply sum_congr rfl
      intro U hU
      rw [sum_mul]
      apply sum_congr rfl
      intro a ha
      ring
    _ ≤ ∑U∈G,(D A x:ℝ)*mass P U w := by
      apply sum_le_sum
      intro U hU
      exact mul_le_mul_of_nonneg_right (hD U hU) (mass_nonneg (hG U hU) hw)
    _ ≤ ∑U∈P.powerset,(D A x:ℝ)*mass P U w := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro U hU _
      exact mul_nonneg (by positivity) (mass_nonneg (mem_powerset.mp hU) hw)
    _ = _ := by rw [←mul_sum,mass_total,mul_one]
#print axioms divisor_amplifier
end ErdosSarkozySharp
