module
public import problems.erdos_sarkozy_divisor_constant.lean.LowMass
public import problems.erdos_sarkozy_divisor_constant.lean.DilationCarrier
@[expose] public section
namespace ErdosSarkozySharp
open Finset Real
open scoped BigOperators Classical

private theorem dil_prod_pos {P:Finset ℕ} (hP:∀p∈P,Nat.Prime p) :
    0<∏p∈P,p := prod_pos (fun p hp=>(hP p hp).pos)

private theorem dil_log_prod {P:Finset ℕ} (hP:∀p∈P,Nat.Prime p) :
    log ((∏p∈P,p:ℕ):ℝ)=∑p∈P,log (p:ℝ) := by
  rw [Nat.cast_prod,log_prod]
  intro p hp
  exact_mod_cast (hP p hp).ne_zero

private theorem dil_product_gcd_bound {U F:Finset ℕ} {a:ℕ}
    (hF:F⊆a.primeFactors) (ha:0<a) :
    (∏p∈U∩F,(p:ℝ)) ≤ (a.gcd (∏p∈U,p):ℝ) := by
  have hd1 : (∏p∈U∩F,p)∣a :=
    (prod_dvd_prod_of_subset _ _ _ (inter_subset_right.trans hF)).trans (Nat.prod_primeFactors_dvd a)
  have hd2 : (∏p∈U∩F,p)∣∏p∈U,p := prod_dvd_prod_of_subset _ _ _ inter_subset_left
  have hpos : 0<a.gcd (∏p∈U,p) := Nat.gcd_pos_of_pos_left _ ha
  have H := Nat.le_of_dvd hpos (Nat.dvd_gcd hd1 hd2)
  rw [←Nat.cast_prod]
  exact_mod_cast H

private theorem lcm_le_of_outside_cost {U F:Finset ℕ} {a x Y:ℕ}
    (hU:∀p∈U,Nat.Prime p) (hF:F⊆a.primeFactors) (ha:0<a) (hax:a≤x)
    (hx:1<x) (hxy:x<Y)
    (hcost:∑p∈U,(if p∈F then 0 else log (p:ℝ))≤log (Y:ℝ)-log (x:ℝ)) :
    a.lcm (∏p∈U,p)≤Y := by
  let V:=U\F
  let W:=U∩F
  let r:=∏p∈V,p
  have hV : V⊆U := sdiff_subset
  have hr : 0<r := dil_prod_pos (fun p hp=>hU p (hV hp))
  have hlog : log (r:ℝ)≤log (Y:ℝ)-log (x:ℝ) := by
    rw [dil_log_prod (fun p hp=>hU p (hV hp))]
    have H : ∑p∈V,log (p:ℝ)=∑p∈U,(if p∈F then 0 else log (p:ℝ)) := by
      rw [show V=U.filter (·∉F) by exact sdiff_eq_filter U F,sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases h:p∈F <;> simp [h]
    rw [H]
    exact hcost
  have har : a*r≤Y := by
    have haR : (0:ℝ)<a := by exact_mod_cast ha
    have hrR : (0:ℝ)<r := by exact_mod_cast hr
    have hxR : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
    have hYR : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
    have hlogA := log_le_log haR (by exact_mod_cast hax : (a:ℝ)≤(x:ℝ))
    have H : log ((a:ℝ)*r)≤log (Y:ℝ) := by
      rw [log_mul haR.ne' hrR.ne']
      linarith
    exact_mod_cast (log_le_log_iff (mul_pos haR hrR) hYR).mp H
  have hW : (∏p∈W,p)∣a :=
    (prod_dvd_prod_of_subset _ _ _ (inter_subset_right.trans hF)).trans (Nat.prod_primeFactors_dvd a)
  have hq : (∏p∈U,p)=(∏p∈W,p)*r := by
    have hdis : Disjoint W V := disjoint_left.mpr (fun p hp hq=>(mem_sdiff.mp hq).2 (mem_inter.mp hp).2)
    have hUV : W∪V=U := by
      ext p
      simp only [W,V,mem_union,mem_inter,mem_sdiff]
      tauto
    change (∏p∈U,p)=(∏p∈W,p)*∏p∈V,p
    rw [←prod_union hdis,hUV]
  have hDiv : (∏p∈U,p)∣a*r := by
    rw [hq]
    exact Nat.mul_dvd_mul hW (dvd_refl _)
  have hlcm := Nat.lcm_dvd (show a∣a*r by exact dvd_mul_right a r) hDiv
  exact (Nat.le_of_dvd (Nat.mul_pos ha hr) hlcm).trans har

theorem dilation_divisor_amplifier {A:Set ℕ}{x Y:ℕ}(P:Finset ℕ)(w:ℕ→ℝ)
    (hP:∀p∈P,Nat.Prime p)(hw:∀p∈P,0≤w p∧w p≤1)
    (hx:1<x)(hXY:x<Y)
    (hme:∑p∈P,log (p:ℝ)*w p≤(log (Y:ℝ)-log (x:ℝ))/2) :
    (1/4:ℝ)*(∑a∈(Icc 1 x).filter (·∈A),ampFactor P w a/a)≤(D A Y:ℝ) := by
  classical
  let B:=(Icc 1 x).filter (·∈A)
  let q : Finset ℕ→ℕ:=fun U=>∏p∈U,p
  let cap:=log (Y:ℝ)-log (x:ℝ)
  have hc : 0<cap := sub_pos.mpr (log_lt_log (by exact_mod_cast (show 0<x by omega)) (by exact_mod_cast hXY))
  have hq : ∀U∈P.powerset,0<q U := fun U hU=>dil_prod_pos (fun p hp=>hP p (mem_powerset.mp hU hp))
  have htotal : ∀a∈B,(1/2:ℝ)*ampFactor P w a ≤
      ∑U∈P.powerset.filter (fun U=>a.lcm (q U)≤Y),(a.gcd (q U):ℝ)*mass P U w := by
    intro a ha
    let F:=P∩a.primeFactors
    let c : ℕ→ℝ:=fun p=>if p∈F then 0 else log (p:ℝ)
    let G:=P.powerset.filter (fun U=>∑p∈U,c p≤cap)
    have ha' := mem_Icc.mp (mem_filter.mp ha).1
    have ha0:0<a:=by omega
    have hF:F⊆P:=inter_subset_left
    have hcP : ∀p∈P,0≤c p := by
      intro p hp
      unfold c
      split
      · norm_num
      · exact log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
    have hmean2 : ∑p∈P,c p*tilted F w p≤cap/2 := by
      calc
        _≤∑p∈P,log (p:ℝ)*w p := by
          apply sum_le_sum
          intro p hp
          by_cases h:p∈F
          · simp [c,h]
            exact mul_nonneg (log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)) (hw p hp).1
          · simp [c,tilted,h]
        _≤_ := hme
    have hgmass : (1/2:ℝ)≤∑U∈G,mass P U (tilted F w) :=
      mass_cost_cap P (tilted F w) c hc (fun p hp=>tilted_bounds (hP p hp).one_lt.le (hw p hp)) hcP hmean2
    have hM : 0≤ampFactor P w a := by
      rw [ampFactor_exp P w a hP (fun p hp=>(hw p hp).1)]
      positivity
    have hsub : G⊆P.powerset.filter (fun U=>a.lcm (q U)≤Y) := by
      intro U hU
      have hU':=mem_filter.mp hU
      exact mem_filter.mpr ⟨hU'.1,lcm_le_of_outside_cost (fun p hp=>hP p (mem_powerset.mp hU'.1 hp)) (show F⊆a.primeFactors from inter_subset_right) ha0 ha'.2 hx hXY hU'.2⟩
    calc
      _≤ampFactor P w a * (∑U∈G,mass P U (tilted F w)) := by
        rw [mul_comm (1/2:ℝ)]
        exact mul_le_mul_of_nonneg_left hgmass hM
      _=∑U∈G,(∏p∈U∩F,(p:ℝ))*mass P U w := by
        rw [mul_sum]
        apply sum_congr rfl
        intro U hU
        exact (tilt_identity (mem_powerset.mp (mem_filter.mp hU).1) hF (fun p hp=>(hP p hp).one_lt.le) hw).symm
      _≤∑U∈G,(a.gcd (q U):ℝ)*mass P U w := by
        apply sum_le_sum
        intro U hU
        exact mul_le_mul_of_nonneg_right (dil_product_gcd_bound (show F⊆a.primeFactors from inter_subset_right) ha0)
          (mass_nonneg (mem_powerset.mp (mem_filter.mp hU).1) hw)
      _≤_ := sum_le_sum_of_subset_of_nonneg hsub
        (fun U hU _=>mul_nonneg (by positivity) (mass_nonneg (mem_powerset.mp (mem_filter.mp hU).1) hw))
  have hD : ∀U∈P.powerset, (∑a∈B.filter (fun a=>a.lcm (q U)≤Y),(a.gcd (q U):ℝ)/(2*a))≤(D A Y:ℝ) := by
    intro U hU
    have H := dilation_carrier_divisor_average A (q:=q U) (x:=x) (Y:=Y) (hq U hU)
    simpa [B,filter_filter] using H
  calc
    _=∑a∈B,((1/2:ℝ)*ampFactor P w a)/(2*a) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      ring
    _≤∑a∈B,(∑U∈P.powerset.filter (fun U=>a.lcm (q U)≤Y),(a.gcd (q U):ℝ)*mass P U w)/(2*a) := by
      apply sum_le_sum
      intro a ha
      exact div_le_div_of_nonneg_right (htotal a ha) (by positivity)
    _=∑U∈P.powerset,(∑a∈B.filter (fun a=>a.lcm (q U)≤Y),(a.gcd (q U):ℝ)/(2*a))*mass P U w := by
      simp only [sum_div,sum_filter,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro U hU
      apply sum_congr rfl
      intro a ha
      by_cases h:a.lcm (q U)≤Y <;> simp [h]; ring
    _≤∑U∈P.powerset,(D A Y:ℝ)*mass P U w :=
      sum_le_sum (fun U hU=>mul_le_mul_of_nonneg_right (hD U hU) (mass_nonneg (mem_powerset.mp hU) hw))
    _=_ := by rw [←mul_sum,mass_total,mul_one]

#print axioms dilation_divisor_amplifier
end ErdosSarkozySharp
