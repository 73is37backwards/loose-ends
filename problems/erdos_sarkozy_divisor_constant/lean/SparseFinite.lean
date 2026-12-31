module
public import problems.erdos_sarkozy_divisor_constant.lean.LowMass
@[expose] public section
namespace ErdosSarkozySharp
open Finset Real
open scoped BigOperators Classical

private theorem ampLog_ge_support {P:Finset ℕ}{w:ℕ→ℝ}{a:ℕ}{b:ℝ}
    (h : ∀p∈P,b≤ampLog P w p) :
    b*(∑p∈a.primeFactors,(if p∈P then (1:ℝ) else 0)) ≤
      ∑p∈a.primeFactors,ampLog P w p := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  by_cases hpP:p∈P
  · simpa [hpP] using h p hpP
  · simp [hpP,ampLog]

theorem sparse_finite_gate {A:Set ℕ} {x y:ℕ} (P:Finset ℕ)(w:ℕ→ℝ)
    (hP:∀p∈P,Nat.Prime p) (hw:∀p∈P,0≤w p∧w p≤1)
    (hx:1<x)(hy0:1≤y)(hy:y^8≤x)
    (hme:∑p∈P,log (p:ℝ)*w p≤log (x:ℝ)/8)
    {L b h:ℝ} (hL:0<L)(hb:0<b)(hh:4*log 2≤h)(hhL:h<L)
    (hH:h≤log (H A y))(hHpos:0<H A y)
    (hlog:∀p∈P,b*L≤ampLog P w p)
    (hoff:∑p∈y.primesLE\P,1/((p:ℝ)-1)≤h/8)
    (hAll:∑p∈y.primesLE,1/((p:ℝ)-1)≤L) :
    b/8*h*L/log (2*L/h)≤log (D A x:ℝ) := by
  classical
  have hh0 : 0<h := (by positivity : 0<4*log 2).trans_le hh
  let s := log (2*L/h)
  have hs : 0<s := log_pos ((lt_div_iff₀ hh0).mpr (by linarith))
  let r := h/(8*s)
  let g : ℕ→ℝ := fun p=>if p∈P then 1 else 0
  let T := b*L*r
  have hsubset : (Icc 1 y).filter (fun a=>∑p∈a.primeFactors,ampLog P w p≤T) ⊆
      (Icc 1 y).filter (fun a=>∑p∈a.primeFactors,g p≤r) := by
    intro a ha
    refine mem_filter.mpr ⟨(mem_filter.mp ha).1,?_⟩
    have H := ampLog_ge_support (a:=a) hlog
    have H' := H.trans (mem_filter.mp ha).2
    exact le_of_mul_le_mul_left H' (mul_pos hb hL)
  have hPprod : (∏p∈y.primesLE,(1+exp (-s*g p)/((p:ℝ)-1))) ≤ exp (5*h/8) := by
    have hz : exp (-s)=h/(2*L) := by
      rw [exp_neg,exp_log (by positivity)]
      field_simp
    have hsum : ∑p∈y.primesLE,exp (-s*g p)/((p:ℝ)-1)≤5*h/8 := by
      calc
        _ = ∑p∈y.primesLE, (if p∈P then h/(2*L)*(1/((p:ℝ)-1)) else 1/((p:ℝ)-1)) := by
          apply sum_congr rfl
          intro p hp
          by_cases hpp:p∈P
          · simp [g,hpp,hz,div_eq_mul_inv]
          · simp [g,hpp]
        _ ≤ ∑p∈y.primesLE, (h/(2*L)*(1/((p:ℝ)-1)) + if p∉P then 1/((p:ℝ)-1) else 0) := by
          apply sum_le_sum
          intro p hp
          have hp1 : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
          have hn : 0≤h/(2*L)*(1/((p:ℝ)-1)) := by positivity
          by_cases hpp:p∈P
          · simp [hpp]
          · simpa [hpp] using hn
        _ = h/(2*L)*(∑p∈y.primesLE,1/((p:ℝ)-1))+
            ∑p∈y.primesLE\P,1/((p:ℝ)-1) := by
          rw [sum_add_distrib,←mul_sum,←sum_filter]
          rw [sdiff_eq_filter]
        _ ≤ _ := by
          have H := mul_le_mul_of_nonneg_left hAll (show 0≤h/(2*L) by positivity)
          have he : h/(2*L)*L=h/2 := by field_simp
          rw [he] at H
          linarith
    calc
      _ ≤ ∏p∈y.primesLE,exp (exp (-s*g p)/((p:ℝ)-1)) := by
        apply prod_le_prod₀
        · intro p hp
          have hp1 : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
          positivity
        · intro p hp
          simpa only [add_comm] using Real.add_one_le_exp (exp (-s*g p)/((p:ℝ)-1))
      _ = exp (∑p∈y.primesLE,exp (-s*g p)/((p:ℝ)-1)) := (Real.exp_sum _ _).symm
      _ ≤ _ := exp_le_exp.mpr hsum
  have hlow : lowMass y (ampLog P w) T≤H A y/2 := by
    calc
      _ ≤ lowMass y g r := by
        unfold lowMass
        exact sum_le_sum_of_subset_of_nonneg hsubset (fun a _ _=>by positivity)
      _ ≤ exp (s*r)*(∏p∈y.primesLE,(1+exp (-s*g p)/((p:ℝ)-1))) := lowMass_bound y g hs.le
      _ ≤ exp (s*r)*exp (5*h/8) := mul_le_mul_of_nonneg_left hPprod (exp_pos _).le
      _ = exp (3*h/4) := by
        rw [←exp_add]
        congr 1
        dsimp [r]
        field_simp
        ring
      _ ≤ H A y/2 := by
        have h1 : exp h≤H A y := by simpa [exp_log hHpos] using exp_le_exp.mpr hH
        have h2 : (2:ℝ)≤exp (h/4) := by
          rw [←exp_log (by norm_num : (0:ℝ)<2)]
          exact exp_le_exp.mpr (by linarith)
        have h3 : exp (3*h/4)*exp (h/4)=exp h := by rw [←exp_add]; congr 1; ring
        nlinarith [mul_le_mul_of_nonneg_left h2 (exp_pos (3*h/4)).le]
  have hD := high_mass_divisor (A:=A) P w hP hw hx hy0 hy hme hlow
  have h8 : 8≤H A y := by
    have he : log (8:ℝ)=3*log 2 := by rw [show (8:ℝ)=2^3 by norm_num,log_pow]; norm_num
    have hl := log_pos (by norm_num : (1:ℝ)<2)
    rw [←exp_log (by norm_num : (0:ℝ)<8),←exp_log hHpos]
    exact exp_le_exp.mpr (by linarith)
  have hd : exp T≤(D A x:ℝ) := by
    have H := mul_le_mul_of_nonneg_left h8 (exp_pos T).le
    linarith
  have hdpos : 0<(D A x:ℝ) := (exp_pos T).trans_le hd
  have hres := log_le_log (exp_pos T) hd
  rw [log_exp] at hres
  calc
    _ = T := by dsimp [T,r,s]; ring
    _ ≤ _ := hres
#print axioms sparse_finite_gate
end ErdosSarkozySharp
