module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
namespace ErdosSarkozySharp
open Finset
open scoped BigOperators

private theorem factorization_prod_on (n : ℕ) (hn : 0 < n) (P : Finset ℕ)
    (hs : n.primeFactors ⊆ P) : (∏ p ∈ P, p^(n.factorization p)) = n := by
  calc
    _ = ∏ p ∈ n.primeFactors, p^(n.factorization p) := by
      symm
      apply Finset.prod_subset hs
      intro p hp hnot
      have hz : n.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa using hnot
      simp [hz]
    _ = n := Nat.prod_factorization_pow_eq_self hn.ne'

theorem weighted_harmonic_le (y : ℕ) (z : ℕ → ℝ)
    (hz : ∀p∈y.primesLE,0≤z p) :
    ∑ a∈Icc 1 y, (∏ p∈a.primeFactors,z p)/a ≤
      ∏ p∈y.primesLE, (1+z p/((p:ℝ)-1)) := by
  classical
  let P := y.primesLE
  let D := Icc 1 y
  let box := P.pi (fun _ => range (y+1))
  let v : ℕ → (∀ p ∈ P, ℕ) := fun n p _ => n.factorization p
  let f : ℕ → ℕ → ℝ := fun p j => if j=0 then 1 else z p*((p:ℝ)⁻¹)^j
  let w : (∀ p ∈ P, ℕ) → ℝ := fun e => ∏ p∈P.attach, f p.1 (e p.1 p.2)
  have hsub : ∀n∈D, n.primeFactors ⊆ P := by
    intro n hn p hp
    have H := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega : 0<n) H.2.1).trans (mem_Icc.mp hn).2,H.1⟩
  have heq : ∀ n∈D, (∏ p∈n.primeFactors,z p)/n = w (v n) := by
    intro n hn
    have hn0 : 0<n := by have H := mem_Icc.mp hn; omega
    have H := factorization_prod_on n hn0 P (hsub n hn)
    have Hr : (n:ℝ) = ∏ p∈P, (p:ℝ)^(n.factorization p) := by exact_mod_cast H.symm
    have Hnum : (∏ p∈n.primeFactors,z p) = ∏p∈P, if n.factorization p=0 then 1 else z p := by
      calc
        _ = ∏ p∈n.primeFactors, (if n.factorization p=0 then 1 else z p) := by
          apply prod_congr rfl
          intro p hp
          have hne : n.factorization p≠0 := by simpa [← Finsupp.mem_support_iff] using hp
          simp [hne]
        _ = _ := by
          apply prod_subset (hsub n hn)
          intro p hp hnot
          have hzero : n.factorization p=0 := by simpa [← Finsupp.notMem_support_iff] using hnot
          simp [hzero]
    change (∏ p∈n.primeFactors,z p)/n = ∏ p∈P.attach,f p.1 (n.factorization p.1)
    rw [div_eq_mul_inv,Hnum,show (n:ℝ)⁻¹ = ∏ p∈P, ((p:ℝ)⁻¹)^(n.factorization p) by
      rw [Hr,← Finset.prod_inv_distrib]; simp only [inv_pow],← prod_mul_distrib]
    rw [prod_attach P (fun p=>f p (n.factorization p))]
    apply prod_congr rfl
    intro p hp
    by_cases h : n.factorization p=0 <;> simp [f,h]
  have hinj : Set.InjOn v D := by
    intro n hn m hm he
    have Hn := factorization_prod_on n (by have := mem_Icc.mp hn; omega) P (hsub n hn)
    have Hm := factorization_prod_on m (by have := mem_Icc.mp hm; omega) P (hsub m hm)
    rw [←Hn,←Hm]
    apply prod_congr rfl
    intro p hp
    exact congrArg (fun t:ℕ=>p^t) (congrFun (congrFun he p) hp)
  have hbox : D.image v ⊆ box := by
    intro e he
    obtain ⟨n,hn,rfl⟩ := mem_image.mp he
    apply mem_pi.mpr
    intro p hp
    have hnN := (mem_Icc.mp hn).2
    have H : p*n.factorization p ≤ n := Nat.mul_factorization_le
    have Hp := (Nat.mem_primesLE.mp hp).2.pos
    have H' : n.factorization p ≤ p*n.factorization p := by
      simpa using Nat.mul_le_mul_right (n.factorization p) (show 1≤p by omega)
    exact mem_range.mpr (by change n.factorization p<y+1; omega)
  have hw : ∀e,0≤w e := by
    intro e
    apply prod_nonneg
    intro p hp
    dsimp [f]
    split
    · norm_num
    · exact mul_nonneg (hz p.1 p.2) (pow_nonneg (by positivity) _)
  change ∑ n∈D,(∏ p∈n.primeFactors,z p)/n ≤ _
  calc
    _ = ∑ n∈D,w (v n) := sum_congr rfl heq
    _ = ∑ e∈D.image v,w e := (sum_image hinj).symm
    _ ≤ ∑ e∈box,w e := sum_le_sum_of_subset_of_nonneg hbox (fun e _ _=>hw e)
    _ = ∏ p∈P,∑ j∈range (y+1),f p j := by
      symm
      exact prod_sum P (fun _=>range (y+1)) f
    _ ≤ _ := by
      change (∏ p ∈ P, ∑ j ∈ range (y + 1), f p j) ≤ ∏ p ∈ P, (1 + z p / (↑p - 1))
      refine prod_le_prod₀ (s:=P) (f:=fun p=>∑ j∈range (y+1),f p j) (g:=fun p=>1+z p/((p:ℝ)-1)) ?_ ?_
      · intro p hp
        apply sum_nonneg
        intro j hj
        dsimp [f]
        split
        · norm_num
        · exact mul_nonneg (hz p hp) (pow_nonneg (by positivity) _)
      · intro p hp
        have hp1 : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
        have hp0 : 0<(p:ℝ) := by linarith
        have hv : (p:ℝ)⁻¹<1 := (inv_lt_one₀ hp0).mpr hp1
        rw [sum_range_succ']
        simp only [f, Nat.succ_ne_zero, ite_false, ite_true]
        rw [←mul_sum]
        have hgeom : ∑ j∈range y, ((p:ℝ)⁻¹)^(j+1) ≤ 1/((p:ℝ)-1) := by
          have hh : ∑ j∈range y, ((p:ℝ)⁻¹)^j ≤ (1-(p:ℝ)⁻¹)⁻¹ := by
            conv_rhs => rw [←one_div]
            apply (le_div_iff₀ (sub_pos.mpr hv)).mpr
            rw [geom_sum_mul_neg]
            exact sub_le_self _ (pow_nonneg (by positivity) _)
          simp only [pow_succ,←sum_mul]
          calc
            _ ≤ (1-(p:ℝ)⁻¹)⁻¹ * (p:ℝ)⁻¹ := mul_le_mul_of_nonneg_right hh (by positivity)
            _ = _ := by field_simp
        have H := mul_le_mul_of_nonneg_left hgeom (hz p hp)
        rw [mul_one_div] at H
        linarith
#print axioms weighted_harmonic_le
end ErdosSarkozySharp
