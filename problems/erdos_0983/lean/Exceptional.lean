module
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic

@[expose] public section

namespace Erdos983Intermediate.Finite
open Finset
open scoped BigOperators

/-- Union bound for positive integer multiples of an arbitrary finite divisor
set. The subset may be further restricted in any way. -/
theorem divisor_union_count (N : ℕ) (A D : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ N)
    (hD : ∀ a ∈ A, ∃ d ∈ D, d ∣ a) :
    A.card ≤ ∑ d ∈ D, N/d := by
  classical
  let V := fun d : ℕ => (Ioc 0 N).filter (fun a => d ∣ a)
  have hsub : A ⊆ D.biUnion V := by
    intro a ha
    obtain ⟨d,hd,hda⟩ := hD a ha
    exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr (hA a ha),hda⟩⟩
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro d hd
  exact (Nat.Ioc_filter_dvd_card_eq_div N d).le

theorem divisor_union_count_real (N : ℕ) (A D : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ N)
    (hD : ∀ a ∈ A, ∃ d ∈ D, d ∣ a) :
    (A.card : ℝ) ≤ (N : ℝ) * ∑ d ∈ D, (1 : ℝ) / d := by
  calc
    _ ≤ ((∑ d ∈ D, N/d : ℕ) : ℝ) := by exact_mod_cast divisor_union_count N A D hA hD
    _ ≤ ∑ d ∈ D, (N:ℝ)/d := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun d _ => Nat.cast_div_le
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring

/-- The exponentially weighted number of prime divisors from a finite set is
controlled by a product of local divisor factors. -/
theorem small_prime_moment (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) {z : ℝ} (hz : 1 ≤ z) :
    ∑ n ∈ Ioc 0 N, z^((P.filter (fun p => p ∣ n)).card) ≤
      (N : ℝ) * ∏ p ∈ P, (1 + (z-1)/(p:ℝ)) := by
  classical
  have hw : 0 ≤ z-1 := sub_nonneg.mpr hz
  let D := fun n : ℕ => P.filter (fun p => p ∣ n)
  have hExp : ∀ n : ℕ, z^(D n).card =
      ∑ S ∈ P.powerset, if S ⊆ D n then (z-1)^S.card else 0 := by
    intro n
    have H := Finset.prod_add (fun _ : ℕ => z-1) (fun _ : ℕ => (1:ℝ)) (D n)
    have H' : z^(D n).card = ∑ S ∈ (D n).powerset, (z-1)^S.card := by
      simpa only [sub_add_cancel,Finset.prod_const,Finset.prod_const_one, one_pow, mul_one] using H
    rw [H']
    have hset : (D n).powerset = P.powerset.filter (fun S => S ⊆ D n) := by
      ext S
      simp only [Finset.mem_powerset,Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.filter_subset _ _),h⟩,fun h => h.2⟩
    rw [hset,Finset.sum_filter]
  change ∑ n ∈ Ioc 0 N, z^(D n).card ≤ _
  simp_rw [hExp]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ S ∈ P.powerset, ∑ n ∈ Ioc 0 N, if (∏ p ∈ S, p) ∣ n then (z-1)^S.card else 0 := by
      apply Finset.sum_le_sum
      intro S hS
      apply Finset.sum_le_sum
      intro n hn
      by_cases h : S ⊆ D n
      · have hnpos := (Finset.mem_Ioc.mp hn).1
        have hsubset : S ⊆ n.primeFactors := by
          intro p hp
          have HH := Finset.mem_filter.mp (h hp)
          exact Nat.mem_primeFactors.mpr ⟨hP p HH.1, HH.2,hnpos.ne'⟩
        have hd : (∏ p ∈ S, p) ∣ n :=
          (Finset.prod_dvd_prod_of_subset S n.primeFactors id hsubset).trans (Nat.prod_primeFactors_dvd n)
        simp [h,hd]
      · simp only [ite_eq_right h]
        split_ifs
        · exact pow_nonneg hw _
        · rfl
    _ = ∑ S ∈ P.powerset, ((N / ∏ p ∈ S, p : ℕ) : ℝ) * (z-1)^S.card := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ S ∈ P.powerset, ((N:ℝ)/(∏ p ∈ S, (p:ℝ))) * (z-1)^S.card := by
      apply Finset.sum_le_sum
      intro S hS
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hw _)
      simpa only [Nat.cast_prod] using (Nat.cast_div_le (α := ℝ) (m := N) (n := ∏ p ∈ S, p))
    _ = _ := by
      have H := Finset.prod_add (fun p : ℕ => (z-1)/(p:ℝ)) (fun _ : ℕ => (1:ℝ)) P
      simp only [Finset.prod_const_one,mul_one] at H
      conv_rhs => rw [show (∏ p ∈ P, (1+(z-1)/(p:ℝ))) =
          ∏ p ∈ P, ((z-1)/(p:ℝ)+1) by
        apply Finset.prod_congr rfl
        intro p hp
        ring]
      rw [H,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.prod_div_distrib,Finset.prod_const]
      ring

/-- A convenient exact specialization to large y-smooth divisors. -/
theorem smooth_divisor_exception_count (N B y : ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ N)
    (hbad : ∀ a ∈ A, ∃ d : ℕ, B < d ∧ d ∣ a ∧ d.primeFactors ⊆ y.primesLE) :
    (A.card : ℝ) ≤ (N:ℝ) * ∑ d ∈ (Ioc B N).filter
      (fun d => d.primeFactors ⊆ y.primesLE), (1:ℝ)/d := by
  apply divisor_union_count_real N A _ hA
  intro a ha
  obtain ⟨d,hBd,hda,hd⟩ := hbad a ha
  have hdn := (Nat.le_of_dvd (hA a ha).1 hda).trans (hA a ha).2
  exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBd,hdn⟩,hd⟩,hda⟩

/-- Finite exponential-moment upper tail. -/
theorem small_prime_tail (N : ℕ) (P A : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) {z : ℝ} (hz : 1 ≤ z) (k : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ N)
    (hk : ∀ a ∈ A, k ≤ (P.filter (fun p => p ∣ a)).card) :
    (A.card : ℝ) * z^k ≤ (N : ℝ) * ∏ p ∈ P, (1+(z-1)/(p:ℝ)) := by
  classical
  calc
    _ = ∑ n ∈ A, z^k := by simp
    _ ≤ ∑ n ∈ A, z^((P.filter (fun p => p ∣ n)).card) :=
      Finset.sum_le_sum fun n hn => pow_le_pow_right₀ hz (hk n hn)
    _ ≤ ∑ n ∈ Ioc 0 N, z^((P.filter (fun p => p ∣ n)).card) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact Finset.mem_Ioc.mpr (hA a ha)
      · intro n hn hnot
        exact pow_nonneg (by linarith) _
    _ ≤ _ := small_prime_moment N P hP hz

end Erdos983Intermediate.Finite

namespace Erdos983Intermediate.Finite
open Finset
open scoped BigOperators

private theorem factorization_prod_on
    (n : ℕ) (hn : 0 < n) (P : Finset ℕ) (hs : n.primeFactors ⊆ P) :
    (∏ p ∈ P, p^(n.factorization p)) = n := by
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

private theorem rpow_prod_nonneg (P : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (s : ℝ) :
    (∏ p ∈ P, f p)^s = ∏ p ∈ P, (f p)^s := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hnot ih =>
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot,
      Real.mul_rpow (hf p (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg (fun q hq => hf q (Finset.mem_insert_of_mem hq))),
      ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))]

/-- Every positive integer up to N with prime factors in P contributes to
one distinct exponent vector in the finite exponent box 0,...,N. -/
theorem finite_smooth_rpow_bound (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) {s : ℝ} (hs : s < 0) :
    ∑ n ∈ (Ioc 0 N).filter (fun n => n.primeFactors ⊆ P), (n:ℝ)^s ≤
      ∏ p ∈ P, (1-(p:ℝ)^s)⁻¹ := by
  classical
  let D := (Ioc 0 N).filter (fun n => n.primeFactors ⊆ P)
  let box := P.pi (fun _ => range (N+1))
  let v : ℕ → (∀ p ∈ P, ℕ) := fun n p _ => n.factorization p
  let w : (∀ p ∈ P, ℕ) → ℝ := fun e => ∏ p ∈ P.attach, ((p.1:ℝ)^s)^(e p.1 p.2)
  have heq : ∀ n ∈ D, (n:ℝ)^s = w (v n) := by
    intro n hn
    obtain ⟨hn',hsub⟩ := Finset.mem_filter.mp hn
    have H := factorization_prod_on n (Finset.mem_Ioc.mp hn').1 P hsub
    have Hr : (n:ℝ) = ∏ p ∈ P, (p:ℝ)^(n.factorization p) := by
      exact_mod_cast H.symm
    rw [Hr,rpow_prod_nonneg P _ (fun p _ => pow_nonneg (by positivity) _) s]
    change (∏ p ∈ P, (((p:ℝ)^(n.factorization p))^s)) =
      ∏ p ∈ P.attach, ((p.1:ℝ)^s)^(n.factorization p.1)
    rw [Finset.prod_attach P (fun p : ℕ => ((p:ℝ)^s)^(n.factorization p))]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (p:ℝ)),
      mul_comm,Real.rpow_mul_natCast (by positivity : 0 ≤ (p:ℝ))]
  have hinj : Set.InjOn v D := by
    intro n hn m hm he
    have hn' := Finset.mem_filter.mp hn
    have hm' := Finset.mem_filter.mp hm
    have Hn := factorization_prod_on n (Finset.mem_Ioc.mp hn'.1).1 P hn'.2
    have Hm := factorization_prod_on m (Finset.mem_Ioc.mp hm'.1).1 P hm'.2
    rw [← Hn,← Hm]
    apply Finset.prod_congr rfl
    intro p hp
    have H := congrFun (congrFun he p) hp
    change n.factorization p = m.factorization p at H
    rw [H]
  have hbox : D.image v ⊆ box := by
    intro e he
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp he
    apply Finset.mem_pi.mpr
    intro p hp
    have hnN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
    have H : p*n.factorization p ≤ n := Nat.mul_factorization_le
    have Hp := (hP p hp).pos
    have H' : n.factorization p ≤ p*n.factorization p := by
      simpa using Nat.mul_le_mul_right (n.factorization p) (show 1 ≤ p by omega)
    exact Finset.mem_range.mpr (by change n.factorization p < N+1; omega)
  have hwp : ∀ e, 0 ≤ w e := by
    intro e
    exact Finset.prod_nonneg fun p _ => pow_nonneg (Real.rpow_nonneg (by positivity) _) _
  change ∑ n ∈ D, (n:ℝ)^s ≤ _
  calc
    _ = ∑ n ∈ D, w (v n) := Finset.sum_congr rfl heq
    _ = ∑ e ∈ D.image v, w e := (Finset.sum_image hinj).symm
    _ ≤ ∑ e ∈ box, w e :=
      Finset.sum_le_sum_of_subset_of_nonneg hbox (fun e _ _ => hwp e)
    _ = ∏ p ∈ P, ∑ j ∈ range (N+1), ((p:ℝ)^s)^j := by
      symm
      exact Finset.prod_sum P (fun _ => range (N+1)) (fun p j => ((p:ℝ)^s)^j)
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact Finset.sum_nonneg fun j _ => pow_nonneg (Real.rpow_nonneg (by positivity) _) _
      · intro p hp
        have hprime := hP p hp
        have hp1 : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
        have hp0 : 0 < (p:ℝ) := by linarith
        have ht : (p:ℝ)^s < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 hs
        rw [← one_div]
        apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
        rw [geom_sum_mul_neg]
        exact sub_le_self _ (pow_nonneg (Real.rpow_nonneg hp0.le s) _)

/-- Finite Rankin estimate with a positive lower cutoff. -/
theorem finite_rankin_bound (B N : ℕ) (P : Finset ℕ)
    (hB : 0 < B) (hP : ∀ p ∈ P, Nat.Prime p) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ∑ n ∈ (Ioc B N).filter (fun n => n.primeFactors ⊆ P), (1:ℝ)/n ≤
      (B:ℝ)^(-v) * ∏ p ∈ P, (1-(p:ℝ)^(v-1))⁻¹ := by
  classical
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  let D := (Ioc B N).filter (fun n => n.primeFactors ⊆ P)
  let E := (Ioc 0 N).filter (fun n => n.primeFactors ⊆ P)
  have hsub : D ⊆ E := by
    intro n hn
    obtain ⟨hn',hP'⟩ := Finset.mem_filter.mp hn
    have h := Finset.mem_Ioc.mp hn'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,h.2⟩,hP'⟩
  change ∑ n ∈ D, (1:ℝ)/n ≤ _
  calc
    _ ≤ ∑ n ∈ D, (B:ℝ)^(-v) * (n:ℝ)^(v-1) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
      have hBn : (B:ℝ) ≤ n := by exact_mod_cast hn'.le
      calc
        _ = (n:ℝ)^(-v)*(n:ℝ)^(v-1) := by
          rw [← Real.rpow_add hnR]
          have H : -v+(v-1) = (-1:ℝ) := by ring
          rw [H,Real.rpow_neg_one,one_div]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hBR hBn (by linarith))
          (Real.rpow_nonneg hnR.le _)
    _ = (B:ℝ)^(-v) * ∑ n ∈ D, (n:ℝ)^(v-1) := by rw [Finset.mul_sum]
    _ ≤ (B:ℝ)^(-v) * ∑ n ∈ E, (n:ℝ)^(v-1) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hBR.le _)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_smooth_rpow_bound N P hP
      (sub_neg.mpr hv1)) (Real.rpow_nonneg hBR.le _)

/-- Finite reciprocal-square tail (including empty intervals). -/
theorem inverse_square_tail (y N : ℕ) (hy : 0 < y) :
    ∑ m ∈ Ioc y N, (1:ℝ)/(m:ℝ)^2 ≤ (1:ℝ)/y := by
  by_cases h : y ≤ N
  · have H := sum_Ioc_inv_sq_le_sub (α := ℝ) hy.ne' h
    simpa only [one_div] using H.trans (sub_le_self _ (by positivity : 0 ≤ (N:ℝ)⁻¹))
  · have H : Ioc y N = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hh := Finset.mem_Ioc.mp hi
      omega
    rw [H,Finset.sum_empty]
    positivity

end Erdos983Intermediate.Finite
