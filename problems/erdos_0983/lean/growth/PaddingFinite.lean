module
public import problems.erdos_0983.lean.growth.RadiusPadding
public import problems.erdos_0983.lean.growth.Bernoulli
public import Mathlib.Data.Nat.MaxPrimeFac
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

noncomputable def paddingWeight (J p:ℕ) : ℝ := if p≤J then 1 else (J:ℝ)/(p:ℝ)

theorem paddingWeight_bounds {J p:ℕ} (_hJ:1≤J) (hp:0<p) :
    0≤paddingWeight J p ∧ paddingWeight J p≤1 := by
  unfold paddingWeight
  split
  · norm_num
  · exact ⟨by positivity,(div_le_one (by exact_mod_cast hp)).mpr (by exact_mod_cast (show J≤p by omega))⟩

theorem paddingWeight_lower {J a n:ℕ} (hJ:1≤J) (ha:a∈Icc 1 n)
    (hrough:2≤(a.primeFactors.filter (fun p=>J<p)).card) :
    (J:ℝ)^2/n≤∏ p∈a.primeFactors,paddingWeight J p := by
  classical
  let F:=a.primeFactors.filter (fun p=>J<p)
  let W:=a.primeFactors.filter (fun p=>¬J<p)
  have hdiv : ∏ p∈F,p≤n := by
    exact (prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun p hp _=>
      (Nat.prime_of_mem_primeFactors hp).one_lt.le)).trans
      ((Nat.le_of_dvd (mem_Icc.mp ha).1 (Nat.prod_primeFactors_dvd a)).trans (mem_Icc.mp ha).2)
  have hpos : 0<∏ p∈F,(p:ℝ) := prod_pos (fun p hp=>by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)
  have hdivR : ∏ p∈F,(p:ℝ)≤n := by
    have H : ((∏ p∈F,p:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast hdiv
    push_cast at H
    exact H
  have hnum : (J:ℝ)^2≤(J:ℝ)^F.card := pow_le_pow_right₀ (by exact_mod_cast hJ) hrough
  have hF : ∏ p∈F,paddingWeight J p=(J:ℝ)^F.card/(∏ p∈F,(p:ℝ)) := by
    calc
      _=∏ p∈F,(J:ℝ)/(p:ℝ) := by
        apply prod_congr rfl
        intro p hp
        simp [paddingWeight,not_le_of_gt (mem_filter.mp hp).2]
      _=_ := by rw [prod_div_distrib,prod_const]
  have hW : ∏ p∈W,paddingWeight J p=1 := by
    apply prod_eq_one
    intro p hp
    simp [paddingWeight,le_of_not_gt (mem_filter.mp hp).2]
  have hsplit := prod_filter_mul_prod_filter_not (s:=a.primeFactors) (p:=fun p=>J<p)
    (f:=paddingWeight J)
  change (∏ p∈F,paddingWeight J p)*(∏ p∈W,paddingWeight J p)=_ at hsplit
  rw [hF,hW,mul_one] at hsplit
  rw [←hsplit]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hpos hdivR).trans (div_le_div_of_nonneg_right hnum hpos.le)

/-- Exact-radius fallback for a class containing two rough prime factors. -/
theorem two_rough_padding_witness {A C:Finset ℕ} {n r J:ℕ}
    (hA:A⊆Icc 1 n) (hCA:C⊆A) (hJ:1≤J) (hr:0<r) (hrn:r≤n.primeCounting)
    (hC:∀ a∈C,2≤(a.primeFactors.filter (fun p=>J<p)).card)
    (hcard:∀ a∈C, (a.primeFactors.card:ℝ)≤(r:ℝ)/2)
    (hweight:∑ p∈n.primesLE,paddingWeight J p≤(r:ℝ)/4)
    (hlarge:(r:ℝ)<(1/2:ℝ)*(C.card:ℝ)*(J:ℝ)^2/n) : Witness A r := by
  have H : (C.card:ℝ)*((J:ℝ)^2/n)≤∑ a∈C,∏ p∈a.primeFactors,paddingWeight J p := by
    calc
      _=∑ a∈C,(J:ℝ)^2/n := by simp [nsmul_eq_mul]
      _≤_ := sum_le_sum (fun a ha=>paddingWeight_lower hJ (hA (hCA ha)) (hC a ha))
  have hmul := mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤1/2)
  have hh : (r:ℝ)<(1/2:ℝ)*∑ a∈C,∏ p∈a.primeFactors,paddingWeight J p := by
    calc
      _ < (1/2:ℝ)*(C.card:ℝ)*(J:ℝ)^2/n := hlarge
      _ = (1/2:ℝ)*((C.card:ℝ)*((J:ℝ)^2/n)) := by ring
      _ ≤ _ := hmul
  obtain ⟨U,hU,hUc,hUs⟩ := exists_capped_sample n.primesLE C Nat.primeFactors
    (paddingWeight J) r r hr (fun a ha=>⟨primeFactors_subset (hA (hCA ha)),hcard a ha⟩)
    (fun p hp=>paddingWeight_bounds hJ (Nat.mem_primesLE.mp hp).2.pos) hweight hh
  exact witness_of_subset (filter_subset _ _ |>.trans hCA) hUs hUc hU hrn (fun a ha=>(mem_filter.mp ha).2)

/-- The one-rough-prime labels above n/2 must be individual primes of A. -/
theorem one_rough_label_bound {A C:Finset ℕ} {n J:ℕ}
    (hA:A⊆Icc 1 n) (hCA:C⊆A) (hJ:1≤J) :
    let Q := (n/2).primesLE ∪ (A.filter (fun a=>n/2<a ∧ Nat.Prime a)) ∪ {0}
    ∀ a∈C, (if J<a.maxPrimeFac then a.maxPrimeFac else 0)∈Q := by
  dsimp only
  intro a ha
  have ha' := hA (hCA ha)
  have hna := (mem_Icc.mp ha').2
  have ha0 := (mem_Icc.mp ha').1
  by_cases h : J<a.maxPrimeFac
  · rw [ite_eq_left h]
    by_cases h2 : a.maxPrimeFac≤n/2
    · have hprime := Nat.prime_maxPrimeFac_of_one_lt (show 1<a by
        have H := Nat.maxPrimeFac_le (n:=a)
        omega)
      exact mem_union_left _ (mem_union_left _ (Nat.mem_primesLE.mpr ⟨h2,hprime⟩))
    · have hprime := Nat.prime_maxPrimeFac_of_one_lt (show 1<a by
        have H := Nat.maxPrimeFac_le (n:=a)
        omega)
      obtain ⟨q,hq⟩ := Nat.maxPrimeFac_dvd (n:=a)
      have hp := hprime.pos
      have hq0 : 0<q := by
        by_contra! H
        have : q=0 := by omega
        subst q
        simp at hq
        omega
      have hq1 : q=1 := by
        by_contra! H
        have hmul := Nat.mul_le_mul_left a.maxPrimeFac (show 2≤q by omega)
        omega
      have H : a=a.maxPrimeFac := by simpa [hq1] using hq
      have hAmax : a.maxPrimeFac∈A := H ▸ hCA ha
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hAmax,by omega,hprime⟩))
  · rw [ite_eq_right h]
    exact mem_union_right _ (mem_singleton_self _)

end Erdos983Intermediate.Growth

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

theorem atMostOne_rough_support {n J a:ℕ} (_hJ:1≤J) (ha:a∈Icc 1 n)
    (hrough:¬2≤(a.primeFactors.filter (fun p=>J<p)).card) :
    a.primeFactors⊆insert (if J<a.maxPrimeFac then a.maxPrimeFac else 0) J.primesLE := by
  intro p hp
  by_cases h : p≤J
  · exact mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors hp⟩)
  · have hmax := Nat.le_maxPrimeFac (show a≠0 by have := (mem_Icc.mp ha).1; omega)
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have hJmax : J<a.maxPrimeFac := by omega
    rw [ite_eq_left hJmax]
    have he : p=a.maxPrimeFac := by
      by_contra hn
      have ha1 : 1<a := (Nat.prime_of_mem_primeFactors hp).one_lt.trans_le
        (Nat.le_of_dvd (mem_Icc.mp ha).1 (Nat.dvd_of_mem_primeFactors hp))
      have hpr := Nat.prime_maxPrimeFac_of_one_lt ha1
      have hm : a.maxPrimeFac∈a.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,Nat.maxPrimeFac_dvd,by omega⟩
      have hpair : {p,a.maxPrimeFac}⊆a.primeFactors.filter (fun q=>J<q) :=
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hp,by omega⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨hm,hJmax⟩)⟩
      have H := card_le_card hpair
      rw [card_insert_of_notMem (by simpa only [mem_singleton] using hn),card_singleton] at H
      omega
    exact mem_insert.mpr (Or.inl he)

/-- A finite gate for exact-radius enlargement. It has no monotonicity in the
witness size as a premise. The two analytical fallback inequalities are
supplied by the polynomial-radius parameter lemma. -/
theorem exact_radius_gate {A:Finset ℕ} {n s r J:ℕ}
    (hA:A⊆Icc 1 n) (hAc:n.primeCounting≤A.card)
    (hs:s≤r) (hw:Witness A s)
    (hJ:1≤J) (hJr:J≤r) (hr:0<r) (hrn:r≤n.primeCounting)
    (hcard:∀ a∈A,(a.primeFactors.card:ℝ)≤(r:ℝ)/2)
    (hweight:∑ p∈n.primesLE,paddingWeight J p≤(r:ℝ)/4)
    (htwo:(r:ℝ)<(1/8:ℝ)*(n.primeCounting:ℝ)*(J:ℝ)^2/n)
    (hone1:4*r<3*n.primeCounting)
    (hone2:4*((n/2).primeCounting+r+1)*r<3*(r-J)*n.primeCounting) :
    Witness A r := by
  classical
  let AP:=A.filter Nat.Prime
  by_cases hAP : r≤AP.card
  · exact witness_pad_individual hs hw hAP
  let C := A.filter (fun a=>2≤(a.primeFactors.filter (fun p=>J<p)).card)
  let D := A.filter (fun a=>¬2≤(a.primeFactors.filter (fun p=>J<p)).card)
  have hCDA : C.card+D.card=A.card := card_filter_add_card_filter_not (s:=A) _
  by_cases hC : n.primeCounting≤4*C.card
  · apply two_rough_padding_witness hA (filter_subset _ _) hJ hr hrn
      (fun a ha=>(mem_filter.mp ha).2) (fun a ha=>hcard a (mem_filter.mp ha).1) hweight
    have H : (n.primeCounting:ℝ)≤4*(C.card:ℝ) := by exact_mod_cast hC
    have hn0 : 0<(n:ℝ) := by
      obtain ⟨a,ha⟩ := card_pos.mp (hr.trans_le (hrn.trans hAc))
      have H := (mem_Icc.mp (hA ha)).1.trans (mem_Icc.mp (hA ha)).2
      exact_mod_cast (show 0<n by omega)
    change (r:ℝ)<(1/2:ℝ)*(C.card:ℝ)*(J:ℝ)^2/n
    refine htwo.trans_le ?_
    apply div_le_div_of_nonneg_right _ hn0.le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [H]
  · let Q := (n/2).primesLE ∪ (A.filter (fun a=>n/2<a ∧ Nat.Prime a)) ∪ {0}
    let g := fun a:ℕ=>if J<a.maxPrimeFac then a.maxPrimeFac else 0
    have hQ : Q.card≤(n/2).primeCounting+r+1 := by
      have H := card_union_le ((n/2).primesLE ∪ (A.filter (fun a=>n/2<a ∧ Nat.Prime a))) ({0}:Finset ℕ)
      have H' := card_union_le (n/2).primesLE (A.filter (fun a=>n/2<a ∧ Nat.Prime a))
      have J' : (A.filter (fun a=>n/2<a ∧ Nat.Prime a)).card≤AP.card :=
        card_le_card (fun a ha=>mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.2⟩)
      change Q.card≤_ at H
      rw [Nat.primesLE_card_eq_primeCounting] at H'
      simp only [card_singleton] at H
      omega
    have hDsize : 3*n.primeCounting≤4*D.card := by omega
    have hDr : r<D.card := by omega
    have hW : J.primesLE.card≤J := by
      have H : J.primesLE⊆Icc 1 J := by
        intro a ha
        obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp ha
        exact mem_Icc.mpr ⟨hp.pos,hle⟩
      have H' := card_le_card H
      simpa using H'
    have havg : Q.card*r<(r-J.primesLE.card)*D.card := by
      have H := Nat.mul_le_mul_right r hQ
      have J' := Nat.mul_le_mul_left (r-J) hDsize
      have P := Nat.mul_le_mul_right D.card (show r-J≤r-J.primesLE.card by omega)
      nlinarith only [H,J',P,hone2]
    exact one_rough_average_witness g hA (filter_subset _ _)
      (fun a ha=>atMostOne_rough_support hJ (hA (mem_filter.mp ha).1) (mem_filter.mp ha).2)
      (one_rough_label_bound hA (filter_subset _ _) hJ) (hW.trans hJr) hrn hDr havg

#print axioms exact_radius_gate
end Erdos983Intermediate.Growth
