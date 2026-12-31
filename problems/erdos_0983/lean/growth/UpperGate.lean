module
public import problems.erdos_0983.lean.growth.Bernoulli
public import problems.erdos_0983.lean.growth.Fibers
public import Mathlib.Data.Nat.MaxPrimeFac
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

def lowSupport (y a : ℕ) : Finset ℕ :=
  a.primeFactors.filter (fun p => y<p ∧ p≠a.maxPrimeFac)

def roughPool (n y : ℕ) : Finset ℕ := n.primesLE.filter (fun p => y<p)

def roughPairs (y : ℕ) (z : ℕ×ℕ) : Finset ℕ :=
  lowSupport y z.1 ∪ lowSupport y z.2

theorem lowSupport_subset {n y a : ℕ} (ha : a∈Icc 1 n) :
    lowSupport y a⊆roughPool n y := by
  intro p hp
  obtain ⟨hpf,hyp,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨primeFactors_subset ha hpf,hyp⟩

theorem lowSupport_card {y a u : ℕ} (h : a.primeFactors.card≤u) :
    (lowSupport y a).card≤u := (card_le_card (filter_subset _ _)).trans h

theorem support_insert_low {a y : ℕ} {U : Finset ℕ}
    (hU : lowSupport y a⊆U) : a.primeFactors⊆insert a.maxPrimeFac (y.primesLE∪U) := by
  intro p hp
  by_cases he : p=a.maxPrimeFac
  · exact mem_insert.mpr (Or.inl he)
  · apply mem_insert.mpr
    right
    by_cases h : p≤y
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors hp⟩)
    · exact mem_union_right _ (hU (mem_filter.mpr ⟨hp,by omega,he⟩))

theorem primesLE_card_le (y : ℕ) : y.primesLE.card≤y := by
  calc
    _ ≤ (Icc 1 y).card := card_le_card (fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩)
    _ = _ := by simp

theorem smooth_support {a y : ℕ} (ha : 0<a) (h : a.maxPrimeFac≤y) :
    a.primeFactors⊆y.primesLE := by
  intro p hp
  have H := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_maxPrimeFac ha.ne' H (Nat.dvd_of_mem_primeFactors hp)).trans h,H⟩

theorem high_cofactor {a B : ℕ} (_h : B<a.maxPrimeFac) (ha : 0<a) :
    0<a/a.maxPrimeFac ∧ a=a.maxPrimeFac*(a/a.maxPrimeFac) := by
  have H : (a/a.maxPrimeFac)*a.maxPrimeFac=a := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  rw [mul_comm] at H
  exact ⟨Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at H; omega),H.symm⟩

theorem high_witness {A C : Finset ℕ} {n B r j u : ℕ}
    (hB : 0<B) (hBn : B≤n) (hA : A⊆Icc 1 n) (hC : C⊆A)
    (hhigh : ∀ a∈C, B<a.maxPrimeFac ∧ a.primeFactors.card≤u)
    (hj : 0<j) (henough : r<2*j) (hbudget : j+2*u≤r)
    (hrn : r≤n.primeCounting)
    (hlarge : (C.image Nat.maxPrimeFac).card+j*(n/B)^2≤C.card) : Witness A r := by
  classical
  let b := fun a : ℕ => a/a.maxPrimeFac
  let F := Icc 1 (n/B)
  have hc : ∀ a∈C, 0<b a ∧ a=a.maxPrimeFac*b a := fun a ha =>
    high_cofactor (hhigh a ha).1 (mem_Icc.mp (hA (hC ha))).1
  refine witness_of_high_pairs (C:=C) (F:=F) Nat.maxPrimeFac b hA hC ?_ ?_ ?_ ?_ ?_ hj henough hbudget hrn ?_
  · intro a ha
    apply mem_Icc.mpr
    refine ⟨(hc a ha).1,?_⟩
    have H : n/a.maxPrimeFac≤n/B := Nat.div_le_div_left (show B≤a.maxPrimeFac from (hhigh a ha).1.le) hB
    exact (Nat.div_le_div_right (mem_Icc.mp (hA (hC ha))).2).trans H
  · exact ⟨1,mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le hB).mpr (by simpa)⟩⟩
  · intro a ha a' ha' hga hba
    calc
      a = a.maxPrimeFac*b a := (hc a ha).2
      _ = a'.maxPrimeFac*b a' := by rw [hga,hba]
      _ = a' := (hc a' ha').2.symm
  · intro a ha
    have H : 1<a := (show 1<a.maxPrimeFac by have := (hhigh a ha).1; omega).trans_le Nat.maxPrimeFac_le
    have hp := Nat.prime_maxPrimeFac_of_one_lt H
    conv_lhs => rw [(hc a ha).2]
    rw [Nat.primeFactors_mul hp.ne_zero (hc a ha).1.ne',
      hp.primeFactors,singleton_union]
  · intro a ha
    have H : (b a).primeFactors⊆a.primeFactors := by
      intro p hp
      have ha0 := (mem_Icc.mp (hA (hC ha))).1
      apply Nat.mem_primeFactors.mpr
      refine ⟨Nat.prime_of_mem_primeFactors hp,?_,by omega⟩
      conv_rhs => rw [(hc a ha).2]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
    exact (card_le_card H).trans (hhigh a ha).2
  · simpa [F] using hlarge

theorem high_labels_bound {C : Finset ℕ} {n B : ℕ}
    (hC : C⊆Icc 1 n) (hB:0<B) (hhigh : ∀ a∈C,B<a.maxPrimeFac) :
    (C.image Nat.maxPrimeFac).card≤n.primeCounting := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro q hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
  exact Nat.mem_primesLE.mpr ⟨Nat.maxPrimeFac_le.trans (mem_Icc.mp (hC ha)).2,
    Nat.prime_maxPrimeFac_of_one_lt ((show 1<a.maxPrimeFac by have := hhigh a ha; omega).trans_le Nat.maxPrimeFac_le)⟩


theorem low_band_witness {A C : Finset ℕ} {n y u r cap P m : ℕ}
    (hA : A⊆Icc 1 n) (hC : C⊆A)
    (hband : ∀ a∈C, y<a.maxPrimeFac ∧ P≤a.maxPrimeFac ∧ a.maxPrimeFac<2*P ∧
      a.primeFactors.card≤u)
    (hP : 0<P) (hm : 4*P≤m) (hsize : m≤C.card)
    (hcap : 0<cap) (hucap : 4*u≤cap)
    (hbudget : y+cap+(r/2+1)≤r) (hrn : r≤n.primeCounting)
    (w : ℕ→ℝ) (v : ℝ)
    (hw : ∀ p∈roughPool n y,0≤w p ∧ w p≤1)
    (hsmall : ∑ p∈roughPool n y,w p≤(cap:ℝ)/4)
    (hv : 0≤v)
    (hprod : ∀ a∈C, ∀ b∈C, a.maxPrimeFac=b.maxPrimeFac →
      v≤∏ p∈roughPairs y (a,b),w p)
    (hmargin : 8*(P:ℝ)*(r:ℝ)^2<(m:ℝ)^2*v) : Witness A r := by
  classical
  let Q := range (2*P)
  let pairs := samePairs C Nat.maxPrimeFac
  have H := samePairs_lower C Nat.maxPrimeFac Q
    (fun a ha => mem_range.mpr (hband a ha).2.2.1) (by simp [Q]; omega)
  have Hp : m^2≤4*P*pairs.card := by
    have H' := (Nat.pow_le_pow_left hsize 2).trans H
    simpa [Q,pairs,←mul_assoc] using H'
  have HpR : (m:ℝ)^2≤4*(P:ℝ)*pairs.card := by exact_mod_cast Hp
  have hvpair : ∀ e∈pairs, v≤∏ p∈roughPairs y e,w p := by
    intro e he
    have he' := mem_filter.mp he
    exact hprod e.1 (mem_product.mp he'.1).1 e.2 (mem_product.mp he'.1).2 he'.2.2
  have Hlarge : ((r*r:ℕ):ℝ)<(1/2:ℝ)*∑ e∈pairs,∏ p∈roughPairs y e,w p := by
    have Hsum : (pairs.card:ℝ)*v≤∑ e∈pairs,∏ p∈roughPairs y e,w p := by
      calc
        _ = ∑ e∈pairs,v := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hvpair
    have Hm := mul_le_mul_of_nonneg_right HpR hv
    have HH : 8*(P:ℝ)*(r:ℝ)^2 < (4*(P:ℝ)*pairs.card)*v := hmargin.trans_le Hm
    have HP : (0:ℝ)<P := by exact_mod_cast hP
    have Hmid : 2*(r:ℝ)^2<(pairs.card:ℝ)*v := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h (show 0≤4*(P:ℝ) by positivity)
      nlinarith
    push_cast
    nlinarith only [Hmid,Hsum]
  have hF : ∀ e∈pairs, roughPairs y e⊆roughPool n y ∧
      ((roughPairs y e).card:ℝ)≤(cap:ℝ)/2 := by
    intro e he
    have he' := mem_product.mp (mem_filter.mp he).1
    refine ⟨union_subset (lowSupport_subset (hA (hC he'.1)))
      (lowSupport_subset (hA (hC he'.2))),?_⟩
    have H := card_union_le (lowSupport y e.1) (lowSupport y e.2)
    have H₁ := lowSupport_card (y:=y) (hband e.1 he'.1).2.2.2
    have H₂ := lowSupport_card (y:=y) (hband e.2 he'.2).2.2.2
    have H' : 2*(roughPairs y e).card≤cap := by
      change 2*(lowSupport y e.1∪lowSupport y e.2).card≤cap
      omega
    have H'' : (2:ℝ)*(roughPairs y e).card≤cap := by exact_mod_cast H'
    linarith
  obtain ⟨U,hU,hUc,hpair⟩ := exists_capped_sample (roughPool n y) pairs (roughPairs y)
    w cap (r*r) hcap hF hw hsmall Hlarge
  let C' := C.filter (fun a => lowSupport y a⊆U)
  let W := y.primesLE∪U
  have hC'C : C'⊆C := filter_subset _ _
  have heq : pairs.filter (fun e => roughPairs y e⊆U) = samePairs C' Nat.maxPrimeFac := by
    ext e
    simp only [pairs,samePairs,roughPairs,C',mem_filter,mem_product,union_subset_iff]
    tauto
  rw [heq] at hpair
  apply witness_of_pair_count (W:=W) Nat.maxPrimeFac hA (hC'C.trans hC) ?_ ?_ hrn hpair
  · intro a ha
    exact support_insert_low (mem_filter.mp ha).2
  · have H := (card_union_le y.primesLE U).trans
      (Nat.add_le_add (primesLE_card_le y) hUc)
    change W.card≤_ at H
    omega

end Erdos983Intermediate.Growth
