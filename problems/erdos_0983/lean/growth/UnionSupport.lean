module
public import problems.erdos_0983.lean.growth.TwoWeight
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

def highBand (i:ℕ) : ℕ := if i=0 then 0 else 2^(i-1)

def unionRough (y:ℕ)(e:ℕ×ℕ) : Finset ℕ := lowSupport y e.1 ∪ lowSupport y e.2
def unionFirst (y:ℕ)(e:ℕ×ℕ) : ℕ := (unionRough y e).sup id
def unionSecond (y:ℕ)(e:ℕ×ℕ) : ℕ := ((unionRough y e).erase (unionFirst y e)).sup id
def unionRest (y:ℕ)(e:ℕ×ℕ) : Finset ℕ := ((unionRough y e).erase (unionFirst y e)).erase (unionSecond y e)

theorem unionRough_subset {n y:ℕ} {e:ℕ×ℕ}
    (h₁:e.1∈Icc 1 n) (h₂:e.2∈Icc 1 n) :
    unionRough y e⊆roughPool n y :=
  union_subset (lowSupport_subset h₁) (lowSupport_subset h₂)

theorem unionRest_subset {y:ℕ} {e:ℕ×ℕ} : unionRest y e⊆unionRough y e :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem unionRough_prime {y p:ℕ} {e:ℕ×ℕ} (hp:p∈unionRough y e) : p.Prime ∧ y<p := by
  rcases mem_union.mp hp with H|H <;>
    exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp H).1,(mem_filter.mp H).2.1⟩

theorem unionRough_card {y u:ℕ} {e:ℕ×ℕ}
    (h₁:e.1.primeFactors.card≤u) (h₂:e.2.primeFactors.card≤u) :
    (unionRough y e).card≤2*u := by
  have H := card_union_le (lowSupport y e.1) (lowSupport y e.2)
  have J₁ := lowSupport_card (y:=y) h₁
  have J₂ := lowSupport_card (y:=y) h₂
  change (unionRough y e).card≤_ at H
  omega

theorem unionRest_card {y u:ℕ} {e:ℕ×ℕ}
    (h₁:e.1.primeFactors.card≤u) (h₂:e.2.primeFactors.card≤u) :
    (unionRest y e).card≤2*u := (card_le_card unionRest_subset).trans (unionRough_card h₁ h₂)

theorem unionFirst_mem {y:ℕ} {e:ℕ×ℕ} (h:0<unionFirst y e) : unionFirst y e∈unionRough y e := by
  unfold unionFirst at h ⊢
  have hne : (unionRough y e).Nonempty := by
    by_contra! h'
    rw [h',sup_empty] at h
    exact (lt_irrefl 0) h
  simpa only [Set.image_id,Finset.mem_coe] using (sup_mem_of_nonempty (f:=id) hne)

theorem unionSecond_mem {y:ℕ} {e:ℕ×ℕ} (h:0<unionSecond y e) :
    unionSecond y e∈(unionRough y e).erase (unionFirst y e) := by
  unfold unionSecond at h ⊢
  have hne : ((unionRough y e).erase (unionFirst y e)).Nonempty := by
    by_contra! h'
    rw [h',sup_empty] at h
    exact (lt_irrefl 0) h
  simpa only [Set.image_id,Finset.mem_coe] using (sup_mem_of_nonempty (f:=id) hne)

theorem unionFirst_ge {y p:ℕ} {e:ℕ×ℕ} (hp:p∈unionRough y e) : p≤unionFirst y e :=
  le_sup (f:=fun p:ℕ=>p) hp

theorem unionSecond_ge {y p:ℕ} {e:ℕ×ℕ} (hp:p∈(unionRough y e).erase (unionFirst y e)) :
    p≤unionSecond y e := le_sup (f:=fun p:ℕ=>p) hp

theorem unionSecond_le_first (y:ℕ)(e:ℕ×ℕ) : unionSecond y e≤unionFirst y e := by
  apply Finset.sup_le
  intro p hp
  exact unionFirst_ge (mem_erase.mp hp).2

theorem unionRest_le_second {y p:ℕ}{e:ℕ×ℕ}(hp:p∈unionRest y e) : p≤unionSecond y e :=
  unionSecond_ge (mem_erase.mp hp).2

theorem unionRough_subset_first_of_second_zero {y:ℕ}{e:ℕ×ℕ}
    (h:unionSecond y e=0) : unionRough y e⊆{unionFirst y e} := by
  intro p hp
  apply mem_singleton.mpr
  by_contra hn
  have H := unionSecond_ge (mem_erase.mpr ⟨hn,hp⟩)
  have J := (unionRough_prime hp).1.pos
  omega

theorem unionRest_empty_of_second_zero {y:ℕ}{e:ℕ×ℕ}
    (h:unionSecond y e=0) : unionRest y e=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have H:=unionRest_le_second hp
  have J:0<p:=(unionRough_prime (unionRest_subset hp)).1.pos
  omega

theorem union_support_cover {y:ℕ} {e:ℕ×ℕ} {U:Finset ℕ}
    (hU:unionRest y e⊆U) {a:ℕ} (ha:a=e.1∨a=e.2) :
    a.primeFactors⊆insert a.maxPrimeFac (insert (unionFirst y e)
      (insert (unionSecond y e) (y.primesLE∪U))) := by
  have hR : unionRough y e⊆insert (unionFirst y e) (insert (unionSecond y e) U) := by
    intro p hp
    by_cases h₁:p=unionFirst y e
    · exact mem_insert.mpr (Or.inl h₁)
    · apply mem_insert.mpr; right
      by_cases h₂:p=unionSecond y e
      · exact mem_insert.mpr (Or.inl h₂)
      · exact mem_insert.mpr (Or.inr (hU (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hp⟩⟩)))
  have hlow : lowSupport y a⊆unionRough y e := by
    rcases ha with rfl|rfl
    · exact subset_union_left
    · exact subset_union_right
  intro p hp
  have H:=support_insert_low (hlow.trans hR) hp
  rcases mem_insert.mp H with H|H
  · exact mem_insert.mpr (Or.inl H)
  · apply mem_insert.mpr; right
    rcases mem_union.mp H with H|H
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_union_left _ H))))
    · rcases mem_insert.mp H with H|H
      · exact mem_insert.mpr (Or.inl H)
      · apply mem_insert.mpr; right
        rcases mem_insert.mp H with H|H
        · exact mem_insert.mpr (Or.inl H)
        · exact mem_insert.mpr (Or.inr (mem_union_right _ H))

theorem lowSupport_prod_bound {n B y a:ℕ} (ha:a∈Icc 1 n) (hB:0<B)
    (hp:B<a.maxPrimeFac) : B*(∏ p∈lowSupport y a,p)≤n := by
  have ha0:0<a := (mem_Icc.mp ha).1
  have hpm : a.maxPrimeFac∈a.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_maxPrimeFac_of_one_lt
      (by have := Nat.maxPrimeFac_le (n:=a); omega),Nat.maxPrimeFac_dvd,ha0.ne'⟩
  have hnp : a.maxPrimeFac∉lowSupport y a := by
    intro h
    exact (mem_filter.mp h).2.2 rfl
  have hs : insert a.maxPrimeFac (lowSupport y a)⊆a.primeFactors :=
    insert_subset hpm (filter_subset _ _)
  have hprod : a.maxPrimeFac*(∏ p∈lowSupport y a,p)≤a := by
    rw [←prod_insert (f:=fun p:ℕ=>p) hnp]
    exact (prod_le_prod_of_subset_of_one_le hs (fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.le)).trans
      (Nat.le_of_dvd ha0 (Nat.prod_primeFactors_dvd a))
  exact (Nat.mul_le_mul_right _ hp.le).trans (hprod.trans (mem_Icc.mp ha).2)

theorem unionRough_prod_bound {n B y:ℕ}{e:ℕ×ℕ}
    (h₁:e.1∈Icc 1 n) (h₂:e.2∈Icc 1 n) (hB:0<B)
    (hp₁:B<e.1.maxPrimeFac) (hp₂:B<e.2.maxPrimeFac) :
    B^2*(∏ p∈unionRough y e,p)≤n^2 := by
  have H₁:=lowSupport_prod_bound (y:=y) h₁ hB hp₁
  have H₂:=lowSupport_prod_bound (y:=y) h₂ hB hp₂
  have hi : 0<∏ p∈lowSupport y e.1∩lowSupport y e.2,p :=
    prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_inter.mp hp).1).1).pos)
  have J := Finset.prod_union_inter (f:=fun p:ℕ=>p) (s₁:=lowSupport y e.1) (s₂:=lowSupport y e.2)
  have J' : (∏ p∈unionRough y e,p)≤(∏ p∈lowSupport y e.1,p)*(∏ p∈lowSupport y e.2,p) := by
    rw [←J]
    exact Nat.le_mul_of_pos_right _ hi
  calc
    _≤B^2*((∏ p∈lowSupport y e.1,p)*(∏ p∈lowSupport y e.2,p)) := Nat.mul_le_mul_left _ J'
    _=(B*∏ p∈lowSupport y e.1,p)*(B*∏ p∈lowSupport y e.2,p) := by ring
    _≤n^2 := by simpa [pow_two] using Nat.mul_le_mul H₁ H₂

theorem unionRough_le_bound {n B y p:ℕ}{e:ℕ×ℕ}
    (h₁:e.1∈Icc 1 n) (h₂:e.2∈Icc 1 n) (hB:0<B)
    (hp₁:B<e.1.maxPrimeFac) (hp₂:B<e.2.maxPrimeFac)
    (hp:p∈unionRough y e) : p≤n/B := by
  have aux {a:ℕ} (ha:a∈Icc 1 n) (hpa:B<a.maxPrimeFac) (hm:p∈lowSupport y a) : p≤n/B := by
    have H:=lowSupport_prod_bound (y:=y) ha hB hpa
    have J : p≤∏ q∈lowSupport y a,q := by
      simpa using (prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hm)
        (fun q hq _ => (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).one_lt.le)
        (f:=fun p:ℕ=>p))
    exact (Nat.le_div_iff_mul_le hB).mpr (by simpa [mul_comm] using (Nat.mul_le_mul_left B J).trans H)
  rcases mem_union.mp hp with H|H
  · exact aux h₁ hp₁ H
  · exact aux h₂ hp₂ H

theorem unionFirst_le_bound {n B y:ℕ}{e:ℕ×ℕ}
    (h₁:e.1∈Icc 1 n) (h₂:e.2∈Icc 1 n) (hB:0<B)
    (hp₁:B<e.1.maxPrimeFac) (hp₂:B<e.2.maxPrimeFac) : unionFirst y e≤n/B := by
  apply Finset.sup_le
  intro p hp
  exact unionRough_le_bound h₁ h₂ hB hp₁ hp₂ hp

theorem unionSecond_le_bound {n B y:ℕ}{e:ℕ×ℕ}
    (h₁:e.1∈Icc 1 n) (h₂:e.2∈Icc 1 n) (hB:0<B)
    (hp₁:B<e.1.maxPrimeFac) (hp₂:B<e.2.maxPrimeFac) : unionSecond y e≤n/B :=
  (unionSecond_le_first y e).trans (unionFirst_le_bound h₁ h₂ hB hp₁ hp₂)

#print axioms unionRough_prod_bound
#print axioms union_support_cover
end Erdos983Intermediate.Growth
