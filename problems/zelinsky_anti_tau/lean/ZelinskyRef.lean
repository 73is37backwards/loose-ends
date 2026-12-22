module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic
@[expose] public section
namespace ZelinskyRef
open Finset
def tau (n : ℕ) : ℕ := n.divisors.card
def refCount (n : ℕ) : ℕ := ((Icc 1 n).filter (fun k => tau k ∣ k)).card

theorem odd_ref_square {n : ℕ} (hn : 0<n) (ho : Odd n) (ht : tau n∣n) : IsSquare n := by
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p hp
  by_cases hpn : p∈n.primeFactors
  · have hd : n.factorization p+1 ∣ tau n := by
      unfold tau
      rw [Nat.card_divisors (by omega : n≠0)]
      exact Finset.dvd_prod_of_mem _ hpn
    have hdn := dvd_trans hd ht
    have hno : ¬2∣n := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have := Nat.odd_iff.mp ho
      omega
    have hpodd : (n.factorization p+1)%2=1 := by
      by_contra! h
      have hd2 : 2∣n.factorization p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact hno (dvd_trans hd2 hdn)
    exact Nat.even_iff.mpr (by omega)
  · have hfac : n.factorization p=0 := by
      rw [← Nat.support_factorization] at hpn
      exact Finsupp.notMem_support_iff.mp hpn
    simp [hfac]
theorem ref_shape {k : ℕ} (hk : 0<k) (ht : tau k∣k) :
    4∣k ∨ (∃ a : ℕ, 0<a ∧ k=a*a) ∨ (∃ a : ℕ, 0<a ∧ k=2*(a*a)) := by
  by_cases hf : 4∣k
  · exact Or.inl hf
  by_cases he : Even k
  · obtain ⟨m,hm⟩:=he
    have hk2 : k=2*m := by omega
    have hm0 : 0<m := by omega
    have hmod : m%2=1 := by
      by_contra! hn
      have hm2 : 2∣m := Nat.dvd_of_mod_eq_zero (by omega)
      exact hf (by rw [hk2]; simpa using Nat.mul_dvd_mul_left 2 hm2)
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hmod)
    have hτ : tau k=2*tau m := by
      rw [hk2]
      unfold tau
      rw [hcop.card_divisors_mul,show (2:ℕ).divisors.card=2 by decide]
    rw [hτ,hk2] at ht
    have htm : tau m∣m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) ht
    obtain ⟨a,ha⟩ := odd_ref_square hm0 (Nat.odd_iff.mpr hmod) htm
    right; right
    have haPos : 0<a := by
      by_contra! h
      have ha0 : a=0 := by omega
      simp [ha0] at ha
      omega
    exact ⟨a,haPos,by rw [hk2,ha]⟩
  · have ho : Odd k := by
      apply Nat.odd_iff.mpr
      rw [Nat.even_iff] at he
      omega
    obtain ⟨a,ha⟩:=odd_ref_square hk ho ht
    right; left
    have haPos : 0<a := by
      by_contra! h
      have ha0 : a=0 := by omega
      simp [ha0] at ha
      omega
    exact ⟨a,haPos,ha⟩
theorem ref_upper (n : ℕ) : refCount n≤n/4+2*n.sqrt := by
  let A := (Icc 1 (n/4)).image (4*·)
  let B := (Icc 1 n.sqrt).image (fun a=>a*a)
  let C := (Icc 1 n.sqrt).image (fun a=>2*(a*a))
  have hs : (Icc 1 n).filter (fun k => tau k ∣ k) ⊆ A ∪ B ∪ C := by
    intro k h
    simp only [mem_filter,mem_Icc] at h
    rcases ref_shape (by omega : 0<k) h.2 with h4|hB|hC
    · obtain ⟨a,ha⟩:=h4
      apply mem_union_left
      apply mem_union_left
      unfold A
      exact mem_image.mpr ⟨a,mem_Icc.mpr ⟨by omega,by omega⟩,ha.symm⟩
    · obtain ⟨a,ha0,ha⟩:=hB
      apply mem_union_left
      apply mem_union_right
      unfold B
      exact mem_image.mpr ⟨a,mem_Icc.mpr ⟨by omega,Nat.le_sqrt.mpr (by omega)⟩,ha.symm⟩
    · obtain ⟨a,ha0,ha⟩:=hC
      apply mem_union_right
      unfold C
      exact mem_image.mpr ⟨a,mem_Icc.mpr ⟨by omega,Nat.le_sqrt.mpr (by omega)⟩,ha.symm⟩
  have hA : A.card≤n/4 := by
    unfold A
    exact card_image_le.trans (by simp [Nat.card_Icc])
  have hB : B.card≤n.sqrt := by
    unfold B
    exact card_image_le.trans (by simp [Nat.card_Icc])
  have hC : C.card≤n.sqrt := by
    unfold C
    exact card_image_le.trans (by simp [Nat.card_Icc])
  have hab : (A∪B∪C).card≤A.card+B.card+C.card := by
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  unfold refCount
  exact (card_le_card hs).trans (hab.trans (by omega))
end ZelinskyRef
