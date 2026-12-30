module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

namespace Erdos983Intermediate.Finite
open Finset
open scoped BigOperators

theorem primeFactors_card_le_log {m : ℕ} (hm : 0 < m) :
    m.primeFactors.card ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2 ^ m.primeFactors.card = ∏ p ∈ m.primeFactors, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

/-- The ordered prime-pair count includes equal labels: fixing the product
and the two prime labels determines the positive cofactor. -/
theorem candidate_triples_card (T : Finset (ℕ × ℕ × ℕ)) (n : ℕ)
    (ht : ∀ t ∈ T, t.1 ≠ 0 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2 ∧
      t.1 * t.2.1 * t.2.2 ≤ n) :
    T.card ≤ (Nat.log 2 n)^2 * n := by
  classical
  let m : ℕ × ℕ × ℕ → ℕ := fun t => t.1 * t.2.1 * t.2.2
  have hmap : ∀ t ∈ T, m t ∈ Finset.Icc 1 n := by
    intro t hT
    obtain ⟨hb,hp,hq,hbound⟩ := ht t hT
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.mul_ne_zero hb hp.ne_zero) hq.ne_zero), hbound⟩
  have hcap : ∀ u ∈ Finset.Icc 1 n, (T.filter (fun t => m t = u)).card ≤ (Nat.log 2 n)^2 := by
    intro u hu
    have hu' := Finset.mem_Icc.mp hu
    have hpos : 0 < u := by omega
    calc
      _ ≤ (u.primeFactors ×ˢ u.primeFactors).card := by
        apply Finset.card_le_card_of_injOn Prod.snd
        · intro t hT
          obtain ⟨htT,heq⟩ := Finset.mem_filter.mp hT
          obtain ⟨hb,hp,hq,_⟩ := ht t htT
          have hd₁ : t.2.1 ∣ m t := by
            change t.2.1 ∣ t.1 * t.2.1 * t.2.2
            exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
          have hd₂ : t.2.2 ∣ m t := by
            change t.2.2 ∣ t.1 * t.2.1 * t.2.2
            exact dvd_mul_left _ _
          rw [heq] at hd₁ hd₂
          exact Finset.mem_product.mpr ⟨hp.mem_primeFactors hd₁ hpos.ne',hq.mem_primeFactors hd₂ hpos.ne'⟩
        · intro t hT t' hT' he
          have e₁ := (Finset.mem_filter.mp hT).2
          have e₂ := (Finset.mem_filter.mp hT').2
          have ee : t.1 * (t.2.1 * t.2.2) = t'.1 * (t'.2.1 * t'.2.2) := by
            simpa [m, Nat.mul_assoc] using e₁.trans e₂.symm
          change t.2 = t'.2 at he
          rw [he] at ee
          obtain ⟨_,hp,hq,_⟩ := ht t' (Finset.mem_filter.mp hT').1
          have hb := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp.pos hq.pos) ee
          exact Prod.ext hb he
      _ = u.primeFactors.card^2 := by rw [Finset.card_product,pow_two]
      _ ≤ (Nat.log 2 n)^2 := by
        apply Nat.pow_le_pow_left
        exact (primeFactors_card_le_log hpos).trans (Nat.log_mono_right hu'.2)
  simpa using Finset.card_le_mul_card_image_of_maps_to hmap ((Nat.log 2 n)^2) hcap

/-- Some positive-capacity cell has at least the global edge/slot ratio.
This cross-multiplied form avoids zero denominators. -/
theorem weighted_cell {ι : Type*} [DecidableEq ι] (I : Finset ι) (e c : ι → ℕ)
    (hle : ∀ i ∈ I, e i ≤ c i) (hpos : 0 < ∑ i ∈ I, e i) :
    ∃ i ∈ I, 0 < c i ∧ (∑ j ∈ I, e j) * c i ≤ e i * (∑ j ∈ I, c j) := by
  classical
  let E := ∑ i ∈ I, e i
  let C := ∑ i ∈ I, c i
  obtain ⟨i,hi,hei⟩ : ∃ i ∈ I, 0 < e i := by
    by_contra! h
    have hz : ∑ i ∈ I, e i = 0 := Finset.sum_eq_zero (fun i hi => by have := h i hi; omega)
    omega
  by_contra! hn
  have hci : 0 < c i := hei.trans_le (hle i hi)
  have hstrict : ∀ j ∈ I, 0 < c j → e j * C < E * c j := hn
  have hweak : ∀ j ∈ I, e j * C ≤ E * c j := by
    intro j hj
    by_cases h : 0 < c j
    · exact (hstrict j hj h).le
    · have hcz : c j = 0 := by omega
      have hez : e j = 0 := by have := hle j hj; omega
      simp [hcz,hez]
  have H := Finset.sum_lt_sum hweak ⟨i,hi,hstrict i hi hci⟩
  rw [← Finset.sum_mul, ← Finset.mul_sum] at H
  exact Nat.lt_irrefl _ H

/-- Uniquely binned candidate pairs count at most the number of ordered
cofactor/prime triples. This makes the cell count independent of the number
of cells, including empty cells and cells with coincident bands. -/
theorem sum_cell_slots {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (b : ι → ℕ) (X Y : ι → Finset ℕ) (n : ℕ)
    (hvalid : ∀ i ∈ I, ∀ p ∈ X i, ∀ q ∈ Y i,
      b i ≠ 0 ∧ Nat.Prime p ∧ Nat.Prime q ∧ b i * p * q ≤ n)
    (hunique : ∀ i ∈ I, ∀ j ∈ I, b i = b j →
      ∀ p ∈ X i, p ∈ X j → ∀ q ∈ Y i, q ∈ Y j → i = j) :
    (∑ i ∈ I, (X i).card * (Y i).card) ≤ (Nat.log 2 n)^2 * n := by
  classical
  let D := I.sigma (fun i => (X i) ×ˢ (Y i))
  let f : (Σ _ : ι, ℕ × ℕ) → ℕ × ℕ × ℕ := fun t => (b t.1,t.2)
  have hinj : Set.InjOn f (↑D : Set (Σ _ : ι, ℕ × ℕ)) := by
    rintro ⟨i,p,q⟩ h₁ ⟨j,r,s⟩ h₂ h
    change Sigma.mk i (p,q) ∈ D at h₁
    change Sigma.mk j (r,s) ∈ D at h₂
    obtain ⟨hi,hpq⟩ := Finset.mem_sigma.mp h₁
    obtain ⟨hj,hrs⟩ := Finset.mem_sigma.mp h₂
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨hr,hs⟩ := Finset.mem_product.mp hrs
    change (b i,p,q) = (b j,r,s) at h
    obtain ⟨hb,hpr,hqs⟩ : b i = b j ∧ p = r ∧ q = s := by simpa using h
    subst r
    subst s
    have hij := hunique i hi j hj hb p hp hr q hq hs
    subst j
    rfl
  have hcard : D.card = ∑ i ∈ I, (X i).card * (Y i).card := by
    simp [D, Finset.card_sigma]
  let T := D.image f
  have hTcard : T.card = D.card := Finset.card_image_of_injOn hinj
  have hTv : ∀ t ∈ T, t.1 ≠ 0 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2 ∧
      t.1 * t.2.1 * t.2.2 ≤ n := by
    intro t ht
    obtain ⟨⟨i,p,q⟩,hmem,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,hmem⟩ := Finset.mem_sigma.mp hmem
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hmem
    exact hvalid i hi p hp q hq
  rw [← hcard, ← hTcard]
  exact candidate_triples_card T n hTv

end Erdos983Intermediate.Finite

namespace Erdos983Intermediate.Finite
open Finset
open scoped BigOperators

/-- Edges supplied by assigned integers, with possible left and right
labels drawn from the same interval. -/
noncomputable def assignedEdges {ι : Type*} [DecidableEq ι] (A : Finset ℕ)
    (tag : ℕ → ι) (p q : ℕ → ℕ) (i : ι) : Finset (ℕ × ℕ) :=
  (A.filter (fun a => tag a = i)).image (fun a => (p a,q a))

theorem assignedEdges_spec {ι : Type*} [DecidableEq ι]
    (A : Finset ℕ) (I : Finset ι) (tag : ℕ → ι) (b : ι → ℕ)
    (X Y : ι → Finset ℕ) (p q : ℕ → ℕ) (u : ℕ)
    (htag : ∀ a ∈ A, tag a ∈ I)
    (hb : ∀ i ∈ I, b i ≠ 0)
    (hpq : ∀ a ∈ A, p a ∈ X (tag a) ∧ q a ∈ Y (tag a) ∧
      p a < q a ∧ Nat.Prime (p a) ∧ Nat.Prime (q a) ∧
      a = b (tag a) * p a * q a)
    (hu : ∀ a ∈ A, a.primeFactors.card ≤ u) :
    (∑ i ∈ I, (assignedEdges A tag p q i).card) = A.card ∧
      (∀ i ∈ I, assignedEdges A tag p q i ⊆ X i ×ˢ Y i) ∧
      (∀ i ∈ I, ∀ e ∈ assignedEdges A tag p q i,
        e.1 < e.2 ∧ Nat.Prime e.1 ∧ Nat.Prime e.2 ∧
        b i * e.1 * e.2 ∈ A ∧ (b i).primeFactors.card ≤ u) := by
  classical
  have hcard : ∀ i, (assignedEdges A tag p q i).card =
      (A.filter (fun a => tag a = i)).card := by
    intro i
    unfold assignedEdges
    apply Finset.card_image_of_injOn
    intro a ha a' ha' he
    have H := Finset.mem_filter.mp ha
    have H' := Finset.mem_filter.mp ha'
    have ea := (hpq a H.1).2.2.2.2.2
    have ea' := (hpq a' H'.1).2.2.2.2.2
    have hpp : p a = p a' := congrArg Prod.fst he
    have hqq : q a = q a' := congrArg Prod.snd he
    rw [H.2] at ea
    rw [H'.2] at ea'
    rw [ea,ea',hpp,hqq]
  refine ⟨?_,?_,?_⟩
  · calc
      _ = ∑ i ∈ I, (A.filter (fun a => tag a = i)).card :=
        Finset.sum_congr rfl (fun i _ => hcard i)
      _ = _ := (Finset.card_eq_sum_card_fiberwise htag).symm
  · intro i _ e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ha,hcell⟩ := Finset.mem_filter.mp ha
    obtain ⟨hpx,hqy,_⟩ := hpq a ha
    rw [hcell] at hpx hqy
    exact Finset.mem_product.mpr ⟨hpx,hqy⟩
  · intro i hi e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ha,hcell⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,_,hlt,hp,hq,ea⟩ := hpq a ha
    rw [hcell] at ea
    refine ⟨hlt,hp,hq,ea ▸ ha,?_⟩
    have hsub : (b i).primeFactors ⊆ a.primeFactors := by
      rw [ea, Nat.primeFactors_mul (Nat.mul_ne_zero (hb i hi) hp.ne_zero) hq.ne_zero,
        Nat.primeFactors_mul (hb i hi) hp.ne_zero]
      exact fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
    exact (Finset.card_le_card hsub).trans (hu a ha)

end Erdos983Intermediate.Finite

namespace Erdos983Intermediate.Finite
open Finset

/-- Natural dyadic half-open band [2^j y,2^(j+1)y), with y a positive
integer. The original strict large-prime cutoff also permits this banding. -/
def bandBase (y j : ℕ) : ℕ := 2^j*y

def bandIndex (y p : ℕ) : ℕ := Nat.log 2 (p/y)

def primeBand (y j : ℕ) : Finset ℕ :=
  (Finset.Ico (bandBase y j) (2*bandBase y j)).filter Nat.Prime

theorem band_base_ge {y j : ℕ} : y ≤ bandBase y j := by
  have H : 1 ≤ (2:ℕ)^j := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  simpa [bandBase] using Nat.mul_le_mul_right y H

theorem band_index_bounds {y p : ℕ} (hy : 0 < y) (hp : y ≤ p) :
    bandBase y (bandIndex y p) ≤ p ∧ p < 2*bandBase y (bandIndex y p) := by
  have hx : 1 ≤ p/y := (Nat.le_div_iff_mul_le hy).mpr (by simpa using hp)
  have hlo := Nat.pow_log_le_self 2 (by omega : p/y ≠ 0)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p/y)
  refine ⟨?_,?_⟩
  · exact (Nat.le_div_iff_mul_le hy).mp hlo
  · have H := (Nat.div_lt_iff_lt_mul hy).mp hhi
    simpa [bandIndex, bandBase, pow_succ, Nat.mul_left_comm, Nat.mul_comm] using H

theorem band_index_unique {y j p : ℕ} (hy : 0 < y)
    (h₁ : bandBase y j ≤ p) (h₂ : p < 2*bandBase y j) :
    bandIndex y p = j := by
  have hpos : 0 < p/y := by
    have H : 1 ≤ p/y := (Nat.le_div_iff_mul_le hy).mpr (by simpa using (band_base_ge.trans h₁))
    omega
  have hlo : (2:ℕ)^j ≤ p/y := (Nat.le_div_iff_mul_le hy).mpr h₁
  have hhi : p/y < (2:ℕ)^(j+1) := by
    apply (Nat.div_lt_iff_lt_mul hy).mpr
    simpa [bandBase,pow_succ,Nat.mul_left_comm,Nat.mul_comm] using h₂
  have L := Nat.le_log_of_pow_le (by decide : 1 < 2) hlo
  have H := Nat.log_lt_of_lt_pow hpos.ne' hhi
  unfold bandIndex
  omega

theorem mem_primeBand_iff {y p j : ℕ} :
    p ∈ primeBand y j ↔ Nat.Prime p ∧ bandBase y j ≤ p ∧ p < 2*bandBase y j := by
  simp [primeBand, and_comm]

theorem prime_mem_own_band {y p : ℕ} (hy : 0 < y) (hp : y ≤ p) (hpp : Nat.Prime p) :
    p ∈ primeBand y (bandIndex y p) := by
  exact mem_primeBand_iff.mpr ⟨hpp, band_index_bounds hy hp⟩

theorem primeBand_index_eq {y j p : ℕ} (hy : 0 < y) (hp : p ∈ primeBand y j) :
    bandIndex y p = j :=
  band_index_unique hy (mem_primeBand_iff.mp hp).2.1 (mem_primeBand_iff.mp hp).2.2

abbrev DyadicCell := ℕ × ℕ × ℕ

def dyadicTag (y : ℕ) (b p q : ℕ → ℕ) (a : ℕ) : DyadicCell :=
  (b a, bandIndex y (p a), bandIndex y (q a))

def dyadicCells (A : Finset ℕ) (y : ℕ) (b p q : ℕ → ℕ) : Finset DyadicCell :=
  A.image (dyadicTag y b p q)

def dyadicLeft (y : ℕ) (i : DyadicCell) : Finset ℕ := primeBand y i.2.1

def dyadicRight (y : ℕ) (i : DyadicCell) : Finset ℕ := primeBand y i.2.2

theorem dyadic_tag_mem {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) (y : ℕ)
    (b p q : ℕ → ℕ) : dyadicTag y b p q a ∈ dyadicCells A y b p q :=
  Finset.mem_image_of_mem _ ha

theorem dyadic_tag_spec {a y : ℕ} (b p q : ℕ → ℕ)
    (hy : 0 < y) (hp : y ≤ p a) (hq : y ≤ q a)
    (hpp : Nat.Prime (p a)) (hqp : Nat.Prime (q a)) :
    p a ∈ dyadicLeft y (dyadicTag y b p q a) ∧
    q a ∈ dyadicRight y (dyadicTag y b p q a) :=
  ⟨prime_mem_own_band hy hp hpp, prime_mem_own_band hy hq hqp⟩

theorem dyadic_unique {y : ℕ} (hy : 0 < y) (i j : DyadicCell)
    (hb : i.1 = j.1) {p q : ℕ}
    (hp : p ∈ dyadicLeft y i) (hp' : p ∈ dyadicLeft y j)
    (hq : q ∈ dyadicRight y i) (hq' : q ∈ dyadicRight y j) : i = j := by
  have hp_eq : i.2.1 = j.2.1 := (primeBand_index_eq hy hp).symm.trans (primeBand_index_eq hy hp')
  have hq_eq : i.2.2 = j.2.2 := (primeBand_index_eq hy hq).symm.trans (primeBand_index_eq hy hq')
  exact Prod.ext hb (Prod.ext hp_eq hq_eq)

/-- Every populated cell has cofactor positive, both bases at least y,
and base product at most n. The bases themselves are at most n/y. -/
theorem dyadic_cell_bounds {A : Finset ℕ} {n y : ℕ} (b p q : ℕ → ℕ) (hy : 0 < y)
    (hA : ∀ a ∈ A, b a ≠ 0 ∧ y ≤ p a ∧ y ≤ q a ∧ b a * p a * q a ≤ n)
    (i : DyadicCell) (hi : i ∈ dyadicCells A y b p q) :
    i.1 ≠ 0 ∧ y ≤ bandBase y i.2.1 ∧ y ≤ bandBase y i.2.2 ∧
      i.1 * bandBase y i.2.1 * bandBase y i.2.2 ≤ n ∧
      bandBase y i.2.1 ≤ n/y ∧ bandBase y i.2.2 ≤ n/y := by
  obtain ⟨a,ha, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hb,hp,hq,hbound⟩ := hA a ha
  dsimp [dyadicTag]
  let P := bandBase y (bandIndex y (p a))
  let Q := bandBase y (bandIndex y (q a))
  have hP : y ≤ P := band_base_ge
  have hQ : y ≤ Q := band_base_ge
  have hprod : b a*P*Q ≤ n := (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (band_index_bounds hy hp).1) (band_index_bounds hy hq).1).trans hbound
  have hb' : 1 ≤ b a := Nat.one_le_iff_ne_zero.mpr hb
  have hpQ : P*y ≤ b a*P*Q := by
    have H := Nat.mul_le_mul (Nat.mul_le_mul_right P hb') hQ
    simpa using H
  have hqP : Q*y ≤ b a*P*Q := by
    have H := Nat.mul_le_mul (Nat.mul_le_mul_right Q hb') hP
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H
  exact ⟨hb,hP,hQ,hprod,
    (Nat.le_div_iff_mul_le hy).mpr (hpQ.trans hprod),
    (Nat.le_div_iff_mul_le hy).mpr (hqP.trans hprod)⟩

theorem dyadic_candidate_bounds {A : Finset ℕ} {n y : ℕ} (b p q : ℕ → ℕ) (hy : 0 < y)
    (hA : ∀ a ∈ A, b a ≠ 0 ∧ y ≤ p a ∧ y ≤ q a ∧ b a * p a * q a ≤ n)
    (i : DyadicCell) (hi : i ∈ dyadicCells A y b p q)
    {r s : ℕ} (hr : r ∈ dyadicLeft y i) (hs : s ∈ dyadicRight y i) :
    i.1 ≠ 0 ∧ Nat.Prime r ∧ Nat.Prime s ∧ i.1*r*s ≤ 4*n := by
  obtain ⟨hb,hP,hQ,hprod,_⟩ := dyadic_cell_bounds b p q hy hA i hi
  obtain ⟨hrp,_,hr'⟩ := mem_primeBand_iff.mp hr
  obtain ⟨hsp,_,hs'⟩ := mem_primeBand_iff.mp hs
  refine ⟨hb,hrp,hsp,?_⟩
  calc
    i.1*r*s ≤ i.1*(2*bandBase y i.2.1)*(2*bandBase y i.2.2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hr'.le) hs'.le
    _ = 4*(i.1*bandBase y i.2.1*bandBase y i.2.2) := by ring
    _ ≤ 4*n := Nat.mul_le_mul_left _ hprod

theorem primeBand_card (y j : ℕ) :
    (primeBand y j).card =
      Nat.primeCounting' (2*bandBase y j) - Nat.primeCounting' (bandBase y j) := by
  let P := bandBase y j
  have H : primeBand y j = (2*P).primesBelow \ P.primesBelow := by
    ext p
    rw [mem_primeBand_iff, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
    change (Nat.Prime p ∧ P ≤ p ∧ p < 2*P) ↔ (p < 2*P ∧ Nat.Prime p) ∧ ¬(p<P ∧ Nat.Prime p)
    constructor
    · rintro ⟨hp,hlo,hhi⟩
      exact ⟨⟨hhi,hp⟩,fun h => (Nat.not_lt_of_ge hlo) h.1⟩
    · rintro ⟨⟨hhi,hp⟩,hn⟩
      exact ⟨hp, Nat.le_of_not_gt (fun hl => hn ⟨hl,hp⟩), hhi⟩
  have hsub : P.primesBelow ⊆ (2*P).primesBelow := by
    intro p hp
    obtain ⟨hl,hpr⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega,hpr⟩
  rw [H,Finset.card_sdiff_of_subset hsub,
    Nat.primesBelow_card_eq_primeCounting',Nat.primesBelow_card_eq_primeCounting']

/-- A uniform half-open prime interval lower bound applies to each populated cell. -/
theorem dyadic_cell_card_lower {A : Finset ℕ} {n y L : ℕ} (b p q : ℕ → ℕ) (hy : 0 < y)
    (hA : ∀ a ∈ A, b a ≠ 0 ∧ y ≤ p a ∧ y ≤ q a ∧ b a * p a * q a ≤ n)
    (hcount : ∀ P : ℕ, y ≤ P → P ≤ n/y →
      L ≤ Nat.primeCounting' (2*P) - Nat.primeCounting' P)
    (i : DyadicCell) (hi : i ∈ dyadicCells A y b p q) :
    L ≤ (dyadicLeft y i).card ∧ L ≤ (dyadicRight y i).card := by
  obtain ⟨_,hP,hQ,_,hP',hQ'⟩ := dyadic_cell_bounds b p q hy hA i hi
  exact ⟨by simpa [dyadicLeft,primeBand_card] using hcount _ hP hP',
    by simpa [dyadicRight,primeBand_card] using hcount _ hQ hQ'⟩

end Erdos983Intermediate.Finite

namespace Erdos983Intermediate.Finite
open Finset
open scoped BigOperators

/-- The selected cell has positive edge count and inherits the global
density lower bound in cross-multiplied natural-number form. -/
theorem dyadic_dense_cell_rep (A : Finset ℕ) {n y u L : ℕ} (hy : 0 < y)
    (hA : ∀ a ∈ A, a ≤ n ∧ ∃ p q b : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      y < p ∧ p < q ∧ 0 < b ∧ a = b*p*q ∧ b.primeFactors.card ≤ u)
    (hne : A.Nonempty)
    (hcount : ∀ P : ℕ, y ≤ P → P ≤ n/y →
      L ≤ Nat.primeCounting' (2*P) - Nat.primeCounting' P) :
    ∃ (b : ℕ) (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)),
      b ≠ 0 ∧ b.primeFactors.card ≤ u ∧
      L ≤ X.card ∧ L ≤ Y.card ∧ E.Nonempty ∧ E ⊆ X ×ˢ Y ∧
      A.card * (X.card * Y.card) ≤ E.card * ((Nat.log 2 (4*n))^2*(4*n)) ∧
      (∀ e ∈ E, e.1 < e.2 ∧ Nat.Prime e.1 ∧ Nat.Prime e.2 ∧ b*e.1*e.2 ∈ A) ∧
      (∀ p ∈ X, Nat.Prime p) ∧ (∀ q ∈ Y, Nat.Prime q) := by
  classical
  have hx : ∀ a ∈ A, ∃ b p q : ℕ, b ≠ 0 ∧ y < p ∧ p < q ∧
      Nat.Prime p ∧ Nat.Prime q ∧ a = b*p*q ∧ b.primeFactors.card ≤ u := by
    intro a ha
    obtain ⟨p,q,b,hp,hq,hpy,hpq,hb,he,hu⟩ := (hA a ha).2
    exact ⟨b,p,q,hb.ne',hpy,hpq,hp,hq,he,hu⟩
  let triple : ℕ → ℕ × ℕ × ℕ := fun a =>
    if ha : a ∈ A then
      (Classical.choose (hx a ha), Classical.choose (Classical.choose_spec (hx a ha)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hx a ha))))
    else (0,0,0)
  let b := fun a => (triple a).1
  let p := fun a => (triple a).2.1
  let q := fun a => (triple a).2.2
  have hchoice : ∀ a ∈ A, b a ≠ 0 ∧ y < p a ∧ p a < q a ∧
      Nat.Prime (p a) ∧ Nat.Prime (q a) ∧ a = b a*p a*q a ∧ (b a).primeFactors.card ≤ u := by
    intro a ha
    simpa [b,p,q,triple,dite_eq_left ha] using
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hx a ha)))
  let I := dyadicCells A y b p q
  let tag := dyadicTag y b p q
  let X := dyadicLeft y
  let Y := dyadicRight y
  let E := assignedEdges A tag p q
  have hbase : ∀ a ∈ A, b a ≠ 0 ∧ y ≤ p a ∧ y ≤ q a ∧ b a*p a*q a ≤ n := by
    intro a ha
    obtain ⟨hb,hpy,hpq,_,_,he,_⟩ := hchoice a ha
    refine ⟨hb,hpy.le,(hpy.trans hpq).le,?_⟩
    rw [← he]
    exact (hA a ha).1
  have hbpos : ∀ i ∈ I, i.1 ≠ 0 := fun i hi => (dyadic_cell_bounds b p q hy hbase i hi).1
  have hes := assignedEdges_spec A I tag Prod.fst X Y p q (Nat.log 2 n)
    (fun a ha => dyadic_tag_mem ha y b p q) hbpos
    (fun a ha => by
      obtain ⟨hb,hpy,hpq,hpp,hqp,he,_⟩ := hchoice a ha
      obtain ⟨hp,hq⟩ := dyadic_tag_spec b p q hy hpy.le (hpy.trans hpq).le hpp hqp
      exact ⟨hp,hq,hpq,hpp,hqp,he⟩)
    (fun a ha => by
      obtain ⟨hb,_,_,hp,hq,he,_⟩ := hchoice a ha
      have hapos : 0 < a := by
        rw [he]
        exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hb) hp.pos) hq.pos
      exact (primeFactors_card_le_log hapos).trans (Nat.log_mono_right (hA a ha).1))
  have hc : ∀ i ∈ I, (E i).card ≤ (X i).card * (Y i).card := by
    intro i hi
    rw [← Finset.card_product]
    exact Finset.card_le_card (hes.2.1 i hi)
  have htotal : 0 < ∑ i ∈ I, (E i).card := by
    change 0 < ∑ i ∈ I, (assignedEdges A tag p q i).card
    rw [hes.1]
    exact Finset.card_pos.mpr hne
  obtain ⟨i,hi,hci,hden⟩ := weighted_cell I
    (fun i => (E i).card) (fun i => (X i).card * (Y i).card) hc htotal
  have hEpos : 0 < (E i).card := by
    by_contra! h
    have hz : (E i).card = 0 := by omega
    rw [hz,zero_mul] at hden
    have hp := Nat.mul_pos htotal hci
    omega
  have hslots : (∑ i ∈ I, (X i).card*(Y i).card) ≤
      (Nat.log 2 (4*n))^2*(4*n) :=
    sum_cell_slots I Prod.fst X Y (4*n)
      (fun i hi r hr s hs => dyadic_candidate_bounds b p q hy hbase i hi hr hs)
      (fun i _ j _ hb r hr hr' s hs hs' => dyadic_unique hy i j hb hr hr' hs hs')
  have hparts := dyadic_cell_card_lower b p q hy hbase hcount i hi
  have hbprime : i.1.primeFactors.card ≤ u := by
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hi
    rw [← he]
    exact (hchoice a ha).2.2.2.2.2.2
  refine ⟨i.1,X i,Y i,E i,hbpos i hi,hbprime,hparts.1,hparts.2,Finset.card_pos.mp hEpos,hes.2.1 i hi,?_,?_,?_,?_⟩
  · have H := hden.trans (Nat.mul_le_mul_left ((E i).card) hslots)
    simpa [E,hes.1] using H
  · intro e he
    obtain ⟨hord,hp,hq,hm,_⟩ := hes.2.2 i hi e he
    exact ⟨hord,hp,hq,hm⟩
  · intro p hp
    exact (mem_primeBand_iff.mp hp).1
  · intro q hq
    exact (mem_primeBand_iff.mp hq).1

/-- The assigned edges are contained in the full ordered product graph,
whose number of edges is the sum of right-vertex degrees. -/
theorem ordered_product_edge_card_le (A X Y : Finset ℕ) (E : Finset (ℕ × ℕ)) (b : ℕ)
    (hsub : E ⊆ X ×ˢ Y) (hedge : ∀ e ∈ E, e.1 < e.2 ∧ b*e.1*e.2 ∈ A) :
    E.card ≤ ∑ q ∈ Y, (X.filter (fun p => p < q ∧ b*p*q ∈ A)).card := by
  classical
  have hmap : ∀ e ∈ E, e.2 ∈ Y := fun e he => (Finset.mem_product.mp (hsub he)).2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_le_sum
  intro q hq
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro e he
    obtain ⟨heE,heq⟩ := Finset.mem_filter.mp he
    obtain ⟨hlt,hm⟩ := hedge e heE
    rw [heq] at hlt hm
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hsub heE)).1,hlt,hm⟩
  · intro e he f hf h
    exact Prod.ext h ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)

end Erdos983Intermediate.Finite
