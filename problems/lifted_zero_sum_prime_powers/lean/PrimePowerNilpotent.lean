module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
open scoped BigOperators
namespace PrimeLift
open AddMonoidAlgebra
variable {R : Type*} [CommRing R]

lemma prod_span_nilpotent {r m q : ℕ} (g : Fin r → R) (hq : ∀ j, g j ^ q = 0)
    (a : Fin m → R) (ha : ∀ i, a i ∈ Ideal.span (Set.range g))
    (hm : r*(q-1) < m) (hqpos : 0 < q) :
    (∏ i, a i) = 0 := by
  classical
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (ha i)
  simp_rw [← hc]
  rw [Fintype.prod_sum]
  apply Finset.sum_eq_zero
  intro f _
  obtain ⟨j,hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (by simpa using hm)
  let T := Finset.univ.filter (fun i : Fin m => f i = j)
  have ht : q ≤ T.card := by
    change q-1 < T.card at hj
    omega
  have hp : (∏ i ∈ T, (c i (f i) * g (f i))) = 0 := by
    have hg : (∏ i ∈ T, g (f i)) = g j ^ T.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.prod_mul_distrib,hg,show T.card=q+(T.card-q) by omega,pow_add,hq j,zero_mul,mul_zero]
  rw [← Finset.prod_sdiff (Finset.subset_univ T),hp,mul_zero]

abbrev PPAlg (p q r : ℕ) := AddMonoidAlgebra (ZMod p) (Fin r → ZMod q)

noncomputable def delta {p q r : ℕ} (a : Fin r → ZMod q) : PPAlg p q r := single a 1

lemma delta_zero {p q r : ℕ} : (delta (p:=p) (0 : Fin r → ZMod q)) = 1 := by
  rfl
lemma delta_add {p q r : ℕ} (a b : Fin r → ZMod q) :
    delta (p:=p) (a+b) = delta (p:=p) a * delta (p:=p) b := by
  simp [delta]
lemma delta_nsmul {p q r : ℕ} (a : Fin r → ZMod q) (n : ℕ) :
    delta (p:=p) (n • a) = delta (p:=p) a ^ n := by
  simp [delta]
noncomputable def gen {p q r : ℕ} (j : Fin r) : PPAlg p q r := delta (Pi.single j 1) - 1

lemma gen_pow_zero {p r e : ℕ} [Fact p.Prime] (j : Fin r) :
    (gen (p:=p) (q:=p^e) j)^(p^e) = 0 := by
  let : CharP (PPAlg p (p^e) r) p := ⟨fun n => by
    rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_eq_zero, CharP.cast_eq_zero_iff (ZMod p) p]⟩
  rw [gen, sub_pow_char_pow _ _ e (p:=p), one_pow, ← delta_nsmul]
  have h : (p^e : ℕ) • (Pi.single j 1 : Fin r → ZMod (p^e)) = 0 := by
    ext k
    simp [nsmul_eq_mul]
  rw [h,delta_zero,sub_self]

lemma delta_sub_one_mem {p q r : ℕ} [NeZero q] (a : Fin r → ZMod q) :
    delta (p:=p) a - 1 ∈ Ideal.span (Set.range (gen (p:=p) (q:=q) (r:=r))) := by
  classical
  let I := Ideal.span (Set.range (gen (p:=p) (q:=q) (r:=r)))
  have hadd (x y : Fin r → ZMod q) (hx : delta (p:=p) x - 1 ∈ I)
      (hy : delta (p:=p) y - 1 ∈ I) : delta (p:=p) (x+y)-1 ∈ I := by
    rw [delta_add,show delta (p:=p) x * delta (p:=p) y - 1 =
      delta x * (delta y-1)+(delta x-1) by ring]
    exact I.add_mem (I.mul_mem_left _ hy) hx
  have hmul (j : Fin r) (n : ℕ) : delta (p:=p) (n • Pi.single j (1 : ZMod q))-1 ∈ I := by
    induction n with
    | zero => simp [delta_zero]
    | succ n ih =>
      rw [succ_nsmul]
      apply hadd _ _ ih
      exact Ideal.subset_span ⟨j,rfl⟩
  have hsing (j : Fin r) : delta (p:=p) (Pi.single j (a j))-1 ∈ I := by
    have he : (a j).val • (Pi.single j (1 : ZMod q) : Fin r → ZMod q) = (Pi.single j (a j) : Fin r → ZMod q) := by
      ext k
      by_cases h : k=j
      · subst k; simp [nsmul_eq_mul]
      · simp [h]
    rw [← he]
    exact hmul j (a j).val
  have hs : ∑ j : Fin r, Pi.single j (a j) = a := by
    ext k; simp [Finset.sum_apply,Pi.single_apply]
  have hsum (S : Finset (Fin r)) : delta (p:=p) (∑ j ∈ S, Pi.single j (a j))-1 ∈ I := by
    induction S using Finset.induction_on with
    | empty => simp [delta_zero]
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      exact hadd _ _ (hsing j) ih
  exact hs ▸ hsum Finset.univ

theorem delta_product_zero {p e r m : ℕ} [Fact p.Prime]
    (a : Fin m → Fin r → ZMod (p^e)) (hm : r*(p^e-1)<m) :
    (∏ i, (1 - delta (p:=p) (a i))) = 0 := by
  have hq : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  let : NeZero (p^e) := ⟨hq.ne'⟩
  apply prod_span_nilpotent (q:=p^e) (gen (p:=p) (q:=p^e) (r:=r)) gen_pow_zero _ _ hm hq
  intro i
  have h := (Ideal.span (Set.range (gen (p:=p) (q:=p^e) (r:=r)))).neg_mem (delta_sub_one_mem (p:=p) (a i))
  rwa [neg_sub] at h

end PrimeLift
