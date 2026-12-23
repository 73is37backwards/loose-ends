module

public import problems.zelinsky_cyclotomic.lean.Necessity
public import problems.zelinsky_cyclotomic.lean.FixedTau
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Polynomial
namespace TauSupport
open TauCyclotomic TauConstruction

/-- All base primes are simultaneous quadratic residues, and the residue modulo 16 is fixed. -/
theorem exists_good_prime (B : Finset ℕ) (hB : ∀ b ∈ B, b.Prime) :
    ∃ p : ℕ, p.Prime ∧ p % 16 = 9 ∧ ∀ b ∈ B, IsSquare (b : ZMod p) := by
  classical
  let L := ∏ b ∈ B.erase 2, b
  have hL : Odd L := by
    apply Finset.prod_induction _ _ (fun x y hx hy => hx.mul hy) (by decide : Odd (1:ℕ))
    intro b hb
    exact (hB b (Finset.mem_erase.mp hb).2).odd_of_ne_two (Finset.mem_erase.mp hb).1
  obtain ⟨k, hk⟩ := hL
  have hcop1 : Nat.Coprime (8*L+1) L := by simp [add_comm, Nat.coprime_add_mul_right_left]
  have hcop2 : Nat.Coprime (8*L+1) 16 := by
    rw [show 16 = 2^4 by decide]
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_two_right.mpr (by exact ⟨4*L, by omega⟩))
  have hcop := hcop2.mul_right hcop1
  obtain ⟨p, hpgt, hp, hpres⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 16 (by omega : 16*L ≠ 0) hcop
  have h16 : p ≡ 8*L+1 [MOD 16] := Nat.ModEq.of_dvd (dvd_mul_right 16 L) hpres
  have hp16 : p % 16 = 9 := by change p % 16 = (8*L+1) %16 at h16; omega
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, hp16, ?_⟩
  intro b hb
  by_cases hb2 : b = 2
  · subst b
    simpa using (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inl (by omega))
  let _ : Fact b.Prime := ⟨hB b hb⟩
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=b) (by omega) hb2).mpr
  have hbL : b ∣ L := Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hb2,hb⟩)
  have he : p ≡ 8*L+1 [MOD b] := Nat.ModEq.of_dvd (hbL.trans (dvd_mul_left L 16)) hpres
  have he' : p ≡ 1 [MOD b] := he.trans ((Nat.modEq_iff_dvd' (show 1 ≤ 8*L+1 by omega)).mpr
    (by simpa using (hbL.trans (dvd_mul_left L 8)))).symm
  have he'' : (p : ZMod b) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff p 1 b).mpr he'
  rw [he'']
  exact IsSquare.one

theorem smooth_square {B : Finset ℕ} {u p : ℕ}
    (hu : u ≠ 0) (hsub : u.primeFactors ⊆ B)
    (hB : ∀ b ∈ B, IsSquare (b : ZMod p)) : IsSquare (u : ZMod p) := by
  have he := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.prod_primeFactors_pow_factorization hu)
  simp only [Nat.cast_prod, Nat.cast_pow] at he
  rw [he]
  exact Finset.isSquare_prod _ (fun b hb => (hB b (hsub hb)).pow _)

noncomputable def poly (p t : ℕ) : ℤ[X] := cyclotomic (p*4) ℤ * cyclotomic (p*t) ℤ

theorem value (p t n : ℕ) (ht : t ≠ 4) (hp : 0 < p) :
    ProductValue ({p*4,p*t} : Finset ℕ) id n = (poly p t).eval (n : ℤ) := by
  have hne : p*4 ≠ p*t := fun h => ht (Nat.eq_of_mul_eq_mul_left hp h).symm
  simp [ProductValue, poly, Polynomial.eval_mul, hne]

theorem two_factors {x a b : ℕ} (hx : x ≠ 0) (ha : a.Prime) (hb : b.Prime)
    (hne : a ≠ b) (hax : a ∣ x) (hbx : b ∣ x) : 1 < x.primeFactors.card :=
  Finset.one_lt_card_iff.mpr ⟨a,b,Nat.mem_primeFactors.mpr ⟨ha,hax,hx⟩,
    Nat.mem_primeFactors.mpr ⟨hb,hbx,hx⟩,hne⟩

theorem exclude_smooth {B : Finset ℕ} {p t n : ℕ}
    (hp : p.Prime) (hp16 : p % 16 = 9) (ht : t.Prime) (hpt : p < t)
    (hB : ∀ b ∈ B, IsSquare (b : ZMod p)) (hsub : n.primeFactors ⊆ B)
    (hn : 1 < n) : ¬ (n.divisors.card : ℤ) ∣ (poly p t).eval (n : ℤ) := by
  intro hd
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← value _ _ _ (by omega) hp.pos] at hd
  have hm : ∀ i ∈ ({p*4,p*t} : Finset ℕ), id i ≠ 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [hp.ne_zero, ht.ne_zero]
  have hpm : ∀ i ∈ ({p*4,p*t} : Finset ℕ), p ∣ id i := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  have hmix : ∀ i ∈ ({p*4,p*t} : Finset ℕ), 1 < (id i).primeFactors.card := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact two_factors (mul_ne_zero hp.ne_zero (by decide)) hp Nat.prime_two (by omega)
        (dvd_mul_right p 4) ((by decide : 2 ∣ 4).trans (dvd_mul_left 4 p))
    · exact two_factors (mul_ne_zero hp.ne_zero ht.ne_zero) hp ht hpt.ne (dvd_mul_right p t) (dvd_mul_left t p)
  obtain ⟨u, hu⟩ := product_is_square (by omega) hm hmix hd
  have hpow : ∃ w : ZMod p, (n : ZMod p) = w^4 := by
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu; omega
    have hsub' := hsub
    rw [hu, Nat.primeFactors_pow u (by decide : 2 ≠ 0)] at hsub'
    obtain ⟨w, hw⟩ := (isSquare_iff_exists_sq _).mp (smooth_square hu0 hsub' hB)
    exact ⟨w, by rw [hu,Nat.cast_pow,hw,←pow_mul]⟩
  have hpd := product_common_prime_exception hn hp hpm hm hd
  obtain ⟨i, hi, hr⟩ := product_prime_root hp ((Int.natCast_dvd_natCast.mpr hpd).trans hd)
  have hors : orderOf (n : ZMod p) = 4 ∨ orderOf (n : ZMod p) = t := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · let _ : NeZero ((4 : ℕ) : ZMod p) := ⟨fun h => by
        have hle := Nat.le_of_dvd (by decide : 0<4) ((ZMod.natCast_eq_zero_iff 4 p).mp h); omega⟩
      have hh := (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k:=1) (p:=p) (m:=4)).mp
        (by simpa using hr : (cyclotomic (p^1*4) (ZMod p)).IsRoot (n : ZMod p))
      exact Or.inl hh.eq_orderOf.symm
    · let _ : NeZero (t : ZMod p) := ⟨fun h => hpt.ne ((Nat.prime_dvd_prime_iff_eq hp ht).mp
        ((ZMod.natCast_eq_zero_iff t p).mp h))⟩
      have hh := (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k:=1) (p:=p) (m:=t)).mp
        (by simpa using hr : (cyclotomic (p^1*t) (ZMod p)).IsRoot (n : ZMod p))
      exact Or.inr hh.eq_orderOf.symm
  obtain ⟨a,s,_,_,_,hnz,_⟩ := root_data hp (hm i hi) hr
  obtain ⟨w, hw⟩ := hpow
  have hw0 : w ≠ 0 := by intro he; simp [hw,he] at hnz
  have horder : orderOf (n : ZMod p) ∣ (p-1)/4 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [hw, ← pow_mul, show 4*((p-1)/4)=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hw0
  rcases hors with h | h <;> rw [h] at horder
  · omega
  · have := Nat.le_of_dvd (by omega : 0<(p-1)/4) horder
    omega

end TauSupport

namespace TauSupport
open TauCyclotomic TauConstruction

theorem auxiliary_prime {p t : ℕ} (hp : p.Prime) (hp16 : p%16=9) (ht : t.Prime) (hpt : p<t) :
    ∃ q : ℕ, q.Prime ∧ p*t<q ∧ Nat.gcd (p-1) (q-1)=2 ∧ 2*(p*t)∣q-1 := by
  have hp0 : 0 < p-1 := by omega
  have hpt0 := Nat.mul_pos hp.pos ht.pos
  have hc : (p-1).Coprime (p*t) := by
    apply Nat.Coprime.mul_right <;> apply Nat.Coprime.symm
    · apply hp.coprime_iff_not_dvd.mpr
      intro hd; have := Nat.le_of_dvd hp0 hd; omega
    · apply ht.coprime_iff_not_dvd.mpr
      intro hd; have := Nat.le_of_dvd hp0 hd; omega
  obtain ⟨A,hA,hA'⟩ := Nat.chineseRemainder hc (p-2) 1
  have hcA : A.Coprime ((p-1)*(p*t)) := by
    apply Nat.Coprime.mul_right
    · change A.gcd (p-1) = 1
      rw [hA.gcd_eq]
      have h := (Nat.coprime_self_sub_left (by omega : 1 ≤ p-1)).mpr (Nat.coprime_one_left _)
      exact h
    · change A.gcd (p*t) = 1
      rw [hA'.gcd_eq]
      simp
  obtain ⟨q,hqgt,hq,hqA⟩ := Nat.forall_exists_prime_gt_and_modEq (p*t)
    (mul_ne_zero hp0.ne' hpt0.ne') hcA
  have hqgt' : p<q := (Nat.le_mul_of_pos_right p ht.pos).trans_lt hqgt
  have hqm : q ≡ p-2 [MOD p-1] := ((Nat.ModEq.of_dvd (dvd_mul_right _ _) hqA).trans hA)
  have hqn : q ≡ 1 [MOD p*t] := ((Nat.ModEq.of_dvd (dvd_mul_left _ _) hqA).trans hA')
  have hdiv := (Nat.modEq_iff_dvd' hq.one_le).mp hqn.symm
  have hd2 : 2∣q-1 := by obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega); omega
  have hcop : (2:ℕ).Coprime (p*t) := by
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
    · exact Nat.coprime_two_left.mpr (ht.odd_of_ne_two (by omega))
  refine ⟨q,hq,hqgt,?_,hcop.mul_dvd_of_dvd_of_dvd hd2 hdiv⟩
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd (by omega) hd2)
  have hplus : p-1∣q+1 := Nat.modEq_zero_iff_dvd.mp (by
    have hu := hqm.add_right 1
    rw [show p-2+1=p-1 by omega] at hu
    exact hu.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hh := Nat.dvd_sub ((Nat.gcd_dvd_left (p-1) (q-1)).trans hplus)
    (Nat.gcd_dvd_right (p-1) (q-1))
  rwa [show q+1-(q-1)=2 by omega] at hh

theorem prim_square {p h : ℕ} (hp : p.Prime) (hd : 2*h ∣ p-1) :
    ∃ u : (ZMod p)ˣ, IsPrimitiveRoot ((u : ZMod p)^2) h := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α:=(ZMod p)ˣ)).mp inferInstance
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hg' : IsPrimitiveRoot g (p-1) := hg ▸ IsPrimitiveRoot.orderOf g
  obtain ⟨k,hk⟩ := hd
  have hk' : p-1 = k*(2*h) := by rw [hk, mul_comm]
  have hprim := hg'.pow (by have := hp.one_lt; omega) hk'
  have h0 : 0<2*h := by by_contra! hno; have := hp.one_lt; simp [Nat.eq_zero_of_le_zero hno] at hk; omega
  have hprim' := hprim.pow h0 (rfl : 2*h=2*h)
  exact ⟨g^k, by simpa using IsPrimitiveRoot.coe_units_iff.mpr hprim'⟩

theorem many (p t : ℕ) (hp : p.Prime) (hp16 : p%16=9) (ht : t.Prime) (hpt : p<t) :
    {n : ℕ | 0<n ∧ (n.divisors.card : ℤ) ∣ (poly p t).eval (n : ℤ)}.Infinite := by
  classical
  obtain ⟨q,hq,hqgt,hgcd,hdiv⟩ := auxiliary_prime hp hp16 ht hpt
  have hpq : p < q := (Nat.le_mul_of_pos_right p ht.pos).trans_lt hqgt
  let S : Finset ℕ := {p,q}
  have hgd : S.gcd (fun x => x-1) = 2 := by
    simp [S,Finset.gcd_insert,Finset.gcd_singleton]
    exact hgcd
  have hsp : ∀ l ∈ S, l.Prime := by
    intro l hl; simp [S] at hl; rcases hl with rfl | rfl <;> assumption
  have localRoot : ∀ l ∈ S, ∃ u : (ZMod l)ˣ, (poly p t).eval₂ (Int.castRingHom (ZMod l)) ((u : ZMod l)^2) = 0 := by
    intro l hl
    simp [S] at hl
    rcases hl with rfl | rfl
    · let _ : Fact l.Prime := ⟨hp⟩
      obtain ⟨u,hu⟩ := prim_square hp (show 2*4∣l-1 by omega)
      let _ : NeZero ((4:ℕ) : ZMod l) := ⟨fun h => by
        have := Nat.le_of_dvd (by decide : 0<4) ((ZMod.natCast_eq_zero_iff 4 l).mp h); omega⟩
      have hh := (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k:=1) (p:=l)).mpr hu
      refine ⟨u,?_⟩
      rw [poly,Polynomial.eval₂_mul]
      simp only [Polynomial.eval₂_eq_eval_map,Polynomial.map_cyclotomic_int]
      apply mul_eq_zero_of_left
      simpa [Polynomial.IsRoot.def] using hh
    · let _ : Fact l.Prime := ⟨hq⟩
      obtain ⟨u,hu⟩ := prim_square hq hdiv
      let _ : NeZero ((p*t : ℕ) : ZMod l) := ⟨fun h => by
        have := Nat.le_of_dvd (Nat.mul_pos hp.pos ht.pos) ((ZMod.natCast_eq_zero_iff (p*t) l).mp h); omega⟩
      have hh := Polynomial.isRoot_cyclotomic_iff.mpr hu
      refine ⟨u,?_⟩
      rw [poly,Polynomial.eval₂_mul]
      simp only [Polynomial.eval₂_eq_eval_map,Polynomial.map_cyclotomic_int]
      apply mul_eq_zero_of_right
      exact hh
  let u (l : ℕ) : (ZMod l)ˣ := if hl : l ∈ S then (localRoot l hl).choose else 1
  have hinf := infinite_fixed_tau (poly p t) S ⟨p, by simp [S]⟩ hsp u (fun l hl => by
    rw [hgd]; simpa [u,hl] using (localRoot l hl).choose_spec)
  apply Set.Infinite.mono _ hinf
  intro x hx
  exact ⟨hx.1,hx.2.2⟩

theorem poly_unit (p t : ℕ) (hp : p.Prime) (hp16 : p%16=9) (ht : t.Prime) (hpt : p<t) :
    (poly p t).eval 0 = 1 ∧ (poly p t).eval 1 = 1 := by
  have hm4 : 1<p*4 := by omega
  have hmt : 1<p*t := by have := hp.one_lt; have := ht.one_lt; nlinarith
  have mixed {m a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) (hax : a ∣ m) (hbx : b ∣ m) :
      ∀ {r : ℕ}, r.Prime → ∀ k : ℕ, r^k ≠ m := by
    intro r hr k he
    rw [← he] at hax hbx
    exact hne ((Nat.prime_eq_prime_of_dvd_pow ha hr hax).trans (Nat.prime_eq_prime_of_dvd_pow hb hr hbx).symm)
  constructor
  · simp [poly,Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.cyclotomic_coeff_zero ℤ hm4,Polynomial.cyclotomic_coeff_zero ℤ hmt]
  · have h4 := @mixed (p*4) p 2 hp Nat.prime_two (by omega) (dvd_mul_right p 4)
      ((by decide : 2∣4).trans (dvd_mul_left 4 p))
    have ht' := @mixed (p*t) p t hp ht hpt.ne (dvd_mul_right p t) (dvd_mul_left t p)
    simp [poly,Polynomial.eval_mul,Polynomial.eval_one_cyclotomic_not_prime_pow h4,
      Polynomial.eval_one_cyclotomic_not_prime_pow ht']

/-- No prescribed finite prime support suffices to find a nontrivial relative tau-number. -/
theorem no_fixed_support (B : Finset ℕ) (hB : ∀ b ∈ B, b.Prime) :
    ∃ Q : ℤ[X], Q.eval 0 = 1 ∧ Q.eval 1 = 1 ∧
      {n : ℕ | 0<n ∧ (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ)}.Infinite ∧
      ∀ n : ℕ, 1 < n → n.primeFactors ⊆ B → ¬ (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ) := by
  obtain ⟨p,hp,hp16,hres⟩ := exists_good_prime B hB
  obtain ⟨t,htgt,ht⟩ := Nat.exists_infinite_primes (p+1)
  have hpt : p<t := by omega
  exact ⟨poly p t,(poly_unit p t hp hp16 ht hpt).1,(poly_unit p t hp hp16 ht hpt).2,
    many p t hp hp16 ht hpt,fun _ hn hsub => exclude_smooth hp hp16 ht hpt hres hsub hn⟩

end TauSupport
