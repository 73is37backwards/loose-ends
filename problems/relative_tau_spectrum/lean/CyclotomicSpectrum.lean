module

public import problems.zelinsky_cyclotomic.lean.Necessity
public import problems.zelinsky_cyclotomic.lean.Sufficiency
public import problems.relative_tau_spectrum.lean.FixedTauCriterion
public import Mathlib.NumberTheory.Multiplicity

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Polynomial
namespace TauSpectrum

theorem cyclo_mod_prime_iff {q m n : ℕ} (hq : q.Prime) :
    (q : ℤ) ∣ (cyclotomic m ℤ).eval (n : ℤ) ↔
      (cyclotomic m (ZMod q)).IsRoot (n : ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he := Polynomial.eval₂_at_apply (p := cyclotomic m ℤ) (Int.castRingHom (ZMod q)) (n : ℤ)
  change (Int.castRingHom (ZMod q)) ((cyclotomic m ℤ).eval (n : ℤ)) = 0 ↔ _
  rw [← he, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic_int]
  simp [Polynomial.IsRoot.def]

theorem cyclo_dvd_geometric_quotient {q r a n : ℕ}
    (hq : q.Prime) (hr : 0 < r) (hn : 1 < n) :
    (cyclotomic (r*q^(a+1)) ℤ).eval (n : ℤ) ∣
      ∑ i ∈ Finset.range q, ((n : ℤ)^(r*q^a))^i := by
  let d := r*q^a
  have hd : 0<d := Nat.mul_pos hr (pow_pos hq.pos _)
  have he : r*q^(a+1)=d*q := by rw [pow_succ,←mul_assoc]
  have hdiv : d ∈ (r*q^(a+1)).properDivisors := by
    rw [Nat.mem_properDivisors,he]
    exact ⟨dvd_mul_right _ _, by nlinarith [hq.two_le]⟩
  obtain ⟨F,hF⟩ := Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hdiv
  have heval := congrArg (Polynomial.eval (n : ℤ)) hF
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one] at heval
  have hx : (n : ℤ)^d - 1 ≠ 0 := by
    have hh : (1:ℤ) < (n : ℤ)^d := one_lt_pow₀ (by exact_mod_cast hn) hd.ne'
    omega
  refine ⟨F.eval (n : ℤ),?_⟩
  apply mul_left_cancel₀ hx
  change ((n : ℤ)^d - 1) * (∑ i ∈ Finset.range q, ((n : ℤ)^d)^i) = _
  rw [mul_comm _ (∑ i ∈ Finset.range q, ((n : ℤ)^d)^i), geom_sum_mul, ← pow_mul, ← he]
  rw [heval, mul_assoc]

theorem odd_ramified_valuation_one {q r a n : ℕ} (hq : q.Prime) (hqo : Odd q)
    (hr : 0 < r) (hqr : ¬ q ∣ r) (hn : 1 < n)
    (hord : IsPrimitiveRoot (n : ZMod q) r) :
    (q : ℤ) ∣ (cyclotomic (r*q^(a+1)) ℤ).eval (n : ℤ) ∧
      ¬ (q : ℤ)^2 ∣ (cyclotomic (r*q^(a+1)) ℤ).eval (n : ℤ) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : NeZero (r : ZMod q) := ⟨fun h => hqr ((ZMod.natCast_eq_zero_iff r q).mp h)⟩
  have hroot := (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k:=a+1) (p:=q)).mpr hord
  constructor
  · exact (cyclo_mod_prime_iff hq).mpr (by simpa [mul_comm] using hroot)
  · intro h
    let x := (n : ℤ)^(r*q^a)
    have hxe : (x : ZMod q) = 1 := by
      simp only [x,Int.cast_pow,Int.cast_natCast,pow_mul,hord.pow_eq_one,one_pow]
    have hxy : (q : ℤ) ∣ x - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,hxe,sub_self]
    have hx : ¬ (q : ℤ) ∣ x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,hxe]
      exact one_ne_zero
    have hmult := emultiplicity_geom_sum₂_eq_one (R:=ℤ) (Nat.prime_iff_prime_int.mp hq) hqo hxy hx
    simp only [one_pow,mul_one] at hmult
    have hbad : (q : ℤ)^2 ∣ ∑ i ∈ Finset.range q, x^i :=
      h.trans (cyclo_dvd_geometric_quotient hq hr hn)
    have he := emultiplicity_eq_coe.mp (show emultiplicity (q : ℤ) (∑ i ∈ Finset.range q, x^i) = (1:ℕ) by exact hmult)
    exact he.2 (by simpa using hbad)

end TauSpectrum

namespace TauSpectrum

theorem two_ramified_valuation_one {a n : ℕ} (hn : Odd n) :
    (2:ℤ) ∣ (cyclotomic (2^(a+2)) ℤ).eval (n : ℤ) ∧
      ¬ (2:ℤ)^2 ∣ (cyclotomic (2^(a+2)) ℤ).eval (n : ℤ) := by
  rw [show a+2=(a+1)+1 by omega, Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  norm_num [Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_pow]
  rw [pow_succ',pow_mul]
  have hmod : (n : ZMod 4)^2 = 1 := by
    obtain ⟨k,hk⟩ := hn
    rw [hk]
    push_cast
    ring_nf
    have hz : (4 : ZMod 4) = 0 := by decide
    rw [hz,mul_zero,mul_zero,add_zero,add_zero]
  have he : (((n : ℤ)^2)^ (2^a) + 1 : ℤ) % 4 = 2 := by
    have hh : ((((n : ℤ)^2)^ (2^a) + 1 : ℤ) : ZMod 4) = (2:ℤ) := by
      push_cast
      rw [hmod]
      norm_num
    have h := (ZMod.intCast_eq_intCast_iff (((n : ℤ)^2)^ (2^a) + 1) 2 4).mp hh
    exact h
  constructor <;> omega

end TauSpectrum

namespace TauSpectrum

theorem primitive_unramified_full_lift {q D r b k : ℕ} (hq : q.Prime)
    (hqo : Odd q) (hr : 0 < r) (hqr : ¬q ∣ r)
    (hroot : IsPrimitiveRoot ((b : ZMod q)^D) r) :
    (q : ℤ)^k ∣ (cyclotomic r ℤ).eval (((b^q^k)^D : ℕ) : ℤ) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let n := (b^q^k)^D
  have hbq : (b : ZMod q)^q^k = b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_mul,ih]
      exact ZMod.pow_card _
  have hnq : (n : ZMod q)=(b : ZMod q)^D := by simp [n,hbq]
  have hnr : IsPrimitiveRoot (n : ZMod q) r := hnq ▸ hroot
  let _ : NeZero (r : ZMod q) := ⟨fun h => hqr ((ZMod.natCast_eq_zero_iff r q).mp h)⟩
  let x := (b : ℤ) ^ (D*r)
  have hxq : (x : ZMod q)=1 := by simp [x,pow_mul,hroot.pow_eq_one]
  have hxy : (q : ℤ) ∣ x-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,hxq,sub_self]
  have hx : ¬(q : ℤ)∣x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,hxq]
    exact one_ne_zero
  have hmem := emultiplicity_pow_prime_pow_sub_pow_prime_pow (R:=ℤ)
    (Nat.prime_iff_prime_int.mp hq) hqo hxy hx k
  simp only [one_pow] at hmem
  have hdiv : (q : ℤ)^k ∣ (n : ℤ)^r - 1 := by
    apply pow_dvd_of_le_emultiplicity
    have he : (n : ℤ)^r = x^q^k := by
      simp only [n,Nat.cast_pow,x,←pow_mul]
      congr 1
      ac_rfl
    rw [he,hmem]
    exact le_add_of_nonneg_left bot_le
  have hp := congrArg (Polynomial.eval (n : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hr ℤ)
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one] at hp
  have hprod : emultiplicity (q : ℤ) ((n : ℤ)^r-1) =
      emultiplicity (q : ℤ) ((cyclotomic r ℤ).eval (n : ℤ)) := by
    rw [← hp, Finset.emultiplicity_prod (Nat.prime_iff_prime_int.mp hq),
      ← Finset.sum_erase_add _ _ (Nat.mem_divisors_self r hr.ne')]
    have hz : ∑ i ∈ r.divisors.erase r, emultiplicity (q : ℤ) ((cyclotomic i ℤ).eval (n : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hir := (Nat.mem_divisors.mp (Finset.mem_erase.mp hi).2).1
      have hne := (Finset.mem_erase.mp hi).1
      have hip : ¬ q∣i := fun hd => hqr (hd.trans hir)
      let _ : NeZero (i : ZMod q) := ⟨fun h => hip ((ZMod.natCast_eq_zero_iff i q).mp h)⟩
      apply emultiplicity_eq_zero.mpr
      intro hd
      have hi' := Polynomial.isRoot_cyclotomic_iff.mp ((cyclo_mod_prime_iff hq).mp hd)
      exact hne (hi'.eq_orderOf.trans hnr.eq_orderOf.symm)
    rw [hz,zero_add]
  exact pow_dvd_of_le_emultiplicity (hprod ▸ le_emultiplicity_of_pow_dvd hdiv)

end TauSpectrum

namespace TauSpectrum

theorem odd_product_valuation {ι : Type*} (I : Finset ι) (m : ι → ℕ)
    {q r n : ℕ} (hq : q.Prime) (hqo : Odd q)
    (hr : 0<r) (hqr : ¬q∣r) (hn : 1<n)
    (hm : ∀ i ∈ I, 0<m i) (hneq : ∀ i ∈ I, m i ≠ r)
    (hroot : IsPrimitiveRoot (n : ZMod q) r) :
    emultiplicity (q : ℤ) (∏ i ∈ I, (cyclotomic (m i) ℤ).eval (n : ℤ)) =
      ((@Finset.filter _ (fun i => ∃ a : ℕ, m i = r*q^(a+1)) (Classical.decPred _) I).card : ℕ) := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  rw [Finset.emultiplicity_prod (Nat.prime_iff_prime_int.mp hq)]
  have he (i) (hi : i ∈ I) : emultiplicity (q : ℤ) ((cyclotomic (m i) ℤ).eval (n : ℤ)) =
      if ∃ a : ℕ, m i = r*q^(a+1) then 1 else 0 := by
    split_ifs with h
    · obtain ⟨a,ha⟩ := h
      rw [ha]
      obtain ⟨hd,hnd⟩ := odd_ramified_valuation_one hq hqo hr hqr hn hroot (a:=a)
      exact emultiplicity_eq_coe.mpr ⟨by simpa using hd,hnd⟩
    · apply emultiplicity_eq_zero.mpr
      intro hd
      obtain ⟨a,s,hs,_,_,_,hord⟩ :=
        TauCyclotomic.root_data hq (hm i hi).ne' ((cyclo_mod_prime_iff hq).mp hd)
      have hsr : s = r := hord.symm.trans hroot.eq_orderOf.symm
      rw [hsr] at hs
      rcases a with _|a
      · exact hneq i hi (by simpa using hs)
      · exact h ⟨a, by simpa [mul_comm] using hs⟩
  rw [Finset.sum_congr rfl he]
  rw [← Finset.sum_filter]
  simp

end TauSpectrum

namespace TauSpectrum

theorem primitive_D_power {q D r : ℕ} (hq : q.Prime) (hd : D*r ∣ q-1) :
    ∃ b : ℕ, 1<b ∧ ¬q∣b ∧ IsPrimitiveRoot ((b : ZMod q)^D) r := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hqgt := hq.one_lt
  obtain ⟨v,hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α:=(ZMod q)ˣ)).mp inferInstance
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hv
  obtain ⟨c,hc⟩ := hd
  let w : (ZMod q)ˣ := v^c
  have hw : IsPrimitiveRoot ((w : ZMod q)^D) r := by
    have hprim : IsPrimitiveRoot (v : ZMod q) (q-1) :=
      IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hv)
    rw [show (w : ZMod q)=(v : ZMod q)^c by simp [w],←pow_mul]
    apply IsPrimitiveRoot.pow (Nat.sub_pos_of_lt hq.one_lt) hprim
    rw [hc]
    ring
  let b := (w : ZMod q).val + q
  have hb : (b : ZMod q) = w := by simp [b]
  refine ⟨b,by dsimp [b]; omega,?_,by rw [hb]; exact hw⟩
  intro h
  exact w.ne_zero (hb.symm.trans ((ZMod.natCast_eq_zero_iff b q).mpr h))

/-- The arithmetic criterion for one odd prime power; repeated indices have separate labels. -/
theorem odd_local_criterion {ι : Type*} (I : Finset ι) (m : ι → ℕ)
    {q D k : ℕ} (hq : q.Prime) (hqo : Odd q)
    (hD : 0<D) (hdiv : D∣q-1) (hm : ∀ i ∈ I, 0<m i) :
    (∃ b : ℕ, 1<b ∧ ¬q∣b ∧ (q : ℤ)^k ∣ ∏ i ∈ I, (cyclotomic (m i) ℤ).eval ((b^D : ℕ) : ℤ)) ↔
      ∃ r : ℕ, 0<r ∧ D*r∣q-1 ∧
        ((∃ i ∈ I, m i=r) ∨ k ≤ (@Finset.filter _ (fun i => ∃ a : ℕ, m i = r*q^(a+1)) (Classical.decPred _) I).card) := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  have hqgt := hq.one_lt
  constructor
  · rintro ⟨b,hb,hbq,hd⟩
    let n := b^D
    let r := orderOf (n : ZMod q)
    have hbn : (b : ZMod q)≠0 := fun h => hbq ((ZMod.natCast_eq_zero_iff b q).mp h)
    have hr : r∣(q-1)/D := by
      apply orderOf_dvd_iff_pow_eq_one.mpr
      simp only [n,Nat.cast_pow,←pow_mul,Nat.mul_div_cancel' hdiv]
      exact ZMod.pow_card_sub_one_eq_one hbn
    have hpos : 0<(q-1)/D := Nat.div_pos (Nat.le_of_dvd (by omega : 0<q-1) hdiv) hD
    have hrpos := Nat.pos_of_dvd_of_pos hr hpos
    have hdr : D*r∣q-1 := by
      have hh := Nat.mul_dvd_mul_left D hr
      rwa [Nat.mul_div_cancel' hdiv] at hh
    have hqr : ¬q∣r := by
      intro hdv
      have h := hdv.trans (hr.trans (Nat.div_dvd_of_dvd hdiv))
      have hh := Nat.le_of_dvd (by omega : 0<q-1) h
      omega
    have hroot : IsPrimitiveRoot (n : ZMod q) r := IsPrimitiveRoot.orderOf _
    refine ⟨r,hrpos,hdr,?_⟩
    by_cases h : ∃ i ∈ I, m i=r
    · exact Or.inl h
    · right
      have hval := odd_product_valuation I m hq hqo hrpos hqr (one_lt_pow₀ hb hD.ne') hm
        (fun i hi heq => h ⟨i,hi,heq⟩) hroot
      have hle := le_emultiplicity_of_pow_dvd hd
      change (k : ℕ∞) ≤ emultiplicity (q : ℤ) (∏ i ∈ I, (cyclotomic (m i) ℤ).eval (n : ℤ)) at hle
      rw [hval] at hle
      exact_mod_cast hle
  · rintro ⟨r,hr,hdr,h⟩
    obtain ⟨b,hb,hbq,hbroot⟩ := primitive_D_power hq hdr
    have hqr : ¬q∣r := fun hv => by
      have hh := Nat.le_of_dvd (by omega : 0<q-1) (hv.trans ((dvd_mul_left r D).trans hdr))
      omega
    by_cases he : ∃ i ∈ I, m i=r
    · obtain ⟨i,hi,hrm⟩ := he
      refine ⟨b^q^k,one_lt_pow₀ hb (pow_ne_zero _ hq.ne_zero),fun hh => hbq (hq.dvd_of_dvd_pow hh),?_⟩
      have hl := primitive_unramified_full_lift hq hqo hr hqr hbroot (k:=k)
      rw [← hrm] at hl
      exact hl.trans (Finset.dvd_prod_of_mem _ hi)
    · refine ⟨b,hb,hbq,?_⟩
      have hcount := h.resolve_left he
      have hroot : IsPrimitiveRoot ((b^D : ℕ) : ZMod q) r := by simpa using hbroot
      have hval := odd_product_valuation I m hq hqo hr hqr (one_lt_pow₀ hb hD.ne') hm
        (fun i hi hm => he ⟨i,hi,hm⟩) hroot
      apply pow_dvd_of_le_emultiplicity
      rw [hval]
      exact_mod_cast hcount

end TauSpectrum

namespace TauSpectrum

theorem two_product_valuation {ι : Type*} (I : Finset ι) (m : ι → ℕ)
    {n : ℕ} (hn : Odd n) (hm : ∀ i ∈ I, 0<m i)
    (hneq : ∀ i ∈ I, m i ≠ 1 ∧ m i ≠ 2) :
    emultiplicity (2 : ℤ) (∏ i ∈ I, (cyclotomic (m i) ℤ).eval (n : ℤ)) =
      ((@Finset.filter _ (fun i => ∃ a : ℕ, m i = 2^(a+2)) (Classical.decPred _) I).card : ℕ) := by
  classical
  rw [Finset.emultiplicity_prod Int.prime_two]
  have hnr : (n : ZMod 2)=1 := by
    obtain ⟨z,hz⟩ := hn
    rw [hz,Nat.cast_add,Nat.cast_mul]
    have hz2 : (2 : ZMod 2) = 0 := by decide
    rw [Nat.cast_ofNat,hz2,zero_mul,zero_add,Nat.cast_one]
  have he (i) (hi : i ∈ I) : emultiplicity (2 : ℤ) ((cyclotomic (m i) ℤ).eval (n : ℤ)) =
      if ∃ a : ℕ, m i = 2^(a+2) then 1 else 0 := by
    split_ifs with h
    · obtain ⟨a,ha⟩ := h
      rw [ha]
      obtain ⟨hd,hnd⟩ := two_ramified_valuation_one hn (a:=a)
      exact emultiplicity_eq_coe.mpr ⟨by simpa using hd,hnd⟩
    · apply emultiplicity_eq_zero.mpr
      intro hd
      obtain ⟨a,s,hs,_,_,_,hord⟩ :=
        TauCyclotomic.root_data Nat.prime_two (hm i hi).ne' ((cyclo_mod_prime_iff Nat.prime_two).mp hd)
      have hsr : s = 1 := by simpa [hnr] using hord.symm
      rw [hsr,mul_one] at hs
      rcases a with _|_|a
      · exact (hneq i hi).1 (by simpa using hs)
      · exact (hneq i hi).2 (by simpa using hs)
      · exact h ⟨a,hs⟩
  rw [Finset.sum_congr rfl he,← Finset.sum_filter]
  simp

/-- Exact power-of-two criterion. Here D=1. -/
theorem two_local_criterion {ι : Type*} (I : Finset ι) (m : ι → ℕ)
    {k : ℕ} (hm : ∀ i ∈ I, 0<m i) :
    (∃ n : ℕ, 1<n ∧ Odd n ∧ (2 : ℤ)^k ∣ ∏ i ∈ I, (cyclotomic (m i) ℤ).eval (n : ℤ)) ↔
      (∃ i ∈ I, m i=1 ∨ m i=2) ∨ k ≤ (@Finset.filter _ (fun i => ∃ a : ℕ, m i = 2^(a+2)) (Classical.decPred _) I).card := by
  classical
  constructor
  · rintro ⟨n,_,hn,hd⟩
    by_cases h : ∃ i ∈ I, m i=1 ∨ m i=2
    · exact Or.inl h
    · right
      have hval := two_product_valuation I m hn hm (fun i hi =>
        ⟨fun h1 => h ⟨i,hi,Or.inl h1⟩,fun h2 => h ⟨i,hi,Or.inr h2⟩⟩)
      have hh := le_emultiplicity_of_pow_dvd hd
      rw [hval] at hh
      exact_mod_cast hh
  · intro h
    by_cases he : ∃ i ∈ I, m i=1 ∨ m i=2
    · obtain ⟨i,hi,hmi⟩ := he
      rcases hmi with h1|h2
      · let n := 2^(k+1)+1
        have hn : 1<n := by have := pow_pos (by decide : 0<2) (k+1); dsimp [n]; omega
        have hno : Odd n := by refine ⟨2^k,?_⟩; change 2^(k+1)+1 = 2*2^k+1; rw [pow_succ']
        refine ⟨n,hn,hno,?_⟩
        apply dvd_trans _ (Finset.dvd_prod_of_mem _ hi)
        rw [h1,Polynomial.cyclotomic_one,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_one]
        simp only [n,Nat.cast_succ,Nat.cast_pow,add_sub_cancel_right]
        exact pow_dvd_pow _ (by omega)
      · let n := 2^(k+2)-1
        have hp : 4≤2^(k+2) := by
          rw [pow_add]; have := pow_pos (by decide : 0<2) k; norm_num; omega
        have hn : 1<n := by dsimp [n]; omega
        have hno : Odd n := by
          refine ⟨2^(k+1)-1,?_⟩
          have hp' := pow_pos (by decide : 0<2) (k+1)
          have hh : 2^(k+2)=2*2^(k+1) := by rw [pow_succ']
          omega
        refine ⟨n,hn,hno,?_⟩
        apply dvd_trans _ (Finset.dvd_prod_of_mem _ hi)
        rw [h2,Polynomial.cyclotomic_two,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
        simp only [n,Nat.cast_sub (by omega : 1≤2^(k+2)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel]
        exact pow_dvd_pow _ (by omega)
    · refine ⟨3,by decide,by decide,?_⟩
      have hcount := h.resolve_left he
      have hval := two_product_valuation I m (by decide : Odd (3:ℕ)) hm (fun i hi =>
        ⟨fun h1 => he ⟨i,hi,Or.inl h1⟩,fun h2 => he ⟨i,hi,Or.inr h2⟩⟩)
      apply pow_dvd_of_le_emultiplicity
      rw [hval]
      exact_mod_cast hcount

end TauSpectrum

namespace TauSpectrum
open TauConstruction

/-- The arithmetic prime-power test, with repeats indexed by distinct members of I. -/
def LocalRule {ι : Type*} (I : Finset ι) (m : ι → ℕ) (t q : ℕ) : Prop :=
  if q=2 then
    (∃ i ∈ I, m i=1 ∨ m i=2) ∨
      t.factorization q ≤ (@Finset.filter _ (fun i => ∃ a : ℕ, m i=2^(a+2)) (Classical.decPred _) I).card
  else
    ∃ r : ℕ, 0<r ∧ (t.primeFactors.gcd (fun j => j-1))*r∣q-1 ∧
      ((∃ i ∈ I, m i=r) ∨
        t.factorization q ≤ (@Finset.filter _ (fun i => ∃ a : ℕ, m i=r*q^(a+1)) (Classical.decPred _) I).card)

theorem cyclo_product_unit_zero {ι : Type*} (I : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ I, 0<m i) :
    IsUnit ((productQ I m).eval 0) := by
  classical
  rw [productQ,Polynomial.eval_prod]
  apply Finset.prod_induction _ _ (fun x y hx hy => hx.mul hy) isUnit_one
  intro i hi
  by_cases h : m i=1
  · simp [h]
  · have hh := Polynomial.cyclotomic_coeff_zero ℤ (show 1<m i by have := hm i hi; omega)
    rw [← Polynomial.coeff_zero_eq_eval_zero,hh]
    exact isUnit_one

theorem fixed_local_criterion {ι : Type*} (I : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ I, 0<m i) {t : ℕ} (_ht : 1<t) {q : ℕ} (hqmem : q∈t.primeFactors) :
    LocalRule I m t q ↔
      ∃ b : ℕ, 1<b ∧ ¬q∣b ∧
        (q:ℤ)^t.factorization q ∣ (productQ I m).eval (((b^t.primeFactors.gcd (fun j => j-1)):ℕ):ℤ) := by
  classical
  have hq := Nat.prime_of_mem_primeFactors hqmem
  let D := t.primeFactors.gcd (fun j => j-1)
  have hdiv : D∣q-1 := Finset.gcd_dvd hqmem
  have hD : 0<D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_dvd_iff] at hdiv
    have := hq.one_lt
    omega
  by_cases he : q=2
  · subst q
    have hD1 : D=1 := Nat.dvd_one.mp (by simpa using hdiv)
    have h := two_local_criterion I m hm (k:=t.factorization 2)
    rw [LocalRule,ite_eq_left rfl]
    have h' := h.symm
    change _ ↔ ∃ b : ℕ, 1<b ∧ ¬2∣b ∧ (2:ℤ)^t.factorization 2 ∣ (productQ I m).eval ((b^D:ℕ):ℤ)
    simpa [hD1,productQ,Polynomial.eval_prod,Nat.odd_iff] using h'
  · rw [LocalRule,ite_eq_right he]
    exact (by simpa [productQ,Polynomial.eval_prod] using (odd_local_criterion I m hq (hq.odd_of_ne_two he) hD hdiv hm (k:=t.factorization q)).symm)

theorem exact_cyclotomic_spectrum {ι : Type*} (I : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ I, 0<m i) {t : ℕ} (ht : 1<t) :
    (∃ n : ℕ, 0<n ∧ n.divisors.card=t ∧ (t:ℤ) ∣ (productQ I m).eval (n:ℤ)) ↔
      ∀ q ∈ t.primeFactors, LocalRule I m t q := by
  classical
  let Q := productQ I m
  let S := t.primeFactors
  let D := S.gcd (fun j => j-1)
  let M := fun q : ℕ => q^t.factorization q
  have h0 := cyclo_product_unit_zero I m hm
  constructor
  · rintro ⟨n,hn,htau,hd⟩
    obtain ⟨b,hb⟩ := TauCyclotomic.exists_power_of_tau_prime_congruence n D hn.ne'
      (fun q hp hq => Finset.gcd_dvd (Nat.mem_primeFactors.mpr ⟨hp, htau ▸ hq, by omega⟩))
    have hbgt : 1<b := by
      by_contra! h
      interval_cases b
      · rw [hb] at hn htau
        by_cases h0 : D=0
        · simp [h0] at htau; omega
        · simp [zero_pow h0] at hn
      · simp [hb] at htau
        omega
    have hcop := poly_coprime Q h0 hd
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    apply (fixed_local_criterion I m hm ht hq).mpr
    refine ⟨b,hbgt,?_,?_⟩
    · intro h
      have hh := (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hp,?_,hqd⟩) hcop
      · exact hh
      · rw [hb]
        have hD : D≠0 := by
          intro h
          simp [h,hb] at htau
          omega
        exact h.trans (dvd_pow_self _ hD)
    · rw [← hb]
      exact (by exact_mod_cast Nat.ordProj_dvd t q : (q:ℤ)^t.factorization q ∣ (t:ℤ)).trans hd
  · intro h
    have H (q) (hq : q∈S) := (fixed_local_criterion I m hm ht hq).mp (h q hq)
    let a (q : ℕ) := if hq : q∈S then (H q hq).choose else 1
    have ha (q) (hq : q∈S) : ¬q∣a q ∧ (M q:ℤ) ∣ Q.eval ((a q ^ D:ℕ):ℤ) := by
      have hh := (H q hq).choose_spec
      simp only [a,dite_eq_left hq]
      exact ⟨hh.2.1,by exact_mod_cast hh.2.2⟩
    have hp (q) (hq : q∈S) := Nat.prime_of_mem_primeFactors hq
    have hM : ∀ q∈S, M q ≠ 0 := fun q hq => pow_ne_zero _ (hp q hq).ne_zero
    have hpair : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime M) := by
      intro p hp' q hq' hpq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp p hp') (hp q hq')).mpr hpq)
    obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset a M S hM hpair
    have hqM (q) (hq : q∈S) : q∣M q :=
      dvd_pow_self q ((hp q hq).factorization_pos_of_dvd (by omega : t≠0) (Nat.dvd_of_mem_primeFactors hq)).ne'
    have hcop : b.Coprime t := by
      by_contra H
      obtain ⟨q,hq,hqb,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
      have hqs : q∈S := Nat.mem_primeFactors.mpr ⟨hq,hqt,by omega⟩
      have hh := Nat.ModEq.of_dvd (hqM q hqs) (hb q hqs)
      exact (ha q hqs).1 (Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqb)))
    have hdq (q) (hq : q∈S) : (M q:ℤ) ∣ Q.eval ((b^D:ℕ):ℤ) := by
      have hpow := (hb q hq).pow D
      have hpow' : (M q:ℤ) ∣ (b^D:ℕ) - (a q ^D:ℕ) := by
        exact Nat.ModEq.dvd hpow.symm
      have hdiff := hpow'.trans (Q.sub_dvd_eval_sub (((b^D:ℕ):ℤ)) (((a q ^D:ℕ):ℤ)))
      simpa using dvd_add hdiff (ha q hq).2
    have hdt : (t:ℤ) ∣ Q.eval ((b^D:ℕ):ℤ) := by
      have hh : (∏ q∈S,M q)=t := (Nat.prod_primeFactors_pow_factorization (n:=t) (by omega)).symm
      rw [← hh,Nat.cast_prod]
      exact Finset.prod_dvd_of_coprime (fun i hi j hj hij => (hpair hi hj hij).isCoprime) hdq
    refine (fixed_count_iff Q h0 ht).mpr ⟨ZMod.unitOfCoprime b hcop,?_⟩
    rw [ZMod.coe_unitOfCoprime,←Nat.cast_pow]
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdt
    have he := Polynomial.eval₂_at_apply (p:=Q) (Int.castRingHom (ZMod t)) ((b^D:ℕ):ℤ)
    change Q.eval₂ (Int.castRingHom (ZMod t)) ((b^D:ℕ):ZMod t) = 0
    change (Int.castRingHom (ZMod t)) (Q.eval ((b^D:ℕ):ℤ)) = 0 at hh
    rw [← he] at hh
    simpa using hh

end TauSpectrum

namespace TauSpectrum
open TauConstruction

/-- All positive T, including T=1 (whose empty prime support passes vacuously). -/
theorem exact_cyclotomic_spectrum_positive {ι : Type*} (I : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ I, 0<m i) {t : ℕ} (ht : 0<t) :
    (∃ n : ℕ, 0<n ∧ n.divisors.card=t ∧ (t:ℤ) ∣ (productQ I m).eval (n:ℤ)) ↔
      ∀ q ∈ t.primeFactors, LocalRule I m t q := by
  by_cases h : t=1
  · subst t
    simp
  · exact exact_cyclotomic_spectrum I m hm (by omega)

/-- For T>1 every successful index test gives infinitely many solutions of divisor count T. -/
theorem infinite_cyclotomic_spectrum {ι : Type*} (I : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ I, 0<m i) {t : ℕ} (ht : 1<t) :
    {n : ℕ | 0<n ∧ n.divisors.card=t ∧ (t:ℤ) ∣ (productQ I m).eval (n:ℤ)}.Infinite ↔
      ∀ q ∈ t.primeFactors, LocalRule I m t q := by
  rw [fixed_count_infinite_iff (productQ I m) (cyclo_product_unit_zero I m hm) ht,
    ← fixed_count_iff (productQ I m) (cyclo_product_unit_zero I m hm) ht]
  exact exact_cyclotomic_spectrum I m hm ht

end TauSpectrum
