module

public import problems.zelinsky_cyclotomic.lean.FixedTau
public import problems.zelinsky_cyclotomic.lean.Necessity

set_option warningAsError true
@[expose] public section
open scoped BigOperators
open Polynomial
namespace TauSpectrum

/-- Prime bases in arbitrary unit classes modulo a possibly nonsquarefree bound. -/
theorem prime_residue {t : ℕ} (ht : 0 < t) (u : (ZMod t)ˣ) (B : ℕ) :
    ∃ b > B, b.Prime ∧ (b : ZMod t) = u := by
  let _ : NeZero t := ⟨ht.ne'⟩
  obtain ⟨b,hb,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq B ht.ne' (ZMod.val_coe_unit_coprime u)
  exact ⟨b,hb,hp, ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm).trans (ZMod.natCast_zmod_val _)⟩

/-- Exact, non-squarefree version of the construction. First prescribe the squarefree
core of the divisor count, then multiply by a fresh prime power congruent to one. -/
theorem lift_fixed_count (Q : ℤ[X]) {t : ℕ} (ht : 1 < t) (u : (ZMod t)ˣ)
    (hu : Q.eval₂ (Int.castRingHom (ZMod t))
      ((u : ZMod t) ^ t.primeFactors.gcd (fun j => j-1)) = 0) :
    {n : ℕ | 0 < n ∧ n.divisors.card = t ∧ (t:ℤ) ∣ Q.eval (n:ℤ)}.Infinite := by
  classical
  let S := t.primeFactors
  let e (j : ℕ) := j - 1
  let D := S.gcd e
  have hp (j) (hj : j ∈ S) : Nat.Prime j := Nat.prime_of_mem_primeFactors hj
  obtain ⟨p,hp',hpt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  have hps : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp', hpt, by omega⟩
  obtain ⟨c,hc⟩ := TauConstruction.bezout S e
  obtain ⟨k,hk⟩ := t.prod_primeFactors_dvd
  have hkpos : 0 < k := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp [this] at hk
    omega
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨b,hmono,hbB,hb⟩ := TauConstruction.increasing_choices
    (fun j b => b.Prime ∧ (b : ZMod t) = ((u ^ c j : (ZMod t)ˣ) : ZMod t))
    (fun j C => prime_residue (by omega) (u ^ c j) C) B
  let v := ∏ j ∈ S, b j ^ e j
  have hv : 0 < v := Finset.prod_pos fun i _ => pow_pos (hb i).1.pos _
  have hvB : B < v := (hbB p).trans_le ((Nat.le_pow (Nat.sub_pos_of_lt hp'.one_lt)).trans
    (Nat.le_of_dvd hv (Finset.dvd_prod_of_mem (fun j => b j ^ e j) hps)))
  have htau : v.divisors.card = ∏ j ∈ S, j := by
    rw [← ArithmeticFunction.sigma_zero_apply]
    change ArithmeticFunction.sigma 0 (∏ j ∈ S, b j ^ e j) = _
    rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [ArithmeticFunction.sigma_zero_apply_prime_pow (hb j).1]
      exact Nat.sub_add_cancel (hp j hj).one_le
    · intro i _ j _ hij
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hb i).1 (hb j).1).mpr
        (fun hij' => hij (hmono.injective hij')))
  have hres : (v : ZMod t) = (u : ZMod t) ^ D := by
    change ((∏ j ∈ S, b j ^ e j : ℕ) : ZMod t) = _
    rw [Nat.cast_prod]
    calc
      _ = ∏ j ∈ S, ((u ^ ((e j : ℤ) * c j) : (ZMod t)ˣ) : ZMod t) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [Nat.cast_pow, (hb j).2, zpow_mul', zpow_natCast, Units.val_pow_eq_pow_val]
      _ = ((u ^ ((S.gcd e : ℕ) : ℤ) : (ZMod t)ˣ) : ZMod t) := by
        rw [hc, ← TauConstruction.prod_zpowers]
        exact (map_prod (Units.coeHom (ZMod t)) _ _).symm
      _ = _ := by simp [D]
  obtain ⟨l,hl,hlp,hlr⟩ := prime_residue (t := t) (by omega) 1 v
  have hcvl : v.Coprime l :=
    (hlp.coprime_iff_not_dvd.mpr fun h => (Nat.not_le.mpr hl) (Nat.le_of_dvd hv h)).symm
  have heq : (l^(k-1)).divisors.card = k := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hlp]
    omega
  have hdivcount : (v*l^(k-1)).divisors.card = t := by
    rw [Nat.Coprime.card_divisors_mul (hcvl.pow_right _), htau, heq]
    exact hk.symm
  have hvl : v ≤ v*l^(k-1) := Nat.le_mul_of_pos_right _ (pow_pos hlp.pos _)
  refine ⟨v*l^(k-1), ⟨lt_of_lt_of_le hv hvl, hdivcount, ?_⟩, hvB.trans_le hvl⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hcast (y : ℕ) : ((Q.eval (y:ℤ):ℤ):ZMod t) =
      Q.eval₂ (Int.castRingHom (ZMod t)) (y:ZMod t) := by simp
  rw [hcast, Nat.cast_mul, Nat.cast_pow, hlr, Units.val_one, one_pow, mul_one, hres]
  exact hu

theorem poly_coprime (Q : ℤ[X]) (h0 : IsUnit (Q.eval 0))
    {n t : ℕ} (hd : (t:ℤ) ∣ Q.eval (n:ℤ)) : n.Coprime t := by
  by_contra h
  obtain ⟨p,hp,hpn,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpz : (p:ℤ) ∣ Q.eval (n:ℤ) := (Int.natCast_dvd_natCast.mpr hpt).trans hd
  have hdiff : (p:ℤ) ∣ Q.eval (n:ℤ) - Q.eval 0 :=
    (Int.natCast_dvd_natCast.mpr hpn).trans (by simpa using Q.sub_dvd_eval_sub (n:ℤ) 0)
  have hp0 : (p:ℤ) ∣ Q.eval 0 := by simpa using dvd_sub hpz hdiff
  have hp1 : (p:ℤ) ∣ 1 := hp0.trans (isUnit_iff_dvd_one.mp h0)
  exact hp.not_dvd_one ((Int.natCast_dvd_natCast (m := p) (n := 1)).mp hp1)

/-- For nonzero unit constant term, a prescribed divisor count greater than one is
possible exactly when the polynomial admits a power root in the units modulo t. -/
theorem fixed_count_iff (Q : ℤ[X]) (h0 : IsUnit (Q.eval 0)) {t : ℕ} (ht : 1<t) :
    (∃ n : ℕ, 0<n ∧ n.divisors.card = t ∧ (t:ℤ) ∣ Q.eval (n:ℤ)) ↔
      ∃ u : (ZMod t)ˣ, Q.eval₂ (Int.castRingHom (ZMod t))
        ((u : ZMod t)^t.primeFactors.gcd (fun j => j-1)) = 0 := by
  constructor
  · rintro ⟨n,hn,htau,hd⟩
    let D := t.primeFactors.gcd (fun j => j-1)
    obtain ⟨a,ha⟩ := TauCyclotomic.exists_power_of_tau_prime_congruence n D hn.ne'
      (fun q hp hq => Finset.gcd_dvd (Nat.mem_primeFactors.mpr ⟨hp, htau ▸ hq, by omega⟩))
    obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    have hpos : 0<D := by
      by_contra! h
      have hh := Finset.gcd_dvd (f := fun j : ℕ => j-1) (Nat.mem_primeFactors.mpr ⟨hp,hpt,by omega⟩)
      change D ∣ p-1 at hh
      rw [Nat.eq_zero_of_le_zero h,zero_dvd_iff] at hh
      have := hp.one_lt; omega
    have hcop := poly_coprime Q h0 hd
    rw [ha] at hcop
    refine ⟨ZMod.unitOfCoprime a ((Nat.coprime_pow_left_iff hpos _ _).mp hcop), ?_⟩
    rw [ZMod.coe_unitOfCoprime, ← Nat.cast_pow]
    change Q.eval₂ _ ((a^D:ℕ):ZMod t) = 0
    rw [← ha]
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q.eval (n:ℤ)) t).mpr hd
    simpa using he
  · rintro ⟨u,hu⟩
    exact (lift_fixed_count Q ht u hu).nonempty

/-- At t=1 the unique positive integer of divisor count one is n=1, and the
right-hand side is always true in the one-element residue ring. -/
theorem fixed_count_iff_positive (Q : ℤ[X]) (h0 : IsUnit (Q.eval 0)) {t : ℕ} (ht : 0<t) :
    (∃ n : ℕ, 0<n ∧ n.divisors.card = t ∧ (t:ℤ) ∣ Q.eval (n:ℤ)) ↔
      ∃ u : (ZMod t)ˣ, Q.eval₂ (Int.castRingHom (ZMod t))
        ((u : ZMod t)^t.primeFactors.gcd (fun j => j-1)) = 0 := by
  by_cases he : t=1
  · subst t
    constructor
    · exact fun _ => ⟨1, Subsingleton.elim _ _⟩
    · exact fun _ => ⟨1, by decide, by simp, by simp⟩
  · exact fixed_count_iff Q h0 (by omega)

/-- For t>1 a single positive witness already gives unboundedly many
positive witnesses without changing the exact divisor count. -/
theorem fixed_count_infinite_iff (Q : ℤ[X]) (h0 : IsUnit (Q.eval 0)) {t : ℕ} (ht : 1<t) :
    {n : ℕ | 0<n ∧ n.divisors.card = t ∧ (t:ℤ) ∣ Q.eval (n:ℤ)}.Infinite ↔
      ∃ u : (ZMod t)ˣ, Q.eval₂ (Int.castRingHom (ZMod t))
        ((u : ZMod t)^t.primeFactors.gcd (fun j => j-1)) = 0 := by
  constructor
  · intro h
    exact (fixed_count_iff Q h0 ht).mp h.nonempty
  · rintro ⟨u,hu⟩
    exact lift_fixed_count Q ht u hu

end TauSpectrum
