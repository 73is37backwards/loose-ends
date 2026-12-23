module

public import problems.zelinsky_cyclotomic.lean.FixedTau
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.FieldTheory.Finite.Basic

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Polynomial
namespace TauConstruction

/-- Two arbitrary reduced congruence classes at coprime moduli, on a prime. -/
theorem prime_two_AP {a b m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) (ha : a.Coprime m) (hb : b.Coprime n) (B : ℕ) :
    ∃ q > B, q.Prime ∧ q ≡ a [MOD m] ∧ q ≡ b [MOD n] := by
  obtain ⟨A, hA, hA'⟩ := Nat.chineseRemainder hc a b
  have hcA : A.Coprime (m*n) := Nat.coprime_mul_iff_right.mpr
    ⟨hA.gcd_eq.trans ha, hA'.gcd_eq.trans hb⟩
  obtain ⟨q, hqB, hq, hqA⟩ := Nat.forall_exists_prime_gt_and_modEq B (Nat.mul_pos hm hn).ne' hcA
  exact ⟨q, hqB, hq, (Nat.ModEq.of_dvd (Nat.dvd_mul_right ..) hqA).trans hA,
    (Nat.ModEq.of_dvd (Nat.dvd_mul_left ..) hqA).trans hA'⟩

/-- Prescribe splitting into squares while preventing an extra common factor ℓ. -/
theorem split_avoiding {m ℓ : ℕ} (hm : 0 < m) (hℓ : ℓ.Prime) (hlm : ¬ ℓ ∣ m) :
    ∃ q, q.Prime ∧ 2 < q ∧ 2*m ∣ q-1 ∧ ¬ 2*ℓ ∣ q-1 := by
  by_cases htwo : ℓ = 2
  · subst ℓ
    have hc : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hlm
    have hc4 : m.Coprime 4 := by simpa using hc.symm.pow_right 2
    obtain ⟨q, hq2, hq, hqm, hq4⟩ := prime_two_AP hm (by decide : 0<4) hc4
      (by simp : Nat.Coprime 1 m) (by decide : Nat.Coprime 3 4) 2
    refine ⟨q, hq, hq2, hc.mul_dvd_of_dvd_of_dvd ?_ ((Nat.modEq_iff_dvd' hq.one_le).mp hqm.symm), ?_⟩
    · change q % 4 = 3 % 4 at hq4
      omega
    · change q % 4 = 3 % 4 at hq4
      omega
  · have h2l := (Nat.coprime_primes Nat.prime_two hℓ).mpr (Ne.symm htwo)
    have hc := Nat.coprime_mul_iff_left.mpr ⟨h2l,(hℓ.coprime_iff_not_dvd.mpr hlm).symm⟩
    obtain ⟨q, hq2, hq, hqm, hql⟩ := prime_two_AP (by omega : 0<2*m) hℓ.pos hc
      (by simp : Nat.Coprime 1 (2*m)) h2l 2
    refine ⟨q, hq, hq2, (Nat.modEq_iff_dvd' hq.one_le).mp hqm.symm, ?_⟩
    intro hd
    have hl := (Nat.modEq_iff_dvd' hq.one_le).mpr ((Nat.dvd_mul_left ℓ 2).trans hd)
    have hc12 := hl.trans hql
    have hh := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hc12
    exact hℓ.not_dvd_one (by simpa using hh)

/-- Cyclicity of the multiplicative group realizes every allowed order amongst squares. -/
theorem primitive_square {q m : ℕ} (hq : q.Prime) (hdiv : 2*m ∣ q-1) :
    ∃ u : (ZMod q)ˣ, IsPrimitiveRoot ((u : ZMod q)^2) m := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨v, hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod q)ˣ)).mp inferInstance
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hv
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨v^k, ?_⟩
  have hprim : IsPrimitiveRoot (v : ZMod q) (q-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hv)
  rw [Units.val_pow_eq_pow_val, ← pow_mul]
  apply IsPrimitiveRoot.pow (Nat.sub_pos_of_lt hq.one_lt) hprim
  rw [hk]
  ring

/-- A good prime is an odd prime with a square root of the polynomial, i.e.
a square input at which the polynomial vanishes. -/
def Good (Q : ℤ[X]) (q : ℕ) : Prop :=
  q.Prime ∧ 2 ∣ q-1 ∧ ∃ u : (ZMod q)ˣ, Q.eval₂ (Int.castRingHom _) ((u : ZMod q)^2) = 0

/-- Only finitely many local blockers have to be removed: those dividing q₀−1. -/
theorem realize_gcd_two (Q : ℤ[X])
    (h : ∀ ℓ, ℓ.Prime → ∃ q, Good Q q ∧ ¬ 2*ℓ ∣ q-1) :
    ∃ S : Finset ℕ, S.Nonempty ∧ (∀ q ∈ S, Good Q q) ∧ S.gcd (fun q => q-1) = 2 := by
  classical
  have hx (ℓ : ℕ) : ∃ q, ℓ.Prime → Good Q q ∧ ¬ 2*ℓ ∣ q-1 := by
    by_cases hℓ : ℓ.Prime
    · obtain ⟨q, hq⟩ := h ℓ hℓ
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun hp => (hℓ hp).elim⟩
  choose x hx using hx
  let q₀ := x 2
  have h₀ : Good Q q₀ := (hx 2 Nat.prime_two).1
  let T := (q₀-1).primeFactors
  let S := insert q₀ (T.image x)
  have hc₀ : q₀ ∈ S := Finset.mem_insert_self _ _
  have hs : ∀ q ∈ S, Good Q q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact h₀
    · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hq
      exact (hx ℓ (Nat.prime_of_mem_primeFactors hℓ)).1
  refine ⟨S, ⟨q₀, hc₀⟩, hs, ?_⟩
  let D := S.gcd (fun q => q-1)
  have h2 : 2 ∣ D := Finset.dvd_gcd fun q hq => (hs q hq).2.1
  obtain ⟨t, ht⟩ := h2
  change D = 2
  suffices t = 1 by simp [ht, this]
  by_contra ht1
  obtain ⟨ℓ, hℓ, hl⟩ := Nat.exists_prime_and_dvd ht1
  have hlD : 2*ℓ ∣ D := ht ▸ Nat.mul_dvd_mul_left 2 hl
  have hmem : ℓ ∈ T := Nat.mem_primeFactors.mpr ⟨hℓ,
    (Nat.dvd_mul_left ℓ 2).trans (hlD.trans (Finset.gcd_dvd hc₀)),
    (Nat.sub_pos_of_lt h₀.1.one_lt).ne'⟩
  have hmem' : x ℓ ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hmem)
  exact (hx ℓ hℓ).2 (hlD.trans (Finset.gcd_dvd hmem'))

theorem infinite_via_squares (Q : ℤ[X])
    (h : ∀ ℓ, ℓ.Prime → ∃ q, Good Q q ∧ ¬ 2*ℓ ∣ q-1) :
    {n : ℕ | 0<n ∧ (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ)}.Infinite := by
  classical
  obtain ⟨S, hS, hgood, hD⟩ := realize_gcd_two Q h
  let u := fun q => if hq : q ∈ S then Classical.choose ((hgood q hq).2.2) else 1
  have hr (q) (hq : q ∈ S) : Q.eval₂ (Int.castRingHom (ZMod q))
      ((u q : ZMod q) ^ (S.gcd (fun j => j-1))) = 0 := by
    simpa [u, hq, hD] using Classical.choose_spec ((hgood q hq).2.2)
  have hinf := infinite_fixed_tau Q S hS (fun q hq => (hgood q hq).1) u hr
  apply Set.Infinite.mono _ hinf
  intro n hn
  exact ⟨hn.1, hn.2.2⟩

variable {ι : Type*} (I : Finset ι) (m : ι → ℕ)

noncomputable def productQ : ℤ[X] := ∏ i ∈ I, cyclotomic (m i) ℤ

theorem good_of_root {i : ι} (hi : i ∈ I) {q : ℕ} (hq : q.Prime) (hq2 : 2 ∣ q-1)
    {u : (ZMod q)ˣ} (hr : (cyclotomic (m i) (ZMod q)).IsRoot ((u : ZMod q)^2)) :
    Good (productQ I m) q := by
  refine ⟨hq, hq2, u, ?_⟩
  rw [productQ, Polynomial.eval₂_finsetProd]
  apply Finset.prod_eq_zero hi
  rwa [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic_int]

theorem good_avoiding {i : ι} (hi : i ∈ I) (hm : 0 < m i) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hlm : ¬ℓ ∣ m i) :
    ∃ q, Good (productQ I m) q ∧ ¬ 2*ℓ ∣ q-1 := by
  obtain ⟨q, hq, _, hqm, hlq⟩ := split_avoiding hm hℓ hlm
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, hu⟩ := primitive_square hq hqm
  exact ⟨q, good_of_root I m hi hq ((Nat.dvd_mul_right 2 _).trans hqm)
    (hu.isRoot_cyclotomic hm), hlq⟩

theorem good_ramified {i : ι} (hi : i ∈ I) {p a s : ℕ} (hp : p.Prime)
    (hms : m i = p^a*s) (hs : 0<s) (hd : 2*s ∣ p-1) :
    Good (productQ I m) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hns : ¬ p ∣ s := by
    intro hps
    have hle := Nat.le_of_dvd hs hps
    have hle' := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    omega
  let _ : NeZero (s : ZMod p) := ⟨fun hz => hns ((ZMod.natCast_eq_zero_iff s p).mp hz)⟩
  obtain ⟨u, hu⟩ := primitive_square hp hd
  apply good_of_root I m hi hp ((Nat.dvd_mul_right 2 _).trans hd) (u := u)
  rw [hms, Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP]
  exact hu

theorem infinite_gcd_one (hm : ∀ i ∈ I, 0<m i) (hg : I.gcd m = 1) :
    {n : ℕ | 0<n ∧ (n.divisors.card : ℤ) ∣ (productQ I m).eval (n : ℤ)}.Infinite := by
  apply infinite_via_squares
  intro ℓ hℓ
  by_contra H
  have hdiv : ℓ ∣ I.gcd m := Finset.dvd_gcd fun i hi => by
    by_contra hno
    exact H (good_avoiding I m hi (hm i hi) hℓ hno)
  exact hℓ.not_dvd_one (hg ▸ hdiv)

theorem infinite_gcd_prime_power (hm : ∀ i ∈ I, 0<m i)
    {p a : ℕ} (hp : p.Prime) (hg : I.gcd m = p^a) {i : ι} (hi : i ∈ I)
    {b s : ℕ} (hms : m i = p^b*s) (hs : 0<s) (hd : 2*s ∣ p-1) :
    {n : ℕ | 0<n ∧ (n.divisors.card : ℤ) ∣ (productQ I m).eval (n : ℤ)}.Infinite := by
  apply infinite_via_squares
  intro ℓ hℓ
  by_cases he : ℓ = p
  · subst ℓ
    refine ⟨p, good_ramified I m hi hp hms hs hd, ?_⟩
    intro hbad
    have hbound := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hbad
    have hp1 := hp.one_lt
    omega
  · by_contra H
    have hdiv : ℓ ∣ I.gcd m := Finset.dvd_gcd fun j hj => by
      by_contra hno
      exact H (good_avoiding I m hj (hm j hj) hℓ hno)
    exact he (Nat.prime_eq_prime_of_dvd_pow hℓ hp (hg ▸ hdiv))

/-- Literal p-free-part formulation of the two sufficiency alternatives. -/
theorem product_sufficient_explicit (hm : ∀ i ∈ I, 0<m i)
    (h : I.gcd m = 1 ∨ ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0<k ∧ I.gcd m = p^k ∧
      ∃ i ∈ I, m i / p ^ (m i).factorization p ∣ (p-1)/2) :
    {n : ℕ | 0<n ∧ (n.divisors.card : ℤ) ∣ (productQ I m).eval (n : ℤ)}.Infinite := by
  rcases h with hg | ⟨p, k, hp, hop, _, hg, i, hi, hco⟩
  · exact infinite_gcd_one I m hm hg
  · let t := p ^ (m i).factorization p
    have htm : t ∣ m i := Nat.ordProj_dvd _ _
    have hid : t * (m i / t) = m i := Nat.mul_div_cancel' htm
    have hpos : 0 < m i / t := Nat.div_pos (Nat.le_of_dvd (hm i hi) htm) (pow_pos hp.pos _)
    apply infinite_gcd_prime_power I m hm hp hg hi hid.symm hpos
    obtain ⟨v, hv⟩ := hop
    have hodd : p-1 = 2*((p-1)/2) := by omega
    conv_rhs => rw [hodd]
    exact Nat.mul_dvd_mul_left 2 hco

end TauConstruction
