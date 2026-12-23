module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Tactic

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Polynomial
namespace TauConstruction

/-- Finite Bézout identity in a form compatible with integer powers of units. -/
theorem bezout (S : Finset ℕ) (e : ℕ → ℕ) :
    ∃ c : ℕ → ℤ, ((S.gcd e : ℕ) : ℤ) = ∑ j ∈ S, (e j : ℤ) * c j := by
  have hc : ((S.gcd e : ℕ) : ℤ) = S.gcd (fun j => (e j : ℤ)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.gcd_insert, Finset.gcd_insert, ← ih]
      exact (congrArg (Nat.cast : ℕ → ℤ) (Int.gcd_natCast_natCast (e j) (S.gcd e)).symm).trans
        (Int.coe_gcd _ _)
  rw [hc]
  exact Finset.gcd_eq_sum_mul _ _

/-- CRT followed by the fully formalized Dirichlet theorem. -/
theorem simultaneous_prime (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime)
    (u : (q : ℕ) → (ZMod q)ˣ) (B : ℕ) :
    ∃ p > B, p.Prime ∧ ∀ q ∈ S, (p : ZMod q) = u q := by
  classical
  let a := fun q => (u q : ZMod q).val
  have hNZ (q) (hq : q ∈ S) : q ≠ 0 := (hp q hq).ne_zero
  have hpair : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun i hi j hj hij => (Nat.coprime_primes (hp i hi) (hp j hj)).mpr hij
  obtain ⟨A, hA⟩ := Nat.chineseRemainderOfFinset a id S hNZ hpair
  have hcast (q) (hq : q ∈ S) : (A : ZMod q) = u q := by
    let _ : NeZero q := ⟨hNZ q hq⟩
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hA q hq)).trans (ZMod.natCast_zmod_val _)
  let M := ∏ q ∈ S, q
  have hM : 0 < M := Finset.prod_pos fun q hq => (hp q hq).pos
  have hcop : A.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    let _ : Fact q.Prime := ⟨hp q hq⟩
    apply Nat.Coprime.symm
    apply (hp q hq).coprime_iff_not_dvd.mpr
    intro hd
    exact (u q).ne_zero ((hcast q hq).symm.trans ((ZMod.natCast_eq_zero_iff A q).mpr hd))
  obtain ⟨p, hpB, hp', hpeq⟩ := Nat.forall_exists_prime_gt_and_modEq B hM.ne' hcop
  refine ⟨p, hpB, hp', fun q hq => ?_⟩
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem id hq) hpeq)).trans (hcast q hq)

/-- The primes needed for different factors can be chosen distinct, all above a bound. -/
theorem increasing_choices (P : ℕ → ℕ → Prop) (h : ∀ j B, ∃ p > B, P j p) (B : ℕ) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ (∀ j, B < b j) ∧ ∀ j, P j (b j) := by
  choose f hf using h
  let b : ℕ → ℕ := Nat.rec (f 0 B) (fun j v => f (j+1) v)
  have hs : StrictMono b := strictMono_nat_of_lt_succ fun j => (hf (j+1) (b j)).1
  refine ⟨b, hs, fun j => lt_of_lt_of_le (hf 0 B).1 (hs.monotone (Nat.zero_le j)), ?_⟩
  rintro (_|j)
  · exact (hf 0 B).2
  · exact (hf (j+1) (b j)).2

theorem prod_zpowers {G : Type*} [CommGroup G] (u : G) (f : ℕ → ℤ) (S : Finset ℕ) :
    (∏ j ∈ S, u ^ f j) = u ^ (∑ j ∈ S, f j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => simp [hj, ih, zpow_add]

/-- Every finite nonempty prime set admitting compatible power-roots gives an
unbounded family with *exactly* its squarefree product as divisor count. -/
theorem infinite_fixed_tau (Q : ℤ[X]) (S : Finset ℕ) (hS : S.Nonempty)
    (hp : ∀ q ∈ S, q.Prime) (u : (q : ℕ) → (ZMod q)ˣ)
    (hr : ∀ q ∈ S, Q.eval₂ (Int.castRingHom (ZMod q))
      ((u q : ZMod q) ^ (S.gcd (fun j => j-1))) = 0) :
    {n : ℕ | 0 < n ∧ n.divisors.card = ∏ q ∈ S, q ∧
      (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ)}.Infinite := by
  classical
  let e (j : ℕ) := j - 1
  obtain ⟨c, hc⟩ := bezout S e
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨b, hbmono, hbB, hbres⟩ := increasing_choices
    (fun j p => p.Prime ∧ ∀ q ∈ S, (p : ZMod q) = (u q ^ c j : (ZMod q)ˣ))
    (fun j t => simultaneous_prime S hp (fun q => u q ^ c j) t) B
  let n := ∏ j ∈ S, b j ^ e j
  have hn : 0 < n := Finset.prod_pos fun j _ => pow_pos (hbres j).1.pos _
  have htau : n.divisors.card = ∏ j ∈ S, j := by
    rw [← ArithmeticFunction.sigma_zero_apply]
    change ArithmeticFunction.sigma 0 (∏ j ∈ S, b j ^ e j) = _
    rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [ArithmeticFunction.sigma_zero_apply_prime_pow (hbres j).1]
      exact Nat.sub_add_cancel (hp j hj).one_le
    · intro i _ j _ hij
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hbres i).1 (hbres j).1).mpr
        (fun hij' => hij (hbmono.injective hij')))
  have hQ (q) (hq : q ∈ S) : (q : ℤ) ∣ Q.eval (n : ℤ) := by
    let _ : Fact q.Prime := ⟨hp q hq⟩
    have hc' : (n : ZMod q) = (u q : ZMod q) ^ S.gcd e := by
      change ((∏ j ∈ S, b j ^ e j : ℕ) : ZMod q) = _
      rw [Nat.cast_prod]
      calc
        _ = ∏ j ∈ S, (((u q) ^ ((e j : ℤ) * c j) : (ZMod q)ˣ) : ZMod q) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [Nat.cast_pow, (hbres j).2 q hq, zpow_mul', zpow_natCast, Units.val_pow_eq_pow_val]
        _ = ((u q ^ ((S.gcd e : ℕ) : ℤ) : (ZMod q)ˣ) : ZMod q) := by
          rw [hc, ← prod_zpowers]
          exact (map_prod (Units.coeHom (ZMod q)) _ _).symm
        _ = _ := by simp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have he' : ((Q.eval (n : ℤ) : ℤ) : ZMod q) = Q.eval₂ (Int.castRingHom (ZMod q)) (n : ZMod q) := by
      simp
    rw [he', hc']
    exact hr q hq
  have hprod : (n.divisors.card : ℤ) ∣ Q.eval (n : ℤ) := by
    rw [htau, Nat.cast_prod]
    exact Finset.prod_dvd_of_coprime (fun i hi j hj hij =>
      ((Nat.coprime_primes (hp i hi) (hp j hj)).mpr hij).isCoprime) hQ
  obtain ⟨j, hj⟩ := hS
  have hdiv : b j ^ e j ∣ n := Finset.dvd_prod_of_mem _ hj
  have hej : 0 < e j := Nat.sub_pos_of_lt (hp j hj).one_lt
  exact ⟨n, ⟨hn, htau, hprod⟩, (hbB j).trans_le ((Nat.le_pow hej).trans (Nat.le_of_dvd hn hdiv))⟩

end TauConstruction
