module
public import problems.kucheriaviy_log_density.lean.CriticalFinite
public import problems.kucheriaviy_log_density.lean.RankDefinitions
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
namespace Kucheriaviy
open Finset
noncomputable section

def primeMonomial {d : ℕ} (p : Fin d → ℕ) (e : Fin d → ℕ) : ℕ := ∏ i, p i ^ e i
abbrev selectedMonomial {d : ℕ} (p : Fin d → ℕ) (e : Fin d → ℕ) := primeMonomial p e

def selectedRatio {d : ℕ} (z : ℝ) (p : Fin d → ℕ) : Fin d → ℝ :=
  fun i => z / (p i : ℝ)

def Rough {d : ℕ} (p : Fin d → ℕ) (b : ℕ) : Prop := ∀ i, ¬p i ∣ b

def selectedRough {d : ℕ} (p : Fin d → ℕ) (b : ℕ) : Prop := 0 < b ∧ Rough p b

def selectedExponent {d : ℕ} (p : Fin d → ℕ) (a : ℕ) : Fin d → ℕ :=
  fun i => a.factorization (p i)

def roughCore {d : ℕ} (p : Fin d → ℕ) (a : ℕ) : ℕ :=
  a / primeMonomial p (selectedExponent p a)

abbrev selectedCore {d : ℕ} (p : Fin d → ℕ) (a : ℕ) := roughCore p a

def roughSet {d : ℕ} (p : Fin d → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (selectedRough p)

def roughMass {d : ℕ} (z : ℝ) (p : Fin d → ℕ) (N : ℕ) : ℝ :=
  ∑ b ∈ roughSet p N, weight z b

theorem mem_roughSet {d N b : ℕ} {p : Fin d → ℕ} :
    b ∈ roughSet p N ↔ b ∈ Icc 1 N ∧ selectedRough p b := by
  classical
  simp [roughSet]

theorem primeMonomial_pos {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (e : Fin d → ℕ) : 0 < primeMonomial p e := by
  unfold primeMonomial
  exact Finset.prod_pos fun i _ => pow_pos (hp i).pos _

theorem selectedMonomial_pos {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (e : Fin d → ℕ) : 0 < selectedMonomial p e := primeMonomial_pos hp e

theorem primeMonomial_factorization {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (e : Fin d → ℕ) (r : ℕ) :
    (primeMonomial p e).factorization r = ∑ i, if p i = r then e i else 0 := by
  classical
  unfold primeMonomial
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (hp i).ne_zero)]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hp i).factorization_pow, Finsupp.single_apply]

theorem primeMonomial_factorization_selected {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (e : Fin d → ℕ) (i : Fin d) :
    (primeMonomial p e).factorization (p i) = e i := by
  classical
  rw [primeMonomial_factorization hp]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [show p j ≠ p i from fun h => hji (hinj h)]
  · simp

theorem selectedMonomial_dvd {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {a : ℕ} (ha : a ≠ 0) :
    primeMonomial p (selectedExponent p a) ∣ a := by
  apply (Nat.factorization_le_iff_dvd (primeMonomial_pos hp _).ne' ha).mp
  rw [Finsupp.le_def]
  intro r
  by_cases hr : ∃ i, p i = r
  · obtain ⟨i, rfl⟩ := hr
    rw [primeMonomial_factorization_selected hp hinj]
    rfl
  · rw [primeMonomial_factorization hp]
    have hne : ∀ i, p i ≠ r := fun i h => hr ⟨i,h⟩
    simp [hne]

theorem selected_repr {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {a : ℕ} (ha : a ≠ 0) :
    selectedCore p a * primeMonomial p (selectedExponent p a) = a := by
  exact Nat.div_mul_cancel (selectedMonomial_dvd hp hinj ha)

theorem selectedCore_pos {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {a : ℕ} (ha : a ≠ 0) :
    0 < selectedCore p a := by
  unfold selectedCore roughCore
  exact Nat.div_pos (Nat.le_of_dvd ha.bot_lt (selectedMonomial_dvd hp hinj ha))
    (primeMonomial_pos hp _)

theorem selectedCore_le {d : ℕ} (p : Fin d → ℕ) (a : ℕ) : selectedCore p a ≤ a :=
  Nat.div_le_self _ _

theorem selectedCore_rough {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {a : ℕ} (ha : a ≠ 0) :
    selectedRough p (selectedCore p a) := by
  refine ⟨selectedCore_pos hp hinj ha, ?_⟩
  intro i hd
  have hh := ((hp i).dvd_iff_one_le_factorization (selectedCore_pos hp hinj ha).ne').mp hd
  unfold selectedCore roughCore at hh
  rw [Nat.factorization_div (selectedMonomial_dvd hp hinj ha), Finsupp.tsub_apply,
    primeMonomial_factorization_selected hp hinj] at hh
  simp [selectedExponent] at hh

theorem primeMonomial_injective {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    Function.Injective (primeMonomial p) := by
  intro e f h
  funext i
  have hi := congrArg (fun m : ℕ => m.factorization (p i)) h
  simpa only [primeMonomial_factorization_selected hp hinj] using hi

theorem rough_monomial_injective {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {b c : ℕ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hrb : Rough p b) (hrc : Rough p c) {e f : Fin d → ℕ}
    (he : b * primeMonomial p e = c * primeMonomial p f) : b = c ∧ e = f := by
  have hef : e = f := by
    funext i
    have hi := congrArg (fun m : ℕ => m.factorization (p i)) he
    simpa [Nat.factorization_mul hb (primeMonomial_pos hp e).ne',
      Nat.factorization_mul hc (primeMonomial_pos hp f).ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hrb i), Nat.factorization_eq_zero_of_not_dvd (hrc i),
      primeMonomial_factorization_selected hp hinj] using hi
  refine ⟨?_, hef⟩
  rw [hef] at he
  exact Nat.mul_right_cancel (primeMonomial_pos hp f) he

theorem primeMonomial_dvd_of_le {d : ℕ} (p : Fin d → ℕ) {e f : Fin d → ℕ} (h : e ≤ f) :
    primeMonomial p e ∣ primeMonomial p f := by
  unfold primeMonomial
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)

theorem omega_one : Omega 1 = 0 := by simp [Omega]

theorem omega_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : Omega (p^k) = k := by
  simp [Omega, hp.primeFactorsList_pow]

theorem omega_primeMonomial {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (e : Fin d → ℕ) : Omega (primeMonomial p e) = ∑ i, e i := by
  classical
  unfold primeMonomial
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [omega_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      omega_mul (pow_ne_zero _ (hp i).ne_zero) (Finset.prod_ne_zero_iff.mpr
        (fun j _ => pow_ne_zero _ (hp j).ne_zero)),
      omega_prime_pow (hp i), ih]

theorem omega_eq_of_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : a ∣ b)
    (he : Omega a = Omega b) : a = b := by
  obtain ⟨c, rfl⟩ := hd
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [omega_mul ha hc] at he
  have hz : Omega c = 0 := by omega
  have hl : c.primeFactorsList = [] := List.length_eq_zero_iff.mp hz
  have hc1 : c = 1 := ((Nat.primeFactorsList_eq_nil c).mp hl).resolve_left hc
  simp [hc1]

theorem weight_mul {z : ℝ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weight z (a*b) = weight z a * weight z b := by
  unfold weight
  rw [omega_mul ha hb, pow_add, Nat.cast_mul, div_mul_div_comm]

theorem weight_primeMonomial {d : ℕ} (z : ℝ) {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (e : Fin d → ℕ) :
    weight z (primeMonomial p e) = WeightedSperner.vectorWeight (selectedRatio z p) e := by
  unfold weight WeightedSperner.vectorWeight selectedRatio
  rw [omega_primeMonomial hp]
  simp_rw [div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  simp [primeMonomial, Nat.cast_prod]

theorem weight_mul_primeMonomial {d : ℕ} (z : ℝ) {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) {b : ℕ} (hb : b ≠ 0) (e : Fin d → ℕ) :
    weight z (b * primeMonomial p e) =
      weight z b * WeightedSperner.vectorWeight (selectedRatio z p) e := by
  rw [weight_mul hb (primeMonomial_pos hp e).ne', weight_primeMonomial z hp]

end
end Kucheriaviy
