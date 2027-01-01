module
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section
namespace Kucheriaviy
open Finset

def Omega (n : ℕ) : ℕ := n.primeFactorsList.length

noncomputable def weight (z : ℝ) (n : ℕ) : ℝ := z^(Omega n)/(n:ℝ)

def Primitive (A : Finset ℕ) : Prop := ∀ a∈A, ∀ b∈A, a∣b → a=b

def topInterval (N : ℕ) : Finset ℕ := Finset.Icc (N/2+1) N

def topOf (N a : ℕ) : ℕ := a*2^(Nat.log 2 (N/a))

theorem topOf_bounds {N a : ℕ} (h1 : 0<a) (h2 : a≤N) : topOf N a∈topInterval N := by
  have hdiv : 0<N/a := Nat.div_pos h2 h1
  have hp := Nat.pow_log_le_self 2 (Nat.ne_of_gt hdiv)
  have hle := Nat.mul_le_of_le_div a _ _ hp
  have hlt : N/a < 2^((Nat.log 2 (N/a))+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hhi := (Nat.div_lt_iff_lt_mul h1).mp hlt
  rw [pow_succ] at hhi
  unfold topOf topInterval
  apply Finset.mem_Icc.mpr
  constructor
  · have hh : N < 2*(a*2^Nat.log 2 (N/a)) := by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hhi
    omega
  · simpa [Nat.mul_comm] using hle

theorem powers_equal_comparable {a b k l : ℕ} (he : a*2^k=b*2^l) : a∣b ∨ b∣a := by
  by_cases hk : k≤l
  · right
    have hl : l=(l-k)+k := by omega
    rw [hl,pow_add,←Nat.mul_assoc] at he
    have hpos : 0<(2:ℕ)^k := by positivity
    have heq := Nat.mul_right_cancel hpos he
    exact ⟨2^(l-k),heq⟩
  · left
    have hl : k=(k-l)+l := by omega
    rw [hl,pow_add,←Nat.mul_assoc] at he
    have hpos : 0<(2:ℕ)^l := by positivity
    have heq := Nat.mul_right_cancel hpos he
    exact ⟨2^(k-l),heq.symm⟩

theorem topOf_injectiveOn {N : ℕ} {A : Finset ℕ} (hA : Primitive A) :
    Set.InjOn (topOf N) (↑A : Set ℕ) := by
  intro a ha b hb he
  have hh : a*2^Nat.log 2 (N/a)=b*2^Nat.log 2 (N/b) := he
  rcases powers_equal_comparable hh with h|h
  · exact hA a ha b hb h
  · exact (hA b hb a ha h).symm

theorem topInterval_primitive (N : ℕ) : Primitive (topInterval N) := by
  intro a ha b hb hdiv
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  have hb0 : b≠0 := by omega
  exact (Nat.eq_of_dvd_of_lt_two_mul hb0 hdiv (by omega)).symm

theorem topInterval_sub (N : ℕ) : topInterval N ⊆ Finset.Icc 1 N := by
  intro a ha
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp ha
  exact Finset.mem_Icc.mpr ⟨by omega,h2⟩

theorem omega_mul_two_pow {a : ℕ} (ha : a≠0) (k : ℕ) : Omega (a*2^k)=Omega a+k := by
  unfold Omega
  have hh := (Nat.perm_primeFactorsList_mul ha (show (2:ℕ)^k≠0 by positivity)).length_eq
  rw [List.length_append, Nat.prime_two.primeFactorsList_pow, List.length_replicate] at hh
  exact hh

theorem weight_mul_two_pow {z : ℝ} {a : ℕ} (ha : a≠0) (k : ℕ) :
    weight z (a*2^k)=weight z a*(z/2)^k := by
  unfold weight
  rw [omega_mul_two_pow ha,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_pow]
  rw [div_mul_div_comm]

theorem weight_nonneg {z : ℝ} (hz : 0≤z) (a : ℕ) : 0≤weight z a := by
  unfold weight
  positivity

theorem weight_top_mono {z : ℝ} (hz : 2≤z) {N a : ℕ} (ha : a≠0) :
    weight z a ≤ weight z (topOf N a) := by
  unfold topOf
  rw [weight_mul_two_pow ha]
  have hp : (1:ℝ)≤z/2 := by linarith
  have hp' : (1:ℝ)≤(z/2)^Nat.log 2 (N/a) := one_le_pow₀ hp
  simpa using mul_le_mul_of_nonneg_left hp' (weight_nonneg (by linarith) a)

/-- The upper half is a maximizer for every finite N and z≥2. The set {1}
 is allowed in the definition, exactly as in the source question. -/
theorem maximum_topInterval {z : ℝ} (hz : 2≤z) (N : ℕ) (A : Finset ℕ)
    (ha : A⊆Finset.Icc 1 N) (hp : Primitive A) :
    (∑ a∈A, weight z a) ≤ ∑ a∈topInterval N, weight z a := by
  classical
  have hm : A.image (topOf N) ⊆ topInterval N := by
    intro b hb
    obtain ⟨a,hA,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp (ha hA)
    exact topOf_bounds (by omega) h2
  calc
    _ ≤ ∑ a∈A,weight z (topOf N a) := Finset.sum_le_sum (fun a hA =>
      weight_top_mono hz (show a≠0 from by have := (Finset.mem_Icc.mp (ha hA)).1; omega))
    _ = ∑ b∈A.image (topOf N),weight z b := (Finset.sum_image (topOf_injectiveOn hp)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hm (fun b _ _ => weight_nonneg (by linarith) b)

noncomputable def density (z : ℝ) (A : Finset ℕ) (N : ℕ) : ℝ :=
  (∑ a∈A,weight z a)/(∑ n∈Finset.Icc 1 N,weight z n)

/-- The literal normalized maximum is attained by the upper half interval. -/
theorem density_maximum_topInterval (z : ℝ) (hz : 2≤z) (N : ℕ) :
    Primitive (topInterval N) ∧ topInterval N⊆Finset.Icc 1 N ∧
      ∀ A⊆Finset.Icc 1 N, Primitive A → density z A N≤density z (topInterval N) N := by
  refine ⟨topInterval_primitive N,topInterval_sub N,?_⟩
  intro A ha hp
  unfold density
  exact div_le_div_of_nonneg_right (maximum_topInterval hz N A ha hp)
    (Finset.sum_nonneg fun n _=>weight_nonneg (by linarith) n)

/-- The denominator of the finite weighted density. -/
noncomputable def totalWeight (z : ℝ) (N : ℕ) : ℝ := ∑ n∈Finset.Icc 1 N,weight z n

/-- The part of the denominator supported on odd integers, including 1. -/
noncomputable def oddWeightSum (z : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ n∈(Finset.Icc 1 N).filter Odd,weight z n

theorem oddWeight_mono {z : ℝ} (hz : 0≤z) : Monotone (oddWeightSum z) := by
  classical
  intro m n hmn
  unfold oddWeightSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨hb,ho⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2.trans hmn⟩,ho⟩
  · intro a _ _; exact weight_nonneg hz a

theorem weight_recurrence (z : ℝ) (N : ℕ) :
    totalWeight z N = (z/2)*totalWeight z (N/2)+oddWeightSum z N := by
  classical
  let E := (Finset.Icc 1 N).filter (fun n=>¬Odd n)
  let S := Finset.Icc 1 (N/2)
  let f (n : ℕ) := n*2
  have he : S.image f=E := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩,?_⟩
      rw [Nat.not_odd_iff_even,even_iff_two_dvd]
      exact ⟨a,Nat.mul_comm a 2⟩
    · intro hx
      obtain ⟨hm,hno⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
      rw [Nat.not_odd_iff_even,even_iff_two_dvd] at hno
      obtain ⟨a,rfl⟩ := hno
      exact Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Nat.mul_comm a 2⟩
  have hf : Set.InjOn f (↑S : Set ℕ) := by intro a _ b _ he; dsimp [f] at he; omega
  have hw (a : ℕ) (ha : a∈S) : weight z (f a) = (z/2)*weight z a := by
    have h1 := (Finset.mem_Icc.mp ha).1
    have hh := weight_mul_two_pow (z:=z) (show a≠0 by omega) 1
    simpa [f,mul_comm] using hh
  have hsum : ∑ n∈E,weight z n=(z/2)*totalWeight z (N/2) := by
    unfold totalWeight
    change (∑ n∈E,weight z n)=(z/2)*(∑ n∈S,weight z n)
    rw [←he,Finset.sum_image hf,Finset.sum_congr rfl hw,Finset.mul_sum]
  unfold totalWeight oddWeightSum
  have hp := Finset.sum_filter_add_sum_filter_not (s:=Finset.Icc 1 N) (p:=Odd) (weight z)
  change (∑ n∈(Icc 1 N).filter Odd,weight z n)+(∑ n∈E,weight z n) = _ at hp
  rw [hsum] at hp
  unfold totalWeight at hp
  linarith

theorem two_recurrence (N : ℕ) :
    totalWeight 2 N - totalWeight 2 (N/2) = oddWeightSum 2 N := by
  have h := weight_recurrence 2 N
  norm_num at h
  linarith

theorem top_sum_eq_sub (z : ℝ) (N : ℕ) :
    (∑ n∈topInterval N,weight z n) = totalWeight z N - totalWeight z (N/2) := by
  have hsub : Finset.Icc 1 (N/2) ⊆ Finset.Icc 1 N := by
    intro a ha
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp ha
    exact Finset.mem_Icc.mpr ⟨h1,by omega⟩
  have he : Finset.Icc 1 N \ Finset.Icc 1 (N/2)=topInterval N := by
    ext a
    simp only [Finset.mem_sdiff,topInterval,Finset.mem_Icc]
    omega
  have hh := Finset.sum_sdiff hsub (f:=weight z)
  rw [he] at hh
  unfold totalWeight
  linarith

end Kucheriaviy
