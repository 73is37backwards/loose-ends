module
public import problems.kucheriaviy_log_density.lean.FiniteOptimizer
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace Kucheriaviy
open Finset

def dyad (N : ℕ) : ℕ := Nat.log 2 N

theorem dyad_div (N j : ℕ) : dyad (N/2^j)=dyad N-j := Nat.log_div_base_pow 2 N j

theorem omega_mul {a b : ℕ} (ha : a≠0) (hb : b≠0) : Omega (a*b)=Omega a+Omega b := by
  unfold Omega
  simpa only [List.length_append] using (Nat.perm_primeFactorsList_mul ha hb).length_eq

theorem same_omega_of_dvd_eq {a b : ℕ} (hb : b≠0) (hdiv : a∣b) (homega : Omega a=Omega b) : a=b := by
  obtain ⟨c,rfl⟩ := hdiv
  have ha : a≠0 := left_ne_zero_of_mul hb
  have hc : c≠0 := right_ne_zero_of_mul hb
  rw [omega_mul ha hc] at homega
  have hnil : c.primeFactorsList = [] := List.length_eq_zero_iff.mp (by unfold Omega at homega; omega)
  have he := (Nat.primeFactorsList_eq_nil c).1 hnil
  have hc1 : c=1 := he.resolve_left hc
  simp [hc1]

theorem odd_pow_cancel {a b i j : ℕ} (ha : Odd a) (hb : Odd b) (he : a*2^i=b*2^j) : a=b := by
  rcases le_total i j with hij|hji
  · have hj : j=i+(j-i) := by omega
    rw [hj,pow_add,mul_comm (2^i) (2^(j-i)),←mul_assoc] at he
    have heq : a=b*2^(j-i) := Nat.mul_right_cancel (by positivity) he
    by_cases h : j-i=0
    · simpa [h] using heq
    · have hd : (2:ℕ)∣2^(j-i) := dvd_pow_self 2 h
      have hd' : (2:ℕ)∣a := heq ▸ dvd_mul_of_dvd_right hd b
      exact False.elim ((Nat.not_even_iff_odd.mpr ha) ((even_iff_two_dvd).2 hd'))
  · have hi : i=j+(i-j) := by omega
    rw [hi,pow_add,mul_comm (2^j) (2^(i-j)),←mul_assoc] at he
    have heq : b=a*2^(i-j) := (Nat.mul_right_cancel (by positivity) he).symm
    by_cases h : i-j=0
    · simpa [h] using heq.symm
    · have hd : (2:ℕ)∣2^(i-j) := dvd_pow_self 2 h
      have hd' : (2:ℕ)∣b := heq ▸ dvd_mul_of_dvd_right hd a
      exact False.elim ((Nat.not_even_iff_odd.mpr hb) ((even_iff_two_dvd).2 hd'))

noncomputable def oddCore (n : ℕ) : ℕ := if hn : n≠0 then Classical.choose (Classical.choose_spec (Nat.exists_eq_two_pow_mul_odd hn)) else 0

theorem oddCore_spec {n : ℕ} (hn : n≠0) : Odd (oddCore n) ∧ ∃ k, n=oddCore n * 2^k := by
  unfold oddCore
  rw [dite_eq_left hn]
  let k := Classical.choose (Nat.exists_eq_two_pow_mul_odd hn)
  have h := Classical.choose_spec (Classical.choose_spec (Nat.exists_eq_two_pow_mul_odd hn))
  refine ⟨h.1,k,?_⟩
  simpa [k,mul_comm] using h.2

theorem oddCore_injective {A : Finset ℕ} (hA : Primitive A) (hn : ∀ a∈A,a≠0) : Set.InjOn oddCore (↑A : Set ℕ) := by
  intro a ha b hb he
  obtain ⟨_,i,hi⟩ := oddCore_spec (hn a ha)
  obtain ⟨_,j,hj⟩ := oddCore_spec (hn b hb)
  by_cases hij : i≤j
  · have hdiv : a∣b := by
      refine ⟨2^(j-i),?_⟩
      rw [hi,hj,he, mul_assoc,←pow_add]
      congr 2; omega
    exact hA a ha b hb hdiv
  · have hdiv : b∣a := by
      refine ⟨2^(i-j),?_⟩
      rw [hi,hj,he,mul_assoc,←pow_add]
      congr 2; omega
    exact (hA b hb a ha hdiv).symm

/-- On the subcritical side, the mass on odd integers bounds every primitive subset. -/
theorem subcritical_odd_upper {z : ℝ} (hz : 0≤z) (hz2 : z≤2) (N : ℕ) (A : Finset ℕ)
    (hs : A⊆Icc 1 N) (hp : Primitive A) : (∑ a∈A,weight z a)≤oddWeightSum z N := by
  classical
  have hn : ∀ a∈A,a≠0 := fun a ha => by have h := (mem_Icc.mp (hs ha)).1; omega
  have hsubset : A.image oddCore ⊆ (Icc 1 N).filter Odd := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨hodd,k,hk⟩ := oddCore_spec (hn a ha)
    have hp : 0 < oddCore a := Nat.pos_of_ne_zero (by intro h; simp [h] at hodd)
    have hle : oddCore a≤a := (Nat.le_mul_of_pos_right _ (show 0<(2:ℕ)^k by positivity)).trans_eq hk.symm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hle.trans (mem_Icc.mp (hs ha)).2⟩,hodd⟩
  calc
    _≤∑ a∈A,weight z (oddCore a) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ho,k,hk⟩ := oddCore_spec (hn a ha)
      have hc : oddCore a≠0 := by intro h; simp [h] at ho
      calc
        weight z a = weight z (oddCore a*2^k) := congrArg (weight z) hk
        _ = weight z (oddCore a)*(z/2)^k := weight_mul_two_pow hc k
        _ ≤ _ := mul_le_of_le_one_right (weight_nonneg hz _) (pow_le_one₀ (show 0≤z/2 by linarith) (show z/2≤1 by linarith))
    _=∑ b∈A.image oddCore,weight z b := (sum_image (oddCore_injective hp hn)).symm
    _≤oddWeightSum z N := sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => weight_nonneg hz _)

noncomputable def goodOdds (X k : ℕ) : Finset ℕ := by
  classical
  exact ((Icc 1 X).filter Odd).filter (fun a => Omega a≤k)

noncomputable def badOdds (X k : ℕ) : Finset ℕ := by
  classical
  exact ((Icc 1 X).filter Odd).filter (fun a => ¬ Omega a≤k)

def fillRank (k a : ℕ) : ℕ := a*2^(k-Omega a)

theorem goodOdds_mem {a X k : ℕ} : a∈goodOdds X k ↔ (1≤a ∧ a≤X) ∧ Odd a ∧ Omega a≤k := by
  classical
  simp only [goodOdds,mem_filter,mem_Icc, and_assoc]

theorem fill_injective (X k : ℕ) : Set.InjOn (fillRank k) (↑(goodOdds X k) : Set ℕ) := by
  intro a ha b hb he
  exact odd_pow_cancel (goodOdds_mem.mp ha).2.1 (goodOdds_mem.mp hb).2.1 he

theorem fill_omega {a X k : ℕ} (ha : a∈goodOdds X k) : Omega (fillRank k a)=k := by
  obtain ⟨⟨h1,hX⟩,ho,hΩ⟩ := goodOdds_mem.mp ha
  unfold fillRank
  rw [omega_mul_two_pow (by omega : a≠0)]
  omega

theorem fill_primitive (X k : ℕ) : Primitive ((goodOdds X k).image (fillRank k)) := by
  intro a ha b hb hab
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hny : fillRank k y≠0 := mul_ne_zero (by have := (goodOdds_mem.mp hy).1.1; omega) (by positivity)
  exact same_omega_of_dvd_eq hny hab ((fill_omega hx).trans (fill_omega hy).symm)

theorem fill_subset (N k : ℕ) : (goodOdds (N/2^k) k).image (fillRank k) ⊆ Icc 1 N := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨h1,hX⟩,ho,hΩ⟩ := goodOdds_mem.mp hx
  apply mem_Icc.mpr
  constructor
  · unfold fillRank; exact Nat.pos_of_ne_zero (mul_ne_zero (by omega) (by positivity))
  · unfold fillRank
    calc
      _≤x*2^k := Nat.mul_le_mul_left x (pow_le_pow_right₀ (by decide : (1:ℕ)≤2) (by omega))
      _≤N := by simpa [Nat.mul_comm] using Nat.mul_le_of_le_div (2^k) x N hX

/-- At one common Ω rank, almost all sufficiently small odd cores can be retained. -/
theorem fill_weight_lower {z : ℝ} (hz : 0≤z) (hz2 : z≤2) (X k : ℕ) :
    (z/2)^k * (∑ a∈goodOdds X k,weight z a) ≤ ∑ a∈(goodOdds X k).image (fillRank k),weight z a := by
  rw [mul_sum,sum_image (fill_injective X k)]
  apply sum_le_sum
  intro a ha
  have h1 := (goodOdds_mem.mp ha).1.1
  unfold fillRank
  rw [weight_mul_two_pow (by omega : a≠0)]
  have hpow : (z/2)^k≤(z/2)^(k-Omega a) := by
    have he : k=(k-Omega a)+Omega a := by have := (goodOdds_mem.mp ha).2.2; omega
    conv_lhs => rw [he,pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hpow (weight_nonneg hz a)

theorem good_bad_sum (z : ℝ) (X k : ℕ) :
    (∑ a∈goodOdds X k,weight z a)+(∑ a∈badOdds X k,weight z a)=oddWeightSum z X := by
  classical
  unfold goodOdds badOdds oddWeightSum
  exact sum_filter_add_sum_filter_not _ _ _

/-- Exponential rank tail from a fixed, larger z'. The analytic upper bound on the
larger-weight odd sum is supplied by the Mertens product estimate separately. -/
theorem bad_tail_bound {z z' q : ℝ} (hz : 0≤z) (hz' : 0<z') (hq : 0≤q) (hq1 : q≤1) (hzq : z/z'≤q)
    (X k : ℕ) : (∑ a∈badOdds X k,weight z a)≤q^k * oddWeightSum z' X := by
  classical
  calc
    _≤∑ a∈badOdds X k,q^k * weight z' a := by
      apply sum_le_sum
      intro a ha
      have hka : k≤Omega a := by
        have h := (mem_filter.mp ha).2
        omega
      have hp : (z/z')^Omega a ≤ q^k := by
        calc
          _ ≤ q^Omega a := pow_le_pow_left₀ (by positivity) hzq _
          _ ≤ q^k := by
            have he : Omega a=k+(Omega a-k) := by omega
            rw [he,pow_add]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq hq1)
      have hw : weight z a=(z/z')^Omega a * weight z' a := by
        unfold weight
        rw [div_pow, ←mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt hz'))]
      rw [hw]
      exact mul_le_mul_of_nonneg_right hp (weight_nonneg hz'.le a)
    _≤q^k * oddWeightSum z' X := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => weight_nonneg hz'.le _)

/-- Exact dyadic decomposition of the denominator, before truncating after log₂N. -/
theorem weight_iteration (z : ℝ) (N k : ℕ) :
    totalWeight z N = (∑ j∈range k,(z/2)^j * oddWeightSum z (N/2^j))+(z/2)^k * totalWeight z (N/2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, weight_recurrence z (N/2^k),sum_range_succ,pow_succ]
    rw [Nat.div_div_eq_div_mul,←pow_succ]
    ring

theorem weight_dyadic_sum (z : ℝ) (N : ℕ) :
    totalWeight z N = ∑ j∈range (dyad N+1),(z/2)^j * oddWeightSum z (N/2^j) := by
  rw [weight_iteration z N (dyad N+1)]
  have h : N/2^(dyad N+1)=0 := Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) N)
  rw [h]
  simp [totalWeight]

end Kucheriaviy
