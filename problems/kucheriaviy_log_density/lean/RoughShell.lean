module
public import problems.kucheriaviy_log_density.lean.RoughMoment
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset

def shellPrimes (Y M N K c : ℕ) : Finset ℕ :=
  (roughPrimes Y N).filter fun p => M < p^K ∧ M < c*p ∧ c*p ≤ N

noncomputable def roughShell (Y M N : ℕ) : Finset ℕ :=
  (roughSetCutoff Y N).filter (M < ·)

noncomputable def largestPrimeOf (b : ℕ) : ℕ :=
  if h : b.primeFactors.Nonempty then b.primeFactors.max' h else 0

theorem largestPrimeOf_mem {b : ℕ} (hb : 1 < b) : largestPrimeOf b ∈ b.primeFactors := by
  have h := Nat.nonempty_primeFactors.mpr hb
  rw [largestPrimeOf,dite_eq_left h]
  exact max'_mem _ _

theorem le_largestPrimeOf {b p : ℕ} (hp : p ∈ b.primeFactors) : p ≤ largestPrimeOf b := by
  have h : b.primeFactors.Nonempty := ⟨p,hp⟩
  rw [largestPrimeOf,dite_eq_left h]
  exact le_max' _ _ hp

theorem largestPrimeOf_power_bound {b K : ℕ} (hb : 1 < b) (hK : Omega b ≤ K) :
    b ≤ largestPrimeOf b ^ K := by
  have hp := Nat.prime_of_mem_primeFactors (largestPrimeOf_mem hb)
  calc
    b = b.primeFactorsList.prod := (Nat.prod_primeFactorsList (by omega : b ≠ 0)).symm
    _ ≤ largestPrimeOf b ^ Omega b := List.prod_le_pow_length _ _ fun q hq =>
      le_largestPrimeOf (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
    _ ≤ _ := Nat.pow_le_pow_right hp.pos hK

theorem roughShell_split {z : ℝ} (Y M N : ℕ) (hMN : M ≤ N) :
    roughMassCutoff z Y N = roughMassCutoff z Y M + ∑ b ∈ roughShell Y M N, weight z b := by
  classical
  have hset : (roughSetCutoff Y N).filter (· ≤ M) = roughSetCutoff Y M := by
    ext b
    simp only [mem_filter,mem_roughSetCutoff]
    constructor
    · rintro ⟨⟨hb0,hbN,hp⟩,hbM⟩
      exact ⟨hb0,hbM,hp⟩
    · rintro ⟨hb0,hbM,hp⟩
      exact ⟨⟨hb0,hbM.trans hMN,hp⟩,hbM⟩
  unfold roughMassCutoff roughShell
  have h := sum_filter_add_sum_filter_not (s:=roughSetCutoff Y N) (p:=(· ≤ M)) (weight z)
  rw [hset] at h
  simpa only [not_le] using h.symm

theorem roughShell_low_le {z B : ℝ} (hz : 0 ≤ z) (Y M N K : ℕ) (hM : 1 ≤ M)
    (hB : ∀ c ∈ roughSetCutoff Y N, (∑ p ∈ shellPrimes Y M N K c, (p:ℝ)⁻¹) ≤ B) :
    (∑ b ∈ (roughShell Y M N).filter (fun b => Omega b ≤ K), weight z b) ≤
      z * B * roughMassCutoff z Y N := by
  classical
  let S := (roughShell Y M N).filter (fun b => Omega b ≤ K)
  let R := roughSetCutoff Y N
  let T (c : ℕ) := (shellPrimes Y M N K c).image (fun p => (c,p))
  let Q := R.biUnion T
  let f (b : ℕ) := (b / largestPrimeOf b, largestPrimeOf b)
  have hbinfo (b : ℕ) (hb : b ∈ S) : b ∈ R ∧ M < b ∧ Omega b ≤ K := by
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
    obtain ⟨hb₃,hb₄⟩ := mem_filter.mp hb₁
    exact ⟨hb₃,hb₄,hb₂⟩
  have hpr (b : ℕ) (hb : b ∈ S) : (f b).2 ∈ b.primeFactors := largestPrimeOf_mem (hM.trans_lt (hbinfo b hb).2.1)
  have hfprod (b : ℕ) (hb : b ∈ S) : (f b).1 * (f b).2 = b :=
    Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hpr b hb))
  have hf : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb he
    exact (hfprod a ha).symm.trans ((congrArg (fun q : ℕ×ℕ => q.1*q.2) he).trans (hfprod b hb))
  have hsub : S.image f ⊆ Q := by
    intro q hq
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    obtain ⟨hbR,hbM,hbK⟩ := hbinfo b hb
    have hb' := (mem_roughSetCutoff Y N b).mp hbR
    have hpP := Nat.prime_of_mem_primeFactors (hpr b hb)
    have hpD := Nat.dvd_of_mem_primeFactors (hpr b hb)
    have hcR : (f b).1 ∈ R := roughSet_divisor hbR (Nat.div_dvd_of_dvd hpD)
    have hpp : M < (f b).2 ^ K := hbM.trans_le (largestPrimeOf_power_bound (hM.trans_lt hbM) hbK)
    have hpS : (f b).2 ∈ shellPrimes Y M N K (f b).1 := by
      apply mem_filter.mpr
      constructor
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hb'.2.2 _ hpP hpD,(Nat.le_of_dvd hb'.1 hpD).trans hb'.2.1⟩,hpP⟩
      · rw [hfprod b hb]
        exact ⟨hpp,hbM,hb'.2.1⟩
    exact mem_biUnion.mpr ⟨(f b).1,hcR,mem_image.mpr ⟨(f b).2,hpS,by cases f b; rfl⟩⟩
  have hdis : Set.PairwiseDisjoint (↑R : Set ℕ) T := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro q hqa hqb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hqa
    obtain ⟨r,hr,he⟩ := mem_image.mp hqb
    exact hab (congrArg Prod.fst he).symm
  have hsum : ∑ q ∈ Q, weight z (q.1*q.2) =
      ∑ c ∈ R, ∑ p ∈ shellPrimes Y M N K c, weight z (c*p) := by
    rw [show Q = R.biUnion T by rfl,sum_biUnion hdis]
    apply sum_congr rfl
    intro c hc
    exact sum_image (g:=fun p : ℕ => (c,p)) (f:=fun q : ℕ×ℕ => weight z (q.1*q.2)) (by intro a _ b _ he; exact congrArg Prod.snd he)
  change (∑ b ∈ S,weight z b) ≤ _
  calc
    _ = ∑ b ∈ S,weight z ((f b).1*(f b).2) := sum_congr rfl fun b hb => congrArg (weight z) (hfprod b hb).symm
    _ = ∑ q ∈ S.image f,weight z (q.1*q.2) := (sum_image (f:=fun q : ℕ×ℕ => weight z (q.1*q.2)) hf).symm
    _ ≤ ∑ q ∈ Q,weight z (q.1*q.2) := sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => weight_nonneg hz _
    _ = ∑ c ∈ R,∑ p ∈ shellPrimes Y M N K c,weight z (c*p) := hsum
    _ = ∑ c ∈ R,z * (∑ p ∈ shellPrimes Y M N K c,(p:ℝ)⁻¹) * weight z c := by
      apply sum_congr rfl
      intro c hc
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro p hp
      have hc0 := ((mem_roughSetCutoff Y N c).mp hc).1
      have hpP : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
      rw [weight_mul_rough z (Nat.ne_of_gt hc0) hpP.ne_zero]
      have hw : weight z p = z * (p:ℝ)⁻¹ := by
        simpa [div_eq_mul_inv] using weight_prime_power_rough z hpP 1
      rw [hw]
      ring
    _ ≤ ∑ c ∈ R,z * B * weight z c := by
      apply sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB c hc) hz) (weight_nonneg hz c)
    _ = _ := by unfold roughMassCutoff; rw [mul_sum]

theorem roughShell_high_le {z : ℝ} (hz : 0 ≤ z) (Y M N K : ℕ) (hK : 0 < K) :
    (∑ b ∈ (roughShell Y M N).filter (fun b => ¬ Omega b ≤ K),weight z b) ≤
      roughMoment z Y N / K := by
  classical
  let S := (roughShell Y M N).filter (fun b => ¬ Omega b ≤ K)
  have hsub : S ⊆ roughSetCutoff Y N := fun b hb => (mem_filter.mp (mem_filter.mp hb).1).1
  have hK0 : 0 < (K:ℝ) := by exact_mod_cast hK
  apply (le_div_iff₀ hK0).mpr
  change (∑ b ∈ S,weight z b) * K ≤ _
  rw [sum_mul]
  calc
    _ ≤ ∑ b ∈ S,(Omega b : ℝ)*weight z b := by
      apply sum_le_sum
      intro b hb
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (weight_nonneg hz b)
      exact_mod_cast (show K ≤ Omega b from by have := (mem_filter.mp hb).2; omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => mul_nonneg (by positivity) (weight_nonneg hz b)

/-- The rough-prime shell has small mass once the prime-reciprocal intervals and the first rank moment are small. -/
theorem roughShell_bound {z B : ℝ} (hz : 0 ≤ z) (Y M N K : ℕ) (hzy : z ≤ (Y:ℝ))
    (hM : 1 ≤ M) (hMN : M ≤ N) (hK : 0 < K)
    (hB : ∀ c ∈ roughSetCutoff Y N, (∑ p ∈ shellPrimes Y M N K c, (p:ℝ)⁻¹) ≤ B) :
    roughMassCutoff z Y N - roughMassCutoff z Y M ≤
      (z * B + (∑ p ∈ roughPrimes Y N,z / ((p:ℝ)-z)) / K) * roughMassCutoff z Y N := by
  classical
  conv_lhs => rw [roughShell_split (z:=z) Y M N hMN, add_sub_cancel_left]
  have hs := sum_filter_add_sum_filter_not (s:=roughShell Y M N) (p:=(fun b => Omega b ≤ K)) (weight z)
  have hl := roughShell_low_le hz Y M N K hM hB
  have hh := roughShell_high_le hz Y M N K hK
  have hm := div_le_div_of_nonneg_right (roughMoment_le hz Y N hzy) (show 0 ≤ (K:ℝ) by positivity)
  calc
    _ = _ := hs.symm
    _ ≤ z * B * roughMassCutoff z Y N + roughMoment z Y N / K := add_le_add hl hh
    _ ≤ z * B * roughMassCutoff z Y N + (roughMassCutoff z Y N * ∑ p ∈ roughPrimes Y N,z / ((p:ℝ)-z)) / K := add_le_add (le_refl _) hm
    _ = _ := by ring

end
end Kucheriaviy
