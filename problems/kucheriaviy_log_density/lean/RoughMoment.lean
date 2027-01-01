module
public import problems.kucheriaviy_log_density.lean.CriticalFinite
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Data.Finsupp.Multiset

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset

def roughByCutoff (Y b : ℕ) : Prop := 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → Y < p

noncomputable def roughSetCutoff (Y N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (roughByCutoff Y)

noncomputable def roughMassCutoff (z : ℝ) (Y N : ℕ) : ℝ :=
  ∑ b ∈ roughSetCutoff Y N, weight z b

noncomputable def roughMoment (z : ℝ) (Y N : ℕ) : ℝ :=
  ∑ b ∈ roughSetCutoff Y N, (Omega b : ℝ) * weight z b

def roughPrimes (Y N : ℕ) : Finset ℕ := (Ioc Y N).filter Nat.Prime

theorem mem_roughSetCutoff (Y N b : ℕ) : b ∈ roughSetCutoff Y N ↔
    0 < b ∧ b ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ b → Y < p := by
  classical
  simp only [roughSetCutoff, mem_filter, mem_Icc, roughByCutoff, Nat.one_le_iff_ne_zero]
  constructor
  · rintro ⟨⟨_,hbN⟩,hb0,hp⟩; exact ⟨hb0,hbN,hp⟩
  · rintro ⟨hb0,hbN,hp⟩; exact ⟨⟨by omega,hbN⟩,hb0,hp⟩

theorem roughSet_divisor {Y N b c : ℕ} (hb : b ∈ roughSetCutoff Y N) (hc : c ∣ b) :
    c ∈ roughSetCutoff Y N := by
  obtain ⟨hb0,hbN,hp⟩ := (mem_roughSetCutoff Y N b).mp hb
  have hc0 : 0 < c := by contrapose! hb0; simp [show c=0 by omega] at hc; omega
  exact (mem_roughSetCutoff Y N c).mpr ⟨hc0,(Nat.le_of_dvd hb0 hc).trans hbN,
    fun p hpp hpc => hp p hpp (dvd_trans hpc hc)⟩

theorem roughSet_mono {Y N M : ℕ} (h : N ≤ M) : roughSetCutoff Y N ⊆ roughSetCutoff Y M := by
  intro b hb
  obtain ⟨hb0,hbN,hp⟩ := (mem_roughSetCutoff Y N b).mp hb
  exact (mem_roughSetCutoff Y M b).mpr ⟨hb0,hbN.trans h,hp⟩

theorem roughMass_nonneg {z : ℝ} (hz : 0 ≤ z) (Y N : ℕ) :
    0 ≤ roughMassCutoff z Y N := Finset.sum_nonneg fun b _ => weight_nonneg hz b

theorem roughMass_mono {z : ℝ} (hz : 0 ≤ z) {Y N M : ℕ} (h : N ≤ M) :
    roughMassCutoff z Y N ≤ roughMassCutoff z Y M :=
  Finset.sum_le_sum_of_subset_of_nonneg (roughSet_mono h) fun b _ _ => weight_nonneg hz b

theorem weight_mul_rough (z : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weight z (a*b) = weight z a * weight z b := by
  unfold weight
  rw [omega_mul ha hb,pow_add,Nat.cast_mul,div_mul_div_comm]

theorem weight_prime_power_rough (z : ℝ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    weight z (p^j) = (z / (p:ℝ))^j := by
  unfold weight Omega
  rw [hp.primeFactorsList_pow,List.length_replicate,Nat.cast_pow,div_pow]

theorem omega_eq_primeSum {Y N b : ℕ} (hb : b ∈ roughSetCutoff Y N) :
    Omega b = ∑ p ∈ roughPrimes Y N, b.factorization p := by
  have hcard : Omega b = b.factorization.sum (fun _ k => k) := by
    rw [Nat.factorization_eq_primeFactorsList_multiset]
    exact (Multiset.toFinsupp_sum_eq (b.primeFactorsList : Multiset ℕ)).symm
  rw [hcard]
  change ∑ p ∈ b.factorization.support, b.factorization p = _
  apply Finset.sum_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hb' := (mem_roughSetCutoff Y N b).mp hb
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hb'.2.2 p hpP hpd,
      (Nat.le_of_dvd hb'.1 hpd).trans hb'.2.1⟩,hpP⟩
  · intro p _ h
    exact Finsupp.notMem_support_iff.mp h

theorem omega_eq_primePowerSum {Y N b : ℕ} (hb : b ∈ roughSetCutoff Y N) :
    Omega b = ∑ p ∈ roughPrimes Y N, ∑ j ∈ Ico 1 (N+1), if p^j ∣ b then (1:ℕ) else 0 := by
  classical
  rw [omega_eq_primeSum hb]
  apply Finset.sum_congr rfl
  intro p hp
  have hP := (mem_filter.mp hp).2
  have hb' := (mem_roughSetCutoff Y N b).mp hb
  have hlt : b < p^(N+1) := hb'.2.1.trans_lt (lt_trans (Nat.lt_succ_self N) (Nat.lt_pow_self hP.one_lt))
  rw [Nat.factorization_eq_card_pow_dvd_of_lt hP hb'.1 hlt]
  simp

theorem rough_divisor_mass_le {z : ℝ} (hz : 0 ≤ z) (Y N : ℕ) {d : ℕ} (hd0 : 0 < d) :
    (∑ b ∈ (roughSetCutoff Y N).filter (d ∣ ·), weight z b) ≤ weight z d * roughMassCutoff z Y N := by
  classical
  let S := (roughSetCutoff Y N).filter (d ∣ ·)
  let f (b : ℕ) := b / d
  have hdiv (b : ℕ) (hb : b ∈ S) : d ∣ b := (mem_filter.mp hb).2
  have hprod (b : ℕ) (hb : b ∈ S) : f b * d = b := Nat.div_mul_cancel (hdiv b hb)
  have hf : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb he
    rw [← hprod a ha, ← hprod b hb, he]
  have hsub : S.image f ⊆ roughSetCutoff Y N := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    exact roughSet_divisor (mem_filter.mp hb).1 (Nat.div_dvd_of_dvd (hdiv b hb))
  have hw (b : ℕ) (hb : b ∈ S) : weight z b = weight z d * weight z (f b) := by
    have hbp := (mem_roughSetCutoff Y N b).mp (mem_filter.mp hb).1
    have hf0 : f b ≠ 0 := by intro hfz; have h := hprod b hb; simp [hfz] at h; omega
    calc
      _ = weight z (f b * d) := congrArg (weight z) (hprod b hb).symm
      _ = _ := by rw [weight_mul_rough z hf0 (Nat.ne_of_gt hd0),mul_comm]
  change (∑ b ∈ S, weight z b) ≤ _
  calc
    _ = ∑ b ∈ S, weight z d * weight z (f b) := sum_congr rfl hw
    _ = weight z d * (∑ c ∈ S.image f, weight z c) := by rw [sum_image hf, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => weight_nonneg hz b) (weight_nonneg hz d)

theorem roughMoment_le {z : ℝ} (hz : 0 ≤ z) (Y N : ℕ) (hzy : z ≤ (Y:ℝ)) :
    roughMoment z Y N ≤ roughMassCutoff z Y N * ∑ p ∈ roughPrimes Y N, z / ((p:ℝ)-z) := by
  classical
  have hsum : roughMoment z Y N = ∑ p ∈ roughPrimes Y N, ∑ j ∈ Ico 1 (N+1),
      ∑ b ∈ (roughSetCutoff Y N).filter (p^j ∣ ·), weight z b := by
    unfold roughMoment
    calc
      _ = ∑ b ∈ roughSetCutoff Y N, ∑ p ∈ roughPrimes Y N, ∑ j ∈ Ico 1 (N+1),
          if p^j ∣ b then weight z b else 0 := by
        apply sum_congr rfl
        intro b hb
        rw [omega_eq_primePowerSum hb]
        push_cast
        rw [sum_mul]
        apply sum_congr rfl
        intro p hp
        rw [sum_mul]
        apply sum_congr rfl
        intro j hj
        split_ifs <;> simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        exact (sum_filter (s:=roughSetCutoff Y N) (p^j ∣ ·) (weight z)).symm
  rw [hsum]
  calc
    _ ≤ ∑ p ∈ roughPrimes Y N, ∑ j ∈ Ico 1 (N+1), (z/(p:ℝ))^j * roughMassCutoff z Y N := by
      apply sum_le_sum
      intro p hp
      have hpP := (mem_filter.mp hp).2
      apply sum_le_sum
      intro j hj
      simpa only [weight_prime_power_rough z hpP j] using rough_divisor_mass_le hz Y N (d:=p^j) (pow_pos hpP.pos _)
    _ = (∑ p ∈ roughPrimes Y N, ∑ j ∈ Ico 1 (N+1), (z/(p:ℝ))^j) * roughMassCutoff z Y N := by
      simp only [sum_mul]
    _ ≤ _ := by
      rw [mul_comm (roughMassCutoff z Y N)]
      apply mul_le_mul_of_nonneg_right _ (roughMass_nonneg hz Y N)
      apply sum_le_sum
      intro p hp
      obtain ⟨hpY,hpN⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      have hpz : z < (p:ℝ) := hzy.trans_lt (by exact_mod_cast hpY)
      have hp0 : 0 < (p:ℝ) := by linarith
      have hq0 : 0 ≤ z/(p:ℝ) := div_nonneg hz hp0.le
      have hq1 : z/(p:ℝ) < 1 := (div_lt_one hp0).2 hpz
      calc
        _ ≤ (z/(p:ℝ))^1 / (1 - z/(p:ℝ)) := geom_sum_Ico_le_of_lt_one hq0 hq1
        _ = z/((p:ℝ)-z) := by rw [pow_one]; field_simp [hp0.ne',ne_of_gt (sub_pos.mpr hpz)]

end
end Kucheriaviy
