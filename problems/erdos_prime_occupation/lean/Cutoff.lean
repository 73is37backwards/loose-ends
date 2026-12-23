module
public import problems.erdos_prime_occupation.lean.Core
public import Mathlib.NumberTheory.PrimeCounting
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section
theorem rankHits_mono (A:Finset ℕ) {N M:ℕ} (hNM:N≤M) :
    rankHits A N⊆rankHits A M := by
  intro k hk
  simp only [rankHits,mem_filter,mem_Icc] at hk ⊢
  exact ⟨⟨hk.1.1,hk.1.2.trans hNM⟩,hk.2⟩

theorem rankHits_card_diff_le (A:Finset ℕ) (N M:ℕ) :
    (rankHits A M).card ≤ (rankHits A N).card+(M-N) := by
  by_cases h : M≤N
  · simpa [Nat.sub_eq_zero_of_le h] using card_le_card (rankHits_mono A h)
  · have hNM : N≤M := by omega
    have H := card_sdiff_of_subset (rankHits_mono A hNM)
    have hsub : rankHits A M \ rankHits A N ⊆ Ioc N M := by
      intro k hk
      change k ∈ rankHits A M \ rankHits A N at hk
      obtain ⟨hM,hN⟩:=Finset.mem_sdiff.mp hk
      have H : k∈Icc 1 M ∧ hitsAt A k := Finset.mem_filter.mp hM
      have hz : ¬ k≤N := by
        intro h
        exact hN (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp H.1).1,h⟩,H.2⟩)
      exact Finset.mem_Ioc.mpr ⟨by omega,(Finset.mem_Icc.mp H.1).2⟩
    have C := card_le_card hsub
    rw [Nat.card_Ioc] at C
    omega

theorem hitSet_all_rank_le (n:ℕ) (_hn:2≤n) :
    ∀ p∈hitSet n.primeFactors,rankLE n.primeFactors p≤⌊Real.log (Real.log n)⌋₊ := by
  intro p hp
  obtain ⟨hP,hHit⟩ := mem_filter.mp hp
  have hpprime:=Nat.prime_of_mem_primeFactors hP
  have hpLe := Nat.le_of_mem_primeFactors hP
  have hpLog : 0<Real.log p := Real.log_pos (by exact_mod_cast hpprime.one_lt)
  have hlog : Real.log (Real.log p)≤Real.log (Real.log n) :=
    Real.log_le_log hpLog (Real.log_le_log (by exact_mod_cast hpprime.pos) (by exact_mod_cast hpLe))
  have hr : (rankLE n.primeFactors p:ℝ)≤Real.log (Real.log n) := hHit.1.le.trans hlog
  exact (Nat.le_floor_iff ((Nat.cast_nonneg _).trans hr)).mpr hr

theorem primeOccupation_eq_partial (n:ℕ) (hn:2≤n) :
    primeOccupation n=partialOccupation n.primeFactors ⌊Real.log (Real.log n)⌋₊ := by
  unfold primeOccupation partialOccupation
  rw [filter_true_of_mem]
  exact hitSet_all_rank_le n hn

theorem partialOccupation_le_total (n N:ℕ) :
    partialOccupation n.primeFactors N≤primeOccupation n :=
  card_le_card (filter_subset _ _)

theorem primeOccupation_truncation (n N:ℕ) (hn:2≤n) :
    primeOccupation n≤partialOccupation n.primeFactors N +
      (⌊Real.log (Real.log n)⌋₊-N) := by
  rw [primeOccupation_eq_partial n hn,partialOccupation_eq_rankHits,partialOccupation_eq_rankHits]
  exact rankHits_card_diff_le _ _ _

def modelCutoff (N:ℕ) : ℕ := ⌊Real.exp (Real.exp ((N:ℝ)+1))⌋₊
def modelPrimes (N:ℕ) : Finset ℕ := (modelCutoff N).primesLE

theorem mem_modelPrimes {N p:ℕ} : p∈modelPrimes N ↔
    p.Prime ∧ Real.log (Real.log p)≤(N:ℝ)+1 := by
  rw [modelPrimes,Nat.mem_primesLE,modelCutoff]
  constructor
  · rintro ⟨h,hp⟩
    have hpLog : 0<Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have H := (Nat.le_floor_iff (Real.exp_pos _).le).mp h
    exact ⟨hp,(Real.log_le_iff_le_exp hpLog).mpr
      ((Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr H)⟩
  · rintro ⟨hp,h⟩
    have hpLog : 0<Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    exact ⟨(Nat.le_floor_iff (Real.exp_pos _).le).mpr ((Real.log_le_iff_le_exp
      (by exact_mod_cast hp.pos)).mp ((Real.log_le_iff_le_exp hpLog).mp h)),hp⟩

theorem modelPrimes_enough (n N:ℕ) :
    partialOccupation (n.primeFactors∩modelPrimes N) N =
      partialOccupation n.primeFactors N := by
  apply partialOccupation_restrict
  · intro p hp h
    exact mem_modelPrimes.mpr ⟨Nat.prime_of_mem_primeFactors hp,h.le⟩
  · exact fun _ hp=>Nat.prime_of_mem_primeFactors hp

def modelMask {P:Finset ℕ} (ω:Occupancy.PrimeBits P) : Finset ℕ :=
  (Occupancy.selectedIndices ω).image Subtype.val

def modelOccupation (N:ℕ) (ω:Occupancy.PrimeBits (modelPrimes N)) : ℕ :=
  partialOccupation (modelMask ω) N

def modelOccupationCDF (N:ℕ) (t:ℝ) : ℝ :=
  eventProb (univ.filter (fun ω:Occupancy.PrimeBits (modelPrimes N)=>
    (modelOccupation N ω:ℝ)/Real.sqrt N≤t))

def ModelHalfNormalLaw : Prop :=
  ∀ t:ℝ,Tendsto (fun N:ℕ=>modelOccupationCDF N t) atTop (𝓝 (halfNormalCDF t))

/-- The mask-event formulation of Kubilius total variation (Ford, Anatomy of
integers, Theorem 4.5).  Taking prime presence instead of exponent vectors
cannot increase total variation. -/
def KubiliusMaskTV : Prop :=
  ∃ C>0, ∀ X y:ℕ,2≤y → y≤X → ∀ E:Set (Finset ℕ),
    |(((Icc 1 X).filter (fun n=>n.primeFactors∩y.primesLE ∈ E)).card:ℝ)/X-
      eventProb (univ.filter (fun ω:Occupancy.PrimeBits y.primesLE=>modelMask ω∈E))|
      ≤ C*Real.exp (-(Real.log X)/(5*Real.log y))

#print axioms primeOccupation_truncation
#print axioms modelPrimes_enough


end
end PrimeOccupation

