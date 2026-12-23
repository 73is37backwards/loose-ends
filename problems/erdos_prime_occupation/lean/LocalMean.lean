module
public import problems.erdos_prime_occupation.lean.JointSum
public import Mathlib.Analysis.PSeries

@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def intervalPrimes (P:Finset ℕ) (a b:ℕ) : Finset ℕ :=
  P.filter (fun p=>a<p ∧ p<b)

def intervalMean (P:Finset ℕ) (a b:ℕ) : ℝ :=
  ∑ p∈intervalPrimes P a b,1/(p:ℝ)

def intervalVariance (P:Finset ℕ) (a b:ℕ) : ℝ :=
  ∑ p∈intervalPrimes P a b,(1/(p:ℝ))*(1-1/(p:ℝ))

/-- Auld--Neammanee (2024), Theorem 1.2, with a larger absolute
constant: 3.23/V + 1.35/V^(3/2) + 0.25/V² ≤ 5/V when V≥1.
The coordinates of PrimeBits restricted to the interval are independent
Bernoulli presences of probabilities 1/p. -/
def AuldNeammaneeLocal : Prop :=
  ∀ (P:Finset ℕ), (∀ p∈P,p.Prime) → ∀ a b m:ℕ,
    1 ≤ intervalVariance P a b → m≤(intervalPrimes P a b).card →
    |eventProb (openCountEvent P a b m) -
      Real.exp (-(((m:ℝ)-intervalMean P a b)^2)/(2*intervalVariance P a b))/
      Real.sqrt (2*Real.pi*intervalVariance P a b)| ≤ 5/intervalVariance P a b

def squareRecipBound : ℝ := ∑' n:ℕ,1/(n:ℝ)^2

theorem squareRecipBound_nonneg : 0≤squareRecipBound := tsum_nonneg (fun _=>by positivity)

theorem interval_variance_mean (P:Finset ℕ) (a b:ℕ) :
    intervalMean P a b-intervalVariance P a b =
      ∑ p∈intervalPrimes P a b,1/(p:ℝ)^2 := by
  unfold intervalMean intervalVariance
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun p _=>by ring

theorem interval_variance_diff_le (P:Finset ℕ) (a b:ℕ) :
    |intervalMean P a b-intervalVariance P a b|≤squareRecipBound := by
  rw [interval_variance_mean,abs_of_nonneg (sum_nonneg (fun _ _=>by positivity))]
  exact (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).sum_le_tsum _ (fun _ _=>by positivity)

theorem interval_mean_le_card_half (P:Finset ℕ) (hp:∀ p∈P,p.Prime) (a b:ℕ) :
    intervalMean P a b≤((intervalPrimes P a b).card:ℝ)/2 := by
  unfold intervalMean
  have H := sum_le_sum (s:=intervalPrimes P a b) (f:=fun p:ℕ=>1/(p:ℝ)) (g:=fun _=> (1:ℝ)/2) (fun p h=>?_ )
  · simpa [nsmul_eq_mul,div_eq_mul_inv] using H
  · have H : (2:ℝ)≤p := by exact_mod_cast (hp p (mem_filter.mp h).1).two_le
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

theorem logPrimes_log_eq (N:ℕ) {b:ℕ} (hb:b∈modelPrimes N) :
    logPrimes (Real.log b)=(modelPrimes N).filter (·≤b) := by
  ext p
  rw [mem_logPrimes,mem_filter]
  constructor
  · rintro ⟨hp,hl⟩
    have H := (Real.log_le_log_iff (by exact_mod_cast hp.pos)
      (by exact_mod_cast (mem_modelPrimes.mp hb).1.pos)).mp hl
    have hpb:p≤b := by exact_mod_cast H
    exact ⟨Nat.mem_primesLE.mpr ⟨hpb.trans (Nat.le_of_mem_primesLE hb),hp⟩,hpb⟩
  · rintro ⟨hm,hpb⟩
    have hp := (mem_modelPrimes.mp hm).1
    exact ⟨hp,Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpb)⟩

theorem intervalMean_zero (N:ℕ) {b:ℕ} (hb:b∈modelPrimes N) :
    intervalMean (modelPrimes N) 0 b=primeRecipLog (Real.log b)-1/(b:ℝ) := by
  unfold intervalMean primeRecipLog
  rw [logPrimes_log_eq N hb]
  have he : (modelPrimes N).filter (·≤b)=insert b (intervalPrimes (modelPrimes N) 0 b) := by
    ext p
    simp only [mem_filter,intervalPrimes,mem_insert]
    constructor
    · rintro ⟨hp,hpb⟩
      rcases lt_or_eq_of_le hpb with h|rfl
      · exact Or.inr ⟨hp,(Nat.prime_of_mem_primesLE hp).pos,h⟩
      · exact Or.inl rfl
    · rintro (rfl|⟨hp,_,hpb⟩)
      · exact ⟨hb,le_rfl⟩
      · exact ⟨hp,hpb.le⟩
  rw [he,sum_insert]
  · ring
  · simp [intervalPrimes]

theorem intervalMean_between (N:ℕ) {a b:ℕ}
    (ha:a∈modelPrimes N) (hb:b∈modelPrimes N) (hab:a<b) :
    intervalMean (modelPrimes N) a b=
      primeRecipLog (Real.log b)-primeRecipLog (Real.log a)-1/(b:ℝ) := by
  unfold intervalMean primeRecipLog
  rw [logPrimes_log_eq N hb,logPrimes_log_eq N ha]
  let L:Finset ℕ := (modelPrimes N).filter (·≤a)
  let R:=intervalPrimes (modelPrimes N) a b
  have he : (modelPrimes N).filter (·≤b)=insert b (L∪R) := by
    ext p
    simp only [mem_filter,mem_insert,mem_union,L,R,intervalPrimes]
    constructor
    · rintro ⟨hp,hpb⟩
      rcases lt_or_eq_of_le hpb with h|rfl
      · by_cases hpa:p≤a
        · exact Or.inr (Or.inl ⟨hp,hpa⟩)
        · exact Or.inr (Or.inr ⟨hp,by omega,h⟩)
      · exact Or.inl rfl
    · rintro (rfl|⟨hp,hpa⟩|⟨hp,_,hpb⟩)
      · exact ⟨hb,le_rfl⟩
      · exact ⟨hp,hpa.trans hab.le⟩
      · exact ⟨hp,hpb.le⟩
  have hd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro p hl hr
    have H := (mem_filter.mp hl).2
    have J := (mem_filter.mp hr).2.1
    omega
  have hn : b∉L∪R := by simp only [mem_union,L,R,intervalPrimes,mem_filter]; omega
  rw [he,sum_insert hn,sum_union hd]
  ring

theorem model_log_window_large {N p k:ℕ} (hp:p∈modelPrimes N)
    (hk:1≤k) (hw:windowPrime k ⟨p,hp⟩) : 1≤Real.log p := by
  have H := hw.1
  have H0 : 0<Real.log p := Real.log_pos (by exact_mod_cast (mem_modelPrimes.mp hp).1.one_lt)
  have he := (Real.lt_log_iff_exp_lt H0).mp H
  have hK : (1:ℝ)≤k := by exact_mod_cast hk
  have hE : 1≤Real.exp (k:ℝ) := Real.one_le_exp (by linarith)
  exact hE.trans he.le

theorem logRecip_window_error (C K:ℝ) (hK:0≤K)
    (hM:∀ s≥Real.log 2,|primeRecipLog s-Real.log s-C|≤K/s^2)
    {N p k:ℕ} (hp:p∈modelPrimes N) (hk:1≤k)
    (hw:windowPrime k ⟨p,hp⟩) :
    |primeRecipLog (Real.log p)-(k:ℝ)-C|≤K+1 := by
  have H := model_log_window_large hp hk hw
  have M := hM (Real.log p) (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])
  have E : K/(Real.log p)^2≤K := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith [mul_nonneg hK (show 0≤(Real.log p)^2-1 by nlinarith)])
  have h1 := abs_le.mp (M.trans E)
  have hw1 := hw.1
  have hw2 := hw.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem intervalMean_near_gap (hM:MertensRecipQuant) :
    ∃ D>0, ∀ (N r:ℕ) (q:Fin r→modelPrimes N) (k:Fin r→ℕ),
      StrictMono k → (∀i,0 < k i)→q∈admissibleTuples (modelPrimes N) k →
      ∀ i, |intervalMean (modelPrimes N) (prevValue (fun j=>(q j).val) i) (q i).val-
        (gapSize k i:ℝ)|≤D := by
  obtain ⟨C,K,hK,hM⟩:=hM
  refine ⟨|C|+2*K+4,by positivity,?_⟩
  intro N r q k hk hkpos hq i
  have hw := (mem_filter.mp hq).2
  have H := logRecip_window_error C K hK hM (q i).property (hkpos i) (hw i)
  have hb : 0≤1/((q i).val:ℝ) := by positivity
  have hb1 : 1/((q i).val:ℝ)≤1 := (div_le_one (by exact_mod_cast (mem_modelPrimes.mp (q i).property).1.pos)).mpr
    (by exact_mod_cast (mem_modelPrimes.mp (q i).property).1.one_lt.le)
  by_cases hi:0 < i.val
  · let j:Fin r := ⟨i.val-1,by omega⟩
    have hj : j < i := by change i.val-1 < i.val; omega
    have hqmono := admissible_strict (fun _ hp=>(mem_modelPrimes.mp hp).1) hk hq
    have hab:(q j).val<(q i).val := hqmono hj
    have H' := logRecip_window_error C K hK hM (q j).property (hkpos j) (hw j)
    have hprev : prevValue (fun t=>(q t).val) i=(q j).val := by simp [prevValue,hi,j]
    have hprevK : prevValue k i=k j := by simp [prevValue,hi,j]
    rw [hprev,intervalMean_between N (q j).property (q i).property hab]
    unfold gapSize
    rw [hprevK,Nat.cast_sub (hk hj).le]
    have HH := abs_le.mp H
    have HH' := abs_le.mp H'
    exact abs_le.mpr ⟨by linarith [abs_nonneg C],by linarith [abs_nonneg C]⟩
  · have hprev : prevValue (fun t=>(q t).val) i=0 := by simp [prevValue,hi]
    have hprevK : prevValue k i=0 := by simp [prevValue,hi]
    rw [hprev,intervalMean_zero N (q i).property]
    unfold gapSize
    rw [hprevK,Nat.sub_zero]
    have HH := abs_le.mp H
    exact abs_le.mpr ⟨by linarith [neg_abs_le C],by linarith [le_abs_self C]⟩

#print axioms intervalMean_near_gap
end
end PrimeOccupation

