module

public import problems.erdos_prime_occupation.lean.JointLocal
public import problems.erdos_prime_occupation.lean.GapTransfer

@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy ErdosPrimeTargets
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def weightScale (d : ℕ) : ℝ := Real.sqrt (2*Real.pi*(d:ℝ)) * gapWeight d

theorem weightScale_limit : Tendsto weightScale atTop (𝓝 (Real.sqrt 2)) := by
  have H := gapWeight_sqrt_limit.const_mul (Real.sqrt (2*Real.pi))
  have hs : Real.sqrt (2*Real.pi) * (1/Real.sqrt Real.pi)=Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp [Real.sqrt_ne_zero'.2 Real.pi_pos]
  rw [hs] at H
  refine H.congr fun d=>?_ 
  unfold weightScale
  rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi)]
  ring

theorem gapWeight_pos' {d : ℕ} (hd:0<d) : 0<gapWeight d := by
  rw [show d=(d-1)+1 by omega,gapWeight_succ]
  exact centralWeight_pos _

theorem jointLocal_nonneg (N:ℕ) {r:ℕ} (q:Fin r→modelPrimes N) (k:Fin r→ℕ) (i:Fin r) :
    0≤jointLocal N q k i := eventProb_nonneg _

theorem jointLocal_le_one (N:ℕ) {r:ℕ} (q:Fin r→modelPrimes N) (k:Fin r→ℕ) (i:Fin r) :
    jointLocal N q k i≤1 := by
  let : Nonempty (PrimeBits (modelPrimes N)) := ⟨fun i=>⟨0,(mem_modelPrimes.mp i.property).1.pos⟩⟩
  unfold jointLocal eventProb
  apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
  exact_mod_cast card_le_univ _

theorem gapSize_pos {r:ℕ} {k:Fin r→ℕ} (hk:StrictMono k) (hkpos:∀ i,0<k i) (i:Fin r) :
    0<gapSize k i := Nat.sub_pos_of_lt (prevValue_lt k hk hkpos i)

def localRatio (N:ℕ) {r:ℕ} (q:Fin r→modelPrimes N) (k:Fin r→ℕ) (i:Fin r) : ℝ :=
  jointLocal N q k i / gapWeight (gapSize k i)

theorem localRatio_nonneg (N:ℕ) {r:ℕ} (q:Fin r→modelPrimes N) (k:Fin r→ℕ) (i:Fin r) :
    0≤localRatio N q k i := div_nonneg (jointLocal_nonneg _ _ _ _) (gapWeight_nonneg _)

theorem localRatio_relative (hM:MertensRecipQuant) (hL:AuldNeammaneeLocal)
    (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ, ∀ (N r:ℕ) (q:Fin r→modelPrimes N) (k:Fin r→ℕ),
      StrictMono k → (∀i,0 < k i)→q∈admissibleTuples (modelPrimes N) k →
      ∀ i, K≤gapSize k i →
      |localRatio N q k i-1/Real.sqrt 2|≤ε := by
  let s := Real.sqrt 2
  have hs:0<s := by positivity
  have hs2:s*s=2 := by simp [s,←pow_two]
  let δ := min (s/2) (ε/(s+1))
  have hδ:0<δ := lt_min (by positivity) (div_pos hε (by positivity))
  obtain ⟨K,hK⟩:=jointLocal_relative hM hL δ hδ
  obtain ⟨K',hK'⟩:=Metric.tendsto_atTop.mp weightScale_limit δ hδ
  refine ⟨max K K',?_⟩
  intro N r q k hk hkpos hq i hi
  let d:=gapSize k i
  have hdpos:=gapSize_pos hk hkpos i
  let u:=Real.sqrt (2*Real.pi*(d:ℝ))*jointLocal N q k i
  let w:=weightScale d
  have hu:|u-1|≤δ:=hK N r q k hk hkpos hq i (le_trans (le_max_left _ _) hi)
  have hw:|w-s|≤δ:=by
    have H:=hK' d (le_trans (le_max_right _ _) hi)
    rw [Real.dist_eq] at H
    exact H.le
  have hwlow:s/2≤w:=by
    have hδ' : δ≤s/2 := min_le_left _ _
    linarith [(abs_le.mp hw).1]
  have hwpos:0<w:=by linarith
  have hden:1≤s*w:=by nlinarith [mul_le_mul_of_nonneg_left hwlow hs.le]
  have hratio:localRatio N q k i=u/w:=by
    unfold localRatio u w weightScale d
    rw [mul_div_mul_left _ _ (Real.sqrt_ne_zero'.2 (by positivity))]
  rw [hratio,show Real.sqrt 2=s from rfl,div_sub_div _ _ hwpos.ne' hs.ne',abs_div,abs_of_pos (mul_pos hwpos hs)]
  have he : |u*s-w*1|≤s*δ+δ := by
    calc
      _ = |s*(u-1)-(w-s)| := by ring_nf
      _ ≤ |s*(u-1)|+|w-s| := abs_sub _ _
      _ ≤ s*δ+δ := by rw [abs_mul,abs_of_pos hs]; gcongr
  apply (div_le_iff₀ (mul_pos hwpos hs)).mpr
  calc
    _ ≤ s*δ+δ := he
    _ = (s+1)*δ := by ring
    _ ≤ (s+1)*(ε/(s+1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = ε := by field_simp
    _ ≤ ε*(w*s) := by rw [mul_comm w s]; nlinarith [mul_le_mul_of_nonneg_left hden hε.le]

theorem localRatio_bounded (hM:MertensRecipQuant) (hL:AuldNeammaneeLocal) :
    ∃ C>0, ∀ (N r:ℕ) (q:Fin r→modelPrimes N) (k:Fin r→ℕ),
      StrictMono k → (∀i,0 < k i)→q∈admissibleTuples (modelPrimes N) k →
      ∀ i,localRatio N q k i≤C := by
  obtain ⟨K,hK⟩:=localRatio_relative hM hL 1 (by norm_num)
  obtain ⟨c,C,hc,hC,hbound⟩:=gapWeight_sqrt_bounds
  refine ⟨1/Real.sqrt 2+1+Real.sqrt (K:ℝ)/c,by positivity,?_⟩
  intro N r q k hk hkpos hq i
  let d:=gapSize k i
  have hdpos:=gapSize_pos hk hkpos i
  by_cases hd:K≤d
  · have H := hK N r q k hk hkpos hq i hd
    linarith [(abs_le.mp H).2,show 0≤Real.sqrt (K:ℝ)/c by positivity]
  · have hW := (hbound d hdpos).1
    have hwp := gapWeight_pos' hdpos
    have hS : Real.sqrt (d:ℝ)≤Real.sqrt (K:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp hd).le)
    have h1 : c≤Real.sqrt (K:ℝ)*gapWeight d := hW.trans (mul_le_mul_of_nonneg_right hS hwp.le)
    have h2 : localRatio N q k i≤Real.sqrt (K:ℝ)/c := by
      unfold localRatio
      rw [div_le_div_iff₀ hwp hc]
      exact (mul_le_mul_of_nonneg_right (jointLocal_le_one N q k i) hc.le).trans (by simpa using h1)
    linarith [show (0:ℝ)<1/Real.sqrt 2 by positivity]

#print axioms localRatio_relative
#print axioms localRatio_bounded
end
end PrimeOccupation
