module
public import problems.erdos_prime_occupation.lean.WindowMean
public import problems.erdos_prime_occupation.lean.RelativeNormal
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def jointLocal (N:ℕ) {r:ℕ} (q:Fin r→modelPrimes N) (k:Fin r→ℕ) (i:Fin r) : ℝ :=
  eventProb (openCountEvent (modelPrimes N) (prevValue (fun j=>(q j).val) i)
    (q i).val (gapSize k i-1))

theorem jointLocal_relative (hM:MertensRecipQuant) (hL:AuldNeammaneeLocal)
    (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ, ∀ (N r:ℕ) (q:Fin r→modelPrimes N) (k:Fin r→ℕ),
      StrictMono k → (∀i,0 < k i)→q∈admissibleTuples (modelPrimes N) k →
      ∀ i, K≤gapSize k i →
      |Real.sqrt (2*Real.pi*(gapSize k i:ℝ))*jointLocal N q k i-1|≤ε := by
  obtain ⟨D,hD,hmean⟩:=intervalMean_near_gap hM
  let B:=D+squareRecipBound+1
  have hB:0≤B := by dsimp [B]; linarith [squareRecipBound_nonneg]
  obtain ⟨K,hK⟩:=relative_Normal_uniform B ε hB hε
  refine ⟨max K (⌈2*B+2⌉₊),?_⟩
  intro N r q k hk hkpos hq i hi
  let d:=gapSize k i
  let a:=prevValue (fun j=>(q j).val) i
  let b:=(q i).val
  let μ:=intervalMean (modelPrimes N) a b
  let V:=intervalVariance (modelPrimes N) a b
  have hdpos : 0<d := by dsimp [d,gapSize]; exact Nat.sub_pos_of_lt (prevValue_lt k hk hkpos i)
  have hdB : 2*B+2≤(d:ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hi))
  have hμ : |μ-(d:ℝ)|≤D := hmean N r q k hk hkpos hq i
  have hμ' : |μ-(d:ℝ)|≤B := hμ.trans (by dsimp [B]; linarith [squareRecipBound_nonneg])
  have hV : |V-(d:ℝ)|≤B := by
    calc
      _ = |(V-μ)+(μ-(d:ℝ))| := by ring_nf
      _ ≤ |V-μ|+|μ-(d:ℝ)| := abs_add_le _ _
      _ ≤ squareRecipBound+D := add_le_add (by rw [abs_sub_comm]; exact interval_variance_diff_le _ _ _) hμ
      _ ≤ B := by dsimp [B]; linarith
  have hVpos:1≤V := by linarith [(abs_le.mp hV).1]
  have hm: |((d-1:ℕ):ℝ)-(d:ℝ)|≤B := by
    rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    norm_num
    dsimp [B]; linarith [squareRecipBound_nonneg]
  have hcard := interval_mean_le_card_half (modelPrimes N) (fun _ hp=>(mem_modelPrimes.mp hp).1) a b
  have hmcard : d-1≤(intervalPrimes (modelPrimes N) a b).card := by
    have H:(d:ℝ)≤((intervalPrimes (modelPrimes N) a b).card:ℝ) := by
      linarith [(abs_le.mp hμ').1]
    exact (Nat.sub_le _ _).trans (by exact_mod_cast H)
  exact hK d (le_trans (le_max_left _ _) hi) hdpos μ V ((d-1:ℕ):ℝ)
    (jointLocal N q k i) hμ' hV hm hVpos (hL _ (fun _ hp=>(mem_modelPrimes.mp hp).1) a b (d-1) hVpos hmcard)

#print axioms jointLocal_relative
end
end PrimeOccupation

