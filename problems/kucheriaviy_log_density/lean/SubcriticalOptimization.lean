module
public import problems.kucheriaviy_log_density.lean.WeightedSpernerVectors
public import problems.kucheriaviy_log_density.lean.GeometricRankNormalization
public import problems.kucheriaviy_log_density.lean.GeometricDecomposition
public import problems.kucheriaviy_log_density.lean.GeometricRankFill

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter WeightedSperner
open scoped Topology

/-- Ratio of the unrestricted selected-prime product mass and the rough-core mass
to the actual truncated integer weight. -/
def selectedUpperFactor {d : ℕ} (z : ℝ) (p : Fin d→ℕ) (N : ℕ) : ℝ :=
  normalizer (selectedRatio z p) * roughMass z p N / totalWeight z N

/-- The matching product factor for a prescribed finite family of good rough cores. -/
def selectedLowerFactor {d : ℕ} (z : ℝ) (p : Fin d→ℕ) (N : ℕ) (B : Finset ℕ) : ℝ :=
  normalizer (selectedRatio z p) * (∑ b∈B,weight z b) / totalWeight z N

theorem maximumDensity_rank_upper {d N : ℕ} {p : Fin (d+1)→ℕ}
    (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
    {z U : ℝ} (hz : 0<z) (hq1 : ∀ i,selectedRatio z p i<1)
    (hU : ∀ k, normalizedRank (selectedRatio z p) k≤U) :
    maximumDensity z N≤selectedUpperFactor z p N*U := by
  let q := selectedRatio z p
  have hq0 : ∀ i,0<q i := fun i=>div_pos hz (by exact_mod_cast (hp i).pos)
  have hn := normalizer_pos q hq1
  have hmass : ∀ k,rankMass q k≤normalizer q*U := by
    intro k
    have hh := hU k
    change rankMass q k / normalizer q ≤ U at hh
    simpa [mul_comm] using (div_le_iff₀ hn).1 hh
  have hanti : ∀ E : Finset (Fin (d+1)→ℕ),
      (∀ e∈E,∀ f∈E,e≤f→e=f)→∑ e∈E,vectorWeight q e≤normalizer q*U :=
    fun E hE=>exponent_antichain_bound q hq0 E hE _ hmass
  have hh := maximum_selected_prime_upper hp hinj hz hanti N
  have hS : 0≤totalWeight z N := by
    unfold totalWeight
    exact sum_nonneg fun n _=>weight_nonneg hz.le n
  unfold maximumDensity selectedUpperFactor
  calc
    _ ≤ (normalizer q*U*roughMass z p N)/totalWeight z N :=
      div_le_div_of_nonneg_right hh hS
    _ = _ := by dsimp [q]; ring

theorem maximumDensity_rank_lower {d N Y k : ℕ} {p : Fin d→ℕ}
    (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
    (hY0 : 0<Y) (hY : ∀ i,p i≤Y) {z V : ℝ} (hz : 0<z)
    (hq1 : ∀ i,selectedRatio z p i<1) (B : Finset ℕ)
    (hB : ∀ b∈B,selectedRough p b ∧ b*Y^k≤N ∧ Omega b≤k)
    (hV : ∀ b∈B,V≤normalizedRank (selectedRatio z p) (k-Omega b)) :
    selectedLowerFactor z p N B*V≤maximumDensity z N := by
  let q := selectedRatio z p
  have hn := normalizer_pos q hq1
  have hv : ∀ b∈B,V*normalizer q≤rankMass q (k-Omega b) := by
    intro b hb
    have hh := hV b hb
    change V≤rankMass q (k-Omega b)/normalizer q at hh
    exact (le_div_iff₀ hn).1 hh
  have hh := primitive_selected_prime_lower hp hinj hY0 hY z B hB
  have hS : 0≤totalWeight z N := by
    unfold totalWeight
    exact sum_nonneg fun n _=>weight_nonneg hz.le n
  unfold maximumDensity selectedLowerFactor
  calc
    _ = (∑ b∈B,weight z b*(V*normalizer q))/totalWeight z N := by
      rw [←sum_mul]
      dsimp [q]; ring
    _ ≤ (∑ b∈B,weight z b*rankMass q (k-Omega b))/totalWeight z N := by
      apply div_le_div_of_nonneg_right _ hS
      exact sum_le_sum fun b hb=>mul_le_mul_of_nonneg_left (hv b hb) (weight_nonneg hz.le b)
    _ ≤ _ := div_le_div_of_nonneg_right hh hS

/-- Relative squeeze with asymptotically unit factors on both sides. -/
theorem tendsto_scaled_of_bounds {D s a b : ℕ→ℝ} {M : ℝ}
    (hs : ∀ᶠ n in atTop,0<s n)
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1))
    (hU : ∀ ε>0,∀ᶠ n in atTop,D n≤a n*((M+ε)*s n))
    (hL : ∀ ε>0,∀ᶠ n in atTop,b n*((M-ε)*s n)≤D n) :
    Tendsto (fun n=>D n/s n) atTop (𝓝 M) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu : Tendsto (fun n=>a n*(M+ε/2)) atTop (𝓝 (M+ε/2)) := by
    simpa using ha.mul tendsto_const_nhds
  have hl : Tendsto (fun n=>b n*(M-ε/2)) atTop (𝓝 (M-ε/2)) := by
    simpa using hb.mul tendsto_const_nhds
  filter_upwards [hs, hU (ε/2) (by linarith), hL (ε/2) (by linarith),
    Metric.tendsto_nhds.mp hu (ε/2) (by linarith),
    Metric.tendsto_nhds.mp hl (ε/2) (by linarith)] with n hsN huN hlN hua hla
  have hu' : D n/s n ≤ a n*(M+ε/2) := (div_le_iff₀ hsN).2 (by
    convert huN using 1; ring)
  have hl' : b n*(M-ε/2) ≤ D n/s n := (le_div_iff₀ hsN).2 (by
    convert hlN using 1; ring)
  rw [Real.dist_eq] at hua hla ⊢
  have hua' := abs_lt.mp hua
  have hla' := abs_lt.mp hla
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Reduction of a moving density limit to normalized geometric rank estimates.
All arithmetic cutoff and mass conditions are explicit. -/
theorem subcritical_scaled_limit (d Y : ℕ→ℕ) (p : ∀ N, Fin (d N+1)→ℕ)
    (z s : ℕ→ℝ) (B : ℕ→Finset ℕ) {M : ℝ}
    (hp : ∀ N i,(p N i).Prime) (hinj : ∀ N,Function.Injective (p N))
    (hz : ∀ N,0<z N) (hq1 : ∀ N i,selectedRatio (z N) (p N) i<1)
    (hY0 : ∀ᶠ N in atTop,0<Y N) (hY : ∀ᶠ N in atTop,∀ i,p N i≤Y N)
    (hBrough : ∀ᶠ N in atTop,∀ b,b∈B N→selectedRough (p N) b)
    (hs : ∀ᶠ N in atTop,0<s N)
    (hα : Tendsto (fun N=>selectedUpperFactor (z N) (p N) N) atTop (𝓝 1))
    (hβ : Tendsto (fun N=>selectedLowerFactor (z N) (p N) N (B N)) atTop (𝓝 1))
    (hU : ∀ ε>0,∀ᶠ N in atTop,∀ k,
      normalizedRank (selectedRatio (z N) (p N)) k≤(M+ε)*s N)
    (hL : ∀ ε>0,∀ᶠ N in atTop,∃ k,∀ b∈B N,
      b*(Y N)^k≤N ∧ Omega b≤k ∧
        (M-ε)*s N≤normalizedRank (selectedRatio (z N) (p N)) (k-Omega b)) :
    Tendsto (fun N=>maximumDensity (z N) N/s N) atTop (𝓝 M) := by
  apply tendsto_scaled_of_bounds hs hα hβ
  · intro ε hε
    filter_upwards [hU ε hε] with N h
    exact maximumDensity_rank_upper (hp N) (hinj N) (hz N) (hq1 N) h
  · intro ε hε
    filter_upwards [hL ε hε,hY0,hY,hBrough] with N h hY0N hYN hBroughN
    obtain ⟨k,hk⟩ := h
    exact maximumDensity_rank_lower (hp N) (hinj N) hY0N hYN (hz N) (hq1 N) (B N)
      (fun b hb=>⟨hBroughN b hb,(hk b hb).1,(hk b hb).2.1⟩)
      (fun b hb=>(hk b hb).2.2)

end
end Kucheriaviy
