module

public import problems.sullivan_watling_divisibility.lean.FixedCount
public import problems.sullivan_watling_divisibility.lean.CountBridge
public import problems.sullivan_watling_divisibility.lean.Characterization
public import problems.sullivan_watling_divisibility.lean.MeanCertificateBridge
public import problems.sullivan_watling_divisibility.lean.DivPairsCountFinal

@[expose] public section
open Filter Finset
open scoped Topology BigOperators
namespace SullivanMean
noncomputable def fixedLimit (i : ℕ) : ℝ :=
  ((i+2).totient:ℝ)/(i+2:ℕ) * inner (i+2)

theorem cterm_eq (q i : ℕ) :
    SullivanFixed.cterm q i = (q.totient:ℝ)/q * term q (i+1) := by
  unfold SullivanFixed.cterm term
  push_cast
  rfl

theorem fixedLimit_tendsto (i : ℕ) :
    Tendsto (SullivanMeanLimit.countFunction i) atTop (𝓝 (fixedLimit i)) := by
  let q := i+2
  have hq : 2≤q := by dsimp [q]; omega
  have hs : Summable (SullivanFixed.cterm q) := by
    rw [show SullivanFixed.cterm q = (fun j => (q.totient:ℝ)/q * term q (j+1)) from funext (cterm_eq q)]
    exact (inner_summable q (by omega)).mul_left ((q.totient:ℝ)/q)
  have he : (∑' j,SullivanFixed.cterm q j) = fixedLimit i := by
    simp_rw [cterm_eq]
    rw [tsum_mul_left]
    rfl
  rw [←he]
  exact SullivanFixed.f_tendsto q hq hs

theorem fixedLimit_div (i : ℕ) :
    fixedLimit i / ((i+2:ℕ):ℝ) = outer (i+2) := by
  unfold fixedLimit outer
  have h : (0:ℝ)<(i+2:ℕ) := by positivity
  field_simp

theorem average_limit_exact :
    Tendsto (SullivanMeanLimit.average SullivanMeanLimit.countFunction) atTop (𝓝 Cmean) := by
  have H := SullivanMeanLimit.average_limit SullivanMeanLimit.countFunction fixedLimit
    (fun i k=>SullivanFixed.f_bound (i+2) k (by omega)) fixedLimit_tendsto
  simpa only [fixedLimit_div,Cmean] using H

noncomputable def actualAverage (n : ℕ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ k∈range n, (DivPairs.v (k+1):ℝ)/(k+1:ℕ)

theorem actual_average_limit_of_characterization
    (H : ∀ N q b, 1 < q → q < b → b < N →
      ((N/q)*(N/b)=N*(N/(Nat.lcm q b)) ↔ q ∣ N ∧ q.Coprime b ∧ q ∣ N/b)) :
    Tendsto actualAverage atTop (𝓝 Cmean) := by
  apply average_limit_exact.congr
  intro n
  exact SullivanMeanLimit.literal_average_eq n H

theorem mean_strict_upper : Cmean < (14387:ℝ)/100000 := by
  exact certified_mean_upper.trans_lt (by norm_num)

theorem actual_mean_of_characterization
    (H : ∀ N q b, 1 < q → q < b → b < N →
      ((N/q)*(N/b)=N*(N/(Nat.lcm q b)) ↔ q ∣ N ∧ q.Coprime b ∧ q ∣ N/b)) :
    Tendsto actualAverage atTop (𝓝 Cmean) ∧ Cmean < (14387:ℝ)/100000 :=
  ⟨actual_average_limit_of_characterization H, mean_strict_upper⟩
theorem actual_average_limit : Tendsto actualAverage atTop (𝓝 Cmean) :=
  actual_average_limit_of_characterization
    (fun _N _q _b hq hb hN=>SullivanMeanLimit.independence_iff hq hb hN)

theorem actual_mean : Tendsto actualAverage atTop (𝓝 Cmean) ∧
    Cmean < (14387:ℝ)/100000 :=
  ⟨actual_average_limit,mean_strict_upper⟩
end SullivanMean
