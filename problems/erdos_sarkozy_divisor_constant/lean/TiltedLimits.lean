module
public import problems.erdos_sarkozy_divisor_constant.lean.ProfileSample
public import problems.erdos_sarkozy_divisor_constant.lean.WeightedProfiles
public import Mathlib.Analysis.PSeries
@[expose] public section

namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Topology


/-- A common error constant, independent of the actual finite pool. -/
theorem tilt_mean_error_uniform : ∃ C:ℝ,0≤C ∧ ∀ (P:Finset ℕ) (r c:ℕ→ℝ),
    (∀ p∈P,0<p)→(∀ p∈P,0<r p ∧ r p≤1)→(∀ p∈P,0≤c p ∧ c p≤1)→
    0≤(∑ p∈P,c p*r p/p)-meanSum P (profileTilted r) c ∧
    (∑ p∈P,c p*r p/p)-meanSum P (profileTilted r) c≤C := by
  let C := ∑' p:ℕ, (1:ℝ)/(p:ℝ)^2
  have hs : Summable (fun p:ℕ=>(1:ℝ)/(p:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hnon : ∀ p:ℕ,0≤(1:ℝ)/(p:ℝ)^2 := fun p=>by positivity
  refine ⟨C,tsum_nonneg hnon,?_⟩
  intro P r c hp hr hc
  have hterm : ∀ p∈P,0≤c p*r p/p-c p*profileTilted r p ∧
      c p*r p/p-c p*profileTilted r p≤(1:ℝ)/(p:ℝ)^2 := by
    intro p h
    have H : 0<(p:ℝ) := by exact_mod_cast hp p h
    have H' := hr p h
    have J := hc p h
    have heq : c p*r p/p-c p*profileTilted r p = c p*(r p)^2/(p*(p+r p)) := by
      unfold profileTilted
      have hden : 0<(p:ℝ)+r p := add_pos H H'.1
      field_simp [H.ne',hden.ne']
      ring
    rw [heq]
    refine ⟨div_nonneg (mul_nonneg J.1 (sq_nonneg _)) (mul_nonneg H.le (add_nonneg H.le H'.1.le)),?_⟩
    have hnum : c p*(r p)^2≤1 := by
      have H2 : (r p)^2≤1 := by nlinarith only [H'.1,H'.2,mul_nonneg H'.1.le (sub_nonneg.mpr H'.2)]
      exact (mul_le_of_le_one_left (sq_nonneg _) J.2).trans H2
    have hden : (p:ℝ)^2≤p*(p+r p) := by nlinarith only [mul_nonneg H.le H'.1.le]
    exact (div_le_div_of_nonneg_right hnum (mul_nonneg H.le (add_nonneg H.le H'.1.le))).trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos H) hden)
  rw [meanSum,←sum_sub_distrib]
  exact ⟨sum_nonneg (fun p h=>(hterm p h).1),(sum_le_sum (fun p h=>(hterm p h).2)).trans (hs.sum_le_tsum P (fun p _=>hnon p))⟩

noncomputable def samplePool (v:ℝ) (n:ℕ) := primeSet (v*ell n)

theorem samplePool_mem {v:ℝ} {n p:ℕ} (hn:3≤n) (hv:0≤v) (hv1:v≤1)
    (hp:p∈samplePool v n) : Nat.Prime p ∧ 3≤p ∧ p≤n := by
  have hL:=ell_pos_of_three_le hn
  have H := (mem_primeSet_iff (mul_nonneg hv hL.le)).mp hp
  refine ⟨H.1,H.2.1,?_⟩
  by_contra! h
  have J := ell_strictMono (by omega : 2≤n) h
  have K := mul_le_of_le_one_left hL.le hv1
  linarith [H.2.2]

theorem profileTilt_bounds {a v:ℝ} (ha:IsRoot a) {n p:ℕ} (hn:3≤n) (hv:0≤v) (hv1:v≤1)
    (hp:p∈samplePool v n) : 0<profileTilt a n p ∧ profileTilt a n p≤1 := by
  have H := samplePool_mem hn hv hv1 hp
  have J := sampleCoordinate_bounds H.2.1 H.2.2
  refine ⟨exp_pos _,?_⟩
  unfold profileTilt rho
  rw [Real.exp_le_one_iff]
  have ha0:0≤a:=by linarith [ha.1]
  have K := mul_le_of_le_one_right ha0 J.2
  linarith [ha.2.1]

theorem sample_tilt_mean_one (hm:PublishedMertens) {a v:ℝ} (ha:IsRoot a)
    (hv:0≤v) (hv1:v≤1) :
    Tendsto (fun n=>meanSum (samplePool v n) (profileTilted (profileTilt a n)) (fun _=>1)/ell n)
      atTop (𝓝 (profileCum a v)) := by
  obtain ⟨C,hC,herr⟩:=tilt_mean_error_uniform
  have H := rho_weighted_tendsto hm ha ell_top (Eventually.of_forall (fun _=>⟨hv,hv1⟩)) tendsto_const_nhds
  have hC0 : Tendsto (fun n=>C/ell n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ell_top
  have hlo := H.sub hC0
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo H
  all_goals
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    have hL:=ell_pos_of_three_le hn
    have H := herr (samplePool v n) (profileTilt a n) (fun _=>1)
      (fun p hp=>(samplePool_mem hn hv hv1 hp).1.pos) (fun p hp=>profileTilt_bounds ha hn hv hv1 hp) (by simp)
    have heq : (∑ p∈samplePool v n,1*profileTilt a n p/p)=weightedPrimeSum (ell n) v (rho a) := by
      unfold samplePool weightedPrimeSum profileTilt sampleCoordinate
      apply sum_congr rfl
      intro p hp
      ring
    rw [heq] at H
  · rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith [H.2]) hL.le
  · exact div_le_div_of_nonneg_right (by linarith [H.1]) hL.le

theorem sample_tilt_mean_moment (hm:PublishedMertens) {a v:ℝ} (ha:IsRoot a)
    (hv:0≤v) (hv1:v≤1) :
    Tendsto (fun n=>meanSum (samplePool v n) (profileTilted (profileTilt a n)) (sampleCoordinate n)/ell n)
      atTop (𝓝 (profileFirst a v)) := by
  obtain ⟨C,hC,herr⟩:=tilt_mean_error_uniform
  have H := moment_weighted_tendsto hm ha ell_top (Eventually.of_forall (fun _=>⟨hv,hv1⟩)) tendsto_const_nhds
  have hC0 : Tendsto (fun n=>C/ell n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ell_top
  have hlo := H.sub hC0
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo H
  all_goals
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    have hL:=ell_pos_of_three_le hn
    have H := herr (samplePool v n) (profileTilt a n) (sampleCoordinate n)
      (fun p hp=>(samplePool_mem hn hv hv1 hp).1.pos) (fun p hp=>profileTilt_bounds ha hn hv hv1 hp)
      (fun p hp=>let J:=samplePool_mem hn hv hv1 hp; sampleCoordinate_bounds J.2.1 J.2.2)
    have heq : (∑ p∈samplePool v n,sampleCoordinate n p*profileTilt a n p/p)=
        weightedPrimeSum (ell n) v (fun u=>u*rho a u) := by
      unfold samplePool weightedPrimeSum profileTilt sampleCoordinate
      apply sum_congr rfl
      intro p hp
      ring
    rw [heq] at H
  · rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith [H.2]) hL.le
  · exact div_le_div_of_nonneg_right (by linarith [H.1]) hL.le

end ErdosSarkozySharp
