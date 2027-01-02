module

public import problems.erdos_gpf_exponent_irrationality.lean.Defs
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace ErdosGPF

open Finset Filter
open scoped Topology

noncomputable def residueSum (f : ℕ → ℝ) (M r X : ℕ) : ℝ :=
  ∑ k ∈ (range (X+1)).filter (fun k => k % M = r), f k

noncomputable def progSum (f : ℕ → ℝ) (M s N : ℕ) : ℝ :=
  ∑ i ∈ range N, f (M*i+s)

private theorem filter_residue_eq_image (M s N : ℕ) (hM : 0 < M) :
    (range (M*N+s+1)).filter (fun k => k%M=s%M) =
      (range (N+s/M+1)).image (fun i => M*i+s%M) := by
  classical
  ext k
  simp only [mem_filter,mem_range,mem_image]
  constructor
  · intro hk
    refine ⟨k/M,?_,?_⟩
    · have hdivk := Nat.mod_add_div k M
      have hdivs := Nat.mod_add_div s M
      have hmul : M*(k/M) ≤ M*(N+s/M) := by
        rw [mul_add]
        omega
      exact Nat.lt_succ_iff.mpr (Nat.le_of_mul_le_mul_left hmul hM)
    · rw [← hk.2,Nat.add_comm]
      exact Nat.mod_add_div k M
  · rintro ⟨i,hi,rfl⟩
    have him : M*i ≤ M*(N+s/M) := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hi)
    have hdivs := Nat.mod_add_div s M
    have hh : M*i+s%M≤M*N+s := by rw [mul_add] at him; omega
    refine ⟨by omega,?_⟩
    simp

theorem residueSum_eq_prefix_prog (f : ℕ → ℝ) (M s N : ℕ) (hM : 0 < M) :
    residueSum f M (s%M) (M*N+s) =
      progSum f M (s%M) (s/M) + progSum f M s (N+1) := by
  classical
  have hinj : Function.Injective (fun i : ℕ => M*i+s%M) := by
    intro a b hab
    change M*a+s%M=M*b+s%M at hab
    exact Nat.eq_of_mul_eq_mul_left hM (by omega)
  unfold residueSum progSum
  rw [filter_residue_eq_image M s N hM, sum_image hinj.injOn]
  rw [show N+s/M+1=s/M+(N+1) by omega, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i hi
  congr 1
  rw [mul_add]
  have H := Nat.mod_add_div s M
  omega


private theorem progression_tendsto_atTop (M s : ℕ) (hM : 0 < M) :
    Tendsto (fun N : ℕ => M*N+s) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro a
  filter_upwards [eventually_ge_atTop a] with N hN
  exact hN.trans ((Nat.le_mul_of_pos_left N hM).trans (Nat.le_add_right _ _))

private theorem ratio_tendsto (M s : ℕ) :
    Tendsto (fun N : ℕ => ((M*N+s:ℕ):ℝ)/((N+1:ℕ):ℝ)) atTop (𝓝 (M:ℝ)) := by
  have H := (tendsto_const_div_atTop_nhds_zero_nat ((s:ℝ)-M)).comp (tendsto_add_atTop_nat 1)
  have H' := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (M:ℝ)) atTop (𝓝 (M:ℝ))).add H
  rw [add_zero] at H'
  apply H'.congr
  intro N
  push_cast
  dsimp
  have hn : (N:ℝ)+1≠0 := by positivity
  field_simp
  push_cast
  ring

private theorem prefix_div_zero (C : ℝ) :
    Tendsto (fun N : ℕ => C/((N+1:ℕ):ℝ)) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)

private theorem progAverage_exact (f : ℕ → ℝ) (M s N : ℕ) (hM : 0 < M) (hN : 0<N) :
    progSum f M s (N+1)/((N+1:ℕ):ℝ) =
      (residueSum f M (s%M) (M*N+s)/((M*N+s:ℕ):ℝ)) *
        (((M*N+s:ℕ):ℝ)/((N+1:ℕ):ℝ)) -
      progSum f M (s%M) (s/M)/((N+1:ℕ):ℝ) := by
  rw [residueSum_eq_prefix_prog f M s N hM]
  have hX : ((M*N+s:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show M*N+s≠0 by positivity)
  have hN' : ((N+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem progMean_of_residueMean (f : ℕ → ℝ) (M s : ℕ) (hM : 0 < M) (c : ℝ)
    (h : Tendsto (fun X : ℕ => residueSum f M (s%M) X/(X:ℝ)) atTop (𝓝 (c/(M:ℝ)))) :
    Tendsto (fun N : ℕ => progSum f M s N/(N:ℝ)) atTop (𝓝 c) := by
  have H := h.comp (progression_tendsto_atTop M s hM)
  have H' := (H.mul (ratio_tendsto M s)).sub (prefix_div_zero (progSum f M (s%M) (s/M)))
  have he : c/(M:ℝ)*(M:ℝ)-0=c := by
    have hm : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
    field_simp
    simp
  rw [he] at H'
  apply (tendsto_add_atTop_iff_nat 1).1
  apply H'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact (progAverage_exact f M s N hM hN).symm

theorem progLower_of_residueLower (f : ℕ → ℝ) (M s : ℕ) (hM : 0 < M) (c d : ℝ) (hd : d<c)
    (h : ∀ᶠ X in atTop, c/(M:ℝ) ≤ residueSum f M (s%M) X/(X:ℝ)) :
    ∀ᶠ N in atTop, d ≤ progSum f M s N/(N:ℝ) := by
  have H := (progression_tendsto_atTop M s hM).eventually h
  have H' := ((ratio_tendsto M s).const_mul (c/(M:ℝ))).sub (prefix_div_zero (progSum f M (s%M) (s/M)))
  have he : c/(M:ℝ)*(M:ℝ)-0=c := by
    have hm : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
    field_simp
    simp
  rw [he] at H'
  have Hlow := H'.eventually (lt_mem_nhds hd)
  have HH : ∀ᶠ N : ℕ in atTop, d ≤ progSum f M s (N+1)/((N+1:ℕ):ℝ) := by
    filter_upwards [H,Hlow,eventually_gt_atTop (0:ℕ)] with N hN hD hpos
    rw [progAverage_exact f M s N hM hpos]
    refine hD.le.trans ?_
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right hN (by positivity)) _
  rcases eventually_atTop.1 HH with ⟨K,hK⟩
  apply eventually_atTop.2
  refine ⟨K+1,?_⟩
  intro N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
  exact hK n (by omega)

end ErdosGPF
