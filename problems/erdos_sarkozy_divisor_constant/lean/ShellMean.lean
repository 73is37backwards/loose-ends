module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellEuler
public import problems.erdos_sarkozy_divisor_constant.lean.SameCutoffSummatory
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

noncomputable def shellInverse (β lam s:ℝ) (y a:ℕ) : ℝ :=
  exp (-s*∑p∈a.primeFactors,ampLog y.primesLE (dilationWeight β lam y) p)

theorem shell_amp_nonneg {β lam:ℝ} (hlam:0≤lam) (y p:ℕ) :
    0≤ampLog y.primesLE (dilationWeight β lam y) p := by
  unfold ampLog
  split_ifs with hp
  · have hpP:Nat.Prime p:=(Nat.mem_primesLE.mp hp).2
    have hp2:(2:ℝ)≤p:=by exact_mod_cast hpP.two_le
    exact log_nonneg (by nlinarith [(dilationWeight_bounds (β:=β) (n:=y) hlam hpP).1])
  · rfl

theorem shell_inverse_bounds {β lam s:ℝ} (hlam:0≤lam) (hs:0≤s) (y a:ℕ) :
    0≤shellInverse β lam s y a ∧ shellInverse β lam s y a≤1 := by
  unfold shellInverse
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sum_nonneg (fun p _=>shell_amp_nonneg hlam y p)))⟩

theorem shell_inverse_dvd {β lam s:ℝ} (hlam:0≤lam) (hs:0≤s) (y:ℕ)
    {a b:ℕ} (hb:0<b) (hab:a∣b) :
    shellInverse β lam s y b≤shellInverse β lam s y a := by
  unfold shellInverse
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  exact sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hab hb.ne') (fun p _ _=>shell_amp_nonneg hlam y p)

theorem shell_inverse_mean (hm:PublishedMertens) {β lam K:ℝ} (hβ:0<β) (hlam:0<lam)
    (hlam1:lam≤1) (hK:1/β<K) :
    ∃ C>0, ∃ s₀>0, ∀ {s:ℝ},0<s→s≤s₀→∀ {N y:ℕ},3≤y→y≤N→
      (∑a∈Icc 1 N,shellInverse β lam s y a) ≤
        C*exp (K/s)*(N:ℝ)/log (y:ℝ) := by
  obtain ⟨C,hC,s₀,hs₀,hE⟩:=shell_euler hm hβ hlam hlam1 hK
  have hc:0<sameCutoffMeanConstant:=by
    unfold sameCutoffMeanConstant
    linarith [log_nonneg (show (1:ℝ)≤4 by norm_num)]
  refine ⟨sameCutoffMeanConstant*C,mul_pos hc hC,s₀,hs₀,?_⟩
  intro s hs hs0 N y hy hyN
  let f:=shellInverse β lam s y
  let z:=fun p:ℕ=>exp (-s*ampLog y.primesLE (dilationWeight β lam y) p)
  have he:∀ a,f a=∏p∈a.primeFactors,z p:=by
    intro a
    unfold f shellInverse z
    rw [←exp_sum,←Finset.mul_sum]
  have hprod:∑a∈Icc 1 N,f a/(a:ℝ)≤
      ∏p∈N.primesLE,(1+z p/((p:ℝ)-1)):=by
    simp_rw [he]
    exact weighted_harmonic_le N z (fun _ _=>(exp_pos _).le)
  have hsum:=divisor_monotone_sum_le f (show 2≤N by omega)
    (fun a=>(shell_inverse_bounds hlam.le hs.le y a).1)
    (fun a=>(shell_inverse_bounds hlam.le hs.le y a).2)
    (by simp [f,shellInverse])
    (fun {_ _} _ hb hab=>shell_inverse_dvd hlam.le hs.le y hb hab)
  have hNlog:0<log (N:ℝ):=log_pos (by exact_mod_cast (show 1<N by omega))
  change (∑a∈Icc 1 N,f a)≤_
  calc
    _≤sameCutoffMeanConstant*(N:ℝ)/log (N:ℝ)*(∑a∈Icc 1 N,f a/(a:ℝ)):=hsum
    _≤sameCutoffMeanConstant*(N:ℝ)/log (N:ℝ)*(C*exp (K/s)*(log (N:ℝ)/log (y:ℝ))):=
      mul_le_mul_of_nonneg_left (hprod.trans (hE hs hs0 hy hyN)) (by positivity)
    _=_:=by field_simp [hNlog.ne']
#print axioms shell_inverse_mean
end ErdosSarkozySharp
