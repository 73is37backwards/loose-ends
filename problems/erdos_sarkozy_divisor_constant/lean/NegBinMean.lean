module
public import problems.erdos_sarkozy_divisor_constant.lean.NegBinHarmonic
public import problems.erdos_sarkozy_divisor_constant.lean.NegProfileMean
public import problems.erdos_sarkozy_divisor_constant.lean.NegShellCore
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- Uniform count of rough numbers whose global log-log bin holds at least B prime factors. -/
theorem neg_bin_bad_mean (hm:PublishedMertens) :
    ∃ K>0, ∀ {N y:ℕ},2≤y→y≤N→∀ {C:ℝ},1<C→∀ k B:ℕ,
    (((Icc 1 N).filter (fun a=>(∀p∈a.primeFactors,y<p)∧
      B≤(a.primeFactors.filter (fun p=>negBin C p=k)).card)).card:ℝ)≤
      K*C*(N:ℝ)/((2:ℝ)^B*log (y:ℝ)) := by
  obtain ⟨K,hK,hM⟩:=neg_profile_bad_mean hm
  obtain ⟨E,hE,hH⟩:=neg_bin_harmonic_uniform hm
  refine ⟨K*exp E,mul_pos hK (exp_pos _),?_⟩
  intro N y hy hyN C hC k B
  let bin:=N.primesLE.filter (fun p=>3≤p∧negBin C p=k)
  have hc:0<log C:=log_pos hC
  have hbin:∀p∈bin,Nat.Prime p ∧ 3≤p ∧ k*log C≤ell p ∧ ell p≤(k+1:ℝ)*log C:=by
    intro p hp
    obtain ⟨hP,hp3,hk⟩:=mem_filter.mp hp
    have hP':Nat.Prime p:=(Nat.mem_primesLE.mp hP).2
    have hlow:0≤ell p/log C:=div_nonneg (ell_nonneg_of_three hp3) hc.le
    have H:=Nat.floor_le hlow
    have J:=Nat.lt_floor_add_one (ell p/log C)
    change (negBin C p:ℝ)≤ell p/log C at H
    change ell p/log C < (negBin C p:ℝ)+1 at J
    rw [hk] at H J
    exact ⟨hP',hp3,(le_div_iff₀ hc).mp H,((div_lt_iff₀ hc).mp J).le⟩
  have hH':=hH (l:=(k:ℝ)*log C) (u:=((k:ℝ)+1)*log C) (by positivity)
    (by nlinarith) bin hbin
  have hbinexp:exp (∑p∈bin,(1:ℝ)/p)≤C*exp E:=by
    rw [←exp_log (show 0<C by linarith),←exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hfilter:(Icc 1 N).filter (fun a=>(∀p∈a.primeFactors,y<p)∧
      B≤(a.primeFactors.filter (fun p=>negBin C p=k)).card)=
    (Icc 1 N).filter (fun a=>(∀p∈a.primeFactors,y<p)∧
      B≤(a.primeFactors∩bin).card):=by
    ext a
    simp only [mem_filter]
    constructor <;> rintro ⟨ha,hr,hB⟩ <;> refine ⟨ha,hr,?_⟩
    all_goals
      have he:a.primeFactors.filter (fun p=>negBin C p=k)=a.primeFactors∩bin:=by
        ext p
        simp only [mem_filter,mem_inter,bin]
        constructor
        · rintro ⟨hp,hk⟩
          have hpD:=Nat.mem_primeFactors.mp hp
          have hpn:=Nat.le_of_dvd (show 0<a from (mem_Icc.mp ha).1) hpD.2.1
          exact ⟨hp,Nat.mem_primesLE.mpr ⟨hpn.trans (mem_Icc.mp ha).2,hpD.1⟩,by have :=hr p hp; omega,hk⟩
        · rintro ⟨hp,_,_,hk⟩
          exact ⟨hp,hk⟩
      simpa only [←he] using hB
  rw [hfilter]
  have H:=hM hy hyN bin B
  have hh:0<(2:ℝ)^B*log (y:ℝ):=mul_pos (by positivity) (log_pos (by exact_mod_cast (show 1<y by omega)))
  calc
    _≤_:=H
    _≤(K*(C*exp E)*(N:ℝ))/((2:ℝ)^B*log (y:ℝ)):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbinexp hK.le) (by positivity)) hh.le
    _=_:=by ring
#print axioms neg_bin_bad_mean
end ErdosSarkozySharp
