module
public import problems.erdos_sarkozy_divisor_constant.lean.PrimeCut
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- Uniform interval estimate, allowing both endpoints. -/
theorem neg_bin_harmonic_uniform (hm:PublishedMertens) :
    ∃ B:ℝ,0≤B ∧ ∀ {l u:ℝ},0≤l→l≤u→∀ bin:Finset ℕ,
    (∀ p∈bin,Nat.Prime p ∧ 3≤p ∧ l≤ell p ∧ ell p≤u)→
    ∑p∈bin,(1:ℝ)/p≤u-l+B := by
  obtain ⟨C,hC,hM⟩:=prime_cut_harmonic_uniform hm
  refine ⟨2*C+1,by positivity,?_⟩
  intro l u hl hlu bin hbin
  let P:= (primeCut u).primesLE.filter (fun p=>3≤p)
  have hP:bin⊆P:=by
    intro p hp
    obtain ⟨hprime,hp3,_,hpu⟩:=hbin p hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(primeCut_iff (by omega) (hl.trans hlu)).mpr hpu,hprime⟩,hp3⟩
  have hU:=abs_le.mp (hM u (hl.trans hlu))
  change -C≤(∑p∈P,(1:ℝ)/p)-u ∧ (∑p∈P,(1:ℝ)/p)-u≤C at hU
  by_cases h:l<1
  · have H:=sum_le_sum_of_subset_of_nonneg hP (fun p _ _=>show 0≤(1:ℝ)/p by positivity)
    linarith [hU.2]
  · have hL:0≤l-1:=by linarith
    let Q:=(primeCut (l-1)).primesLE.filter (fun p=>3≤p)
    have hQP:Q⊆P:=by
      intro p hp
      obtain ⟨hp0,hp3⟩:=mem_filter.mp hp
      obtain ⟨hpL,hprime⟩:=Nat.mem_primesLE.mp hp0
      have hh:ell p≤l-1:=(primeCut_iff (by omega) hL).mp hpL
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(primeCut_iff (by omega) (hl.trans hlu)).mpr (by linarith),hprime⟩,hp3⟩
    have hsub:bin⊆P\Q:=by
      intro p hp
      refine mem_sdiff.mpr ⟨hP hp,?_⟩
      intro hpQ
      have hp3:3≤p:=(hbin p hp).2.1
      have hpL:ell p≤l-1:=(primeCut_iff (by omega) hL).mp (Nat.mem_primesLE.mp (mem_filter.mp hpQ).1).1
      linarith [(hbin p hp).2.2.1]
    have H:=sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>show 0≤(1:ℝ)/p by positivity)
    have hQ:=abs_le.mp (hM (l-1) hL)
    change -(C)≤(∑p∈Q,(1:ℝ)/p)-(l-1) ∧ (∑p∈Q,(1:ℝ)/p)-(l-1)≤C at hQ
    have hsplit:=sum_sdiff hQP (f:=fun p:ℕ=>(1:ℝ)/p)
    linarith [hU.2,hQ.1]
#print axioms neg_bin_harmonic_uniform
end ErdosSarkozySharp
