module
public import problems.erdos_sarkozy_divisor_constant.lean.NegProducts
public import problems.erdos_sarkozy_divisor_constant.lean.PrimeCut
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

noncomputable def negPool (C:ℝ) (j:ℕ) : Finset ℕ :=
  ((primeCut (log (2*negS j))).primesLE.filter (fun p=>3≤p)) \
    ((primeCut (log (2*negS j/C))).primesLE.filter (fun p=>3≤p))

theorem neg_pool_spec {C:ℝ} {j p:ℕ} (hC:1<C) (hz:1≤2*negS j/C) :
    p∈negPool C j ↔ Nat.Prime p ∧ 3≤p ∧ 2*negS j/C<log (p:ℝ) ∧ log (p:ℝ)≤2*negS j := by
  have hC0:0<C:=by linarith
  have hz':1≤2*negS j:=by
    have H: C≤2*negS j:=by simpa using (le_div_iff₀ hC0).mp hz
    linarith
  have hlog:0≤log (2*negS j/C):=log_nonneg hz
  have hlog':0≤log (2*negS j):=log_nonneg hz'
  simp only [negPool,Finset.mem_sdiff,mem_filter,Nat.mem_primesLE]
  constructor
  · intro ⟨⟨⟨hpU,hp⟩,hp3⟩,hnot⟩
    have hpL:¬p≤primeCut (log (2*negS j/C)):=fun h=>hnot ⟨⟨h,hp⟩,hp3⟩
    have hp2:2≤p:=by omega
    have hpos:0<log (p:ℝ):=log_pos (by exact_mod_cast (show 1<p by omega))
    have h1:=not_le.mp (fun h=>hpL ((primeCut_iff hp2 hlog).mpr h))
    have h2:ell p≤log (2*negS j):=(primeCut_iff hp2 hlog').mp hpU
    have h1':2*negS j/C<log (p:ℝ):= (log_lt_log_iff (by positivity) hpos).mp h1
    have h2':log (p:ℝ)≤2*negS j:=(log_le_log_iff hpos (by positivity)).mp h2
    exact ⟨hp,hp3,h1',h2'⟩
  · intro ⟨hp,hp3,hl,hu⟩
    have hp2:2≤p:=by omega
    have hpos:0<log (p:ℝ):=log_pos (by exact_mod_cast (show 1<p by omega))
    have h1:log (2*negS j/C)<ell p:=log_lt_log (by positivity) hl
    have h2:ell p≤log (2*negS j):=log_le_log hpos hu
    refine ⟨⟨⟨(primeCut_iff hp2 hlog').mpr h2,hp⟩,hp3⟩,?_⟩
    intro h
    exact (not_le_of_gt h1) ((primeCut_iff hp2 hlog).mp h.1.1)

theorem neg_pool_harmonic (hm:PublishedMertens) :
    ∃ K:ℝ,0≤K ∧ ∀ {C:ℝ} {j:ℕ},1<C→1≤2*negS j/C→
      log C-K≤∑p∈negPool C j,(1:ℝ)/(p:ℝ) := by
  obtain ⟨K,hK,hM⟩:=prime_cut_harmonic_uniform hm
  refine ⟨2*K,by positivity,?_⟩
  intro C j hC hz
  have hC0:0<C:=by linarith
  have h2:1≤2*negS j:=by
    have H:C≤2*negS j:=by simpa using (le_div_iff₀ hC0).mp hz
    linarith
  have hL:log (2*negS j/C)≤log (2*negS j):=log_le_log (by positivity) (div_le_self (by positivity) hC.le)
  let U:=(primeCut (log (2*negS j))).primesLE.filter (fun p=>3≤p)
  let V:=(primeCut (log (2*negS j/C))).primesLE.filter (fun p=>3≤p)
  have hVU:V⊆U:=by
    intro p hp
    obtain ⟨hpr,h3⟩:=mem_filter.mp hp
    have hp2:2≤p:=by omega
    have hpr':=Nat.mem_primesLE.mp hpr
    have hEll:ell p≤log (2*negS j/C):=(primeCut_iff hp2 (log_nonneg hz)).mp hpr'.1
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(primeCut_iff hp2 (log_nonneg h2)).mpr (hEll.trans hL),hpr'.2⟩,h3⟩
  have hU:=abs_le.mp (hM _ (log_nonneg h2))
  have hV:=abs_le.mp (hM _ (log_nonneg hz))
  change -K≤(∑p∈U,(1:ℝ)/p)-log (2*negS j) ∧ (∑p∈U,(1:ℝ)/p)-log (2*negS j)≤K at hU
  change -K≤(∑p∈V,(1:ℝ)/p)-log (2*negS j/C) ∧ (∑p∈V,(1:ℝ)/p)-log (2*negS j/C)≤K at hV
  have hsum:=sum_sdiff hVU (f:=fun p:ℕ=>(1:ℝ)/p)
  change log C-2*K ≤∑p∈U\V,(1:ℝ)/p
  rw [log_div (by positivity : 2*negS j≠0) hC0.ne'] at hV
  linarith [hU.1,hV.2]
#print axioms neg_pool_spec
#print axioms neg_pool_harmonic
end ErdosSarkozySharp
