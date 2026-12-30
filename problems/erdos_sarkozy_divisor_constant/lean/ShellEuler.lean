module
public import problems.erdos_sarkozy_divisor_constant.lean.DilationLaplace
public import problems.erdos_sarkozy_divisor_constant.lean.DilationBudget
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

theorem shell_budget (hm:PublishedMertens) {β:ℝ} (hβ:β<1) :
  ∃ lam:ℝ,0<lam ∧ lam≤1 ∧ ∀ y:ℕ,3≤y→
    (∀ p∈y.primesLE,0≤dilationWeight β lam y p ∧ dilationWeight β lam y p≤1) ∧
    (∑ p∈y.primesLE,log (p:ℝ)*dilationWeight β lam y p)≤log (y:ℝ)/4 := by
  obtain ⟨C,hC,hrev⟩:=reverse_exp_prime_sum hm
  let B:=1/(1-β)+C
  have hB:0<B:=by positivity
  let lam:=min 1 (1/(4*B))
  have hlam:0<lam:=lt_min (by norm_num) (by positivity)
  refine ⟨lam,hlam,min_le_left _ _,?_⟩
  intro y hy
  refine ⟨fun p hp=>dilationWeight_bounds hlam.le (Nat.mem_primesLE.mp hp).2,?_⟩
  have hlog:0<log (y:ℝ):=Real.log_pos (by exact_mod_cast (show 1<y by omega))
  have hcap:lam≤1/(4*B):=min_le_right _ _
  have hlamB:lam*B≤1/4:=by
    have H:=(le_div_iff₀ (by positivity : 0<4*B)).mp hcap
    linarith
  have hsum:∑p∈y.primesLE,exp (-(1-β)*(ell y-ell p))/(p:ℝ)≤B:=by
    simpa [B, div_eq_mul_inv, mul_comm, mul_assoc] using hrev y hy (1-β) (sub_pos.mpr hβ)
  calc
    _≤lam*log (y:ℝ)*(∑p∈y.primesLE,exp (-(1-β)*(ell y-ell p))/(p:ℝ)):=dilation_weight_cost hlam.le hy
    _≤lam*log (y:ℝ)*B:=mul_le_mul_of_nonneg_left hsum (by positivity)
    _=lam*B*log (y:ℝ):=by ring
    _≤(1/4)*log (y:ℝ):=mul_le_mul_of_nonneg_right hlamB hlog.le
    _=_:=by ring

theorem shell_euler (hm:PublishedMertens) {β lam K:ℝ} (hβ:0<β) (hlam:0<lam)
    (hlam1:lam≤1) (hK:1/β<K) :
    ∃ C>0, ∃ s₀>0, ∀ {s:ℝ},0<s→s≤s₀→∀ {N y:ℕ},3≤y→y≤N→
      (∏p∈N.primesLE,(1+exp (-s*ampLog y.primesLE (dilationWeight β lam y) p)/((p:ℝ)-1))) ≤
        C*exp (K/s)*(log (N:ℝ)/log (y:ℝ)) := by
  obtain ⟨s₀,hs₀,hsmall⟩:=dilation_euler_small hm hβ hlam hlam1 hK
  obtain ⟨B,hB,hM⟩:=hm.1
  refine ⟨exp (2*B+2),exp_pos _,s₀,hs₀,?_⟩
  intro s hs hs0 N y hy hyN
  let P:=y.primesLE
  let Q:=N.primesLE\P
  let f:=fun p:ℕ=>1+exp (-s*ampLog P (dilationWeight β lam y) p)/((p:ℝ)-1)
  have hsub:P⊆N.primesLE:=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hyN,(Nat.mem_primesLE.mp hp).2⟩
  have hPos:∀ p∈N.primesLE,0<f p:=by
    intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (exp_pos _).le (by linarith))
  have hP:∏p∈P,f p≤exp (K/s):=by
    apply (Real.log_le_iff_le_exp (prod_pos (fun p hp=>hPos p (hsub hp)))).mp
    exact hsmall hs hs0 y (by omega)
  have hQsub:Q⊆N.primesLE:=sdiff_subset
  have hQ:∏p∈Q,f p≤exp ((∑p∈Q,(1:ℝ)/p)+2):=by
    have he:∏p∈Q,f p=∏p∈Q,(1+(1:ℝ)/((p:ℝ)-1)):=by
      apply prod_congr rfl
      intro p hp
      have hpP:p∉P:=(mem_sdiff.mp hp).2
      simp [f,ampLog,hpP]
    rw [he]
    exact weighted_euler_exp Q (fun p hp=>⟨(Nat.mem_primesLE.mp (hQsub hp)).2.two_le,(Nat.mem_primesLE.mp (hQsub hp)).1⟩) (fun _=>1) (fun _ _=>⟨by norm_num,le_rfl⟩)
  have hsum:∑p∈Q,(1:ℝ)/p=primeHarmonic N-primeHarmonic y:=by
    have H:=sum_sdiff hsub (f:=fun p:ℕ=>(1:ℝ)/p)
    change (∑p∈Q,(1:ℝ)/p)+primeHarmonic y=primeHarmonic N at H
    linarith
  have hQ' :∏p∈Q,f p≤exp (2*B+2)* (log (N:ℝ)/log (y:ℝ)):=by
    have HN:=abs_le.mp (hM N (by omega))
    have Hy:=abs_le.mp (hM y (by omega))
    rw [hsum] at hQ
    calc
      _≤exp (ell N-ell y+2*B+2):=hQ.trans (exp_le_exp.mpr (by linarith [HN.2,Hy.1]))
      _=_:=by
        have he:ell N-ell y+2*B+2=(2*B+2)+(ell N-ell y):=by ring
        rw [he,exp_add,exp_sub,ell_exp_eq_log (show 1<N by omega),ell_exp_eq_log (show 1<y by omega)]
  have he:∏p∈N.primesLE,f p=(∏p∈Q,f p)*(∏p∈P,f p):=(prod_sdiff hsub).symm
  change ∏p∈N.primesLE,f p≤_
  rw [he]
  calc
    _≤(exp (2*B+2)*(log (N:ℝ)/log (y:ℝ)))*exp (K/s):=mul_le_mul hQ' hP (prod_nonneg (fun p hp=>(hPos p (hsub hp)).le)) (by
      have hnlog:0≤log (N:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
      have hylog:0<log (y:ℝ):=Real.log_pos (by exact_mod_cast (show 1<y by omega))
      positivity)
    _=_:=by ring

#print axioms shell_budget
#print axioms shell_euler
end ErdosSarkozySharp
