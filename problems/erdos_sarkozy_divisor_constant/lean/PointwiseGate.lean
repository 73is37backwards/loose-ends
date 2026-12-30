module
public import problems.erdos_sarkozy_divisor_constant.lean.DilationBudget
public import problems.erdos_sarkozy_divisor_constant.lean.DilationLowMass
public import problems.erdos_sarkozy_divisor_constant.lean.PointwiseScalar
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

/-- Connect the uniform reverse prime sum and inverse Euler estimates to
the literal pointwise ratio gate. Both estimates are proved separately. -/
theorem pointwise_gate_of_laplace {δ:ℝ} (hδ:0<δ)
    (hrev:∃ C:ℝ,0≤C ∧ ∀ n:ℕ,3≤n→∀ r>0,
      ∑p∈n.primesLE,exp (-r*(ell n-ell p))/(p:ℝ)≤1/r+C)
    (hLap:∀ β:ℝ,0<β→β<1→∀ lam:ℝ,0<lam→lam≤1→∀ K>1/β,
      ∃ s0:ℝ,0<s0 ∧ ∀ s:ℝ,0<s→s≤s0→∀ n:ℕ,3≤n→
        (∏p∈n.primesLE,(1+exp (-s*ampLog n.primesLE (dilationWeight β lam n) p)/((p:ℝ)-1)))≤exp (K/s)) :
    PointwiseExpGate δ := by
  intro K hK
  have hK0 : 0<K := by linarith
  have hth : 1/K<1 := (div_lt_one hK0).mpr hK
  obtain ⟨β,hβ0,hβ1⟩:=exists_between hth
  have hβ : 0<β := (by positivity : 0<1/K).trans hβ0
  have hKβ : 1/β<K := (div_lt_iff₀ hβ).mpr (by
    have H := (div_lt_iff₀ hK0).mp hβ0
    nlinarith)
  obtain ⟨C,hC,hrevC⟩:=hrev
  obtain ⟨lam,hlam,hlam1,hbudget⟩:=dilation_budget_of_reverse hδ hβ hβ1 hC
    (fun n hn=>hrevC n hn (1-β) (by linarith))
  obtain ⟨s0,hs0,hE⟩:=hLap β hβ hβ1 lam hlam hlam1 K hKβ
  have hcut : ∀ᶠ n:ℕ in atTop,n<dilate δ n := by
    filter_upwards [dilate_log_gap_eventual hδ,eventually_ge_atTop (3:ℕ)] with n h hn
    have hp : 0<δ/2*log (n:ℝ) := by
      exact mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (show 1<n by omega)))
    have hY : n≤dilate δ n := dilate_ge hδ.le (by omega)
    by_contra! hle
    have J : log (dilate δ n : ℝ) ≤ log (n : ℝ) := Real.log_le_log (by exact_mod_cast (show 0<dilate δ n by omega)) (by exact_mod_cast hle)
    linarith
  have he : ∀ᶠ n:ℕ in atTop,3≤n ∧ n<dilate δ n ∧
      (∀p∈n.primesLE,0≤dilationWeight β lam n p ∧ dilationWeight β lam n p≤1) ∧
      (∑p∈n.primesLE,log (p:ℝ)*dilationWeight β lam n p)≤
        (log (dilate δ n:ℝ)-log (n:ℝ))/2 := by
    filter_upwards [eventually_ge_atTop (3:ℕ),hcut,hbudget] with n hn hcut hb
    exact ⟨hn,hcut,hb.1,hb.2⟩
  obtain ⟨n0,hn0⟩:=eventually_atTop.1 he
  refine ⟨s0,hs0,n0,?_⟩
  intro n hn A hH s hs hsle
  obtain ⟨hn3,hXY,hw,hme⟩:=hn0 n hn
  exact dilation_log_gate (A:=A) n.primesLE (dilationWeight β lam n)
    (fun _ hp=>(Nat.mem_primesLE.mp hp).2) hw (by omega) hXY hme hs (by linarith)
    (hE s hs hsle n hn3)

#print axioms pointwise_gate_of_laplace
end ErdosSarkozySharp
