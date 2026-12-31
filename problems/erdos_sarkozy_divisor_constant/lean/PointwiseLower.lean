module
public import problems.erdos_sarkozy_divisor_constant.lean.PointwiseGate
public import problems.erdos_sarkozy_divisor_constant.lean.DilationLaplace
public import problems.erdos_sarkozy_divisor_constant.lean.Mertens
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

theorem pointwise_lower_quarter {δ:ℝ} (hδ:0<δ) : PointwiseLower δ (1/4) := by
  apply pointwise_lower_from_gate
  apply pointwise_gate_of_laplace hδ
  · obtain ⟨C,hC,h⟩:=reverse_exp_prime_sum publishedMertens_proved
    refine ⟨C,hC,?_⟩
    intro n hn r hr
    simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using h n hn r hr
  · intro β hβ _ lam hlam hlam1 K hK
    obtain ⟨s0,hs0,h⟩:=dilation_euler_small publishedMertens_proved hβ hlam hlam1 hK
    refine ⟨s0,hs0,?_⟩
    intro s hs hsle n hn
    have hp : 0 < ∏p∈n.primesLE,(1+exp (-s*ampLog n.primesLE (dilationWeight β lam n) p)/((p:ℝ)-1)) := by
      apply Finset.prod_pos
      intro p hp
      have hp2 : (2:ℝ)≤p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have hp1 : (0:ℝ)<(p:ℝ)-1 := by linarith
      positivity
    exact (Real.log_le_iff_le_exp hp).mp (h hs hsle n (by omega))

#print axioms pointwise_lower_quarter
end ErdosSarkozySharp
