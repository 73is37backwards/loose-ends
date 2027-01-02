module
public import problems.erdos_0983.lean.Parameters
public import problems.erdos_0983.lean.phase.Parameters
public import problems.erdos_0983.lean.phase.PrimeAttachment
public import problems.erdos_sarkozy_divisor_constant.lean.Mertens
@[expose] public section

namespace Erdos983Intermediate.Param
open Filter Real

/-- The two-sided estimate used in this problem is the harmonic component of the
already kernel-checked Mertens theorem in the Erdős–Sárközy development. -/
theorem publishedTwoSidedMertens_proved : PublishedTwoSidedMertens := by
  obtain ⟨C, hC, h⟩ := ErdosSarkozySharp.publishedMertens_proved.1
  refine ⟨C, hC, fun n hn => ?_⟩
  have hb := h n hn
  change |primeHarmonic n - Real.log (Real.log (n : ℝ))| ≤ C at hb
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  constructor <;> linarith

/-- The eventual upper-only variant follows from the same internal theorem. -/
theorem publishedMertens_proved : PublishedMertens := by
  obtain ⟨C, _, h⟩ := publishedTwoSidedMertens_proved
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact (h n hn).2

end Erdos983Intermediate.Param

namespace Erdos983Intermediate.Phase

/-- The phase argument uses the identical upper-only statement. -/
theorem publishedMertensUpper_proved : PublishedMertensUpper :=
  Param.publishedMertens_proved

end Erdos983Intermediate.Phase
