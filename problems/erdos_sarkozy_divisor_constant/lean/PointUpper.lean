module
public import problems.erdos_sarkozy_divisor_constant.lean.PointSampling
public import problems.erdos_sarkozy_divisor_constant.lean.QuarterUpper
public import problems.erdos_sarkozy_divisor_constant.lean.Mertens
@[expose] public section
namespace ErdosSarkozySharp

theorem pointwise_upper (hm:PublishedMertens) {δ:ℝ} (hδ:0<δ) : PointwiseUpper δ :=
  pointwise_upper_of_sampling hδ (quarter_sampling_eventual hm)

theorem pointwise_upper_unconditional {δ:ℝ} (hδ:0<δ) : PointwiseUpper δ :=
  pointwise_upper publishedMertens_proved hδ

#print axioms pointwise_upper
#print axioms pointwise_upper_unconditional
end ErdosSarkozySharp
