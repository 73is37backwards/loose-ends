module

public import problems.steinerberger_sphere_sequence.lean.CellInteraction
public import problems.steinerberger_sphere_sequence.lean.CubeDerivative
public import problems.steinerberger_sphere_sequence.lean.GridCells
public import problems.steinerberger_sphere_sequence.lean.ChartBridge

@[expose] public section


noncomputable section
namespace SphereSequence
open Set MeasureTheory Metric
open scoped ENNReal NNReal

abbrev P := ℝ×ℝ

def chartSphere (j:Fin 6) (p:P) : Sphere3 :=
  ⟨CubeCharts.chart j p, by simp [CubeCharts.chart_norm]⟩

@[simp] lemma chartSphere_coe (j:Fin 6) (p:P) : (chartSphere j p:E3)=CubeCharts.chart j p := rfl

lemma chartSphere_measurable (j:Fin 6) : Measurable (chartSphere j) := by
  apply Measurable.subtype_mk
  have hu : Measurable CubeCharts.u := by unfold CubeCharts.u CubeCharts.t CubeCharts.θ; simp only [Real.tan_eq_sin_div_cos]; fun_prop
  have hv : Measurable CubeCharts.v := by unfold CubeCharts.v CubeCharts.b; fun_prop
  have hL : Measurable CubeCharts.L := by unfold CubeCharts.L; fun_prop
  have hbase : Measurable CubeCharts.baseChart := by
    unfold CubeCharts.baseChart
    apply (WithLp.measurable_toLp 2 (Fin 3→ℝ)).comp
    apply Measurable.of_eval
    intro i
    fin_cases i <;> simp <;> fun_prop
  have H := (CubeCharts.chartIso j).continuous.measurable.comp hbase
  simpa only [Function.comp_def,CubeCharts.chartIso_apply] using H

def reflectParam (c p:P) : P := c+(c-p)
lemma reflectParam_measurable (c:P) : Measurable (reflectParam c) := by unfold reflectParam;fun_prop

lemma symCentered_eq_symDiff (α:ℝ) (F G:P→Sphere3) (c d u v:P) (R S:P→P) :
    let A₀ : E3 := F c
    let A₁ : E3 := F u
    let A₂ : E3 := F (R u)
    let B₀ : E3 := G d
    let B₁ : E3 := G v
    let B₂ : E3 := G (S v)
    let e := (1/2:ℝ) • (A₁+A₂)-A₀
    let x := (1/2:ℝ) • (A₁-A₂)
    let f := B₀-(1/2:ℝ) • (B₁+B₂)
    let y := (1/2:ℝ) • (B₂-B₁)
    symCentered α F G c d R S (u,v)=symDiff e x (symDiff f y (powerNorm α)) (A₀-B₀) := by
  dsimp only
  let A₀ : E3 := F c
  let A₁ : E3 := F u
  let A₂ : E3 := F (R u)
  let B₀ : E3 := G d
  let B₁ : E3 := G v
  let B₂ : E3 := G (S v)
  let e := (1/2:ℝ) • (A₁+A₂)-A₀
  let x := (1/2:ℝ) • (A₁-A₂)
  let f := B₀-(1/2:ℝ) • (B₁+B₂)
  let y := (1/2:ℝ) • (B₂-B₁)
  change _=symDiff e x (symDiff f y (powerNorm α)) (A₀-B₀)
  have L₁ : A₀-B₀+e+x=A₁-B₀ := by dsimp [e,x]; module
  have L₂ : A₀-B₀+e-x=A₂-B₀ := by dsimp [e,x]; module
  have R₁ (z:E3) : z-B₀+f+y=z-B₁ := by dsimp [f,y]; module
  have R₂ (z:E3) : z-B₀+f-y=z-B₂ := by dsimp [f,y]; module
  have HR (z:E3) : symDiff f y (powerNorm α) (z-B₀)=
      (powerNorm α (z-B₁)+powerNorm α (z-B₂))/2-powerNorm α (z-B₀) := by rw [symDiff,R₁,R₂]
  rw [symDiff,L₁,L₂,HR,HR,HR]
  unfold symCentered centeredKernel chartKernel
  change ((powerNorm α (A₁-B₁)-powerNorm α (A₁-B₀)-powerNorm α (A₀-B₁)+powerNorm α (A₀-B₀))+
    (powerNorm α (A₂-B₁)-powerNorm α (A₂-B₀)-powerNorm α (A₀-B₁)+powerNorm α (A₀-B₀))+
    (powerNorm α (A₁-B₂)-powerNorm α (A₁-B₀)-powerNorm α (A₀-B₂)+powerNorm α (A₀-B₀))+
    (powerNorm α (A₂-B₂)-powerNorm α (A₂-B₀)-powerNorm α (A₀-B₂)+powerNorm α (A₀-B₀)))/4=_
  ring

lemma reflected_chart_displacement {L h:ℝ} (hL:1≤L) (_hh:0≤h)
    (hLip:∀ j p q, p∈CubeCharts.square → q∈CubeCharts.square → ‖CubeCharts.chart j p-CubeCharts.chart j q‖≤L*‖p-q‖)
    (hMid:∀ j c a, c∈CubeCharts.square → c+a∈CubeCharts.square → c-a∈CubeCharts.square →
      ‖(1/2:ℝ) • (CubeCharts.chart j (c+a)+CubeCharts.chart j (c-a))-CubeCharts.chart j c‖≤L*‖a‖^2)
    (j:Fin 6) (c u:P) (hc:c∈CubeCharts.square) (hu:u∈CubeCharts.square)
    (hR:reflectParam c u∈CubeCharts.square) (hcell:‖u-c‖≤h) :
    ‖(1/2:ℝ) • (CubeCharts.chart j u+CubeCharts.chart j (reflectParam c u))-CubeCharts.chart j c‖≤L*h^2 ∧
    ‖(1/2:ℝ) • (CubeCharts.chart j u-CubeCharts.chart j (reflectParam c u))‖≤L*h := by
  have hL0:0≤L:=by linarith
  have h₁ : c+(u-c)=u := by abel
  have h₂ : c-(u-c)=reflectParam c u := by unfold reflectParam;abel
  have H := hMid j c (u-c) hc (by rwa [h₁]) (by rwa [h₂])
  rw [h₁,h₂] at H
  constructor
  · exact H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcell 2) hL0)
  · have K:=hLip j u (reflectParam c u) hu hR
    have H':u-reflectParam c u=(2:ℝ)•(u-c):=by unfold reflectParam;module
    rw [H',norm_smul,Real.norm_of_nonneg (by norm_num: (0:ℝ)≤2)] at K
    rw [norm_smul,Real.norm_of_nonneg (by norm_num: (0:ℝ)≤1/2)]
    nlinarith only [K,mul_le_mul_of_nonneg_left hcell hL0]

end SphereSequence
#print axioms SphereSequence.symCentered_eq_symDiff
#print axioms SphereSequence.reflected_chart_displacement
