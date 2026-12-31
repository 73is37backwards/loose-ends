module
public import problems.erdos_sarkozy_divisor_constant.lean.UniversalLower
public import problems.erdos_sarkozy_divisor_constant.lean.ProfileConstruction
public import problems.erdos_sarkozy_divisor_constant.lean.ProfileLimit
public import problems.erdos_sarkozy_divisor_constant.lean.Consequence
public import problems.erdos_sarkozy_divisor_constant.lean.ConstantBounds
public import problems.erdos_sarkozy_divisor_constant.lean.Mertens
public import problems.erdos_sarkozy_divisor_constant.lean.PointwiseMain
public import problems.erdos_sarkozy_divisor_constant.lean.SameCutoffMain
public import problems.erdos_sarkozy_divisor_constant.lean.NegMain
@[expose] public section
namespace ErdosSarkozySharp
open Filter Real
open scoped Topology

/-- Modular deduction of the sharp coefficient from two elementary
prime estimates, proved unconditionally in Mertens.lean. -/
theorem erdos_sarkozy_sharp_of_mertens (hm:PublishedMertens) {a:ℝ} (ha:IsRoot a) :
    Sharp (sharpConstant a) := by
  refine ⟨?_,?_⟩
  · intro A hA b hb
    exact erdos_sarkozy_lower hm ha A hA hb
  · exact profile_upper_sharp ha (fun _ hε _ hc=>profile_harmonic_lower hm ha hε hc)

/-- The strict lower/upper characterizations determine a unique coefficient. -/
theorem sharp_unique {c d:ℝ} (hc:Sharp c) (hd:Sharp d) : c=d := by
  have H (x y:ℝ) (hx:Sharp x) (hy:Sharp y) : x≤y := by
    by_contra! h
    let b:ℝ := (x+y)/2
    have hb1:y<b := by dsimp [b]; linarith
    have hb2:b<x := by dsimp [b]; linarith
    obtain ⟨A,hA,hup⟩ := hy.2 b hb1
    have hlo := hx.1 A hA b hb2
    obtain ⟨n,hlo',hup'⟩ := (hlo.and_eventually hup).exists
    exact (not_lt_of_ge hup'.le hlo')
  exact le_antisymm (H c d hc hd) (H d c hd hc)

theorem erdos_sarkozy_unique_optimum_of_mertens (hm:PublishedMertens) :
    ∃! c:ℝ, Sharp c := by
  obtain ⟨a,ha,_⟩ := exists_unique_root
  have H := erdos_sarkozy_sharp_of_mertens hm ha
  exact ⟨sharpConstant a,H,fun _ h=>sharp_unique h H⟩

noncomputable def HReal (A:Set ℕ) (x:ℝ) : ℝ := H A ⌊x⌋₊
noncomputable def DReal (A:Set ℕ) (x:ℝ) : ℝ := D A ⌊x⌋₊

/-- Literal real-parameter form of the exponential lower bound, at every
coefficient strictly below the sharp value. -/
theorem erdos_sarkozy_real_lower_of_mertens (hm:PublishedMertens) {a c:ℝ} (ha:IsRoot a)
    (hc:c<sharpConstant a) (A:Set ℕ) (hA:Tendsto (HReal A) atTop atTop) (M:ℝ) :
    ∃ᶠ x in atTop,M < DReal A x*exp (-c*(log (HReal A x))^2) := by
  have hAn : Tendsto (H A) atTop atTop := by
    simpa [HReal,Function.comp_def] using hA.comp tendsto_natCast_atTop_atTop
  have H := sharp_lower_divergence ha (erdos_sarkozy_sharp_of_mertens hm ha) hc A hAn M
  apply frequently_atTop.2
  intro x
  obtain ⟨n,hn,hN⟩ := frequently_atTop.1 H (⌈x⌉₊)
  refine ⟨(n:ℝ), (Nat.le_ceil x).trans (by exact_mod_cast hn),?_⟩
  simpa [DReal,HReal] using hN

/-- Literal real-parameter upper construction for every coefficient
strictly above the sharp value. -/
theorem erdos_sarkozy_real_upper_of_mertens (hm:PublishedMertens) {a c:ℝ} (ha:IsRoot a)
    (hc:sharpConstant a<c) :
    ∃ A:Set ℕ,Tendsto (HReal A) atTop atTop ∧
      Tendsto (fun x=>DReal A x*exp (-c*(log (HReal A x))^2)) atTop (𝓝 0) := by
  obtain ⟨A,hA,hU⟩ := sharp_upper_vanish ha (erdos_sarkozy_sharp_of_mertens hm ha) hc
  exact ⟨A,hA.comp tendsto_nat_floor_atTop,hU.comp tendsto_nat_floor_atTop⟩

/-- Unconditional sharp infimum of the generalized-divisor coefficient. -/
theorem erdos_sarkozy_sharp {a:ℝ} (ha:IsRoot a) :
    Sharp (sharpConstant a) :=
  erdos_sarkozy_sharp_of_mertens publishedMertens_proved ha

theorem erdos_sarkozy_unique_optimum : ∃! c:ℝ, Sharp c :=
  erdos_sarkozy_unique_optimum_of_mertens publishedMertens_proved

theorem erdos_sarkozy_real_lower {a c:ℝ} (ha:IsRoot a)
    (hc:c<sharpConstant a) (A:Set ℕ) (hA:Tendsto (HReal A) atTop atTop) (M:ℝ) :
    ∃ᶠ x in atTop,M < DReal A x*exp (-c*(log (HReal A x))^2) :=
  erdos_sarkozy_real_lower_of_mertens publishedMertens_proved ha hc A hA M

theorem erdos_sarkozy_real_upper {a c:ℝ} (ha:IsRoot a)
    (hc:sharpConstant a<c) :
    ∃ A:Set ℕ,Tendsto (HReal A) atTop atTop ∧
      Tendsto (fun x=>DReal A x*exp (-c*(log (HReal A x))^2)) atTop (𝓝 0) :=
  erdos_sarkozy_real_upper_of_mertens publishedMertens_proved ha hc

#print axioms erdos_sarkozy_sharp
#print axioms erdos_sarkozy_unique_optimum
#print axioms erdos_sarkozy_real_lower
#print axioms erdos_sarkozy_real_upper
end ErdosSarkozySharp
