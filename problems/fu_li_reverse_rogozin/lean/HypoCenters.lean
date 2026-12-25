module

public import problems.fu_li_reverse_rogozin.lean.HypoLaw
public import problems.fu_li_reverse_rogozin.lean.PotentialCenters
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open Set MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Topology

/-- The actual smooth positive density has level models as soon as its
logarithmic curvature has the stated sign and monotonicity. -/
theorem hypoLevelModel_of_curvature (a b : ℝ) (L:List ℝ) (ha:0<a) (hb:0<b) (hL:∀ c∈L,0<c)
    (h2 : ∀ x>0, deriv (deriv (fun y=>Real.log (hypoCore (a::b::L) y))) x<0)
    (h3 : ∀ x>0, 0≤deriv (deriv (deriv (fun y=>Real.log (hypoCore (a::b::L) y)))) x) :
    Nonempty (LevelModel (hypoDensity (a::b::L))) := by
  let T := a::b::L
  have htail : ∀ c∈b::L,0<c := by intro c hc; rcases List.mem_cons.mp hc with rfl|hc; exact hb; exact hL c hc
  have hall : ∀ c∈T,0<c := by intro c hc; rcases List.mem_cons.mp hc with rfl|hc; exact ha; exact htail c hc
  let f := hypoCore T
  let g := hypoDensity T
  let l := fun x=>Real.log (f x)
  let V := fun x=> - l x
  let D := fun x=> -deriv l x
  let DD := fun x=> -deriv (deriv l) x
  have hpos (x:ℝ) (hx:0<x) : 0<f x := hypoCore_pos a (b::L) ha htail hx
  have hposg (x:ℝ) (hx:0<x) : 0<g x := hypoDensity_pos a (b::L) ha htail hx
  have hfg (x:ℝ) (hx:0≤x) : g x=f x := hypoDensity_nonneg_arg T hx
  have hzero (x:ℝ) (hx:x<0) : g x=0 := hypoDensity_neg_arg T hx
  have hf0 : f 0=0 := hypoCore_zero_of_two a b L
  have hg0 : g 0=0 := by rw [hfg 0 le_rfl,hf0]
  have hreg : ContDiff ℝ ∞ f := hypoCore_smooth T
  have hlreg : ContDiffOn ℝ ∞ l (Ioi 0) := hreg.contDiffOn.log (fun x hx=>(hpos x hx).ne')
  have hl1 : ContDiffOn ℝ ∞ (deriv l) (Ioi 0) := hlreg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hl2 : ContDiffOn ℝ ∞ (deriv (deriv l)) (Ioi 0) := hl1.deriv_of_isOpen isOpen_Ioi (by simp)
  have hV (x:ℝ) (hx:0<x) : HasDerivAt V (D x) x :=
    (((hlreg.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt).neg
  have hD (x:ℝ) (hx:0<x) : HasDerivAt D (DD x) x :=
    (((hl1.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt).neg
  have hDD (x:ℝ) (hx:0<x) : HasDerivAt DD (-deriv (deriv (deriv l)) x) x :=
    (((hl2.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt).neg
  have hAnti : AntitoneOn DD (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun x hx => (hDD x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hDD x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hDD x hx).deriv]
      exact neg_nonpos.mpr (h3 x hx)
  obtain ⟨d,hd,_⟩ := hypoDensity_mode a (b::L) ha htail
  have hm : 0<d.m := by
    by_contra! h
    have hz : d.f d.m=0 := by
      rw [hd]
      rcases eq_or_lt_of_le h with e|e
      · rw [e]; exact hg0
      · exact hzero _ e
    have hposm := d.M_pos
    change 0<d.f d.m at hposm
    linarith
  have hlocal : IsLocalMin V d.m := by
    filter_upwards [Ioi_mem_nhds hm] with x hx
    have hmode := d.mode x
    change d.f x≤d.f d.m at hmode
    rw [hd] at hmode
    change g x≤g d.m at hmode
    rw [hfg x hx.le, hfg d.m hm.le] at hmode
    dsimp [V,l]
    exact neg_le_neg (Real.log_le_log (hpos x hx) hmode)
  have hmodeD : D d.m=0 := by
    rw [←(hV d.m hm).deriv]
    exact hlocal.deriv_eq_zero
  have hLeft (v:ℝ) : ∃ x∈Ioo 0 d.m,v<V x := by
    have he : 0<Real.exp (-v) := Real.exp_pos _
    obtain ⟨ε,hε,hcont⟩ := Metric.continuousAt_iff.mp hreg.continuous.continuousAt (Real.exp (-v)) he
    let x := min ε d.m /2
    have hx : 0<x := by dsimp [x]; positivity
    have hxe : x<ε := by dsimp [x]; linarith [min_le_left ε d.m]
    have hxm : x<d.m := by dsimp [x]; linarith [min_le_right ε d.m]
    have H := hcont (x:=x) (by rwa [Real.dist_eq,sub_zero,abs_of_pos hx])
    rw [Real.dist_eq,hf0,sub_zero,abs_of_pos (hpos x hx)] at H
    refine ⟨x,⟨hx,hxm⟩,?_⟩
    dsimp [V,l]
    have hlog := Real.log_lt_log (hpos x hx) H
    rw [Real.log_exp] at hlog
    linarith
  have hRight (v:ℝ) : ∃ x∈Ioi d.m,v<V x := by
    by_contra! H
    have hsmall : 0<Real.exp (-v)/2 := by positivity
    have hgI : Integrable g volume := by change Integrable (hypoDensity (a::b::L)) volume; rw [←hd]; exact d.integrable
    have hfinite := hgI.measure_gt_lt_top hsmall
    have hsub : Ioi d.m ⊆ {x|Real.exp (-v)/2<g x} := by
      intro x hx
      have hp : 0<x := hm.trans hx
      have HV := Real.exp_le_exp.mpr (neg_le_neg (H x hx))
      change Real.exp (-v)≤Real.exp (-(V x)) at HV
      dsimp [V,l] at HV; rw [neg_neg,Real.exp_log (hpos x hp)] at HV
      change Real.exp (-v)/2<g x
      rw [hfg x hp.le]
      linarith [Real.exp_pos (-v)]
    have hh := measure_mono (μ:=(volume:Measure ℝ)) hsub
    rw [Real.volume_Ioi] at hh
    exact hfinite.not_ge hh
  let P : PotentialData := ⟨V,D,DD,d.m,hm,hmodeD,hV,hD,
    (fun x hx=>neg_pos.mpr (h2 x hx)),hAnti,hLeft,hRight⟩
  refine ⟨P.toLevelModel g hposg hzero ?_⟩
  intro x hx
  dsimp [P,V,l]
  rw [hfg x hx.le]

/-- Single positive exponential model directly on the same density recursion. -/
def hypoLevelModel_singleton (a:ℝ) (ha:0<a) : LevelModel (hypoDensity [a]) :=
  exponentialLevelModel _ (1/a) (by positivity) (fun x hx=>by
    rw [hypoDensity_singleton,ite_eq_left hx.le]
    congr 2
    ring) (fun x hx=>hypoDensity_neg_arg _ hx)

end ReverseRogozin.Heterogeneous
#print axioms ReverseRogozin.Heterogeneous.hypoLevelModel_of_curvature
#print axioms ReverseRogozin.Heterogeneous.hypoLevelModel_singleton
