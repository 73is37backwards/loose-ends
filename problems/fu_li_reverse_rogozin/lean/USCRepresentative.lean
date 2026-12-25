module

public import problems.fu_li_reverse_rogozin.lean.BoundLC
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Sequences

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

def hypograph (f:ℝ→ℝ) : Set (ℝ×ℝ) := {z | z.2≤f z.1}
def verticalClosure (f:ℝ→ℝ) (x:ℝ) : Set ℝ := {t | (x,t)∈closure (hypograph f)}
def uscRep (f:ℝ→ℝ) (x:ℝ) : ℝ := sSup (verticalClosure f x)

lemma vertical_nonempty (f:ℝ→ℝ) (x:ℝ) : (verticalClosure f x).Nonempty :=
  ⟨f x,subset_closure (show (x,f x)∈hypograph f from by change f x ≤ f x; exact le_rfl)⟩

lemma vertical_closed (f:ℝ→ℝ) (x:ℝ) : IsClosed (verticalClosure f x) := by
  exact isClosed_closure.preimage (continuous_const.prodMk continuous_id)

lemma vertical_bdd {f:ℝ→ℝ} {B:ℝ} (hB:∀x,f x≤B) (x:ℝ) : BddAbove (verticalClosure f x) := by
  refine ⟨B,?_⟩
  intro t ht
  have H : closure (hypograph f) ⊆ {z:ℝ×ℝ|z.2≤B} :=
    closure_minimal (fun z hz => (show z.2≤f z.1 from hz).trans (hB _)) (isClosed_le continuous_snd continuous_const)
  exact H ht

lemma uscRep_mem {f:ℝ→ℝ} {B:ℝ} (hB:∀x,f x≤B) (x:ℝ) : (x,uscRep f x)∈closure (hypograph f) :=
  (vertical_closed f x).csSup_mem (vertical_nonempty f x) (vertical_bdd hB x)

lemma uscRep_ge {f:ℝ→ℝ} {B:ℝ} (hB:∀x,f x≤B) (x:ℝ) : f x≤uscRep f x :=
  le_csSup (vertical_bdd hB x) (subset_closure (show (x,f x)∈hypograph f from by change f x ≤ f x; exact le_rfl))

lemma vertical_down {f:ℝ→ℝ} {x t r:ℝ} (ht:(x,t)∈closure (hypograph f)) (hr:r≤t) :
    (x,r)∈closure (hypograph f) := by
  let T:ℝ×ℝ→ℝ×ℝ:=fun z=>(z.1,min z.2 r)
  have hT:Continuous T:=by unfold T;fun_prop
  have H : T '' hypograph f⊆hypograph f := by
    rintro z ⟨w,hw,rfl⟩
    exact (min_le_left _ _).trans (show w.2≤f w.1 from hw)
  have H' := image_closure_subset_closure_image hT (mem_image_of_mem T ht)
  change T (x,t)∈closure (T '' hypograph f) at H'
  have H'' := closure_mono H H'
  simpa [T,min_eq_right hr] using H''

lemma uscRep_hypograph {f:ℝ→ℝ} {B:ℝ} (hB:∀x,f x≤B) :
    hypograph (uscRep f)=closure (hypograph f) := by
  ext z
  constructor
  · intro hz
    exact vertical_down (uscRep_mem hB z.1) hz
  · intro hz
    exact le_csSup (vertical_bdd hB z.1) hz

lemma uscRep_usc {f:ℝ→ℝ} {B:ℝ} (hB:∀x,f x≤B) : UpperSemicontinuous (uscRep f) := by
  apply upperSemicontinuous_iff_IsClosed_hypograph.mpr
  change IsClosed (hypograph (uscRep f))
  rw [uscRep_hypograph hB]
  exact isClosed_closure

lemma uscRep_lc {f:ℝ→ℝ} {B:ℝ} (hB:∀x,f x≤B) (hn:∀x,0≤f x) (hl:LogConcave f) :
    LogConcave (uscRep f) := by
  intro x y r hr hr1
  let T:(ℝ×ℝ)×(ℝ×ℝ)→ℝ×ℝ:=fun z=>((1-r)*z.1.1+r*z.2.1,(max z.1.2 0)^(1-r)*(max z.2.2 0)^r)
  have hT:Continuous T:=by
    unfold T
    have H₁:Continuous (fun z:(ℝ×ℝ)×(ℝ×ℝ)=>(max z.1.2 0)^(1-r)) :=
      (Real.continuous_rpow_const (by linarith : 0≤1-r)).comp (by fun_prop)
    have H₂:Continuous (fun z:(ℝ×ℝ)×(ℝ×ℝ)=>(max z.2.2 0)^r) :=
      (Real.continuous_rpow_const hr.le).comp (by fun_prop)
    fun_prop
  have hmaps : T '' (hypograph f ×ˢ hypograph f)⊆hypograph f := by
    rintro _ ⟨z,⟨hz₁,hz₂⟩,rfl⟩
    have h₁:max z.1.2 0≤f z.1.1:=max_le hz₁ (hn _)
    have h₂:max z.2.2 0≤f z.2.1:=max_le hz₂ (hn _)
    change (max z.1.2 0)^(1-r)*(max z.2.2 0)^r≤f ((1-r)*z.1.1+r*z.2.1)
    exact (mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) h₁ (by linarith))
      (Real.rpow_le_rpow (le_max_right _ _) h₂ hr.le) (Real.rpow_nonneg (le_max_right _ _) _)
      (Real.rpow_nonneg (hn _) _)).trans (hl _ _ r hr hr1)
  have H : ((x,uscRep f x),(y,uscRep f y))∈closure (hypograph f ×ˢ hypograph f) := by
    rw [closure_prod_eq]; exact ⟨uscRep_mem hB x,uscRep_mem hB y⟩
  have H' := closure_mono hmaps (image_closure_subset_closure_image hT (mem_image_of_mem T H))
  rw [←uscRep_hypograph hB] at H'
  change (max (uscRep f x) 0)^(1-r)*(max (uscRep f y) 0)^r≤uscRep f ((1-r)*x+r*y) at H'
  simpa [max_eq_left ((hn x).trans (uscRep_ge hB x)),max_eq_left ((hn y).trans (uscRep_ge hB y))] using H'

lemma uscRep_eq_at_cont {f:ℝ→ℝ} {B:ℝ} (hB:∀x,f x≤B) {x:ℝ} (hc:ContinuousAt f x) :
    uscRep f x=f x := by
  refine le_antisymm ?_ (uscRep_ge hB x)
  obtain ⟨p,hp,hlim⟩:=mem_closure_iff_seq_limit.mp (uscRep_mem hB x)
  have hfst:Tendsto (fun n=>(p n).1) atTop (𝓝 x):=continuous_fst.continuousAt.tendsto.comp hlim
  have hsnd:Tendsto (fun n=>(p n).2) atTop (𝓝 (uscRep f x)):=continuous_snd.continuousAt.tendsto.comp hlim
  exact le_of_tendsto_of_tendsto' hsnd (hc.tendsto.comp hfst) hp

lemma uscRep_ae_eq {f:ℝ→ℝ} {B:ℝ} (hB:∀x,f x≤B) (hn:∀x,0≤f x) (hl:LogConcave f) :
    uscRep f =ᵐ[(volume:Measure ℝ)] f := by
  have hnull := (posSupport_convex hl).addHaar_frontier (volume:Measure ℝ)
  have hOff : ∀ᵐ x ∂(volume:Measure ℝ), x∉frontier (posSupport f) := by rw [ae_iff]; simp only [not_not]; exact hnull
  filter_upwards [hOff] with x hx
  apply uscRep_eq_at_cont hB
  by_cases hI:x∈interior (posSupport f)
  · exact (lc_continuous_interior hl x hI).continuousAt (isOpen_interior.mem_nhds hI)
  · have hc:x∈(closure (posSupport f))ᶜ := by
      intro H; exact hx ⟨H,hI⟩
    have hE : f =ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      exact le_antisymm (le_of_not_gt (fun H:0<f y=>hy (subset_closure H))) (hn y)
    have hx0:f x=0:=hE.eq_of_nhds
    exact (continuousAt_congr hE).mpr (continuousAt_const)

/-- Upper semicontinuity suffices for existence of a normalized log-concave
mode, because each positive superlevel interval is bounded. -/
theorem lc_exists_mode_usc {f:ℝ→ℝ} (hn:∀x,0≤f x) (hi:Integrable f) (h1:∫x,f x=1)
    (hc:UpperSemicontinuous f) (hl:LogConcave f) : ∃ m, ∀ x,f x≤f m := by
  obtain ⟨x₀,_,_,hx₀,_⟩:=lc_two_positive hn h1
  let R:=1/f x₀
  have hR:0<R:=by dsimp [R]; positivity
  have bound (a b:ℝ) (hab:a≤b) (ha:f x₀≤f a) (hb:f x₀≤f b) : b-a≤R := by
    have H:=lc_interval_mass_bound hn hi h1 hab (fun z hz=>(le_min ha hb).trans (lc_quasiconcave hn hl hz.1 hz.2))
    exact (le_div_iff₀ hx₀).mpr (by linarith only [H])
  have hS (y:ℝ) (hy:f x₀≤f y) : y∈Icc (x₀-R) (x₀+R) := by
    rcases le_total x₀ y with h|h
    · have h':=bound x₀ y h le_rfl hy
      exact ⟨by linarith,by linarith⟩
    · have h':=bound y x₀ h hy le_rfl
      exact ⟨by linarith,by linarith⟩
  have hx:x₀∈Icc (x₀-R) (x₀+R):=hS x₀ le_rfl
  obtain ⟨m,hm,hmax⟩:=(hc.upperSemicontinuousOn (Icc (x₀-R) (x₀+R))).exists_isMaxOn ⟨x₀,hx⟩ isCompact_Icc
  exact ⟨m,fun y=>by by_cases hy:f x₀≤f y; exact hmax (hS y hy); exact (le_of_not_ge hy).trans (hmax hx)⟩

/-- Every input density admits an attained-mode representative with literally
 the same probability law and the same essential maximum. -/
theorem mode_representative {f:ℝ→ℝ} (hn:∀x,0≤f x) (hi:Integrable f) (h1:∫x,f x=1) (hl:LogConcave f) :
    ∃ d:ModeDensity, d.f=ᵐ[(volume:Measure ℝ)] f ∧
      densityMeasure d.f=densityMeasure f ∧ (∀ x,f x≤d.M) := by
  obtain ⟨B,hB,hbounded⟩:=lc_density_bounded hn hi h1 hl
  let g:=uscRep f
  have hg:UpperSemicontinuous g:=uscRep_usc hbounded
  have hlg:LogConcave g:=uscRep_lc hbounded hn hl
  have hae:g=ᵐ[(volume:Measure ℝ)] f := uscRep_ae_eq hbounded hn hl
  have hng (x:ℝ):0≤g x:=(hn x).trans (uscRep_ge hbounded x)
  have hig:Integrable g:=hi.congr hae.symm
  have hg1:∫x,g x=1 := (integral_congr_ae hae).trans h1
  obtain ⟨m,hm⟩:=lc_exists_mode_usc hng hig hg1 hg hlg
  let d:ModeDensity:=⟨g,hig,hg.measurable,hng,hg1,hlg,m,hm⟩
  refine ⟨d,hae,?_,?_⟩
  · unfold densityMeasure
    apply withDensity_congr_ae
    exact hae.mono (fun _ h=>congrArg ENNReal.ofReal h)
  · intro x
    exact (uscRep_ge hbounded x).trans (hm x)

end ReverseRogozin
#print axioms ReverseRogozin.uscRep_lc
#print axioms ReverseRogozin.mode_representative
