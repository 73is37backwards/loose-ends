module

public import problems.fu_li_reverse_rogozin.lean.USCRepresentative
public import problems.fu_li_reverse_rogozin.lean.ReverseRogozinMain

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal MeasureTheory

lemma mode_representative_peak {f:ℝ→ℝ} (hn:∀x,0≤f x) (hi:Integrable f) (h1:∫x,f x=1) (hl:LogConcave f) :
    ∃ d:ModeDensity, d.f=ᵐ[(volume:Measure ℝ)] f ∧
      densityMeasure d.f=densityMeasure f ∧ d.M=sSup (Set.range f) := by
  obtain ⟨d,hd,hlaw,hbound⟩:=mode_representative hn hi h1 hl
  obtain ⟨B,hB,hbounded⟩:=lc_density_bounded hn hi h1 hl
  have hBdd : BddAbove (range f):=⟨B,by rintro _ ⟨x,rfl⟩; exact hbounded x⟩
  have hSup (x:ℝ):f x≤sSup (range f):=le_csSup hBdd (mem_range_self x)
  have hS0:0≤sSup (range f):=(hn 0).trans (hSup 0)
  have hdom:=density_domination_of_bound hSup
  rw [←hlaw] at hdom
  have H:=d.domination hS0 hdom d.m
  refine ⟨d,hd,hlaw,le_antisymm H ?_⟩
  exact csSup_le (range_nonempty f) (by rintro y ⟨x,rfl⟩;exact hbound x)

/-- Actual normalized one-dimensional log-concave density, without any mode
    hypothesis or continuity convention at the support endpoints. -/
structure GeneralDensity where
  f : ℝ→ℝ
  integrable : Integrable f
  measurable : Measurable f
  nonneg : ∀x,0≤f x
  normalized : ∫x,f x=1
  lc : LogConcave f

namespace GeneralDensity
variable (d:GeneralDensity)
def M : ℝ:=sSup (Set.range d.f)
lemma prob : IsProbabilityMeasure (densityMeasure d.f):=density_probability d.integrable d.nonneg d.normalized

def modeRep : ModeDensity := Classical.choose (mode_representative_peak d.nonneg d.integrable d.normalized d.lc)
lemma ae_modeRep : d.modeRep.f=ᵐ[(volume:Measure ℝ)] d.f :=
  (Classical.choose_spec (mode_representative_peak d.nonneg d.integrable d.normalized d.lc)).1
lemma law_modeRep : densityMeasure d.modeRep.f=densityMeasure d.f :=
  (Classical.choose_spec (mode_representative_peak d.nonneg d.integrable d.normalized d.lc)).2.1
lemma peak_modeRep : d.modeRep.M=d.M :=
  (Classical.choose_spec (mode_representative_peak d.nonneg d.integrable d.normalized d.lc)).2.2
lemma M_pos : 0<d.M := d.peak_modeRep ▸ d.modeRep.M_pos

/-- Pointwise supremum equals the least actual dominating density constant. -/
theorem peak_le_iff {C:ℝ} (hC:0≤C):d.M≤C ↔ densityMeasure d.f≤ENNReal.ofReal C • volume :=by
  rw [←d.peak_modeRep,←d.law_modeRep]
  constructor
  · intro h; exact density_domination_of_bound (fun x=>(d.modeRep.mode x).trans h)
  · intro h; exact d.modeRep.domination hC h d.modeRep.m

def exponentialRef : Measure ℝ := signedGammaLaw 0 (1/d.M)
lemma exponentialRef_eq : densityMeasure (expRef d.modeRep).f=d.exponentialRef :=by
  rw [expRef_law,d.peak_modeRep,exponentialRef]
end GeneralDensity

/-- Convolution of a list of arbitrary finite laws; names distinguish it from
`sumLaw` whose inputs are the density records. -/
def convolutionList : List (Measure ℝ)→Measure ℝ
  | []=>Measure.dirac 0
  | μ::L=>μ∗convolutionList L

theorem convolutionList_prob (L:List (Measure ℝ)) (h:∀μ∈L, IsProbabilityMeasure μ) :
    IsProbabilityMeasure (convolutionList L) := by
  induction L with
  | nil => unfold convolutionList;infer_instance
  | cons μ L ih =>
    have := h μ (by simp)
    have := ih (fun ν hv=>h ν (by simp [hv]))
    unfold convolutionList;infer_instance

theorem convolutionList_mode (L:List ModeDensity) : convolutionList (L.map (fun d=>densityMeasure d.f))=sumLaw L := by
  induction L with
  | nil=>rfl
  | cons d L ih=>simp only [List.map_cons,convolutionList,sumLaw,ih]

def generalSumLaw (L:List GeneralDensity) : Measure ℝ := convolutionList (L.map (fun d=>densityMeasure d.f))
def generalExpLaw (L:List GeneralDensity) : Measure ℝ := convolutionList (L.map GeneralDensity.exponentialRef)

lemma generalSum_mode (L:List GeneralDensity) : sumLaw (L.map GeneralDensity.modeRep)=generalSumLaw L :=by
  rw [←convolutionList_mode,List.map_map]
  congr 1
  apply List.map_congr_left
  intro d hd
  exact d.law_modeRep
lemma generalExp_mode (L:List GeneralDensity) : sumLaw ((L.map GeneralDensity.modeRep).map expRef)=generalExpLaw L :=by
  rw [←convolutionList_mode,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro d hd
  exact d.exponentialRef_eq

/-- Transfer an arbitrary independent-list theorem with actual attained mode
    to all normalized log-concave densities, exactly, no peak-limit argument. -/
theorem lift_all_no_modes (sharp:∀ (L:List ModeDensity), 2≤L.length → ∀ {C:ℝ}, 0≤C →
    sumLaw L≤ENNReal.ofReal C • volume → sumLaw (L.map expRef)≤ENNReal.ofReal C • volume)
    (L:List GeneralDensity) (hn:2≤L.length) {C:ℝ} (hC:0≤C)
    (hdom:generalSumLaw L≤ENNReal.ofReal C • volume) : generalExpLaw L≤ENNReal.ofReal C • volume := by
  rw [←generalExp_mode]
  apply sharp _ (by simpa using hn) hC
  rw [generalSum_mode]
  exact hdom

end ReverseRogozin
#print axioms ReverseRogozin.mode_representative_peak
#print axioms ReverseRogozin.GeneralDensity.peak_le_iff
#print axioms ReverseRogozin.lift_all_no_modes
