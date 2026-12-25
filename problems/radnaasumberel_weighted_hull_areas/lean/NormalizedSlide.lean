module

public import problems.radnaasumberel_weighted_hull_areas.lean.TriangleArea
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section


noncomputable section
set_option maxHeartbeats 500000
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Pointwise
namespace Radnaasumberel

def A : P := (1,0)
def C : P := (0,1)
def B (t:ℝ) : P := (t,-t)
def level (q:P) : ℝ := q.1+q.2

def feasible (t:ℝ) (q:P) : Prop := 1≤level q ∧ 0≤q.1+t*(level q-1) ∧ 0≤q.2-t*(level q-1)

lemma feasible_convex (t:ℝ) : Convex ℝ {q:P | feasible t q} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp0,hp1,hp2⟩
  rcases hq with ⟨hq0,hq1,hq2⟩
  change 1≤a*p.1+b*q.1+(a*p.2+b*q.2) ∧
    0≤a*p.1+b*q.1+t*(a*p.1+b*q.1+(a*p.2+b*q.2)-1) ∧
    0≤a*p.2+b*q.2-t*(a*p.1+b*q.1+(a*p.2+b*q.2)-1)
  unfold level at hp0 hp1 hp2 hq0 hq1 hq2
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hp0 ha,mul_le_mul_of_nonneg_left hq0 hb]
  · have hh := congrArg (fun z:ℝ=>t*z) hab
    nlinarith [mul_nonneg ha hp1,mul_nonneg hb hq1]
  · have hh := congrArg (fun z:ℝ=>t*z) hab
    nlinarith [mul_nonneg ha hp2,mul_nonneg hb hq2]

lemma feasible_hull {S:Set P} {t:ℝ} (h:∀q∈S,feasible t q) :
    ∀ q∈convexHull ℝ S,feasible t q := convexHull_min (show S ⊆ {q:P | feasible t q} from h) (feasible_convex t)

lemma level_B (t:ℝ) : level (B t)=0 := by simp [level,B]
lemma level_A : level A=1 := by norm_num [level,A]
lemma level_C : level C=1 := by norm_num [level,C]

lemma segment_AC_of_coords {z:P} (hz1 : 0≤z.1) (hz2 : 0≤z.2) (hs : level z=1) : z∈segment ℝ A C := by
  refine ⟨z.1,z.2,hz1,hz2,hs,?_⟩
  ext <;> simp [A,C]

/-- The union of the fixed hull and the moving ear stays convex because every
    segment from the moving vertex crosses the ear's base segment. -/
theorem slide_union {S:Set P} {t:ℝ} (ha:A∈S) (hc:C∈S) (h:∀q∈S,feasible t q) :
    convexHull ℝ (insert (B t) S) = convexHull ℝ S ∪ convexHull ℝ ({B t,A,C}:Set P) := by
  let Q:=convexHull ℝ S
  let T:=convexHull ℝ ({B t,A,C}:Set P)
  have hA : A∈Q := subset_convexHull ℝ S ha
  have hC : C∈Q := subset_convexHull ℝ S hc
  have hQ : Convex ℝ Q := convex_convexHull ℝ S
  have hT : Convex ℝ T := convex_convexHull ℝ _
  have hBT : B t∈T := subset_convexHull ℝ _ (by simp)
  have hAT : A∈T := subset_convexHull ℝ _ (by simp)
  have hCT : C∈T := subset_convexHull ℝ _ (by simp)
  apply le_antisymm
  · rw [convexHull_insert ⟨A,ha⟩]
    intro x hx
    obtain ⟨z,hz,q,hq,hxseg⟩:=mem_convexJoin.mp hx
    have he : z=B t := mem_singleton_iff.mp hz
    subst z
    obtain ⟨l,r,hl,hr,hlr,heq⟩:=hxseg
    have ⟨hs,hx,hyp⟩ := feasible_hull h q hq
    let s:=level q
    have hs0 : 0<s := zero_lt_one.trans_le hs
    let y : P := (1-1/s) • B t + (1/s) • q
    have hy1 : y.1=(q.1+t*(s-1))/s := by
      simp [y,B,div_eq_mul_inv]
      field_simp [hs0.ne']
      ring
    have hy2 : y.2=(q.2-t*(s-1))/s := by
      simp [y,B,div_eq_mul_inv]
      field_simp [hs0.ne']
      ring
    have hy_level : level y=1 := by
      unfold level
      rw [hy1,hy2,← add_div]
      have he : q.1+t*(s-1)+(q.2-t*(s-1))=s := by unfold s level; ring
      rw [he,div_self hs0.ne']
    have hyA : y∈segment ℝ A C := segment_AC_of_coords (by rw [hy1]; exact div_nonneg hx hs0.le)
      (by rw [hy2]; exact div_nonneg hyp hs0.le) hy_level
    have hyQ : y∈Q := hQ.segment_subset hA hC hyA
    have hyT : y∈T := hT.segment_subset hAT hCT hyA
    by_cases hrsmall : r≤1/s
    · right
      have hm : r*s≤1 := (le_div_iff₀ hs0).mp hrsmall
      have H := hT hBT hyT (sub_nonneg.mpr hm) (mul_nonneg hr hs0.le) (by ring : 1-r*s+r*s=1)
      have Hx : (1-r*s) • B t+(r*s) • y=x := by
        rw [← heq, show l=1-r by linarith]
        ext <;> simp [y,B,div_eq_mul_inv] <;> field_simp [hs0.ne'] <;> ring
      rwa [Hx] at H
    · left
      have hrs : 1<r*s := (div_lt_iff₀ hs0).mp (lt_of_not_ge hrsmall)
      have hr1 : r≤1 := by linarith
      have hs1 : 1<s := by
        by_contra! hle
        have H := mul_le_mul_of_nonneg_left hle hr
        nlinarith
      let a := (r*s-1)/(s-1)
      have ha0 : 0≤a := div_nonneg (by linarith) (sub_nonneg.mpr hs1.le)
      have ha1 : a≤1 := by
        apply (div_le_one (sub_pos.mpr hs1)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hr1 hs0.le]
      have H := hQ hyQ hq (sub_nonneg.mpr ha1) ha0 (by ring : 1-a+a=1)
      have hxy : (1-a) • y+a • q=x := by
        rw [← heq, show l=1-r by linarith]
        ext <;> simp [a,y,B,div_eq_mul_inv] <;> field_simp [hs0.ne',ne_of_gt (sub_pos.mpr hs1)] <;> ring
      rwa [hxy] at H
  · apply union_subset
    · exact convexHull_mono (subset_insert _ _)
    · apply convexHull_mono
      intro p hp
      simp only [mem_insert_iff,mem_singleton_iff] at hp
      rcases hp with rfl|rfl|rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ha
      · exact mem_insert_of_mem _ hc

lemma level_line_null : (volume:Measure P) {q:P | level q=1}=0 := by
  have hm : MeasurableSet {q:P | level q=1} := (measurable_fst.add measurable_snd) (measurableSet_singleton 1)
  change ((volume:Measure ℝ).prod volume) _=0
  rw [Measure.prod_apply hm]
  have H (x:ℝ) : (fun y:ℝ=>(x,y)) ⁻¹' {q:P | level q=1} = {1-x} := by
    ext y; change x+y=1 ↔ y=1-x
    constructor <;> intro H <;> linarith
  simp_rw [H,measure_singleton,lintegral_zero]

lemma ear_area (t:ℝ) : hullArea ({B t,A,C}:Set P)=1/2 := by
  rw [triArea_eq]
  unfold triArea orient det B A C
  have he : (1-t)*(1+t)-t*(-t)=1 := by ring
  simp only [Prod.fst_sub,Prod.snd_sub,zero_sub,sub_neg_eq_add,zero_add]
  rw [he]; norm_num

theorem slide_area {S:Finset P} {t:ℝ} (ha:A∈S) (hc:C∈S) (h:∀q∈S,feasible t q) :
    hullArea (insert (B t) (↑S:Set P))=hullArea (↑S:Set P)+1/2 := by
  let Q := convexHull ℝ (↑S:Set P)
  let T := convexHull ℝ ({B t,A,C}:Set P)
  have he := slide_union (S:=(↑S:Set P)) (t:=t) ha hc h
  have hQ : IsCompact Q := S.finite_toSet.isCompact_convexHull ℝ
  have hT : IsCompact T := ((finite_singleton C).insert A |>.insert (B t)).isCompact_convexHull ℝ
  have hnull : (volume:Measure P) (Q∩T)=0 := by
    apply measure_mono_null (s:=Q∩T) (t:={q:P|level q=1}) _ level_line_null
    intro q hq
    have hq1 := (feasible_hull (S:=(↑S:Set P)) (t:=t) h q hq.1).1
    have hq2 : level q≤1 := by
      have hs : ({B t,A,C}:Set P)⊆{q:P|level q≤1} := by
        intro p hp
        simp only [mem_insert_iff,mem_singleton_iff] at hp
        rcases hp with rfl|rfl|rfl <;> simp [level_B,level_A,level_C]
      apply convexHull_min hs _ hq.2
      intro p hp q hq a b ha hb hab
      change p.1+p.2≤1 at hp
      change q.1+q.2≤1 at hq
      change a*p.1+b*q.1+(a*p.2+b*q.2)≤1
      nlinarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb]
    exact le_antisymm hq2 hq1
  have hdis : AEDisjoint (volume:Measure P) Q T := hnull
  unfold hullArea
  rw [he]
  have H := measureReal_union₀ (μ:=(volume:Measure P)) hT.measurableSet.nullMeasurableSet hdis
      hQ.measure_lt_top.ne hT.measure_lt_top.ne
  rw [H]
  change hullArea (↑S:Set P)+hullArea ({B t,A,C}:Set P)=hullArea (↑S:Set P)+1/2
  rw [ear_area]

#print axioms slide_union
#print axioms slide_area
end Radnaasumberel
