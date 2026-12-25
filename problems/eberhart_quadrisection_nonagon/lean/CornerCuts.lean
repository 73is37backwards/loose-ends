module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace Eberhart

abbrev P := ℝ×ℝ

def square : Set P := Icc (-12:ℝ) 12 ×ˢ Icc (-12:ℝ) 12

def common : Set P := {p | p∈square ∧ p.1-p.2≤18 ∧ p.2-p.1≤18 ∧ -p.1-p.2≤18}

def octagon : Set P := {p | p∈common ∧ p.1+p.2≤18}

def nonagon : Set P := {p | p∈common ∧ 7*p.1+2*p.2≤90 ∧ 2*p.1+7*p.2≤90}

def oldCut : Set P := {p | p∈common ∧ 18<p.1+p.2}

def newCut : Set P := {p | p∈common ∧ (90<7*p.1+2*p.2 ∨ 90<2*p.1+7*p.2)}

lemma square_closed : IsClosed square := isClosed_Icc.prod isClosed_Icc
lemma square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

lemma common_closed : IsClosed common := by
  exact square_closed.inter ((isClosed_le (continuous_fst.sub continuous_snd) continuous_const).inter
    ((isClosed_le (continuous_snd.sub continuous_fst) continuous_const).inter
      (isClosed_le (continuous_fst.neg.sub continuous_snd) continuous_const)))

lemma common_compact : IsCompact common := square_compact.of_isClosed_subset common_closed (fun _ h=>h.1)
lemma common_meas : MeasurableSet common := common_closed.measurableSet
lemma common_finite : (volume:Measure P) common≠⊤ := common_compact.measure_lt_top.ne

lemma octagon_closed : IsClosed octagon := common_closed.inter (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
lemma octagon_compact : IsCompact octagon := common_compact.of_isClosed_subset octagon_closed (fun _ h=>h.1)

lemma nonagon_closed : IsClosed nonagon := by
  exact common_closed.inter ((isClosed_le (by fun_prop : Continuous (fun p:P=>7*p.1+2*p.2)) continuous_const).inter
    (isClosed_le (by fun_prop : Continuous (fun p:P=>2*p.1+7*p.2)) continuous_const))

lemma nonagon_compact : IsCompact nonagon := common_compact.of_isClosed_subset nonagon_closed (fun _ h=>h.1)

lemma oldCut_meas : MeasurableSet oldCut :=
  common_meas.inter (measurableSet_lt (measurable_const (a:=(18:ℝ))) (measurable_fst.add measurable_snd))
lemma newCut_meas : MeasurableSet newCut :=
  common_meas.inter ((measurableSet_lt (measurable_const (a:=(90:ℝ))) (by fun_prop : Measurable (fun p:P=>7*p.1+2*p.2))).union
    (measurableSet_lt (measurable_const (a:=(90:ℝ))) (by fun_prop : Measurable (fun p:P=>2*p.1+7*p.2))))

lemma octagon_diff : octagon=common\oldCut := by
  ext p
  change (p∈common ∧ p.1+p.2≤18) ↔ (p∈common ∧ ¬(p∈common ∧ 18<p.1+p.2))
  constructor
  · intro h;exact ⟨h.1,fun H=>not_lt_of_ge h.2 H.2⟩
  · intro h;exact ⟨h.1,le_of_not_gt (fun H=>h.2 ⟨h.1,H⟩)⟩
lemma nonagon_diff : nonagon=common\newCut := by
  ext p
  change (p∈common ∧ 7*p.1+2*p.2≤90 ∧ 2*p.1+7*p.2≤90) ↔
    (p∈common ∧ ¬(p∈common ∧ (90<7*p.1+2*p.2∨90<2*p.1+7*p.2)))
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro H
    rcases H.2 with he|he
    · exact not_lt_of_ge h.2.1 he
    · exact not_lt_of_ge h.2.2 he
  · intro h
    exact ⟨h.1,le_of_not_gt (fun H=>h.2 ⟨h.1,Or.inl H⟩),le_of_not_gt (fun H=>h.2 ⟨h.1,Or.inr H⟩)⟩

/-- A vertical cap region. The lower boundary is open, as it is removed
    from the common polygon without deleting its new supporting edge. -/
def cap (I:Set ℝ) (g:ℝ→ℝ) : Set P := {p | p.1∈I ∧ g p.1<p.2 ∧ p.2≤12}

def capOld : Set P := cap (Icc 6 12) (fun x=>18-x)
def capNew1 : Set P := cap (Icc 3 10) (fun x=>(90-2*x)/7)
def capNew2 : Set P := cap (Ioc 10 12) (fun x=>(90-7*x)/2)

lemma oldCut_cap : oldCut=capOld := by
  ext p
  constructor
  · rintro ⟨⟨⟨hx,hy⟩,h1,h2,h3⟩,h4⟩
    exact ⟨⟨(by linarith [hy.2]),hx.2⟩,by linarith,hy.2⟩
  · rintro ⟨⟨hx1,hx2⟩,hy1,hy2⟩
    change 18-p.1<p.2 at hy1
    refine ⟨⟨⟨⟨by linarith,hx2⟩,⟨by linarith,hy2⟩⟩,?_,?_,?_⟩,?_⟩ <;> linarith

lemma newCut_cap : newCut=capNew1∪capNew2 := by
  ext p
  constructor
  · rintro ⟨⟨⟨hx,hy⟩,h1,h2,h3⟩,h4⟩
    by_cases h:p.1≤10
    · left
      refine ⟨⟨?_,h⟩,?_,hy.2⟩
      all_goals rcases h4 with HH|HH <;> linarith [hy.2,h]
    · right
      have hh:10<p.1:=lt_of_not_ge h
      refine ⟨⟨hh,hx.2⟩,?_,hy.2⟩
      rcases h4 with HH|HH <;> linarith
  · rintro (⟨⟨hx1,hx2⟩,hy1,hy2⟩|⟨⟨hx1,hx2⟩,hy1,hy2⟩)
    · change (90-2*p.1)/7<p.2 at hy1
      refine ⟨⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,hy2⟩⟩,?_,?_,?_⟩,Or.inr ?_⟩ <;> linarith
    · change (90-7*p.1)/2<p.2 at hy1
      refine ⟨⟨⟨⟨by linarith,hx2⟩,⟨by linarith,hy2⟩⟩,?_,?_,?_⟩,Or.inl ?_⟩ <;> linarith

lemma capNew_disjoint : Disjoint capNew1 capNew2 := by
  rw [Set.disjoint_left]
  intro p h1 h2
  exact not_lt_of_ge h1.1.2 h2.1.1

lemma cut_in_square_small {p:P} (h:p∈oldCut∨p∈newCut) :
    3≤p.1 ∧ p.1≤12 ∧ 3≤p.2 ∧ p.2≤12 := by
  rw [oldCut_cap,newCut_cap] at h
  rcases h with h|h|h
  · change (6≤p.1∧p.1≤12) ∧ (18-p.1)<p.2 ∧ p.2≤12 at h
    exact ⟨by linarith [h.1.1],h.1.2,by linarith [h.1.2,h.2.1],h.2.2⟩
  · change (3≤p.1∧p.1≤10) ∧ (90-2*p.1)/7<p.2 ∧ p.2≤12 at h
    exact ⟨h.1.1,by linarith [h.1.2],by linarith [h.1.2,h.2.1],h.2.2⟩
  · change (10<p.1∧p.1≤12) ∧ (90-7*p.1)/2<p.2 ∧ p.2≤12 at h
    exact ⟨by linarith [h.1.1],h.1.2,by linarith [h.1.2,h.2.1],h.2.2⟩

lemma cap_meas {I:Set ℝ} (hI:MeasurableSet I) {g:ℝ→ℝ} (hg:Measurable g) :
    MeasurableSet (cap I g) :=
  (measurable_fst hI).inter ((measurableSet_lt (hg.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const))

lemma cap_measure {I:Set ℝ} (hI:MeasurableSet I) {g:ℝ→ℝ} (hg:Measurable g) :
    (volume:Measure P) (cap I g)=∫⁻ x in I,ENNReal.ofReal (12-g x) := by
  change ((volume:Measure ℝ).prod volume) (cap I g)=_
  rw [Measure.prod_apply (cap_meas hI hg)]
  have he (x:ℝ) : (volume:Measure ℝ) ((fun y:ℝ=>(x,y)) ⁻¹' cap I g)=
      I.indicator (fun x:ℝ=>ENNReal.ofReal (12-g x)) x := by
    by_cases hx:x∈I
    · have hset:(fun y:ℝ=>(x,y)) ⁻¹' cap I g=Ioc (g x) 12 := by
        ext y;change (x∈I∧g x<y∧y≤12)↔g x<y∧y≤12;simp [hx]
      rw [hset,Real.volume_Ioc,indicator_of_mem hx]
    · have hset:(fun y:ℝ=>(x,y)) ⁻¹' cap I g=∅:=by
        ext y;change (x∈I∧g x<y∧y≤12)↔False;simp [hx]
      rw [hset,measure_empty,indicator_of_notMem hx]
  simp_rw [he]
  rw [lintegral_indicator hI]

lemma cap_measure_Icc {a b:ℝ} (hab:a≤b) {g:ℝ→ℝ} (hg:Continuous g) (h12:∀x∈Icc a b,g x≤12) :
    (volume:Measure P) (cap (Icc a b) g)=ENNReal.ofReal (∫ x in a..b,(12-g x)) := by
  rw [cap_measure measurableSet_Icc hg.measurable]
  have hi:IntegrableOn (fun x=>12-g x) (Icc a b):=(continuous_const.sub hg).continuousOn.integrableOn_compact isCompact_Icc
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Icc fun x hx=>sub_nonneg.mpr (h12 x hx)),
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]

lemma cap_measure_Ioc {a b:ℝ} (hab:a≤b) {g:ℝ→ℝ} (hg:Continuous g) (h12:∀x∈Icc a b,g x≤12) :
    (volume:Measure P) (cap (Ioc a b) g)=ENNReal.ofReal (∫ x in a..b,(12-g x)) := by
  rw [cap_measure measurableSet_Ioc hg.measurable]
  have hi:IntegrableOn (fun x=>12-g x) (Ioc a b):=((continuous_const.sub hg).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx=>sub_nonneg.mpr (h12 x (Ioc_subset_Icc_self hx))),
    ←intervalIntegral.integral_of_le hab]

lemma capOld_area : (volume:Measure P) capOld=18 := by
  unfold capOld
  rw [cap_measure_Icc (by norm_num) (by fun_prop) (by intro x hx;linarith [hx.1])]
  have he:(fun x:ℝ=>12-(18-x))=fun x=>x-6:=by funext x;ring
  rw [he,intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x:ℝ=>x)).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const]
  norm_num

lemma capNew1_area : (volume:Measure P) capNew1=7 := by
  unfold capNew1
  rw [cap_measure_Icc (by norm_num) (by fun_prop) (by intro x hx;linarith [hx.1])]
  have he:(fun x:ℝ=>12-(90-2*x)/7)=fun x=>(2/7:ℝ)*x-6/7:=by funext x;ring
  rw [he,intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x:ℝ=>(2/7:ℝ)*x)).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
  norm_num

lemma capNew2_area : (volume:Measure P) capNew2=11 := by
  unfold capNew2
  rw [cap_measure_Ioc (by norm_num) (by fun_prop) (by intro x hx;linarith [hx.1])]
  have he:(fun x:ℝ=>12-(90-7*x)/2)=fun x=>(7/2:ℝ)*x-33:=by funext x;ring
  rw [he,intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x:ℝ=>(7/2:ℝ)*x)).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
  norm_num

theorem oldCut_area : (volume:Measure P) oldCut=18 := by rw [oldCut_cap,capOld_area]
theorem newCut_area : (volume:Measure P) newCut=18 := by
  rw [newCut_cap,measure_union capNew_disjoint (cap_meas measurableSet_Ioc (by fun_prop)),capNew1_area,capNew2_area]
  norm_num

#print axioms oldCut_area
#print axioms newCut_area
end Eberhart
