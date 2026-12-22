module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FairCell
public import Mathlib.Probability.BorelCantelli

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal
namespace Occupancy
noncomputable section

open Filter

def activeEvent (i:ℕ) : Set (ℕ→Mark) := {ω | (ω i).1=true}

theorem measurable_activeEvent (i:ℕ) : MeasurableSet (activeEvent i) :=
  ((measurable_of_countable (fun m:Mark=>m.1)).comp (measurable_pi_apply i)) (measurableSet_singleton true)

theorem activeEvent_probability (p:ℕ→ℕ) (hp:∀ i,2≤p i) (i:ℕ) :
    markedModel p hp (activeEvent i)=ENNReal.ofReal (2/(p i:ℝ)) := by
  unfold markedModel
  have E : activeEvent i = (Function.eval i) ⁻¹' {m:Mark|m.1=true} := rfl
  rw [E,← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
    Measure.infinitePi_map_eval,← ENNReal.ofReal_toReal (measure_ne_top _ _),← measureReal_def,
    local_active_probability]

theorem activeEvent_indep (p:ℕ→ℕ) (hp:∀ i,2≤p i) :
    iIndepSet activeEvent (markedModel p hp) := by
  rw [iIndepSet_iff_meas_biInter measurable_activeEvent]
  intro s
  have E : (⋂ i∈s,activeEvent i) = (s:Set ℕ).pi (fun _=>{m:Mark | m.1=true}) := by
    ext ω
    simp [activeEvent,Set.mem_pi]
  rw [E,markedModel,Measure.infinitePi_pi _ (fun _ _=>MeasurableSet.of_discrete)]
  apply Finset.prod_congr rfl
  intro i _
  change (markMeasure (p i) (hp i)) {m|m.1=true}=markedModel p hp (activeEvent i)
  rw [activeEvent_probability,← local_active_probability (p i) (hp i),
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem active_frequently (p:ℕ→ℕ) (hp:∀ i,2≤p i)
    (hdiv:(∑' i, ENNReal.ofReal (2/(p i:ℝ)))=∞) :
    ∀ᵐ ω ∂markedModel p hp, ∀ n:ℕ,∃ i≥n,(ω i).1=true := by
  have H := measure_limsup_eq_one measurable_activeEvent (activeEvent_indep p hp) (by simpa only [activeEvent_probability] using hdiv)
  have he : ∀ᵐ ω ∂markedModel p hp, ω∈limsup activeEvent atTop := by
    rw [ae_iff]
    change markedModel p hp (limsup activeEvent atTop)ᶜ=0
    rw [measure_compl (MeasurableSet.measurableSet_limsup measurable_activeEvent) (measure_ne_top _ _),H,measure_univ]
    simp
  filter_upwards [he] with ω hω
  exact frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp hω)

theorem active_finset_exists (ω:ℕ→Mark) (hω:∀ n:ℕ,∃ i≥n,(ω i).1=true) (k:ℕ) :
    ∃ S:Finset ℕ,S.card=k ∧ ∀ i∈S,(ω i).1=true := by
  induction k with
  | zero=>exact ⟨∅,by simp⟩
  | succ k ih=>
    obtain ⟨S,hS,hact⟩:=ih
    obtain ⟨i,hi,hia⟩:=hω (S.sup id+1)
    have hni:i∉S := by
      intro hx
      have hh := Finset.le_sup (f:=id) hx
      change i≤S.sup id at hh
      omega
    refine ⟨insert i S,by simp [hni,hS],?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hia
    · exact hact x hx

def activeCell (J:Finset ℕ) : Set (ℕ→Mark) := {ω|∀ i∈J,(ω i).1=true}

theorem measurable_activeCell (J:Finset ℕ) : MeasurableSet (activeCell J) := by
  have E : activeCell J=⋂ i∈J,activeEvent i := by ext ω; simp [activeCell,activeEvent]
  rw [E]
  exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun _=>measurable_activeEvent i

theorem flip_activeCell (A J:Finset ℕ) (ω:ℕ→Mark) :
    flipBits A ω∈activeCell J ↔ ω∈activeCell J := by simp [activeCell,flipBits_active]

theorem one_mass_active_cover (p:ℕ→ℕ) (hp:∀ i,2≤p i)
    (hdiv:(∑' i, ENNReal.ofReal (2/(p i:ℝ)))=∞) (k:ℕ) :
    ∃ J:ℕ→Finset ℕ,(∀ j,(J j).card=k) ∧
      ∀ᵐ ω ∂markedModel p hp, ω∈⋃ j,activeCell (J j) := by
  let T := {J:Finset ℕ // J.card=k}
  let : Nonempty T := ⟨⟨Finset.range k,by simp⟩⟩
  obtain ⟨J,hJ⟩:=exists_surjective_nat T
  refine ⟨fun j=>(J j).1,fun j=>(J j).2,?_⟩
  filter_upwards [active_frequently p hp hdiv] with ω hω
  obtain ⟨S,hS,hact⟩:=active_finset_exists ω hω k
  obtain ⟨j,hj⟩:=hJ ⟨S,hS⟩
  apply Set.mem_iUnion.mpr
  use j
  rw [hj]
  exact hact

theorem positive_atom_zero_marked (p:ℕ→ℕ) (hp:∀ i,2≤p i)
    (hdiv:(∑' i, ENNReal.ofReal (2/(p i:ℝ)))=∞)
    (f:(ℕ→ℕ)→ℝ) (hf:Measurable f) (z:ℝ) (hz:0<z)
    (hstrict:∀ᵐ ω ∂markedModel p hp, FiniteStrict f (fun i=>exponent (ω i))) :
    markedModel p hp (atomCell f z)=0 := by
  classical
  let μ:=markedModel p hp
  let C:=atomCell f z
  have hC:=measurable_atomCell f hf z
  have H : ∀ m:ℕ, μ C ≤ ENNReal.ofReal (centralRate m) := by
    intro m
    obtain ⟨J,hJ,hcover⟩:=one_mass_active_cover p hp hdiv (2*m)
    let E := fun j=>activeCell (J j)
    let D := disjointed E
    have hme : ∀ j,MeasurableSet (E j) := fun j=>measurable_activeCell _
    have hmd : ∀ j,MeasurableSet (D j) := MeasurableSet.disjointed hme
    have hd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
    have hsub : ∀ j,D j⊆E j := disjointed_subset _
    have hinv : ∀ j ω A,flipBits A ω∈D j ↔ ω∈D j := by
      intro j ω A
      simp only [D,disjointed_eq_inter_compl,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,E,flip_activeCell]
    have hbound : ∀ j,μ (C∩D j)≤ENNReal.ofReal (centralRate m)*μ (D j) := by
      intro j
      exact cell_atom_bound p hp (J j) m (hJ j) f hf z hz (D j) (hmd j)
        (fun ω hw=>hsub j hw) (hinv j) hstrict
    have hfull : ∀ᵐ ω ∂μ,ω∈⋃ j,D j := by
      simpa only [D,iUnion_disjointed] using hcover
    have heq : C =ᵐ[μ] ⋃ j,C∩D j := by
      filter_upwards [hfull] with ω hw
      obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hw
      constructor
      · intro hc
        exact Set.mem_iUnion.mpr ⟨j,⟨hc,hj⟩⟩
      · intro hu
        obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hu
        exact hi.1
    rw [measure_congr heq,measure_iUnion (fun i j hij=>(hd hij).mono (Set.inter_subset_right) (Set.inter_subset_right)) (fun j=>hC.inter (hmd j))]
    calc
      _ ≤ ∑' j, ENNReal.ofReal (centralRate m)*μ (D j) := tsum_le_tsum hbound
      _ = ENNReal.ofReal (centralRate m)*μ (⋃ j,D j) := by rw [ENNReal.tsum_mul_left,measure_iUnion hd hmd]
      _ ≤ _ := by
        calc
          _ ≤ ENNReal.ofReal (centralRate m)*μ univ := by gcongr; exact subset_univ _
          _ = _ := by simp
  by_contra hn
  have hpos : 0<(μ C).toReal := ENNReal.toReal_pos hn (measure_ne_top _ _)
  obtain ⟨m,hm⟩:=centralRate_small ((μ C).toReal/2) (by positivity)
  have Hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (H m)
  rw [ENNReal.toReal_ofReal (centralRate_nonneg m)] at Hb
  linarith [hm m le_rfl]

theorem positive_atom_zero (p:ℕ→ℕ) (hp:∀ i,2≤p i)
    (hdiv:(∑' i, ENNReal.ofReal (2/(p i:ℝ)))=∞)
    (f:(ℕ→ℕ)→ℝ) (hf:Measurable f) (z:ℝ) (hz:0<z)
    (hstrict:∀ᵐ v ∂geometricPrimeModel p hp, FiniteStrict f v) :
    geometricPrimeModel p hp {v|f v=z}=0 := by
  have hm : Measurable (fun (ω:ℕ→Mark) i=>exponent (ω i)) :=
    Measurable.of_eval (fun i=>(measurable_of_countable exponent).comp (measurable_pi_apply i))
  have hs : ∀ᵐ ω ∂markedModel p hp,FiniteStrict f (fun i=>exponent (ω i)) := by
    rw [← exponent_model_law p hp] at hstrict
    exact ae_of_ae_map hm.aemeasurable hstrict
  change geometricPrimeModel p hp (f ⁻¹' {z})=0
  rw [← exponent_model_law p hp,Measure.map_apply hm (hf (measurableSet_singleton z))]
  exact positive_atom_zero_marked p hp hdiv f hf z hz hs

#print axioms active_frequently
#print axioms positive_atom_zero

end
end Occupancy

