module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.ActivationCore

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal
namespace Occupancy
noncomputable section

open scoped symmDiff

def flipLocal (m : Mark) : Mark := (m.1,(!m.2.1,m.2.2))

theorem fair_flip : fair.map Bool.not = fair := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable Bool.not) (measurableSet_singleton b)]
  have h : σ halfParam = halfParam := by apply Subtype.ext; norm_num [halfParam]
  cases b <;> simp [fair,bernoulliMeasure_def,h]

theorem mark_flip (p:ℕ) (hp:2≤p) :
    (markMeasure p hp).map flipLocal = markMeasure p hp := by
  have E : flipLocal = Prod.map id (Prod.map Bool.not id) := by rfl
  rw [E,markMeasure,← Measure.map_prod_map _ _ measurable_id (measurable_of_countable _),
    ← Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id,
    Measure.map_id,Measure.map_id,fair_flip]

def flipBits {ι:Type*} [DecidableEq ι] (J:Finset ι) (ω:ι→Mark) : ι→Mark :=
  fun i => if i∈J then flipLocal (ω i) else ω i

theorem measurable_flipBits {ι:Type*} [DecidableEq ι] (J:Finset ι) :
    Measurable (flipBits J) := by
  apply Measurable.of_eval
  intro i
  by_cases hi:i∈J
  · simpa [flipBits,hi,Function.comp_def] using
      (measurable_of_countable flipLocal).comp (measurable_pi_apply i)
  · simpa [flipBits,hi] using (measurable_pi_apply i : Measurable (fun ω:ι→Mark=>ω i))

theorem flipBits_preserves {ι:Type*} [DecidableEq ι] (p:ι→ℕ) (hp:∀ i,2≤p i) (J:Finset ι) :
    (markedModel p hp).map (flipBits J) = markedModel p hp := by
  unfold markedModel
  rw [show flipBits J = (fun ω i => (if i∈J then flipLocal else id) (ω i)) by
    funext ω i; by_cases hi:i∈J <;> simp [flipBits,hi]]
  rw [Measure.infinitePi_map_pi _ (fun i=>measurable_of_countable _)]
  congr 1
  funext i
  split_ifs with hi
  · exact mark_flip (p i) (hp i)
  · exact Measure.map_id

theorem flipBits_active {ι:Type*} [DecidableEq ι] (J:Finset ι) (ω:ι→Mark) (i:ι) :
    (flipBits J ω i).1 = (ω i).1 := by
  by_cases hi:i∈J <;> simp [flipBits,hi,flipLocal]

def assignBits {ι:Type*} [DecidableEq ι] (J:Finset ι) (A:Finset J) (ω:ι→Mark) : ι→ℕ :=
  fun i => if hi:i∈J then if (⟨i,hi⟩:J) ∈ A then (ω i).2.2+1 else 0
    else exponent (ω i)

def originalBits {ι:Type*} [DecidableEq ι] (J:Finset ι) (ω:ι→Mark) : Finset J :=
  Finset.univ.filter (fun i : J => (ω i).2.1=true)

theorem assignBits_flip {ι:Type*} [DecidableEq ι] (J:Finset ι) (ω:ι→Mark)
    (hact:∀ i∈J,(ω i).1=true) (A:Finset J) :
    (fun i=>exponent (flipBits (A.map (Function.Embedding.subtype (·∈J))) ω i)) =
      assignBits J (A ∆ originalBits J ω) ω := by
  funext i
  by_cases hi:i∈J
  · have hb := hact i hi
    have H : i∈A.map (Function.Embedding.subtype (·∈J)) ↔ (⟨i,hi⟩:J)∈A := by simp; exact ⟨fun ⟨_,h⟩=>h, fun h=>⟨hi,h⟩⟩
    rw [assignBits,dite_eq_left hi]
    simp only [flipBits,H,Finset.mem_symmDiff,originalBits,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hA:(⟨i,hi⟩:J)∈A <;> cases hbit:(ω i).2.1 <;> simp [hA,hbit,exponent,flipLocal,hb]
  · have H : i∉A.map (Function.Embedding.subtype (·∈J)) := by
      intro hx
      obtain ⟨x,_,rfl⟩:=Finset.mem_map.mp hx
      exact hi x.property
    simp [assignBits,hi,flipBits,H]

theorem assignBits_rel {ι:Type*} [DecidableEq ι] (J:Finset ι) (ω:ι→Mark)
    (A B:Finset J) (hAB:A⊂B) :
    (∀ i,assignBits J A ω i≤assignBits J B ω i) ∧
    assignBits J A ω≠assignBits J B ω ∧
    (∀ i,assignBits J A ω i≠assignBits J B ω i → assignBits J A ω i=0) ∧
    (∀ i∉J,assignBits J A ω i=exponent (ω i) ∧ assignBits J B ω i=exponent (ω i)) := by
  have hs : A⊆B := hAB.1
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    by_cases hi:i∈J
    · simp only [assignBits,dite_eq_left hi]
      by_cases ha:(⟨i,hi⟩:J)∈A
      · simp [ha,hs ha]
      · simp [ha]
    · simp [assignBits,hi]
  · obtain ⟨i,hiB,hiA⟩ := Finset.exists_of_ssubset hAB
    intro he
    have H := congrFun he i.val
    simp [assignBits,i.property,hiA,hiB] at H
  · intro i h
    by_cases hi:i∈J
    · simp only [assignBits,dite_eq_left hi] at *
      by_cases ha:(⟨i,hi⟩:J)∈A
      · simp [ha,hs ha] at h
      · simp [ha]
    · simp [assignBits,hi] at h
  · intro i hi
    simp [assignBits,hi]

#print axioms flipBits_preserves
#print axioms assignBits_rel

def FiniteStrict {ι:Type*} (f:(ι→ℕ)→ℝ) (base:ι→ℕ) : Prop :=
  ∀ (J:Finset ι) (v w:ι→ℕ),
    (∀ i∉J, v i=base i ∧ w i=base i) →
    (∀ i, v i≤w i) → v≠w → (∀ i, v i≠w i → v i=0) →
    0<f v → f w<f v

def atomCell {ι:Type*} (f:(ι→ℕ)→ℝ) (z:ℝ) : Set (ι→Mark) :=
  {ω | f (fun i=>exponent (ω i))=z}

theorem measurable_atomCell {ι:Type*} (f:(ι→ℕ)→ℝ) (hf:Measurable f) (z:ℝ) :
    MeasurableSet (atomCell f z) := by
  apply (hf.comp (Measurable.of_eval (fun i => (measurable_of_countable exponent).comp (measurable_pi_apply i)))) (measurableSet_singleton z)

theorem flip_sum_bound {ι:Type*} [DecidableEq ι] (J:Finset ι) (m:ℕ)
    (hJ:J.card=2*m) (ω:ι→Mark) (hact:∀ i∈J,(ω i).1=true)
    (f:(ι→ℕ)→ℝ) (z:ℝ) (hz:0<z) (hstrict:FiniteStrict f (fun i=>exponent (ω i))) :
    (∑ A : Finset J, (atomCell f z).indicator (1: (ι→Mark)→ℝ)
       (flipBits (A.map (Function.Embedding.subtype (·∈J))) ω)) ≤ (2:ℝ)^(2*m)*centralRate m := by
  classical
  let g : Finset J→ℝ := fun A=>f (assignBits J A ω)
  have hg : ∀ A B:Finset J,A⊂B → 0<g A → g B<g A := by
    intro A B hAB hp
    obtain ⟨hl,hn,hzero,houtside⟩:=assignBits_rel J ω A B hAB
    exact hstrict J _ _ houtside hl hn hzero hp
  have hc : Fintype.card J=2*m := by simpa using hJ
  have H := even_level_prob_bound m hc g z hz hg
  have H' := (div_le_iff₀ (by positivity : 0<(2:ℝ)^(2*m))).mp H
  let e : Finset J ≃ Finset J :=
    { toFun := fun A=>A ∆ originalBits J ω
      invFun := fun A=>A ∆ originalBits J ω
      left_inv := fun _=>symmDiff_symmDiff_cancel_right _ _
      right_inv := fun _=>symmDiff_symmDiff_cancel_right _ _ }
  have He : (∑ A:Finset J, (if g (e A)=z then (1:ℝ) else 0)) =
      (∑ A:Finset J, (if g A=z then (1:ℝ) else 0)) :=
    e.sum_comp (fun A=>if g A=z then (1:ℝ) else 0)
  calc
    _ = ∑ A:Finset J, (if g (e A)=z then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Set.indicator]
      simp only [atomCell,mem_ofPred_eq,Pi.one_apply]
      simp [assignBits_flip J ω hact A,g,e]
    _ = _ := He
    _ = (((Finset.univ : Finset (Finset J)).filter (fun A=>g A=z)).card:ℝ) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := by simpa [mul_comm] using H'

theorem cell_atom_bound {ι:Type*} [DecidableEq ι] (p:ι→ℕ) (hp:∀ i,2≤p i)
    (J:Finset ι) (m:ℕ) (hJ:J.card=2*m)
    (f:(ι→ℕ)→ℝ) (hf:Measurable f) (z:ℝ) (hz:0<z)
    (cell:Set (ι→Mark)) (hcell:MeasurableSet cell)
    (hact:∀ ω∈cell,∀ i∈J,(ω i).1=true)
    (hinv:∀ ω A, flipBits A ω ∈ cell ↔ ω∈cell)
    (hstrict:∀ᵐ ω ∂markedModel p hp, FiniteStrict f (fun i=>exponent (ω i))) :
    (markedModel p hp) (atomCell f z ∩ cell) ≤ ENNReal.ofReal (centralRate m) * markedModel p hp cell := by
  classical
  let μ := markedModel p hp
  let C := atomCell f z ∩ cell
  have hC : MeasurableSet C := (measurable_atomCell f hf z).inter hcell
  let ind : Finset J→(ι→Mark)→ℝ := fun A ω =>
    C.indicator 1 (flipBits (A.map (Function.Embedding.subtype (·∈J))) ω)
  have hInt : ∀ A, Integrable (ind A) μ := by
    intro A
    have H := (integrable_const (μ:=μ) (1:ℝ)).indicator (hC.preimage (measurable_flipBits (A.map (Function.Embedding.subtype (·∈J)))))
    convert H using 1
    ext ω
    simp [ind,Set.indicator]
  have hMass : ∀ A, (∫ ω,ind A ω ∂μ) = μ.real C := by
    intro A
    let T := A.map (Function.Embedding.subtype (·∈J))
    have ht:=flipBits_preserves p hp T
    have H : ind A = (flipBits T ⁻¹' C).indicator 1 := by ext ω; simp [ind,T,Set.indicator]
    rw [H,integral_indicator_one (hC.preimage (measurable_flipBits T))]
    rw [measureReal_def,← Measure.map_apply (measurable_flipBits T) hC,ht]
    rfl
  let K : ℝ := (2:ℝ)^(2*m)
  have hK : 0<K := by unfold K; positivity
  have hcard : (Fintype.card (Finset J):ℝ)=K := by simp [K,Fintype.card_finset,hJ]
  have hpt : (fun ω=>∑ A:Finset J,ind A ω) ≤ᵐ[μ]
      fun ω=>cell.indicator (fun _=>K*centralRate m) ω := by
    filter_upwards [hstrict] with ω hs
    by_cases hw:ω∈cell
    · have H := flip_sum_bound J m hJ ω (hact ω hw) f z hz hs
      simp only [Set.indicator_of_mem hw]
      convert H using 1
      apply Finset.sum_congr rfl
      intro A _
      simp [ind,C,Set.indicator,hinv,hw]
    · have H : ∀ A:Finset J,ind A ω=0 := by
        intro A
        simp [ind,C,Set.indicator,hinv,hw]
      simp [H,hw]
  have hI := integral_mono_ae (integrable_finsetSum Finset.univ (fun A _=>hInt A))
    ((integrable_const _).indicator hcell) hpt
  rw [integral_finsetSum Finset.univ (fun A _=>hInt A)] at hI
  simp only [hMass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard] at hI
  rw [integral_indicator_const _ hcell,smul_eq_mul] at hI
  have H : μ.real C≤centralRate m*μ.real cell := by
    apply (mul_le_mul_iff_right₀ hK).mp
    nlinarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (centralRate_nonneg m)]
  exact H

#print axioms cell_atom_bound

end
end Occupancy

