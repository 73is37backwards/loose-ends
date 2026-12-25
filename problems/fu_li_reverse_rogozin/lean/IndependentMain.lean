module

public import problems.fu_li_reverse_rogozin.lean.IndependentLaw
public import problems.fu_li_reverse_rogozin.lean.HeterogeneousMain

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal MeasureTheory BigOperators

variable {ι Ω Ω':Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P:Measure Ω} [IsProbabilityMeasure P] {Q:Measure Ω'} [IsProbabilityMeasure Q]

/-- The measure statement applied directly to independent random variables
on any two probability spaces. -/
theorem reverse_rogozin_independent_sum
    (X:ι→Ω→ℝ) (Z:ι→Ω'→ℝ) (D:ι→GeneralDensity)
    (hX:iIndepFun X P) (hZ:iIndepFun Z Q)
    (hmX:∀i,Measurable (X i)) (hmZ:∀ i,Measurable (Z i))
    (hXd:∀ i,P.map (X i)=densityMeasure (D i).f)
    (hZd:∀ i,Q.map (Z i)=(D i).exponentialRef)
    (L:List ι) (hL:L.Nodup) (hn:2≤L.length)
    {C:ℝ} (hC:0≤C) (hdom:P.map (L.map X).sum≤ENNReal.ofReal C • volume) :
    Q.map (L.map Z).sum≤ENNReal.ofReal C • volume :=
  independent_sum_of_convolution (fun L hn C hC hdom ↦
    reverse_rogozin_heterogeneous L (by rintro rfl; simp at hn) hC hdom)
    X Z D hX hZ hmX hmZ hXd hZd L hL hn hC hdom

/-- Literal probability-space version in terms of actual attained density
peaks. In particular, min-entropy reverses this inequality. -/
theorem reverse_rogozin_independent_sum_peaks
    [Fintype ι] (hne:Nonempty ι)
    (X:ι→Ω→ℝ) (Z:ι→Ω'→ℝ) (D:ι→GeneralDensity)
    (hX:iIndepFun X P) (hZ:iIndepFun Z Q)
    (hmX:∀ i,Measurable (X i)) (hmZ:∀ i,Measurable (Z i))
    (hXd:∀ i,P.map (X i)=densityMeasure (D i).f)
    (hZd:∀ i,Q.map (Z i)=(D i).exponentialRef) :
    ∃ d e:ModeDensity, densityMeasure d.f=P.map (fun ω↦∑ i,X i ω) ∧
      densityMeasure e.f=Q.map (fun ω↦∑ i,Z i ω) ∧ e.M≤d.M := by
  classical
  let L := (Finset.univ:Finset ι).toList
  have hL : L.Nodup := Finset.nodup_toList _
  have hL' : L≠[] := by
    obtain ⟨i⟩:=hne
    have H:i∈L:=by simp [L]
    intro he
    rw [he] at H
    exact List.not_mem_nil H
  have hDL : L.map D≠[] := by simpa using hL'
  have hSumX : (L.map X).sum=(fun ω↦∑ i,X i ω) := by
    rw [list_sum_eq_finset_sum X L hL]
    funext ω
    rw [show L.toFinset=Finset.univ by simp [L],Finset.sum_apply]
  have hSumZ : (L.map Z).sum=(fun ω↦∑ i,Z i ω) := by
    rw [list_sum_eq_finset_sum Z L hL]
    funext ω
    rw [show L.toFinset=Finset.univ by simp [L],Finset.sum_apply]
  have HX : P.map (fun ω↦∑ i,X i ω)=generalSumLaw (L.map D) := by
    rw [←hSumX,map_list_sum_independent X hX hmX L hL]
    unfold generalSumLaw
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact hXd i
  have HZ : Q.map (fun ω↦∑ i,Z i ω)=generalExpLaw (L.map D) := by
    rw [←hSumZ,map_list_sum_independent Z hZ hmZ L hL]
    unfold generalExpLaw
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact hZd i
  rw [HX,HZ]
  exact reverse_rogozin_heterogeneous_peaks _ hDL


/-- Exact finite-index scalar min-entropy inequality on actual independent
random variables: the logarithm reverses the positive intrinsic-peak bound. -/
theorem reverse_rogozin_independent_fin_entropy
    (n:ℕ) (hn:0<n)
    (X:Fin n→Ω→ℝ) (Z:Fin n→Ω'→ℝ) (D:Fin n→GeneralDensity)
    (hX:iIndepFun X P) (hZ:iIndepFun Z Q)
    (hmX:∀ i,Measurable (X i)) (hmZ:∀ i,Measurable (Z i))
    (hXd:∀ i,P.map (X i)=densityMeasure (D i).f)
    (hZd:∀ i,Q.map (Z i)=(D i).exponentialRef) :
    ∃ d e:ModeDensity, densityMeasure d.f=P.map (fun ω↦∑ i,X i ω) ∧
      densityMeasure e.f=Q.map (fun ω↦∑ i,Z i ω) ∧ -Real.log d.M≤ -Real.log e.M := by
  have hne : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨d,e,hd,he,hpeak⟩:=reverse_rogozin_independent_sum_peaks hne
    X Z D hX hZ hmX hmZ hXd hZd
  exact ⟨d,e,hd,he,neg_le_neg (Real.log_le_log e.M_pos hpeak)⟩

#print axioms reverse_rogozin_independent_fin_entropy

#print axioms reverse_rogozin_independent_sum
#print axioms reverse_rogozin_independent_sum_peaks
end ReverseRogozin.Heterogeneous
