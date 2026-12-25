module

public import problems.fu_li_reverse_rogozin.lean.HypoCenters
public import problems.fu_li_reverse_rogozin.lean.HypoCurvature

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous

/-- Every nonempty positive hypoexponential law has the actual monotone
superlevel center model, with the singleton exponential case included. -/
theorem hypoLevelModel_nonempty (L:List ℝ) (hne:L≠[]) (hpos:∀ a∈L,0<a) :
    Nonempty (LevelModel (hypoDensity L)) := by
  obtain ⟨a,T,rfl⟩:=List.exists_cons_of_ne_nil hne
  have ha:=hpos a (by simp)
  cases T with
  | nil => exact ⟨hypoLevelModel_singleton a ha⟩
  | cons b R =>
    have hb:=hpos b (by simp)
    have hR : ∀ c∈R,0<c:=fun c hc=>hpos c (by simp [hc])
    have htail : ∀c∈b::R,0<c:=fun c hc=>hpos c (by simp [hc])
    apply hypoLevelModel_of_curvature a b R ha hb hR
    · intro x hx
      exact hypoCore_score_strict a b R ha hb hR hx
    · intro x hx
      exact (hypoCore_score_shape a (b::R) ha htail hx).2

end ReverseRogozin.Heterogeneous
#print axioms ReverseRogozin.Heterogeneous.hypoLevelModel_nonempty
