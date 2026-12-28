module
public import problems.avkhadiev_hardy_problem8.lean.HardyLiteralPaths
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathLift

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric
open HardyObstacleDetour HardyPeriodicAttractor HardyAnchorGeometry HardyGlobalPathLift
namespace HardyLiteralPathLift
noncomputable section

theorem localF_eq : localF=HardyTemplateTravel.model HardyRetainedPrisms.inwardNormal :=
  lift_model_eq

theorem localRegion_eq : localRegion=HardyLiteralPaths.region := by
  unfold localRegion
  rw [localF_eq]
  rfl

theorem localD_eq : localD=HardyLiteralPaths.d := by
  funext x
  unfold localD
  rw [localF_eq]

/-- Every actual child path exists in each periodic word placement with precisely
the retained site's cost bound, without a model-path premise. -/
theorem literal_child_path (z : Z) (w : List J) (i : J) :
    ∃ L≤HardyBranchingCertificate.siteCost i,
      PolyCost globalFᶜ globalD (anchor z w) (anchor z (w++[i])) L := by
  obtain ⟨L,hpath,hL⟩ := HardyLiteralPaths.literal_model_path i
  have hp : PolyCost localRegion localD localAnchor (localChild i) L := by
    rw [localRegion_eq,localD_eq]
    exact hpath
  exact child_path_lift z w i hp hL

theorem literal_child_ball (z : Z) (w : List J) (i : J) :
    anchor z (w++[i])∈polyBall (anchor z w) (HardyBranchingCertificate.siteCost i) :=
  literal_child_path z w i

#print axioms literal_child_path
#print axioms literal_child_ball
end
end HardyLiteralPathLift

end AvkhadievHardyProblem8
