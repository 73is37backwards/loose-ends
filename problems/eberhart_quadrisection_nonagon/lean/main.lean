module

public import problems.eberhart_quadrisection_nonagon.lean.Nonagon
public import problems.eberhart_quadrisection_nonagon.lean.Area

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace Eberhart

/-- An unordered pair of unoriented perpendicular affine lines forming
four pieces of equal Lebesgue area in a planar body. The normals are
orthogonal with respect to the usual Euclidean dot product. -/
def IsQuadrisection (K:Set P) (C:Set (Set P)) : Prop :=
  ∃ (o a b:P), o∈interior K ∧ a≠0 ∧ b≠0 ∧ dot a b=0 ∧
    C={{p | dot a (p-o)=0},{p | dot b (p-o)=0}} ∧
    (volume:Measure P) (K ∩ {p | 0≤dot a (p-o)∧0≤dot b (p-o)})=volume K/4 ∧
    (volume:Measure P) (K ∩ {p | dot a (p-o)≤0∧0≤dot b (p-o)})=volume K/4 ∧
    (volume:Measure P) (K ∩ {p | dot a (p-o)≤0∧dot b (p-o)≤0})=volume K/4 ∧
    (volume:Measure P) (K ∩ {p | 0≤dot a (p-o)∧dot b (p-o)≤0})=volume K/4

lemma zero_interior : (0:P)∈interior nonagon := by
  have H:=interior_mono ball_subset_nonagon
  rw [Metric.isOpen_ball.interior_eq] at H
  exact H (by simp)

lemma normal_u (t:ℝ) (p:P) : dot (1,t) (p-0)=u t p := by simp [dot,u]
lemma normal_v (t:ℝ) (p:P) : dot (-t,1) (p-0)=v t p := by simp [dot,v];ring
lemma nonagon_quarter : (volume:Measure P) nonagon/4=126 := by
  rw [nonagon_area]
  have hfin:(504:ENNReal)/4≠⊤:=by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (by norm_num) (by simp)
  apply (ENNReal.toReal_eq_toReal_iff' hfin (by norm_num : (126:ENNReal)≠⊤)).mp
  rw [ENNReal.toReal_div]
  norm_num

/-- Each real parameter in the open interval yields a literal geometric
quadrisection, not just an area-equality relation on slope labels. -/
theorem cross_is_quadrisection (t:ℝ) (ht:t∈slopes) : IsQuadrisection nonagon (cross t) := by
  refine ⟨0,(1,t),(-t,1),zero_interior,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    have := congrArg Prod.fst h
    norm_num at this
  · intro h
    have := congrArg Prod.snd h
    norm_num at this
  · simp [dot]
  · simp_rw [normal_u,normal_v]
    rfl
  · simp_rw [normal_u,normal_v]
    rw [nonagon_quarter]
    exact (each_area_126 t ht).1
  · simp_rw [normal_u,normal_v]
    rw [nonagon_quarter]
    exact (each_area_126 t ht).2.1
  · simp_rw [normal_u,normal_v]
    rw [nonagon_quarter]
    exact (each_area_126 t ht).2.2.1
  · simp_rw [normal_u,normal_v]
    rw [nonagon_quarter]
    exact (each_area_126 t ht).2.2.2

/-- The nonagon admits an injective real-interval family of genuine
unordered quadrisections. -/
theorem continuum_quadrisections : Set.InjOn cross slopes ∧
    ∀ t∈slopes, IsQuadrisection nonagon (cross t) :=
  ⟨cross_injOn,cross_is_quadrisection⟩

/-- A compact convex polygon with precisely nine extreme vertices,
nonempty interior, and infinitely many quadrisections. This contradicts
the global upper bound of Eberhart's first conjecture. -/
theorem eberhart_counterexample :
    ∃ (V:Finset P) (K:Set P), V.card=9 ∧ K=convexHull ℝ (V:Set P) ∧
    IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    K.extremePoints ℝ=(V:Set P) ∧ {C | IsQuadrisection K C}.Infinite := by
  refine ⟨vertices,nonagon,vertices_card,nonagon_eq_hull,nonagon_compact,nonagon_convex,
    nonagon_interior_nonempty,extreme_points_nonagon,?_⟩
  have hi:slopes.Infinite:=Set.Ioo_infinite (by norm_num)
  apply (hi.image cross_injOn).mono
  rintro c ⟨t,ht,rfl⟩
  exact cross_is_quadrisection t ht

#print axioms cross_is_quadrisection
#print axioms continuum_quadrisections
#print axioms eberhart_counterexample
end Eberhart
