module

public import problems.radnaasumberel_weighted_hull_areas.lean.StrictApprox
public import problems.radnaasumberel_weighted_hull_areas.lean.LabelBound
public import problems.radnaasumberel_weighted_hull_areas.lean.BalancedCluster

@[expose] public section


noncomputable section
namespace Radnaasumberel
open Set

lemma balanced_parabola_value (n:ℕ) (hn:3≤n) :
    2*totalArea (cluster (balancedCluster n) 0)=(balanced n:ℝ) := by
  let g:Fin 3→P:=fun j=>parabola j.val
  have hg:Function.Injective g := fun i j h=>Fin.ext (by exact_mod_cast parabola_injective h)
  have he:cluster (balancedCluster n) 0=g∘balancedCluster n:=by funext i; simp [cluster,g]
  have hH:labelHull (cluster (balancedCluster n) 0)=1/2:=by
    rw [labelHull,support_image,cluster_range_zero (balancedCluster n) (balancedCluster_surjective n hn),ear_area]
  have HV:=balanced_cluster_attains n hn g hg
  rw [←he,hH] at HV
  linarith

def strictUnitValues (n:ℕ) : Set ℝ :=
  {v | ∃ p:Fin n→P, strictSupport p ∧ labelHull p=1 ∧ v=totalArea p}

/-- Radnaasumberel's Conjecture 1 in the strict convex-position convention.
    The least upper bound is exact; it is approached by genuine n-gons. -/
theorem radnaasumberel_isLUB (n:ℕ) (hn:3≤n) :
    IsLUB (strictUnitValues n) (balanced n:ℝ) := by
  constructor
  · intro v hv
    obtain ⟨p,_,hp,he⟩:=hv
    have H:=triangle_area_sum_bound p
    simpa [he,hp] using H
  · intro v hv
    by_contra! h
    obtain ⟨p,hp,harea,hlarge⟩ := strict_unit_approximation (balancedCluster n)
      (balancedCluster_surjective n hn) (show 0<(balanced n:ℝ)-v by linarith)
    rw [balanced_parabola_value n hn] at hlarge
    have H:=hv (show totalArea p∈strictUnitValues n from ⟨p,hp,harea,rfl⟩)
    linarith

theorem radnaasumberel_conjecture (n:ℕ) (hn:3≤n) :
    sSup (strictUnitValues n)=(balanced n:ℝ) := by
  have hl:=radnaasumberel_isLUB n hn
  obtain ⟨p,hp,harea,_⟩:=strict_unit_approximation (balancedCluster n)
    (balancedCluster_surjective n hn) (show (0:ℝ)<1 by norm_num)
  exact hl.csSup_eq ⟨totalArea p,p,hp,harea,rfl⟩

#print axioms triangle_area_sum_bound
#print axioms radnaasumberel_isLUB
#print axioms radnaasumberel_conjecture
end Radnaasumberel
