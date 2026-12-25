module

public import problems.steinerberger_sphere_sequence.lean.GridDigital
public import problems.steinerberger_sphere_sequence.lean.ChartBridge
public import problems.steinerberger_sphere_sequence.lean.SpherePowerEnergy

@[expose] public section


noncomputable section
namespace SphereSequence
open CubeCharts Set Metric
open scoped BigOperators

/-- The actual sphere-valued chart, with the unit-norm proof. -/
def chartPoint (j:Fin 6) (p:ℝ×ℝ) : Sphere3 :=
  ⟨chart j p, by rw [mem_sphere,dist_zero_right,chart_norm]⟩

/-- Cycle through the six faces at each successive digital parameter. -/
def face (n:ℕ) : Fin 6 := ⟨n%6,by omega⟩
def point (n:ℕ) : Sphere3 := chartPoint (face n) (parameterReal (n/6))

theorem parameter_mem_openSquare (k:ℕ) : parameterReal k ∈ openSquare := by
  obtain ⟨h1,h2,h3,h4⟩ := parameterReal_interior k
  exact ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩

theorem parameter_mem_square (k:ℕ) : parameterReal k ∈ square := by
  obtain ⟨h1,h2,h3,h4⟩ := parameterReal_interior k
  exact ⟨⟨h1.le,h2.le⟩,⟨h3.le,h4.le⟩⟩

theorem point_index (k:ℕ) (j:Fin 6) : point (6*k+j.val)=chartPoint j (parameterReal k) := by
  have hdiv : (6*k+j.val)/6=k := by omega
  have hface : face (6*k+j.val)=j := by apply Fin.ext; change (6*k+j.val)%6=j.val; omega
  simp only [point,hdiv,hface]

theorem point_injective : Function.Injective point := by
  intro n m hnm
  have h : chart (face n) (parameterReal (n/6)) = chart (face m) (parameterReal (m/6)) := congrArg Subtype.val hnm
  by_cases hj : face n=face m
  · rw [hj] at h
    have hp := chart_inj (face m) (parameter_mem_square _) (parameter_mem_square _) h
    have hq := parameterReal_injective hp
    have hr := congrArg Fin.val hj
    change n%6=m%6 at hr
    omega
  · exfalso
    have hnmem : chart (face n) (parameterReal (n/6)) ∈ chart (face n) '' openSquare := ⟨_,parameter_mem_openSquare _,rfl⟩
    have hmmem : chart (face n) (parameterReal (n/6)) ∈ chart (face m) '' openSquare := ⟨_,parameter_mem_openSquare _,h.symm⟩
    exact Set.disjoint_left.mp (chart_open_disjoint hj) hnmem hmmem

/-- Reindex any additive sum of points in a consecutive multiple-of-six
 interval, exactly and without an asymptotic or probabilistic premise. -/
theorem sum_six_faces {A:Type*} [AddCommMonoid A] (q r:ℕ) (f:Sphere3→A) :
    (∑ i ∈ Finset.range (r*6), f (point (6*q+i))) =
      ∑ j : Fin 6, ∑ k ∈ Finset.range r, f (chartPoint j (parameterReal (q+k))) := by
  calc
    _ = ∑ i : Fin (r*6), f (point (6*q+i.val)) := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ a : Fin r × Fin 6, f (chartPoint a.2 (parameterReal (q+a.1.val))) := by
      symm
      apply Fintype.sum_equiv (finProdFinEquiv : Fin r × Fin 6 ≃ Fin (r*6))
      intro a
      have he : 6*q+(finProdFinEquiv a).val=6*(q+a.1.val)+a.2.val := by simp [finProdFinEquiv]; omega
      rw [he,point_index]
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>f (chartPoint j (parameterReal (q+k)))) r

/-- All sample points of an aligned block of length 6*4^(m+1), indexed by
 actual face and grid cell. This holds for arbitrary additive monoid-valued f,
 in particular counting measures (Dirac masses) on Sphere3. -/
theorem sum_sphere_cells {A:Type*} [AddCommMonoid A] (l m:ℕ) (f:Sphere3→A) :
    (∑ i ∈ Finset.Ico (6*(l*4^(m+1))) (6*(l*4^(m+1))+6*4^(m+1)), f (point i)) =
      ∑ c : GridCells.SphereCellIdx (2^m), ∑ k ∈ GridDigital.samples l m c.2,
        f (chartPoint c.1 (parameterReal (l*4^(m+1)+k))) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  rw [Nat.mul_comm 6 (4^(m+1)),sum_six_faces]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j hj
  exact GridDigital.sum_samples l m (fun k => f (chartPoint j (parameterReal (l*4^(m+1)+k))))

#print axioms point_index
#print axioms point_injective
#print axioms sum_six_faces
#print axioms sum_sphere_cells
end SphereSequence
