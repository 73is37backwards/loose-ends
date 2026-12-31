module
public import problems.ornstein_uhlenbeck_torsion.lean.SymGeometry
public import problems.ornstein_uhlenbeck_torsion.lean.SymExitBounds
public import problems.ornstein_uhlenbeck_torsion.lean.HighDimMainBase

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open Set MeasureTheory

theorem symPoint_inside_scaled (d : ℕ) {x q : ℝ} (hq : 0 ≤ q)
    (hi : symInside x q) : hdPoint d x (Real.sqrt q) ∈ symDomain d := by
  rw [symDomain_scaledXQ, scaledX_hdPoint,scaledQ_hdPoint d x (Real.sqrt q) (Real.sqrt_nonneg q),
    Real.sq_sqrt hq]
  exact hi

theorem sym_euclidean_exit_eq {α : Type*} {d : ℕ} (path : ℝ → α → HDPoint d)
    (ω : α) :
    euclideanExit (symDomain d) path ω =
      symExitTime (fun t ω' => scaledX d (path t ω')) (fun t ω' => scaledQ d (path t ω')) ω := by
  unfold euclideanExit symExitTime
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq,symInside,symDomain_scaledXQ]

/-- Every mean-exit calculation transfers to precisely the OU Dirichlet torsion
on the symmetric domain, with no change of process or of stopping criterion. -/
theorem sym_torsion_transfer {α : Type*} [MeasurableSpace α] {d : ℕ}
    {μ : Measure α} {noise : ℝ → α → HDPoint d}
    {u : HDPoint d → ℝ} (hrep : ∀ p ∈ symDomain d,
      u p = (∫⁻ ω, euclideanExit (symDomain d) (ouPath d noise p) ω ∂μ).toReal)
    {x r : ℝ} (hp : hdPoint d x r ∈ symDomain d)
    (P : HDProcess d μ x (r^2))
    (hX : ∀ t ω, P.X t ω = scaledX d (ouPath d noise (hdPoint d x r) t ω))
    (hQ : ∀ t ω, P.Q t ω = scaledQ d (ouPath d noise (hdPoint d x r) t ω)) :
    u (hdPoint d x r) = (symMeanExit P).toReal := by
  have heX : P.X = (fun t ω => scaledX d (ouPath d noise (hdPoint d x r) t ω)) := by
    funext t ω
    exact hX t ω
  have heQ : P.Q = (fun t ω => scaledQ d (ouPath d noise (hdPoint d x r) t ω)) := by
    funext t ω
    exact hQ t ω
  rw [hrep _ hp]
  unfold symMeanExit
  simp only [heX,heQ, ← sym_euclidean_exit_eq]

theorem sym_center_inside : symInside 0 0 := by
  norm_num [symInside]

theorem sym_mid_inside : symInside (1/10) 0 := by
  norm_num [symInside]

theorem sym_right_inside : symInside (1/5) 0 := by
  norm_num [symInside]

end OrnsteinUhlenbeckTorsion
