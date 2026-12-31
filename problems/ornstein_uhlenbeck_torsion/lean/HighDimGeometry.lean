module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open Set Metric

/-- Coordinates of Euclidean dimension d+2, with a distinguished first coordinate.
The product norm gives the same topology as the Euclidean norm; the transverse factor
has its Euclidean norm, and the OU operator below uses the ordinary coordinate Laplacian. -/
abbrev HDPoint (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin (d+1))

def hdScale (d : ℕ) : ℝ := Real.sqrt (d+1:ℝ)

def hdPoint (d : ℕ) (x r : ℝ) : HDPoint d :=
  (hdScale d*x, (hdScale d*r) • EuclideanSpace.single (0 : Fin (d+1)) (1:ℝ))

def scaledX (d : ℕ) (p : HDPoint d) : ℝ := p.1 / hdScale d
def scaledQ (d : ℕ) (p : HDPoint d) : ℝ := ‖p.2‖^2 / (d+1:ℝ)

theorem hdScale_pos (d : ℕ) : 0 < hdScale d := by
  unfold hdScale
  positivity

theorem hdScale_sq (d : ℕ) : hdScale d ^ 2 = (d+1:ℝ) := by
  unfold hdScale
  exact Real.sq_sqrt (by positivity)

theorem hdPoint_norm (d : ℕ) (x r : ℝ) (hr : 0 ≤ r) :
    ‖(hdPoint d x r).2‖ = hdScale d*r := by
  unfold hdPoint
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos (hdScale_pos d), abs_of_nonneg hr,
    PiLp.norm_single]

theorem scaledX_hdPoint (d : ℕ) (x r : ℝ) :
    scaledX d (hdPoint d x r) = x := by
  unfold scaledX hdPoint
  field_simp [hdScale_pos d |>.ne']

theorem scaledQ_hdPoint (d : ℕ) (x r : ℝ) (hr : 0 ≤ r) :
    scaledQ d (hdPoint d x r) = r^2 := by
  unfold scaledQ
  rw [hdPoint_norm d x r hr, mul_pow, hdScale_sq]
  field_simp


end OrnsteinUhlenbeckTorsion
