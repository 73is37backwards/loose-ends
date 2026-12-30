module
public import problems.ornstein_uhlenbeck_torsion.lean.HighDimGeometry

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open Set Metric

/-- A centrally symmetric convex double cone in the actual Euclidean space.
The axial and transverse norms are divided by sqrt(d+1). -/
def symDomain (d : ℕ) : Set (HDPoint d) :=
  {p | |p.1|+‖p.2‖ < (999/1000:ℝ)*hdScale d}

theorem symDomain_open (d : ℕ) : IsOpen (symDomain d) := by
  unfold symDomain
  exact isOpen_lt (continuous_fst.abs.add continuous_snd.norm) continuous_const

theorem symDomain_convex (d : ℕ) : Convex ℝ (symDomain d) := by
  intro p hp q hq a b ha hb hab
  change |p.1|+‖p.2‖ < (999/1000:ℝ)*hdScale d at hp
  change |q.1|+‖q.2‖ < (999/1000:ℝ)*hdScale d at hq
  change |a*p.1+b*q.1|+‖a • p.2+b • q.2‖ < (999/1000:ℝ)*hdScale d
  have ht1 := abs_add_le (a*p.1) (b*q.1)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at ht1
  have ht2 := norm_add_le (a • p.2) (b • q.2)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb] at ht2
  have hpa : 0 < (999/1000:ℝ)*hdScale d-(|p.1|+‖p.2‖) := by linarith
  have hqa : 0 < (999/1000:ℝ)*hdScale d-(|q.1|+‖q.2‖) := by linarith
  have hpos : 0 < a*((999/1000:ℝ)*hdScale d-(|p.1|+‖p.2‖)) +
      b*((999/1000:ℝ)*hdScale d-(|q.1|+‖q.2‖)) := by
    by_cases h : a = 0
    · have hbp : 0 < b := by linarith
      simpa [h] using mul_pos hbp hqa
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
      exact add_pos_of_pos_of_nonneg (mul_pos hap hpa) (mul_nonneg hb hqa.le)
  nlinarith [congrArg (fun z : ℝ => z*hdScale d) hab]

theorem symDomain_bounded (d : ℕ) : Bornology.IsBounded (symDomain d) := by
  refine (isBounded_closedBall (x := (0 : HDPoint d)) (r := hdScale d)).subset ?_
  intro p hp
  change |p.1|+‖p.2‖ < (999/1000:ℝ)*hdScale d at hp
  have hs := hdScale_pos d
  have hx := abs_nonneg p.1
  have hy := norm_nonneg p.2
  rw [mem_closedBall, dist_eq_norm, sub_zero, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (by linarith) (by linarith)

theorem symDomain_nonempty (d : ℕ) : (symDomain d).Nonempty := by
  refine ⟨0, ?_⟩
  change |(0:ℝ)|+‖(0 : EuclideanSpace ℝ (Fin (d+1)))‖ < (999/1000:ℝ)*hdScale d
  simp [hdScale_pos]

/-- Central symmetry of the same actual bounded domain, not of an approximation. -/
theorem symDomain_symmetric (d : ℕ) (p : HDPoint d) :
    p ∈ symDomain d ↔ -p ∈ symDomain d := by
  unfold symDomain
  simp only [Set.mem_ofPred_eq,Prod.fst_neg,Prod.snd_neg,abs_neg,norm_neg]

theorem symDomain_scaledXQ (d : ℕ) (p : HDPoint d) :
    p ∈ symDomain d ↔ 0 < (999/1000:ℝ)-|scaledX d p| ∧
      scaledQ d p < ((999/1000:ℝ)-|scaledX d p|)^2 := by
  unfold symDomain scaledX scaledQ
  have hs := hdScale_pos d
  have hsq := hdScale_sq d
  have hn := norm_nonneg p.2
  rw [Set.mem_ofPred_eq,abs_div,abs_of_pos hs]
  have hrw : (999/1000:ℝ)-|p.1|/hdScale d =
      ((999/1000:ℝ)*hdScale d-|p.1|)/hdScale d := by
    field_simp
  rw [hrw, ← hsq,← div_pow]
  have hr : 0 < ((999/1000:ℝ)*hdScale d-|p.1|)/hdScale d ↔
      0 < (999/1000:ℝ)*hdScale d-|p.1| := div_pos_iff_of_pos_right hs
  rw [hr]
  constructor
  · intro h
    have hh : ‖p.2‖ < (999/1000:ℝ)*hdScale d-|p.1| := by linarith
    refine ⟨hn.trans_lt hh, ?_⟩
    exact (sq_lt_sq₀ (div_nonneg hn hs.le) (div_pos (hn.trans_lt hh) hs).le).2
      ((div_lt_div_iff_of_pos_right hs).2 hh)
  · rintro ⟨hpos,h⟩
    have hh := (div_lt_div_iff_of_pos_right hs).1 ((sq_lt_sq₀ (div_nonneg hn hs.le)
      (div_pos hpos hs).le).1 h)
    linarith

theorem symDomain_rotational (d : ℕ) (p p' : HDPoint d)
    (hx : p.1=p'.1) (hy : ‖p.2‖=‖p'.2‖) :
    p ∈ symDomain d ↔ p' ∈ symDomain d := by
  unfold symDomain
  simp only [Set.mem_ofPred_eq,hx,hy]

def symCenter (d : ℕ) : HDPoint d := hdPoint d 0 0
def symMid (d : ℕ) : HDPoint d := hdPoint d (1/10) 0
def symRight (d : ℕ) : HDPoint d := hdPoint d (1/5) 0

theorem symCenter_mem (d : ℕ) : symCenter d ∈ symDomain d := by
  rw [symCenter,symDomain_scaledXQ,scaledX_hdPoint,scaledQ_hdPoint _ _ _ (by norm_num)]
  norm_num

theorem symMid_mem (d : ℕ) : symMid d ∈ symDomain d := by
  rw [symMid,symDomain_scaledXQ,scaledX_hdPoint,scaledQ_hdPoint _ _ _ (by norm_num)]
  norm_num

theorem symRight_mem (d : ℕ) : symRight d ∈ symDomain d := by
  rw [symRight,symDomain_scaledXQ,scaledX_hdPoint,scaledQ_hdPoint _ _ _ (by norm_num)]
  norm_num

theorem sym_midpoint (d : ℕ) :
    symMid d = (1/2:ℝ) • symCenter d + (1/2:ℝ) • symRight d := by
  unfold symMid symCenter symRight hdPoint
  apply Prod.ext
  · simp
    ring
  · simp

end OrnsteinUhlenbeckTorsion
