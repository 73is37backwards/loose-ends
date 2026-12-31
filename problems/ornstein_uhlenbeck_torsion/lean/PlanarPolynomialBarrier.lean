module
public import problems.ornstein_uhlenbeck_torsion.lean.PlanarPolynomialCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

private theorem line_deriv_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) :
    deriv (fun z => f z+g z) = fun z => deriv f z + deriv g z := by
  funext z
  exact deriv_add (hf.differentiable (by norm_num) z) (hg.differentiable (by norm_num) z)

private theorem line_deriv_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) :
    deriv (fun z => f z-g z) = fun z => deriv f z - deriv g z := by
  funext z
  exact deriv_sub (hf.differentiable (by norm_num) z) (hg.differentiable (by norm_num) z)

private theorem line_deriv_scale {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) :
    deriv (fun z => c*f z) = fun z => c*deriv f z := by
  funext z
  exact deriv_const_mul c (hf.differentiable (by norm_num) z)

theorem planarOU_add {f g : PlanarPoint → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (p : PlanarPoint) :
    planarOU (fun p => f p+g p) p = planarOU f p+planarOU g p := by
  have hfx : ContDiff ℝ 2 (fun z : ℝ => f (z,p.2)) := hf.comp (by fun_prop)
  have hgx : ContDiff ℝ 2 (fun z : ℝ => g (z,p.2)) := hg.comp (by fun_prop)
  have hfy : ContDiff ℝ 2 (fun z : ℝ => f (p.1,z)) := hf.comp (by fun_prop)
  have hgy : ContDiff ℝ 2 (fun z : ℝ => g (p.1,z)) := hg.comp (by fun_prop)
  have hxx : deriv (deriv (fun z => f (z,p.2)+g (z,p.2))) p.1 =
      deriv (deriv (fun z => f (z,p.2))) p.1 + deriv (deriv (fun z => g (z,p.2))) p.1 := by
    rw [line_deriv_add hfx hgx]
    exact deriv_add (hfx.differentiable_deriv_two _) (hgx.differentiable_deriv_two _)
  have hyy : deriv (deriv (fun z => f (p.1,z)+g (p.1,z))) p.2 =
      deriv (deriv (fun z => f (p.1,z))) p.2 + deriv (deriv (fun z => g (p.1,z))) p.2 := by
    rw [line_deriv_add hfy hgy]
    exact deriv_add (hfy.differentiable_deriv_two _) (hgy.differentiable_deriv_two _)
  simp only [planarOU,planarDx,planarDy]
  change -deriv (deriv (fun z => f (z,p.2)+g (z,p.2))) p.1 -
    deriv (deriv (fun z => f (p.1,z)+g (p.1,z))) p.2 + _ + _ = _
  rw [hxx,hyy,line_deriv_add hfx hgx,line_deriv_add hfy hgy]
  ring

theorem planarOU_sub {f g : PlanarPoint → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (p : PlanarPoint) :
    planarOU (fun p => f p-g p) p = planarOU f p-planarOU g p := by
  have hfx : ContDiff ℝ 2 (fun z : ℝ => f (z,p.2)) := hf.comp (by fun_prop)
  have hgx : ContDiff ℝ 2 (fun z : ℝ => g (z,p.2)) := hg.comp (by fun_prop)
  have hfy : ContDiff ℝ 2 (fun z : ℝ => f (p.1,z)) := hf.comp (by fun_prop)
  have hgy : ContDiff ℝ 2 (fun z : ℝ => g (p.1,z)) := hg.comp (by fun_prop)
  have hxx : deriv (deriv (fun z => f (z,p.2)-g (z,p.2))) p.1 =
      deriv (deriv (fun z => f (z,p.2))) p.1 - deriv (deriv (fun z => g (z,p.2))) p.1 := by
    rw [line_deriv_sub hfx hgx]
    exact deriv_sub (hfx.differentiable_deriv_two _) (hgx.differentiable_deriv_two _)
  have hyy : deriv (deriv (fun z => f (p.1,z)-g (p.1,z))) p.2 =
      deriv (deriv (fun z => f (p.1,z))) p.2 - deriv (deriv (fun z => g (p.1,z))) p.2 := by
    rw [line_deriv_sub hfy hgy]
    exact deriv_sub (hfy.differentiable_deriv_two _) (hgy.differentiable_deriv_two _)
  simp only [planarOU,planarDx,planarDy]
  change -deriv (deriv (fun z => f (z,p.2)-g (z,p.2))) p.1 -
    deriv (deriv (fun z => f (p.1,z)-g (p.1,z))) p.2 + _ + _ = _
  rw [hxx,hyy,line_deriv_sub hfx hgx,line_deriv_sub hfy hgy]
  ring

theorem planarOU_scale {f : PlanarPoint → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (p : PlanarPoint) :
    planarOU (fun p => c*f p) p = c*planarOU f p := by
  have hfx : ContDiff ℝ 2 (fun z : ℝ => f (z,p.2)) := hf.comp (by fun_prop)
  have hfy : ContDiff ℝ 2 (fun z : ℝ => f (p.1,z)) := hf.comp (by fun_prop)
  have hxx : deriv (deriv (fun z => c*f (z,p.2))) p.1 =
      c*deriv (deriv (fun z => f (z,p.2))) p.1 := by
    rw [line_deriv_scale hfx c]
    exact deriv_const_mul c (hfx.differentiable_deriv_two _)
  have hyy : deriv (deriv (fun z => c*f (p.1,z))) p.2 =
      c*deriv (deriv (fun z => f (p.1,z))) p.2 := by
    rw [line_deriv_scale hfy c]
    exact deriv_const_mul c (hfy.differentiable_deriv_two _)
  simp only [planarOU,planarDx,planarDy]
  change -deriv (deriv (fun z => c*f (z,p.2))) p.1 -
    deriv (deriv (fun z => c*f (p.1,z))) p.2 + _ + _ = _
  rw [hxx,hyy,line_deriv_scale hfx c,line_deriv_scale hfy c]
  ring

def planarPhi (p : PlanarPoint) : ℝ := 2-planarT p ^ 2

def planarExp (p : PlanarPoint) : ℝ := Real.exp ((p.1^2-4)/(8*planarH))

def planarCap (p : PlanarPoint) : ℝ := planarExp p*planarPhi p

def planarError (p : PlanarPoint) : ℝ :=
  210*planarH^6*planarPhi p+5*planarH^2*planarCap p

@[fun_prop] theorem planarPhi_smooth : ContDiff ℝ 2 planarPhi := by
  unfold planarPhi planarT
  fun_prop

@[fun_prop] theorem planarCap_smooth : ContDiff ℝ 2 planarCap := by
  unfold planarCap planarExp planarPhi planarT
  fun_prop

theorem planarError_smooth : ContDiff ℝ 2 planarError := by
  unfold planarError
  fun_prop

private theorem phi_hasY (p : PlanarPoint) :
    HasDerivAt (fun s => planarPhi (p.1,s)) (-2*planarT p/planarH) p.2 := by
  have h := ((hasDerivAt_id' p.2).add (hasDerivAt_const p.2 (1:ℝ))).div_const planarH
  convert (hasDerivAt_const p.2 (2:ℝ)).sub (h.fun_pow 2) using 1
  · rfl
  · unfold planarT
    norm_num
    ring

private theorem exp_hasX (p : PlanarPoint) :
    HasDerivAt (fun s => planarExp (s,p.2)) (planarExp p*p.1/(4*planarH)) p.1 := by
  have h := (((hasDerivAt_id' p.1).fun_pow 2).sub (hasDerivAt_const p.1 (4:ℝ))).div_const
    (8*planarH)
  convert h.exp using 1
  · rfl
  · change planarExp p*p.1/(4*planarH) = Real.exp ((p.1^2-4)/(8*planarH))*_
    unfold planarExp
    norm_num
    ring

theorem planarPhi_OU (p : PlanarPoint) :
    planarOU planarPhi p = 2/planarH^2-2*p.2*planarT p/planarH := by
  have hx : ∀ q : PlanarPoint, planarDx planarPhi q = 0 := by
    intro q
    exact (hasDerivAt_const q.1 (planarPhi q)).deriv
  have hy : ∀ q : PlanarPoint, planarDy planarPhi q = -2*planarT q/planarH :=
    fun q => (phi_hasY q).deriv
  have hxx : planarDx (planarDx planarPhi) p = 0 := by
    change deriv (fun s => planarDx planarPhi (s,p.2)) p.1 = _
    simp [hx]
  have hyy : planarDy (planarDy planarPhi) p = -2/planarH^2 := by
    change deriv (fun s => planarDy planarPhi (p.1,s)) p.2 = _
    simp only [hy]
    have h := (((hasDerivAt_id' p.2).add (hasDerivAt_const p.2 (1:ℝ))).div_const
      planarH).const_mul (-2:ℝ)
    have hh : HasDerivAt (fun s => -2*planarT (p.1,s)/planarH) (-2/planarH^2) p.2 := by
      convert h.div_const planarH using 1
      · rfl
      · norm_num
        ring
    exact hh.deriv
  unfold planarOU
  rw [hx,hy,hxx,hyy]
  ring

theorem planarCap_OU (p : PlanarPoint) :
    planarOU planarCap p =
      planarExp p*(planarPhi p*(-1/(4*planarH)-p.1^2/(16*planarH^2)+p.1^2/(4*planarH))+
        (2/planarH^2-2*p.2*planarT p/planarH)) := by
  have hx : ∀ q : PlanarPoint, planarDx planarCap q =
      planarPhi q*(planarExp q*q.1/(4*planarH)) := by
    intro q
    have h : HasDerivAt (fun s => planarCap (s,q.2))
        (planarPhi q*(planarExp q*q.1/(4*planarH))) q.1 := by
      convert (exp_hasX q).const_mul (planarPhi q) using 1
      ext z
      unfold planarCap planarPhi planarT
      ring
    exact h.deriv
  have hy : ∀ q : PlanarPoint, planarDy planarCap q =
      planarExp q*(-2*planarT q/planarH) := fun q =>
    ((phi_hasY q).const_mul (planarExp q)).deriv
  have hxx : planarDx (planarDx planarCap) p =
      planarPhi p*planarExp p*(1/(4*planarH)+p.1^2/(16*planarH^2)) := by
    change deriv (fun s => planarDx planarCap (s,p.2)) p.1 = _
    simp only [hx]
    have h := ((exp_hasX p).fun_mul (hasDerivAt_id' p.1)).div_const (4*planarH)
    have hh : HasDerivAt (fun s => planarPhi (s,p.2)*(planarExp (s,p.2)*s/(4*planarH)))
        (planarPhi p*planarExp p*(1/(4*planarH)+p.1^2/(16*planarH^2))) p.1 := by
      convert h.const_mul (planarPhi p) using 1
      · rfl
      · simp only [Prod.mk.eta]
        field_simp [planarH_pos.ne']
        ring
    exact hh.deriv
  have hyy : planarDy (planarDy planarCap) p = planarExp p*(-2/planarH^2) := by
    change deriv (fun s => planarDy planarCap (p.1,s)) p.2 = _
    simp only [hy]
    have h := (((hasDerivAt_id' p.2).add (hasDerivAt_const p.2 (1:ℝ))).div_const
      planarH).const_mul (-2:ℝ)
    have hh : HasDerivAt (fun s => planarExp (p.1,s)*(-2*planarT (p.1,s)/planarH))
        (planarExp p*(-2/planarH^2)) p.2 := by
      convert (h.div_const planarH).const_mul (planarExp p) using 1
      · rfl
      · norm_num
        ring_nf; simp
    exact hh.deriv
  unfold planarOU
  rw [hx,hy,hxx,hyy]
  ring

theorem planarPhi_bounds {p : PlanarPoint} (hp : p ∈ planarClosed) :
    7/16 ≤ planarPhi p ∧ planarPhi p ≤ 2 := by
  obtain ⟨_,ht,_⟩ := planarClosed_bounds hp
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hsq
  unfold planarPhi
  constructor <;> nlinarith [sq_nonneg (planarT p)]

theorem planarPhi_OU_lower {p : PlanarPoint} (hp : p ∈ planarClosed) :
    1 ≤ planarH^2*planarOU planarPhi p := by
  rw [planarPhi_OU]
  have he : planarH^2*(2/planarH^2-2*p.2*planarT p/planarH) =
      2-2*planarH*p.2*planarT p := by
    field_simp [planarH_pos.ne']
  rw [he]
  obtain ⟨_,ht,hy⟩ := planarClosed_bounds hp
  have hb : |planarH*p.2*planarT p| ≤ (1/8:ℝ)*(37/32)*(5/4) := by
    rw [abs_mul,abs_mul,abs_of_nonneg planarH_pos.le]
    gcongr
    exact planarH_small
  have hupper := (abs_le.mp hb).2
  linarith

theorem planarCap_OU_nonneg {p : PlanarPoint} (hp : p ∈ planarClosed) :
    0 ≤ planarOU planarCap p := by
  rw [planarCap_OU]
  apply mul_nonneg (Real.exp_pos _).le
  obtain ⟨hx,ht,hy⟩ := planarClosed_bounds hp
  obtain ⟨hl,hu⟩ := planarPhi_bounds hp
  have hs : p.1^2 ≤ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    norm_num [sq_abs] at this
    exact this
  have hbound : |planarH*p.2*planarT p| ≤ (1/8:ℝ)*(37/32)*(5/4) := by
    rw [abs_mul,abs_mul,abs_of_nonneg planarH_pos.le]
    gcongr
    exact planarH_small
  have hz : -(9/32:ℝ) ≤ -planarH/4-p.1^2/16+p.1^2*planarH/4 := by
    have := mul_nonneg (sq_nonneg p.1) planarH_pos.le
    linarith [planarH_small]
  have hmul := mul_le_mul_of_nonneg_left hz (show 0 ≤ planarPhi p by linarith)
  have hmin : -(9/16:ℝ) ≤ planarPhi p*(-planarH/4-p.1^2/16+p.1^2*planarH/4) := by
    nlinarith
  apply (nonneg_of_mul_nonneg_right ?_ (pow_pos planarH_pos 2))
  have he : planarH^2*(planarPhi p*(-1/(4*planarH)-p.1^2/(16*planarH^2)+
      p.1^2/(4*planarH))+(2/planarH^2-2*p.2*planarT p/planarH)) =
      planarPhi p*(-planarH/4-p.1^2/16+p.1^2*planarH/4)+2-2*planarH*p.2*planarT p := by
    field_simp [planarH_pos.ne']
    ring
  rw [he]
  linarith [(abs_le.mp hbound).2]

theorem planarError_OU_lower {p : PlanarPoint} (hp : p ∈ planarClosed) :
    210*planarH^4 ≤ planarOU planarError p := by
  unfold planarError
  rw [planarOU_add (by fun_prop) (by fun_prop),
    planarOU_scale planarPhi_smooth,planarOU_scale planarCap_smooth]
  have hphi := planarPhi_OU_lower hp
  have hcap := planarCap_OU_nonneg hp
  have hh : 0 ≤ 210*planarH^4 := by positivity
  have hm := mul_le_mul_of_nonneg_left hphi hh
  have hcap' : 0 ≤ 5*planarH^2*planarOU planarCap p := by positivity
  nlinarith [hm]

theorem planarError_nonneg {p : PlanarPoint} (hp : p ∈ planarClosed) : 0 ≤ planarError p := by
  have hphi : 0 ≤ planarPhi p := by linarith [(planarPhi_bounds hp).1]
  unfold planarError planarCap planarExp
  positivity

theorem planarError_cap {p : PlanarPoint} (hp : p ∈ planarClosed)
    (hc : p.1 = -2 ∨ p.1 = 2) : 2*planarH^2 ≤ planarError p := by
  have hphi := (planarPhi_bounds hp).1
  have hex : planarExp p = 1 := by
    unfold planarExp
    rcases hc with h|h <;> rw [h] <;> norm_num
  unfold planarError planarCap
  rw [hex,one_mul]
  have hpos : 0 ≤ 210*planarH^6*planarPhi p := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hphi (show 0 ≤ 5*planarH^2 by positivity)]

end OrnsteinUhlenbeckTorsion
