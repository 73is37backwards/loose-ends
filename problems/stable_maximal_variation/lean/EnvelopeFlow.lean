module

public import problems.stable_maximal_variation.lean.VariationPaths
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section


set_option warningAsError true

open Set Filter Topology
namespace StableMaximal

/-- Twice differentiable functions have nonpositive second derivative
at a local maximum. -/
theorem second_nonpos_at_localMax (w w' : ℝ → ℝ) (x X : ℝ)
    (hd : ∀ y, HasDerivAt w (w' y) y) (hd2 : HasDerivAt w' X x)
    (hm : IsLocalMax w x) : X≤0 := by
  by_contra! hX
  have hw0 : w' x=0 := (hd x).deriv.symm.trans hm.deriv_eq_zero
  have hdpos : ∀ᶠ y in 𝓝[>] x, 0<slope w' x y :=
    (hd2.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually (lt_mem_nhds hX)
  have he : ∀ᶠ y in 𝓝[>] x, 0<w' y := by
    filter_upwards [hdpos,self_mem_nhdsWithin] with y hy hyx
    rw [slope_def_field,hw0,sub_zero] at hy
    exact (div_pos_iff.mp hy).elim And.left (fun h => False.elim (not_lt_of_ge (sub_nonneg.mpr hyx.le) h.2))
  have he' : ∃ b>x, ∀ y∈Ioo x b, 0<w' y := by
    exact mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨b,hb,hpos⟩ := he'
  have hm' : ∀ᶠ y in 𝓝[>] x, w y≤w x := Filter.Eventually.filter_mono nhdsWithin_le_nhds hm
  obtain ⟨c,hc,hmax⟩ : ∃ c>x, ∀ y∈Ioo x c, w y≤w x := by
    exact mem_nhdsGT_iff_exists_Ioo_subset.mp hm'
  let y := (x+min b c)/2
  have hxy : x<y := by dsimp [y]; have : x<min b c := lt_min hb hc; linarith
  have hyb : y<b := by dsimp [y]; linarith [min_le_left b c]
  have hyc : y<c := by dsimp [y]; linarith [min_le_right b c]
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope w w' hxy
    ((fun y => (hd y).continuousAt) |> continuous_iff_continuousAt.mpr).continuousOn
    (fun z _ => hd z)
  have hzp := hpos z ⟨hz.1,hz.2.trans hyb⟩
  have hymax := hmax y ⟨hxy,hyc⟩
  have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hymax) (sub_nonneg.mpr hxy.le)
  linarith

/-- At every detached envelope point, either a constant limiting value
or a positive-time smooth profile attains the envelope. Nonnegative
curvature of the latter excludes concave upper contacts. -/
theorem noContact_of_attained
    (f g : ℝ → ℝ) (u ux : ℝ → ℝ → ℝ) (m : ℝ)
    (hm : ∀ x, m≤g x) (hu : ∀ x t, 0<t → u x t≤g x)
    (hatt : ∀ x, f x<g x → g x=m ∨ ∃ t>0, u x t=g x)
    (hd : ∀ t>0, ∀ x, HasDerivAt (fun y => u y t) (ux x t) x)
    (hc : ∀ x t, 0<t → u x t=g x →
      ∃ X≥0, HasDerivAt (fun y => ux y t) X x) :
    NoConcaveContact f g := by
  intro x hx A B C hA hmax
  have hq (y : ℝ) : HasDerivAt (fun y : ℝ => A*y^2+B*y+C) (2*A*y+B) y := by
    convert ((((hasDerivAt_id y).mul (hasDerivAt_id y)).const_mul A).add ((hasDerivAt_id y).const_mul B)).add_const C using 1
    · funext z; simp [Pi.mul_apply,pow_two,add_comm]
    · simp [id]; ring
  have hq' : HasDerivAt (fun y : ℝ => 2*A*y+B) (2*A) x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (2*A)).add_const B
  have main (v v' : ℝ → ℝ) (X : ℝ) (hX : 0≤X)
      (hv : ∀ y, v y≤g y) (hvx : v x=g x)
      (hvd : ∀ y, HasDerivAt v (v' y) y) (hvdd : HasDerivAt v' X x) : False := by
    have hloc : IsLocalMax (fun y => v y-(A*y^2+B*y+C)) x := by
      filter_upwards [hmax] with y hy
      change g y-(A*y^2+B*y+C) ≤ g x-(A*x^2+B*x+C) at hy
      rw [hvx]
      linarith [hv y]
    have hn := second_nonpos_at_localMax
      (fun y => v y-(A*y^2+B*y+C)) (fun y => v' y-(2*A*y+B)) x (X-2*A)
      (fun y => (hvd y).sub (hq y)) (hvdd.sub hq') hloc
    linarith
  rcases hatt x hx with hm' | ⟨t,ht,htx⟩
  · exact main (fun _ => m) (fun _ => 0) 0 le_rfl hm hm'.symm
      (fun y => hasDerivAt_const y m) (hasDerivAt_const x 0)
  · obtain ⟨X,hX,hX'⟩ := hc x t ht htx
    exact main (fun y => u y t) (fun y => ux y t) X hX (fun y => hu y t ht) htx (hd t ht) hX'

end StableMaximal
