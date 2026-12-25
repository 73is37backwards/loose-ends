module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.FiveRatio
open Set Filter
open scoped Topology
def P (q:ℝ) := (9214:ℝ) + (36856:ℝ)*q + (92140:ℝ)*q^2 + (184280:ℝ)*q^3 + (322490:ℝ)*q^4 + (473942:ℝ)*q^5 + (605808:ℝ)*q^6 + (706446:ℝ)*q^7 + (764214:ℝ)*q^8 + (749870:ℝ)*q^9 + (779009:ℝ)*q^10 + (712826:ℝ)*q^11 + (595468:ℝ)*q^12 + (471082:ℝ)*q^13 + (360220:ℝ)*q^14 + (146220:ℝ)*q^15 + (90600:ℝ)*q^16 + (43236:ℝ)*q^17 + (10809:ℝ)*q^18
def D (q:ℝ) := (341:ℝ) + (1364:ℝ)*q + (-3331:ℝ)*q^2 + (-20144:ℝ)*q^3 + (-48275:ℝ)*q^4 + (-120272:ℝ)*q^5 + (-141483:ℝ)*q^6 + (-131493:ℝ)*q^7 + (-109887:ℝ)*q^8 + (-70835:ℝ)*q^9 + (6046:ℝ)*q^10 + (-6701:ℝ)*q^11 + (-1606:ℝ)*q^12 + (506:ℝ)*q^13 + (-12610:ℝ)*q^14 + (6360:ℝ)*q^15 + (1590:ℝ)*q^16
def A (q:ℝ) := (1:ℝ) + (1:ℝ)*q + (1:ℝ)*q^2 + (1:ℝ)*q^3 + (1:ℝ)*q^4
def lo (z:ℝ) := (627972:ℝ) + (267402:ℝ)*z + (58049:ℝ)*z^2 + (6820:ℝ)*z^3 + (341:ℝ)*z^4
def hi (z:ℝ) := (131940:ℝ)*z + (6919320:ℝ)*z^2 + (29125545:ℝ)*z^3 + (74163375:ℝ)*z^4 + (133905915:ℝ)*z^5 + (179507790:ℝ)*z^6 + (180641340:ℝ)*z^7 + (135235980:ℝ)*z^8 + (73235745:ℝ)*z^9 + (27153225:ℝ)*z^10 + (6179085:ℝ)*z^11 + (650430:ℝ)*z^12
def transformed (z:ℝ) := lo z⁻¹-hi z
def odds (q:ℝ) := q/(1-q)

/-- The positive and negative coefficients separate after q=z/(1+z). -/
theorem critical_identity {q:ℝ} (hq:0<q) (h1:q<1) :
    D q = (1-q)^16*(odds q)^4*transformed (odds q) := by
  have hh : 1-q≠0 := (sub_pos.mpr h1).ne'
  unfold D odds transformed lo hi
  field_simp [hq.ne',hh]
  ring

theorem transformed_strictAnti : StrictAntiOn transformed (Ioi 0) := by
  intro x hx y hy hxy
  change 0<x at hx
  change 0<y at hy
  have H : y⁻¹≤x⁻¹ := inv_anti₀ hx hxy.le
  have L : lo y⁻¹ ≤ lo x⁻¹ := by unfold lo; gcongr
  have U : hi x < hi y := by unfold hi; gcongr
  change lo y⁻¹-hi y<lo x⁻¹-hi x; linarith

theorem odds_strict {x y:ℝ} (_hx:0<x) (hy:y<1) (hxy:x<y) : odds x<odds y := by
  unfold odds
  apply (div_lt_div_iff₀ (sub_pos.mpr (hxy.trans hy)) (sub_pos.mpr hy)).mpr
  linarith only [hxy]

theorem D_lo : 0 < D (2293197770759/10000000000000) := by norm_num [D]
theorem D_hi : D (2293197770760/10000000000000)<0 := by norm_num [D]

/-- Exactly one interior root; its sign changes there from positive to negative.
The bracket comes from evaluating the degree-16 polynomial at exact rationals. -/
theorem unique_root :
    ∃ r : ℝ, 2293197770759/10000000000000<r ∧ r<2293197770760/10000000000000 ∧ D r=0 ∧
    (∀ x:ℝ,0<x → x<r → 0<D x) ∧ (∀ x:ℝ,r<x → x<1 → D x<0) := by
  let l:ℝ:=2293197770759/10000000000000
  let h:ℝ:=2293197770760/10000000000000
  have lh:l≤h:=by norm_num [l,h]
  have cont:Continuous D := by unfold D; fun_prop
  obtain ⟨r,⟨rl,rh⟩,rz⟩:=intermediate_value_Icc' lh cont.continuousOn (show 0∈Icc (D h) (D l) from ⟨D_hi.le,D_lo.le⟩)
  have rl' : l<r:=lt_of_le_of_ne rl (by rintro rfl; exact D_lo.ne' rz)
  have rh' : r<h:=lt_of_le_of_ne rh (by rintro rfl; exact D_hi.ne rz)
  have rp:0<r:=(show 0<l by norm_num [l]).trans rl'
  have r1:r<1:=rh'.trans (show h<1 by norm_num [h])
  have op {z:ℝ} (hz:0<z) (hz':z<1) : 0<odds z:=div_pos hz (sub_pos.mpr hz')
  have factor {z:ℝ} (hz:0<z) (hz':z<1) :0<(1-z)^16*(odds z)^4:=mul_pos (pow_pos (sub_pos.mpr hz') _) (pow_pos (op hz hz') _)
  have tz : transformed (odds r)=0:=by
    rw [critical_identity rp r1] at rz
    exact (mul_eq_zero.mp rz).resolve_left (factor rp r1).ne'
  refine ⟨r,rl',rh',rz,?_,?_⟩
  · intro x hx hxr
    have H:=transformed_strictAnti (op hx (hxr.trans r1)) (op rp r1) (odds_strict hx r1 hxr)
    change transformed (odds r) < transformed (odds x) at H
    rw [tz] at H; rw [critical_identity hx (hxr.trans r1)]
    exact mul_pos (factor hx (hxr.trans r1)) H
  · intro x hrx hx
    have H:=transformed_strictAnti (op rp r1) (op (rp.trans hrx) hx) (odds_strict rp hx hrx)
    change transformed (odds x) < transformed (odds r) at H
    rw [tz] at H; rw [critical_identity (rp.trans hrx) hx]
    exact mul_neg_of_pos_of_neg (factor (rp.trans hrx) hx) H

end DistanceVariance.FiveRatio
#print axioms DistanceVariance.FiveRatio.unique_root
