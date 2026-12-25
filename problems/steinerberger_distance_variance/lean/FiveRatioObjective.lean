module

public import problems.steinerberger_distance_variance.lean.FiveRatioScalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section
namespace DistanceVariance.FiveRatio
open Set
open scoped Topology
set_option maxHeartbeats 1500000
def Q (q:ℝ) := 1-q^5
def baseVar (q:ℝ) := 5 * P q / (480249 * A q^4)
def objective (q:ℝ) := (Q q)^(-(2:ℝ)/5) * baseVar q
theorem posA {q:ℝ} (hq:0≤q) : 0<A q := by unfold A; positivity
theorem posQ {q:ℝ} (hq:0≤q) (h1:q<1) : 0<Q q :=
  sub_pos.mpr (pow_lt_one₀ hq h1 (by decide))
def Pd (q:ℝ) := (36856:ℝ)*q^0 + (184280:ℝ)*q^1 + (552840:ℝ)*q^2 + (1289960:ℝ)*q^3 + (2369710:ℝ)*q^4 + (3634848:ℝ)*q^5 + (4945122:ℝ)*q^6 + (6113712:ℝ)*q^7 + (6748830:ℝ)*q^8 + (7790090:ℝ)*q^9 + (7841086:ℝ)*q^10 + (7145616:ℝ)*q^11 + (6124066:ℝ)*q^12 + (5043080:ℝ)*q^13 + (2193300:ℝ)*q^14 + (1449600:ℝ)*q^15 + (735012:ℝ)*q^16 + (194562:ℝ)*q^17
theorem derivP (q:ℝ) : HasDerivAt P (Pd q) q := by
  have H := hasDerivAt_const q (9214:ℝ)
  have H := H.add ((hasDerivAt_pow 1 q).const_mul (36856:ℝ))
  have H := H.add ((hasDerivAt_pow 2 q).const_mul (92140:ℝ))
  have H := H.add ((hasDerivAt_pow 3 q).const_mul (184280:ℝ))
  have H := H.add ((hasDerivAt_pow 4 q).const_mul (322490:ℝ))
  have H := H.add ((hasDerivAt_pow 5 q).const_mul (473942:ℝ))
  have H := H.add ((hasDerivAt_pow 6 q).const_mul (605808:ℝ))
  have H := H.add ((hasDerivAt_pow 7 q).const_mul (706446:ℝ))
  have H := H.add ((hasDerivAt_pow 8 q).const_mul (764214:ℝ))
  have H := H.add ((hasDerivAt_pow 9 q).const_mul (749870:ℝ))
  have H := H.add ((hasDerivAt_pow 10 q).const_mul (779009:ℝ))
  have H := H.add ((hasDerivAt_pow 11 q).const_mul (712826:ℝ))
  have H := H.add ((hasDerivAt_pow 12 q).const_mul (595468:ℝ))
  have H := H.add ((hasDerivAt_pow 13 q).const_mul (471082:ℝ))
  have H := H.add ((hasDerivAt_pow 14 q).const_mul (360220:ℝ))
  have H := H.add ((hasDerivAt_pow 15 q).const_mul (146220:ℝ))
  have H := H.add ((hasDerivAt_pow 16 q).const_mul (90600:ℝ))
  have H := H.add ((hasDerivAt_pow 17 q).const_mul (43236:ℝ))
  have H := H.add ((hasDerivAt_pow 18 q).const_mul (10809:ℝ))
  convert H using 1
  · ext x; simp only [P,Pi.add_apply]; ring
  · unfold Pd; norm_num; ring
def Ad (q:ℝ) := (1:ℝ)*q^0 + (2:ℝ)*q^1 + (3:ℝ)*q^2 + (4:ℝ)*q^3
theorem derivA (q:ℝ) : HasDerivAt A (Ad q) q := by
  have H := hasDerivAt_const q (1:ℝ)
  have H := H.add ((hasDerivAt_pow 1 q).const_mul (1:ℝ))
  have H := H.add ((hasDerivAt_pow 2 q).const_mul (1:ℝ))
  have H := H.add ((hasDerivAt_pow 3 q).const_mul (1:ℝ))
  have H := H.add ((hasDerivAt_pow 4 q).const_mul (1:ℝ))
  convert H using 1
  · ext x; simp only [A,Pi.add_apply]; ring
  · unfold Ad; norm_num

theorem objective_deriv {q:ℝ} (hq:0≤q) (h1:q<1) :
    HasDerivAt objective
      (((Q q)^(-(2:ℝ)/5)/(Q q)) * (-(10*q^4)*D q/(43659 * A q^4))) q := by
  have ha:=posA hq
  have hQ:=posQ hq h1
  have hpow : HasDerivAt Q (-(5*q^4)) q := by
    convert (hasDerivAt_const q (1:ℝ)).sub (hasDerivAt_pow 5 q) using 1
    · rfl
    · norm_num
  have hR:=hpow.rpow_const (p:=-(2:ℝ)/5) (Or.inl hQ.ne')
  have hV:=((derivP q).const_mul 5).div (((derivA q).pow 4).const_mul 480249) (by change 480249 * (A q)^4 ≠ 0; positivity)
  have H := hR.mul hV
  convert H using 1
  · rfl
  simp only [Pi.div_apply,Pi.pow_apply]
  rw [Real.rpow_sub hQ,Real.rpow_one]
  field_simp [ha.ne',hQ.ne']
  unfold P Pd A Ad Q D
  ring

/-- Unique minimizer of the exact five-dimensional one-variable objective on [0,1).
A mathematical d=5 shell theorem must additionally identify this function with its
actual Euclidean shell variance, up to a constant positive dilation factor. -/
theorem objective_unique :
    ∃ r : ℝ, 2293197770759/10000000000000<r ∧ r<2293197770760/10000000000000 ∧ D r=0 ∧
    ∀ q:ℝ,0≤q → q<1 → q≠r → objective r<objective q := by
  obtain ⟨r,rl,rh,H,sl,sr⟩:=unique_root
  have hr0:0<r := (by norm_num : (0:ℝ)<2293197770759/10000000000000).trans rl
  have hr1:r<1 := rh.trans (by norm_num)
  have cont:ContinuousOn objective (Ico 0 1) := fun x hx=>
    (objective_deriv hx.1 hx.2).continuousAt.continuousWithinAt
  have left : StrictAntiOn objective (Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 r) (cont.mono (fun _ hz=>⟨hz.1,hz.2.trans_lt hr1⟩))
    intro x hx; rw [interior_Icc] at hx
    have H' := sl x hx.1 hx.2
    have hq := posQ hx.1.le (hx.2.trans hr1)
    have ha := posA hx.1.le
    rw [(objective_deriv hx.1.le (hx.2.trans hr1)).deriv]
    exact mul_neg_of_pos_of_neg (div_pos (Real.rpow_pos_of_pos hq _) hq)
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by exact neg_lt_zero.mpr (mul_pos (by norm_num) (pow_pos hx.1 _))) H') (by positivity))
  have right : StrictMonoOn objective (Ico r 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico r 1) (cont.mono (fun _ hz=>⟨hr0.le.trans hz.1,hz.2⟩))
    intro x hx; rw [interior_Ico] at hx
    have H' := sr x hx.1 hx.2
    have xp := hr0.trans hx.1
    have hq := posQ xp.le hx.2
    have ha := posA xp.le
    rw [(objective_deriv xp.le hx.2).deriv]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos hq _) hq)
      (div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos (by norm_num) (pow_pos xp _))) H') (by positivity))
  refine ⟨r,rl,rh,H,?_⟩
  intro q hq hq1 hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact left ⟨hq,h.le⟩ ⟨hr0.le,le_rfl⟩ h
  · exact right ⟨le_rfl,hr1⟩ ⟨h.le,hq1⟩ h

end DistanceVariance.FiveRatio
#print axioms DistanceVariance.FiveRatio.objective_unique
