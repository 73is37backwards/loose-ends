module

public import problems.lassak_oriented_square.lean.Edges
public import problems.lassak_oriented_square.lean.FarkasTriple
public import problems.lassak_oriented_square.lean.SupportLower
public import problems.lassak_oriented_square.lean.Sharpness
public import problems.lassak_oriented_square.lean.Orientation

set_option warningAsError true
@[expose] public section

open Set
open scoped BigOperators
namespace LassakWidth.Helly

/-- The axis-parallel square of side 1/C is contained in every compact
convex body of width at least one. -/
theorem square_axis_unit_width {K:Set Plane} (hc:IsCompact K) (hv:Convex ℝ K)
    (hne:K.Nonempty) (hw:WidthAtLeast K 1) :
    Fits K (Real.sqrt (2-Real.sqrt 3)/2) := by
  rw [←LassakWidth.Sharp.reciprocal_C_eq]
  let r : ℝ := (1/LassakWidth.C)/2
  have hr : 0 ≤ r := by unfold r; exact div_nonneg (one_div_nonneg.mpr LassakWidth.C_pos.le) (by norm_num)
  change Fits K r
  by_contra hfail
  obtain ⟨n,hbad⟩ := finite_obstruction_three hc hv hne hr hfail
  have hb : ¬∃ x : Plane, ∀ i:Fin 3, (n i).1*x.1+(n i).2*x.2≤shift K r (n i) :=
    hbad
  obtain ⟨l,hl,hzero,hnegative⟩ := LassakWidth.Farkas.farkas_plane n (shift K r ∘ n) hb
  let e (i:Fin 3) : Plane := l i • n i
  let H : ℝ := ∑ i,l i*support K (n i)
  have hH : 0 ≤ H := sum_support_nonneg hc hne n l hl hzero
  have hlen (i:Fin 3) : length (e i) ≤ H := scaled_normal_le_sum hc hne hw n l hl hzero i
  have hsq (i:Fin 3) : (e i).1^2+(e i).2^2 ≤ H^2 := by
    have hnon : 0 ≤ length (e i) := Real.sqrt_nonneg _
    have hs : (length (e i))^2 ≤ H^2 := pow_le_pow_left₀ hnon (hlen i) 2
    simpa only [length,Real.sq_sqrt (by positivity : 0 ≤ (e i).1^2+(e i).2^2)] using hs
  have hz : (∑ i,e i)=0 := hzero
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  simp only [Fin.sum_univ_three, Prod.fst_zero] at hx
  simp only [Fin.sum_univ_three, Prod.snd_zero] at hy
  have hL1 := LassakWidth.edge_l1_bound (e 0) (e 1) (e 2) H hH hx hy (hsq 0) (hsq 1) (hsq 2)
  have he (i:Fin 3) : |(e i).1|+|(e i).2| = l i*(|(n i).1|+|(n i).2|) := by
    simp [e,smul_eq_mul,abs_mul,abs_of_nonneg (hl i)]; ring
  have hs : ∑ i, l i*(|(n i).1|+|(n i).2|) ≤ 2*LassakWidth.C*H := by
    simp_rw [←he]
    rw [Fin.sum_univ_three]
    linarith only [hL1]
  have hprod := mul_le_mul_of_nonneg_left hs hr
  have hcoef : r*(2*LassakWidth.C*H)=H := by
    dsimp [r]
    field_simp [LassakWidth.C_pos.ne']
  have hsum : (∑ i,l i*shift K r (n i)) =
      H-r*(∑ i,l i*(|(n i).1|+|(n i).2|)) := by
    unfold shift
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib]
    simp only [H,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change (∑ i,l i*shift K r (n i))<0 at hnegative
  rw [hsum] at hnegative
  linarith only [hprod,hcoef,hnegative]

/-- Every prescribed Euclidean unit direction is allowed. -/
theorem square_oriented_unit_width {K:Set Plane} (hc:IsCompact K) (hv:Convex ℝ K)
    (hne:K.Nonempty) (hw:WidthAtLeast K 1) {c s : ℝ} (h : c^2+s^2=1) :
    FitsOriented K (Real.sqrt (2-Real.sqrt 3)/2) c s :=
  fits_oriented_of_axis_bound (fun _ hc' hv' hne' hw' =>
    square_axis_unit_width hc' hv' hne' hw') hc hv hne hw h

end LassakWidth.Helly
