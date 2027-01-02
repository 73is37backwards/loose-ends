module
public import problems.melzak_right_cylinder.lean.Cube
public import Mathlib.Analysis.InnerProductSpace.Continuous
@[expose] public section

namespace MelzakCylinder
open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise
noncomputable section

theorem lower_erode_compact {n:ℕ} {K:Set (E n)} (hK:IsCompact K) (u:E n) (l:ℝ) :
    IsCompact (erode K u l) := by
  change IsCompact (K ∩ (fun x=>x+l • u) ⁻¹' K)
  exact hK.inter_right (hK.isClosed.preimage (continuous_id.add continuous_const))

theorem erode_convex {n:ℕ} {K:Set (E n)} (hK:Convex ℝ K) (u:E n) (l:ℝ) :
    Convex ℝ (erode K u l) := by
  change Convex ℝ (K ∩ (fun x=>x+l • u) ⁻¹' K)
  exact hK.inter (hK.translate_preimage_left (l • u))

def sectionBase {n:ℕ} (Q:Set (E n)) (u:E n) (s:ℝ) : Set (E n) :=
  {x | x∈Q ∧ inner ℝ u x=s}

theorem sectionBase_compact {n:ℕ} {Q:Set (E n)} (hQ:IsCompact Q) (u:E n) (s:ℝ) :
    IsCompact (sectionBase Q u s) := by
  change IsCompact (Q∩{x:E n | inner ℝ u x=s})
  exact hQ.inter_right (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

theorem sectionBase_convex {n:ℕ} {Q:Set (E n)} (hQ:Convex ℝ Q) (u:E n) (s:ℝ) :
    Convex ℝ (sectionBase Q u s) := by
  intro x hx y hy a b ha hb hab
  change x∈Q ∧ inner ℝ u x=s at hx
  change y∈Q ∧ inner ℝ u y=s at hy
  refine ⟨hQ hx.1 hy.1 ha hb hab,?_⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hx.2,hy.2,←add_mul,hab,one_mul]

/-- Every base point of an eroded body sweeps a segment staying inside the
original convex body. This proves actual containment, not just volume. -/
theorem tube_erode_subset {n:ℕ} {K:Set (E n)} (hK:Convex ℝ K)
    (u:E n) {l:ℝ} (hl:0<l) (s:ℝ) :
    tube (sectionBase (erode K u l) u s) u l⊆K := by
  intro x hx
  obtain ⟨b,hb,t,ht,rfl⟩:=hx
  have hb' : b∈K ∧ b+l • u∈K := hb.1
  let c:ℝ:=t/l
  have hc:0≤c:=div_nonneg ht.1 hl.le
  have hc' : c≤1 := (div_le_iff₀ hl).mpr (by simpa using ht.2)
  have hc1 : 0≤1-c:=sub_nonneg.mpr hc'
  have hab : (1-c)+c=1 := by ring
  have hmem:=hK hb'.1 hb'.2 hc1 hc hab
  have he : (1-c) • b+c • (b+l • u)=b+t • u := by
    rw [smul_add,←add_assoc,←add_smul,hab,one_smul,smul_smul]
    have hh:c*l=t:=div_mul_cancel₀ _ hl.ne'
    rw [hh]
  exact he ▸ hmem

/-- The lower estimate for an isotropic body, with an explicit standard
coordinate axis. This axis is essential for undoing diagonal normalization
while preserving right angles. -/
theorem lower_isotropic {n:ℕ} (Fct:LowerFacts n) (hn:2≤n)
    {K:Set (E n)} (hK:Body K) (hIso:CenteredSecondMoment K 1) :
    ∃ (i:Fin n) (B:Set (E n)) (l s:ℝ), 0<l ∧ IsCompact B ∧ Convex ℝ B ∧
      (∀ b∈B,inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) b=s) ∧
      tube B (EuclideanSpace.basisFun (Fin n) ℝ i) l⊆K ∧
      vol K/(32*Real.sqrt n)≤vol (tube B (EuclideanSpace.basisFun (Fin n) ℝ i) l) := by
  obtain ⟨i,hi⟩:=coordinate_small_projection Fct hn hK hIso
  let u:=axis i
  have hu:‖u‖=1:=axis_norm i
  let V:=vol K
  let A:=projectionArea K u
  have hV:0<V:=Fct.vol_pos K hK
  have hA:0<A:=Fct.projection_pos K u hK hu
  have hAi:A≤Real.sqrt n*V:=hi
  have hS:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))
  let l:=V/(2*A)
  have hl:0<l:=by dsimp[l]; positivity
  have hlA:l*A=V/2:=by dsimp[l]; field_simp [hA.ne']
  let Q:=erode K u l
  have hQc:IsCompact Q:=lower_erode_compact hK.1 u l
  have hQv:Convex ℝ Q:=erode_convex hK.2.1 u l
  have hQvol:V/2≤vol Q:=by
    have hh:=Fct.erosion_vol K u l hK hu hl.le
    change V-l*A≤vol Q at hh
    linarith
  have hslab:V/4≤vol (Q∩slab u (-2) 2):=by
    have hh:=Fct.slab_erosion_mass K u l hK hIso hu hl.le
    change vol Q-V/4≤vol (Q∩slab u (-2) 2) at hh
    linarith
  obtain ⟨s,hs,havg⟩:=Fct.slice_average Q u (-2) 2 hQc hu (by norm_num)
  have harea:V/16≤area Q u s:=by linarith
  let B:=sectionBase Q u s
  have hBc:IsCompact B:=sectionBase_compact hQc u s
  have hBv:Convex ℝ B:=sectionBase_convex hQv u s
  have hBplane:∀b∈B,inner ℝ u b=s:=fun b hb=>hb.2
  have hcontain:tube B u l⊆K:=tube_erode_subset hK.2.1 u hl s
  have hvol:vol (tube B u l)=l*area Q u s:=Fct.tube_volume Q u s l hQc hu hl.le
  have hheight : 1/(2*Real.sqrt n)≤l := by
    dsimp[l]
    apply (le_div_iff₀ (show 0<2*A by positivity)).mpr
    calc
      _=A/Real.sqrt n := by field_simp [hS.ne']
      _≤V := (div_le_iff₀ hS).mpr (by simpa [mul_comm] using hAi)
  refine ⟨i,B,l,s,hl,hBc,hBv,hBplane,hcontain,?_⟩
  change V/(32*Real.sqrt n)≤ vol (tube B u l)
  rw [hvol]
  calc
    _=(1/(2*Real.sqrt n))*(V/16):=by ring
    _≤l*(V/16):=mul_le_mul_of_nonneg_right hheight (by positivity)
    _≤_:=mul_le_mul_of_nonneg_left harea hl.le

end
end MelzakCylinder
