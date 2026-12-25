module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace SphereSequence.ConeChart
open MeasureTheory MeasureTheory.Measure Set Metric WithLp
open scoped ENNReal Pointwise Topology
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev P := ℝ × ℝ
abbrev S := sphere (0:E) 1

def radLen (p:P) : ℝ := Real.sqrt (1+p.1^2+p.2^2)
def radial (p:P) : E := WithLp.toLp 2 ![1/radLen p,p.1/radLen p,p.2/radLen p]
def invRadial (x:E) : P := (x 1 / x 0, x 2 / x 0)
def sigma : Measure E := Measure.map Subtype.val
    (((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere)

lemma radLen_pos (p:P) : 0<radLen p := Real.sqrt_pos.2 (by positivity)
lemma radLen_sq (p:P) : radLen p^2=1+p.1^2+p.2^2 := Real.sq_sqrt (by positivity)
lemma radial_coords (p:P) :
    radial p 0=1/radLen p ∧ radial p 1=p.1/radLen p ∧ radial p 2=p.2/radLen p := by
  simp [radial]
lemma norm_sq (x:E) : ‖x‖^2=x 0^2+x 1^2+x 2^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
lemma radial_norm (p:P) : ‖radial p‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq]
  obtain ⟨h0,h1,h2⟩:=radial_coords p
  rw [h0,h1,h2,div_pow,div_pow,div_pow,one_pow]
  rw [← add_div,← add_div,radLen_sq]
  exact div_self (by positivity)
lemma radial_pos (p:P) : 0<radial p 0 := by
  rw [(radial_coords p).1]; exact div_pos zero_lt_one (radLen_pos p)
lemma inv_radial (p:P) : invRadial (radial p)=p := by
  obtain ⟨h0,h1,h2⟩:=radial_coords p
  ext <;> simp only [invRadial,h0,h1,h2] <;> field_simp [ne_of_gt (radLen_pos p)]
lemma radial_inv (x:E) (hx : ‖x‖=1) (h0 : 0<x 0) : radial (invRadial x)=x := by
  have hn := norm_sq x
  rw [hx,one_pow] at hn
  have hL : radLen (invRadial x)=1/(x 0) := by
    apply (sq_eq_sq₀ (radLen_pos _).le (by positivity)).mp
    rw [radLen_sq,div_pow,one_pow]
    simp only [invRadial,div_pow]
    field_simp [h0.ne']
    linarith
  obtain ⟨H0,H1,H2⟩:=radial_coords (invRadial x)
  ext i
  fin_cases i
  · change radial (invRadial x) 0=x 0
    rw [H0,hL]
    field_simp
  · change radial (invRadial x) 1=x 1
    rw [H1,hL]
    change (x 1/x 0)/(1/x 0)=x 1
    field_simp
  · change radial (invRadial x) 2=x 2
    rw [H2,hL]
    change (x 2/x 0)/(1/x 0)=x 2
    field_simp
lemma radial_image (B:Set P) : radial '' B = {x:E | ‖x‖=1 ∧ 0<x 0 ∧ invRadial x∈B} := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨radial_norm p,radial_pos p,by rwa [inv_radial]⟩
  · intro hx
    exact ⟨invRadial x,hx.2.2,radial_inv x hx.1 hx.2.1⟩
lemma radial_image_meas (B:Set P) (hB:MeasurableSet B) : MeasurableSet (radial '' B) := by
  rw [radial_image]
  have hnorm : MeasurableSet {x:E | ‖x‖=1} := (measurableSet_singleton (1:ℝ)).preimage (by fun_prop)
  have hpos : MeasurableSet {x:E | 0<x 0} := measurableSet_lt measurable_const (by fun_prop)
  have hinv : Measurable invRadial := by unfold invRadial; fun_prop
  exact hnorm.inter (hpos.inter (hB.preimage hinv))

/-- The product-coordinate identification preserves Lebesgue measure. -/
def coords (x:E) : ℝ×P := (x 0,x 1,x 2)
lemma coords_pres : MeasurePreserving coords := by
  let f := (PiLp.volume_preserving_ofLp (Fin 3))
  let g := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let h := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  convert h.comp (g.comp f) using 1
  funext x
  rfl

def coneProd (B:Set P) : Set (ℝ×P) :=
  {z | 0<z.1 ∧ z.1^2+z.2.1^2+z.2.2^2<1 ∧ (z.2.1/z.1,z.2.2/z.1)∈B}
lemma coneProd_meas (B:Set P) (hB:MeasurableSet B) : MeasurableSet (coneProd B) := by
  have hp : MeasurableSet {z:ℝ×P | 0<z.1} := measurableSet_lt measurable_const (by fun_prop)
  have hh : MeasurableSet {z:ℝ×P | z.1^2+z.2.1^2+z.2.2^2<1} := measurableSet_lt (by fun_prop) measurable_const
  have hm : Measurable (fun z:ℝ×P => (z.2.1/z.1,z.2.2/z.1)) := by fun_prop
  exact hp.inter (hh.inter (hB.preimage hm))

def slice (B:Set P) (t:ℝ) : Set P := {p | p∈B ∧ t<1/radLen p}
lemma slice_meas (B:Set P) (hB:MeasurableSet B) (t:ℝ) : MeasurableSet (slice B t) := by
  have hm : Measurable (fun p:P => 1/radLen p) := by unfold radLen; fun_prop
  exact hB.inter (measurableSet_lt measurable_const hm)
lemma coneProd_slice (B:Set P) (t:ℝ) (ht:0<t) :
    Prod.mk t ⁻¹' coneProd B = t • slice B t := by
  ext z
  constructor
  · intro hz
    change 0<t ∧ t^2+z.1^2+z.2^2<1 ∧ (z.1/t,z.2/t)∈B at hz
    let p : P := (z.1/t,z.2/t)
    have hpos : 0<t*radLen p := mul_pos ht (radLen_pos _)
    have hs : (t*radLen p)^2<1^2 := by
      rw [mul_pow,radLen_sq]
      dsimp [p]
      field_simp [ht.ne']
      nlinarith [hz.2.1]
    have hl := (sq_lt_sq₀ hpos.le zero_le_one).mp hs
    refine ⟨p,⟨hz.2.2,?_⟩,?_⟩
    · exact (lt_div_iff₀ (radLen_pos p)).2 (by simpa using hl)
    · ext <;> simp [p,smul_eq_mul] <;> field_simp [ht.ne']
  · rintro ⟨p,hp,rfl⟩
    change p∈B ∧ t<1/radLen p at hp
    change 0<t ∧ t^2+(t*p.1)^2+(t*p.2)^2<1 ∧ (t*p.1/t,t*p.2/t)∈B
    refine ⟨ht,?_,?_⟩
    · have hlt : t*radLen p<1 := (lt_div_iff₀ (radLen_pos p)).1 hp.2
      have hh := (sq_lt_sq₀ (mul_nonneg ht.le (radLen_pos p).le) zero_le_one).2 hlt
      rw [mul_pow,radLen_sq] at hh
      nlinarith
    · convert hp.1 using 1; field_simp [ht.ne']
lemma coneProd_slice_nonpos (B:Set P) (t:ℝ) (ht:t≤0) :
    Prod.mk t ⁻¹' coneProd B = ∅ := by
  ext z; simp [coneProd,not_lt.mpr ht]

lemma coneProd_fiber (B:Set P) (t:ℝ) :
    (volume : Measure P) (Prod.mk t ⁻¹' coneProd B) =
      if 0<t then ENNReal.ofReal (t^2) * volume (slice B t) else 0 := by
  by_cases ht : 0<t
  · rw [ite_eq_left ht,coneProd_slice B t ht,Measure.addHaar_smul_of_nonneg volume ht.le]
    simp
  · rw [ite_eq_right ht,coneProd_slice_nonpos B t (le_of_not_gt ht),measure_empty]

def region (B:Set P) : Set (ℝ×P) :=
  {z | 0<z.1 ∧ z.2∈B ∧ z.1<1/radLen z.2}
lemma region_meas (B:Set P) (hB:MeasurableSet B) : MeasurableSet (region B) := by
  have hp : MeasurableSet {z:ℝ×P | 0<z.1} := measurableSet_lt measurable_const (by fun_prop)
  have hh : MeasurableSet {z:ℝ×P | z.1<1/radLen z.2} := by
    apply measurableSet_lt (by fun_prop)
    unfold radLen; fun_prop
  exact hp.inter ((hB.preimage measurable_snd).inter hh)

def density (p:P) : ℝ := (1/radLen p)^3
lemma density_nonneg (p:P) : 0≤density p := by
  unfold density; exact pow_nonneg (div_nonneg zero_le_one (radLen_pos p).le) _
lemma density_meas : Measurable density := by unfold density radLen; fun_prop

lemma lintegral_sq_Ioo (T:ℝ) (hT:0≤T) :
    ∫⁻ t in Ioo 0 T, ENNReal.ofReal (t^2) = ENNReal.ofReal (T^3/3) := by
  rw [restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow (a:=0) (b:=T) 2).1
      (ae_of_all _ fun _ => sq_nonneg _),← intervalIntegral.integral_of_le hT, integral_pow]
  norm_num

lemma coneProd_volume (B:Set P) (hB:MeasurableSet B) :
    (volume : Measure (ℝ×P)) (coneProd B) =
      ∫⁻ p in B, ENNReal.ofReal (density p/3) := by
  classical
  let f : ℝ×P → ℝ≥0∞ := (region B).indicator (fun z => ENNReal.ofReal (z.1^2))
  have hf : Measurable f := (Measurable.ennreal_ofReal (by fun_prop)).indicator (region_meas B hB)
  change ((volume : Measure ℝ).prod (volume : Measure P)) (coneProd B) = _
  rw [Measure.prod_apply (coneProd_meas B hB)]
  calc
    (∫⁻ t : ℝ, (volume : Measure P) (Prod.mk t ⁻¹' coneProd B)) =
        ∫⁻ t : ℝ, ∫⁻ p : P, f (t,p) := by
      apply lintegral_congr
      intro t
      rw [coneProd_fiber]
      by_cases ht : 0<t
      · rw [ite_eq_left ht]
        have hh : (fun p:P => f (t,p)) = (slice B t).indicator (fun _=>ENNReal.ofReal (t^2)) := by
          funext p
          have hm : (t,p)∈region B ↔ p∈slice B t := by
            change (0<t ∧ p∈B ∧ t<1/radLen p) ↔ (p∈B ∧ t<1/radLen p)
            exact and_iff_right ht
          unfold f
          by_cases hp : p∈slice B t
          · rw [indicator_of_mem (hm.mpr hp),indicator_of_mem hp]
          · rw [indicator_of_notMem (mt hm.mp hp),indicator_of_notMem hp]
        rw [hh,lintegral_indicator (slice_meas B hB t),lintegral_const, Measure.restrict_apply_univ]
      · rw [ite_eq_right ht]
        have hh : (fun p:P => f (t,p)) = 0 := by
          funext p
          simp [f,region,ht]
        rw [hh]
        exact (lintegral_zero (μ:=volume)).symm
    _ = ∫⁻ p : P, ∫⁻ t : ℝ, f (t,p) := by
      exact lintegral_lintegral_swap (μ:=volume) (ν:=volume) (f:=fun t p => f (t,p)) hf.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator hB]
      apply lintegral_congr
      intro p
      by_cases hp : p∈B
      · rw [indicator_of_mem hp]
        have hh : (fun t:ℝ => f (t,p)) =
            (Ioo 0 (1/radLen p)).indicator (fun t=>ENNReal.ofReal (t^2)) := by
          funext t
          simp [f,region,hp,Set.indicator]
        rw [hh,lintegral_indicator measurableSet_Ioo,lintegral_sq_Ioo _ (div_nonneg zero_le_one (radLen_pos p).le)]
        rfl
      · rw [indicator_of_notMem hp]
        have hh : (fun t:ℝ => f (t,p)) = 0 := by
          funext t
          simp [f,region,hp]
        rw [hh]
        exact lintegral_zero (μ:=volume)

lemma cone_eq (B:Set P) : Ioo (0:ℝ) 1 • (radial '' B) = coords ⁻¹' coneProd B := by
  ext x
  constructor
  · rintro ⟨r,hr,y,⟨p,hp,rfl⟩,rfl⟩
    have HN : ‖r • radial p‖=r := by rw [norm_smul,Real.norm_of_nonneg hr.1.le,radial_norm,mul_one]
    obtain ⟨h0,h1,h2⟩:=radial_coords p
    have hrx : 0<r/radLen p := div_pos hr.1 (radLen_pos p)
    have hpos : 0<(r•radial p) 0 := by
      change 0<r*radial p 0
      rw [h0,mul_one_div]; exact hrx
    change 0<(r•radial p) 0 ∧ (r•radial p) 0^2+(r•radial p) 1^2+(r•radial p) 2^2<1 ∧ invRadial (r•radial p)∈B
    refine ⟨hpos,?_,?_⟩
    · rw [← norm_sq,HN]; nlinarith [hr.1,hr.2]
    · have he : invRadial (r•radial p)=p := by
        ext
        · change (r*radial p 1)/(r*radial p 0)=p.1
          rw [h0,h1]
          field_simp [hr.1.ne',ne_of_gt (radLen_pos p)]
        · change (r*radial p 2)/(r*radial p 0)=p.2
          rw [h0,h2]
          field_simp [hr.1.ne',ne_of_gt (radLen_pos p)]
      rwa [he]
  · intro hx
    change 0<x 0 ∧ x 0^2+x 1^2+x 2^2<1 ∧ invRadial x∈B at hx
    let r := ‖x‖
    have hr : r∈Ioo (0:ℝ) 1 := by
      have hxp : x≠0 := by
        intro he
        rw [he] at hx
        simp at hx
      refine ⟨norm_pos_iff.mpr hxp,?_⟩
      have hn := hx.2.1
      rw [← norm_sq] at hn
      exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hn)
    let y : E := r⁻¹ • x
    have hy : ‖y‖=1 := by
      change ‖r⁻¹ • x‖=1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]
      exact inv_mul_cancel₀ hr.1.ne'
    have hpy : 0<y 0 := by
      change 0<r⁻¹*x 0
      exact mul_pos (inv_pos.mpr hr.1) hx.1
    have hInv : invRadial y=invRadial x := by
      ext
      · change (r⁻¹*x 1)/(r⁻¹*x 0)=x 1/x 0
        field_simp [hr.1.ne',hx.1.ne']
      · change (r⁻¹*x 2)/(r⁻¹*x 0)=x 2/x 0
        field_simp [hr.1.ne',hx.1.ne']
    refine ⟨r,hr,radial (invRadial x),⟨invRadial x,hx.2.2,rfl⟩,?_⟩
    rw [← hInv,radial_inv y hy hpy]
    change r • (r⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul]

lemma sphere_mass : (volume : Measure E).toSphere univ = ENNReal.ofReal (4*Real.pi) := by
  rw [Measure.toSphere_apply_univ]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
  rw [EuclideanSpace.volume_ball_fin_three]
  norm_num only [ENNReal.ofReal_one,one_pow,one_mul]
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  ring_nf

/-- Exact area of the normalized radial image, derived by cone slicing, not
assumed as an area-change formula. Works for every measurable planar set. -/
theorem sigma_radial (B:Set P) (hB:MeasurableSet B) :
    sigma (radial '' B) = ∫⁻ p in B, ENNReal.ofReal (density p/(4*Real.pi)) := by
  let A : Set S := Subtype.val ⁻¹' (radial '' B)
  have hA : MeasurableSet A := (radial_image_meas B hB).preimage measurable_subtype_coe
  have he : Subtype.val '' A = radial '' B := by
    ext x; constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    · intro hx
      obtain ⟨p,hp,rfl⟩:=hx
      refine ⟨⟨radial p,?_⟩,?_,rfl⟩
      · rw [mem_sphere,dist_zero_right,radial_norm]
      · exact ⟨p,hp,rfl⟩
  have hv : (volume : Measure E) (Ioo (0:ℝ) 1 • (Subtype.val '' A)) =
      ∫⁻ p in B, ENNReal.ofReal (density p/3) := by
    rw [he,cone_eq,coords_pres.measure_preimage (coneProd_meas B hB).nullMeasurableSet,coneProd_volume B hB]
  rw [sigma,Measure.map_apply measurable_subtype_coe (radial_image_meas B hB)]
  change (((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere) A = _
  rw [smul_apply,smul_eq_mul,Measure.toSphere_apply' _ hA,hv,sphere_mass]
  simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.cast_ofNat]
  rw [← mul_assoc,← lintegral_const_mul _ ((density_meas.div_const 3).ennreal_ofReal : Measurable (fun p:P=>ENNReal.ofReal (density p/3)))]
  apply lintegral_congr
  intro p
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0<4*Real.pi)]
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity : 0≤(4*Real.pi)⁻¹)]
  rw [← ENNReal.ofReal_mul (by positivity : 0≤(4*Real.pi)⁻¹*3)]
  congr 1
  ring

#print axioms coneProd_slice
#print axioms sigma_radial
end SphereSequence.ConeChart
