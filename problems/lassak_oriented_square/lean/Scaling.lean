module

public import problems.lassak_oriented_square.lean.Lower

set_option warningAsError true
@[expose] public section

open Set
namespace LassakWidth.Helly

lemma scale_convex {K : Set Plane} (hv : Convex ℝ K) (a : ℝ) :
    Convex ℝ ((fun x : Plane => a • x) '' K) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ b c hb hc hbc
  refine ⟨b • x+c • y,hv hx hy hb hc hbc,?_⟩
  ext <;> simp [smul_eq_mul] <;> ring

lemma scale_width {K : Set Plane} (hc : IsCompact K) (hne : K.Nonempty)
    {w a : ℝ} (ha : 0 ≤ a) (hw : WidthAtLeast K w) :
    WidthAtLeast ((fun x : Plane => a • x) '' K) (a*w) := by
  apply (width_iff (hc.image (continuous_const_smul a)) (hne.image _) _).2
  intro n
  obtain ⟨x,hx,y,hy,hxy⟩ := (width_iff hc hne w).1 hw n
  refine ⟨a • x,⟨x,hx,rfl⟩,a • y,⟨y,hy,rfl⟩,?_⟩
  have he : dot n (a • x-a • y) = a * dot n (x-y) := by
    simp [dot,smul_eq_mul]; ring
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left hxy ha

/-- Homogeneous form: the square has any prescribed orientation and side
w sqrt(2-√3) in a compact convex body of width at least w>0. -/
theorem square_oriented_width {K : Set Plane} (hc : IsCompact K) (hv : Convex ℝ K)
    (hne : K.Nonempty) {w : ℝ} (hwpos : 0 < w) (hw : WidthAtLeast K w)
    {c s : ℝ} (h : c^2+s^2=1) :
    FitsOriented K (w*(Real.sqrt (2-Real.sqrt 3)/2)) c s := by
  let L : Set Plane := (fun x : Plane => w⁻¹ • x) '' K
  have hscale : w⁻¹ * w = 1 := inv_mul_cancel₀ hwpos.ne'
  have hLw : WidthAtLeast L 1 := by
    have hh := scale_width hc hne (inv_nonneg.mpr hwpos.le) hw
    rwa [hscale] at hh
  obtain ⟨z,hz⟩ := square_oriented_unit_width
    (hc := hc.image (continuous_const_smul w⁻¹)) (hv := scale_convex hv w⁻¹)
    (hne := hne.image _) hLw h
  refine ⟨w • z,?_⟩
  intro v hv₁ hv₂
  let u := w⁻¹ • v
  have hu₁ : |u.1| ≤ Real.sqrt (2-Real.sqrt 3)/2 := by
    dsimp [u]
    simp only [abs_mul,abs_of_nonneg (inv_nonneg.mpr hwpos.le)]
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ hwpos).mpr (by simpa only [mul_comm] using hv₁)
  have hu₂ : |u.2| ≤ Real.sqrt (2-Real.sqrt 3)/2 := by
    dsimp [u]
    simp only [abs_mul,abs_of_nonneg (inv_nonneg.mpr hwpos.le)]
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ hwpos).mpr (by simpa only [mul_comm] using hv₂)
  obtain ⟨p,hp,hpe⟩ := hz u hu₁ hu₂
  have he := congrArg (fun x : Plane => w • x) hpe
  rw [smul_smul,mul_inv_cancel₀ hwpos.ne',one_smul,smul_add,←rotate_smul] at he
  dsimp [u] at he
  rw [smul_smul,mul_inv_cancel₀ hwpos.ne',one_smul] at he
  rwa [← he]

end LassakWidth.Helly
