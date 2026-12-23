module

public import problems.lassak_oriented_square.lean.HellyReduction

set_option warningAsError true
@[expose] public section

open Set
namespace LassakWidth.Helly

/-- Rotation through the unit direction (c,s).  The assumption c²+s²=1
appears in all the isometry statements. -/
def rotate (c s : ℝ) (x : Plane) : Plane :=
  (c*x.1-s*x.2,s*x.1+c*x.2)

lemma rotate_add (c s : ℝ) (x y : Plane) :
    rotate c s (x+y) = rotate c s x + rotate c s y := by
  ext <;> simp [rotate] <;> ring

lemma rotate_sub (c s : ℝ) (x y : Plane) :
    rotate c s (x-y) = rotate c s x - rotate c s y := by
  ext <;> simp [rotate] <;> ring

lemma rotate_smul (c s a : ℝ) (x : Plane) :
    rotate c s (a • x) = a • rotate c s x := by
  ext <;> simp [rotate, smul_eq_mul] <;> ring

lemma rotate_inverse (c s : ℝ) (h : c^2+s^2=1) (x : Plane) :
    rotate c s (rotate c (-s) x) = x := by
  ext
  · change c*(c*x.1-(-s)*x.2)-s*((-s)*x.1+c*x.2)=x.1
    calc
      _ = (c^2+s^2)*x.1 := by ring
      _ = _ := by rw [h,one_mul]
  · change s*(c*x.1-(-s)*x.2)+c*((-s)*x.1+c*x.2)=x.2
    calc
      _ = (c^2+s^2)*x.2 := by ring
      _ = _ := by rw [h,one_mul]

lemma rotate_norm_sq (c s : ℝ) (h : c^2+s^2=1) (x : Plane) :
    (rotate c s x).1^2+(rotate c s x).2^2 = x.1^2+x.2^2 := by
  calc
    _ = (c^2+s^2)*(x.1^2+x.2^2) := by simp [rotate]; ring
    _ = _ := by rw [h,one_mul]

lemma dot_rotate (c s : ℝ) (n x : Plane) :
    dot n (rotate c s x) = dot (rotate c (-s) n) x := by
  simp [dot,rotate]; ring

lemma rotate_continuous (c s : ℝ) : Continuous (rotate c s) := by
  apply Continuous.prodMk
  · exact (continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)
  · exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

lemma rotate_convex {K : Set Plane} (hv : Convex ℝ K) (c s : ℝ) :
    Convex ℝ (rotate c s '' K) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨a • x+b • y,hv hx hy ha hb hab,?_⟩
  rw [rotate_add,rotate_smul,rotate_smul]

/-- Every orthogonal coordinate rotation preserves a lower bound for
Euclidean width. -/
theorem rotate_width {K : Set Plane} (hc : IsCompact K) (hne : K.Nonempty)
    {w c s : ℝ} (h : c^2+s^2=1) (hw : WidthAtLeast K w) :
    WidthAtLeast (rotate c s '' K) w := by
  apply (width_iff (hc.image (rotate_continuous c s)) (hne.image _) w).2
  intro n
  obtain ⟨x,hx,y,hy,hxy⟩ :=
    (width_iff hc hne w).1 hw (rotate c (-s) n)
  refine ⟨rotate c s x,⟨x,hx,rfl⟩,rotate c s y,⟨y,hy,rfl⟩,?_⟩
  rw [← rotate_sub, dot_rotate]
  have h' : c^2+(-s)^2=1 := by nlinarith only [h]
  rwa [rotate_norm_sq c (-s) h'] at hxy

/-- A square with half-side r whose first side direction is the unit vector
(c,s); all points in the closed square must belong to K. -/
def FitsOriented (K : Set Plane) (r c s : ℝ) : Prop :=
  ∃ z : Plane, ∀ v : Plane, |v.1|≤r → |v.2|≤r → z + rotate c s v ∈ K

/-- A universal axis-parallel guarantee immediately gives the guarantee in
every prescribed direction. -/
theorem fits_oriented_of_axis_bound {w r : ℝ}
    (haxis : ∀ K : Set Plane, IsCompact K → Convex ℝ K → K.Nonempty →
      WidthAtLeast K w → Fits K r)
    {K : Set Plane} (hc : IsCompact K) (hv : Convex ℝ K) (hne : K.Nonempty)
    (hw : WidthAtLeast K w) {c s : ℝ} (h : c^2+s^2=1) :
    FitsOriented K r c s := by
  let L := rotate c (-s) '' K
  have h' : c^2+(-s)^2=1 := by nlinarith only [h]
  obtain ⟨z,hz⟩ := haxis L (hc.image (rotate_continuous c (-s)))
    (rotate_convex hv c (-s)) (hne.image _) (rotate_width hc hne h' hw)
  refine ⟨rotate c s z,?_⟩
  intro v hv₁ hv₂
  obtain ⟨x,hx,hxe⟩ := hz v hv₁ hv₂
  have he := congrArg (rotate c s) hxe
  rw [rotate_inverse c s h,rotate_add] at he
  rw [← he]
  exact hx

end LassakWidth.Helly
