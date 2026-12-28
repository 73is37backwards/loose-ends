module
public import problems.avkhadiev_hardy_problem8.lean.HardyIFSAttractor
public import problems.avkhadiev_hardy_problem8.lean.HardySphereNormals

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric
open HardyObstacleDetour HardyPeriodicAttractor HardyIFSAttractor
namespace HardyRetainedPrisms
noncomputable section

/-- An affine equation on the horizontal coordinate plane. Its zero line is
the relevant arrangement line; the constant case has zero slope norm. -/
structure Plane where
  A : ℝ
  B : ℝ
  C : ℝ

def eval (L : Plane) (x : V) : ℝ := L.A*x 0 + L.B*x 1 + L.C
def slopeNorm (L : Plane) : ℝ := Real.sqrt (L.A^2+L.B^2)
def diff (L K : Plane) : Plane := ⟨L.A-K.A,L.B-K.B,L.C-K.C⟩

theorem eval_diff (L K : Plane) (x : V) : eval (diff L K) x = eval L x-eval K x := by
  unfold eval diff
  ring

theorem slopeNorm_nonneg (L : Plane) : 0 ≤ slopeNorm L := Real.sqrt_nonneg _

theorem slopeNorm_sq (L : Plane) : slopeNorm L ^2 = L.A^2+L.B^2 :=
  Real.sq_sqrt (by positivity)

theorem euclidean_sq (x y : V) : euclideanDist x y ^2 = ∑ j : Fin 3, (x j-y j)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem euclidean_nonneg (x y : V) : 0 ≤ euclideanDist x y := Real.sqrt_nonneg _

theorem line_lipschitz (L : Plane) (x y : V) :
    |eval L x-eval L y| ≤ slopeNorm L * euclideanDist x y := by
  have hsq : (eval L x-eval L y)^2 ≤ (L.A^2+L.B^2) *
      ((x 0-y 0)^2+(x 1-y 1)^2) := by
    unfold eval
    nlinarith [sq_nonneg (L.A*(x 1-y 1)-L.B*(x 0-y 0))]
  have hxy : (x 0-y 0)^2+(x 1-y 1)^2 ≤ euclideanDist x y ^2 := by
    rw [euclidean_sq,Fin.sum_univ_three]
    linarith [sq_nonneg (x 2-y 2)]
  have hs : (eval L x-eval L y)^2 ≤ (slopeNorm L * euclideanDist x y)^2 := by
    calc
      _ ≤ _ := hsq
      _ ≤ (L.A^2+L.B^2)*euclideanDist x y^2 := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = _ := by rw [← slopeNorm_sq]; ring
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (slopeNorm_nonneg _) (euclidean_nonneg _ _))).mp
    (by simpa only [sq_abs] using hs)

def clear (M : ℝ) (L : Plane) (Y : V) : Prop :=
  M * slopeNorm L ≤ |eval L Y|

/-- Arrangement clearance protects the sign on the whole M-ball, including
constant affine functions (slope norm zero). -/
theorem clear_sign_nonpos {M : ℝ} {L : Plane} {Y x : V}
    (hc : clear M L Y) (hd : euclideanDist x Y ≤ M) (hY : eval L Y ≤ 0) :
    eval L x ≤ 0 := by
  have hh := line_lipschitz L x Y
  have hbound := mul_le_mul_of_nonneg_left hd (slopeNorm_nonneg L)
  rw [clear, abs_of_nonpos hY] at hc
  linarith [(abs_le.mp hh).2]

theorem clear_sign_nonneg {M : ℝ} {L : Plane} {Y x : V}
    (hc : clear M L Y) (hd : euclideanDist x Y ≤ M) (hY : 0 ≤ eval L Y) :
    0 ≤ eval L x := by
  have hh := line_lipschitz L x Y
  have hbound := mul_le_mul_of_nonneg_left hd (slopeNorm_nonneg L)
  rw [clear, abs_of_nonneg hY] at hc
  linarith [(abs_le.mp hh).1]

/-- Opposite half-plane signs and arrangement clearance imply a full Euclidean
center separation of at least twice the clearance. -/
theorem opposite_line_gap {M : ℝ} {L : Plane} {Y Z : V}
    (hL : 0 < slopeNorm L) (hY : eval L Y ≤ 0) (hZ : 0 ≤ eval L Z)
    (hcY : clear M L Y) (hcZ : clear M L Z) :
    2*M ≤ euclideanDist Y Z := by
  have hh := line_lipschitz L Y Z
  rw [clear,abs_of_nonpos hY] at hcY
  rw [clear,abs_of_nonneg hZ] at hcZ
  by_contra! h
  have hprod := mul_lt_mul_of_pos_left h hL
  linarith [(abs_le.mp hh).1]

theorem euclidean_symm (x y : V) : euclideanDist x y = euclideanDist y x := by
  rw [euclideanDist_eq_PiL2,euclideanDist_eq_PiL2,dist_comm]

theorem euclidean_triangle (x y z : V) :
    euclideanDist x z ≤ euclideanDist x y+euclideanDist y z := by
  simp only [euclideanDist_eq_PiL2]
  exact dist_triangle _ _ _

theorem euclidean_coord (x y : V) (j : Fin 3) : |x j-y j| ≤ euclideanDist x y := by
  have hh := dist_le_pi_dist x y j
  rw [Real.dist_eq] at hh
  exact hh.trans (euclideanDist_sup_comparison _ _).1

theorem root_coordinates (x : V) (hx : x ∈ box rootLo rootHi) :
    |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 0 := by
  have h0 := mem_box.mp hx 0
  have h1 := mem_box.mp hx 1
  have h2 := mem_box.mp hx 2
  change -1 ≤ x 0 ∧ x 0 ≤ 1 at h0
  change -1 ≤ x 1 ∧ x 1 ≤ 1 at h1
  change -1 ≤ x 2 ∧ x 2 ≤ 0 at h2
  exact ⟨abs_le.mpr h0,abs_le.mpr h1,h2⟩

theorem root_euclidean_radius (x : V) (hx : x ∈ box rootLo rootHi) :
    euclideanDist x 0 ≤ 2 := by
  obtain ⟨h0,h1,h2,h3⟩ := root_coordinates x hx
  have hs := euclidean_sq x 0
  rw [Fin.sum_univ_three] at hs
  change euclideanDist x 0 ^2 = (x 0-0)^2+(x 1-0)^2+(x 2-0)^2 at hs
  nlinarith [sq_abs (x 0),sq_abs (x 1), abs_nonneg (x 0),abs_nonneg (x 1),
    mul_nonneg (show 0 ≤ x 2+1 by linarith) (show 0 ≤ 1-x 2 by linarith),
    euclidean_nonneg x 0]

theorem template_offset {a : ℝ} (ha : 0 < a) {m Y x : V} (hmz : 0 < m 2)
    (hx : x ∈ box rootLo rootHi) :
    euclideanDist (templateAffine a ha m hmz Y x) Y ≤ 2*a := by
  have hzero : templateAffine a ha m hmz Y 0 = Y := by
    rw [templateAffine_apply]
    have hz : frame (m+e3) 0 = 0 := (frameLinear (m+e3)).map_zero
    rw [hz,smul_zero,add_zero]
  calc
    _ = euclideanDist (templateAffine a ha m hmz Y x) (templateAffine a ha m hmz Y 0) := congrArg _ hzero.symm
    _ = a * euclideanDist x 0 := templateAffine_similarity _ _ _ _ _ _ _
    _ ≤ a*2 := mul_le_mul_of_nonneg_left (root_euclidean_radius x hx) ha.le
    _ = _ := by ring

theorem frame_self_adjoint (v x y : V) : dot3 (frame v x) y = dot3 x (frame v y) := by
  unfold dot3 frame frameCoeff dot3
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem inward_component {m : V} (hm : dot3 m m = 1) (hmz : 0 < m 2) (x : V) :
    dot3 m (frame (m+e3) x) = x 2 := by
  calc
    _ = dot3 (frame (m+e3) e3) (frame (m+e3) x) := congrArg (fun z => dot3 z (frame (m+e3) x)) (frame_e3 hm hmz).symm
    _ = dot3 e3 (frame (m+e3) (frame (m+e3) x)) := frame_self_adjoint _ _ _
    _ = dot3 e3 x := congrArg (dot3 e3) (frame_involutive (inward_frame_nonzero hmz) x)
    _ = x 2 := by change 0*x 0+0*x 1+1*x 2 = x 2; ring

/-- The actual supporting height plane of the spherical template. Inward
m is minus the outward unit normal, so its vertical component is positive. -/
def sphericalPlane (m : V) : Plane :=
  ⟨-(m 0)/(m 2), -(m 1)/(m 2), 3/5-1/(m 2)⟩

theorem sphericalPlane_constant_neg {m : V} (hm : dot3 m m = 1) (hmz : 0 < m 2) :
    (sphericalPlane m).C ≤ -(2/5) := by
  have hmax : m 2 ≤ 1 := by unfold dot3 at hm; nlinarith [sq_nonneg (m 0),sq_nonneg (m 1)]
  have hinv : 1 ≤ 1/(m 2) := (le_div_iff₀ hmz).mpr (by linarith)
  change 3/5-1/(m 2) ≤ -(2/5)
  linarith

theorem spherePlane_e3 : ∀ x : V, eval (sphericalPlane e3) x = -(2/5) := by
  intro x
  change -(0:ℝ)/1*x 0 + -(0:ℝ)/1*x 1 + (3/5-1/1) = -(2/5)
  ring

/-- Inward normal depth of a template prism is nonpositive. This is the
exact support-plane half-space condition, not a perturbation estimate. -/
theorem template_below_own_plane {a : ℝ} (ha : 0 < a) {m Y x : V}
    (hm : dot3 m m = 1) (hmz : 0 < m 2) (hx : x 2 ≤ 0)
    (hY : Y 2 = eval (sphericalPlane m) Y) :
    let X := templateAffine a ha m hmz Y x
    X 2 ≤ eval (sphericalPlane m) X := by
  have hdot := inward_component hm hmz x
  have hmul := mul_nonpos_of_nonneg_of_nonpos ha.le hx
  have he : m 2 * ((templateAffine a ha m hmz Y x) 2 -
      eval (sphericalPlane m) (templateAffine a ha m hmz Y x)) = a*x 2 := by
    rw [templateAffine_apply]
    unfold eval sphericalPlane at hY ⊢
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
    unfold dot3 at hdot
    field_simp [hmz.ne'] at hY ⊢
    nlinarith [congrArg (fun z : ℝ => a*z) hdot]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (he.trans_le hmul) hmz)

theorem template_horizontal_below {a : ℝ} (ha : 0 < a) (Y x : V)
    (hY : Y 2 = 0) (hx : x 2 ≤ 0) :
    templateAffine a ha e3 (by norm_num [e3]) Y x 2 ≤ 0 := by
  have h := inward_component (m := e3) (by norm_num [dot3,e3]) (by norm_num [e3]) x
  change 0 * frame (e3+e3) x 0 + 0 * frame (e3+e3) x 1 +
    1 * frame (e3+e3) x 2 = x 2 at h
  change Y 2 + a*frame (e3+e3) x 2 ≤ 0
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hx]

/-- Center margin for fixed root square and root bottom. The upper height
bound is supplied separately by the protected facet. -/
theorem template_root_containment {a M : ℝ} (ha : 0 < a) {m Y x : V}
    (hmz : 0 < m 2) (hsmall : 2*a ≤ M) (hbottom : -2/5 ≤ Y 2)
    (hscale : 2*a ≤ 3/5)
    (hY0 : -1+M ≤ Y 0 ∧ Y 0 ≤ 1-M)
    (hY1 : -1+M ≤ Y 1 ∧ Y 1 ≤ 1-M)
    (hx : x ∈ box rootLo rootHi)
    (hupper : templateAffine a ha m hmz Y x 2 ≤ 0) :
    templateAffine a ha m hmz Y x ∈ box rootLo rootHi := by
  let X := templateAffine a ha m hmz Y x
  have hdist := template_offset ha (Y := Y) hmz hx
  have h0 := abs_le.mp ((euclidean_coord X Y 0).trans hdist)
  have h1 := abs_le.mp ((euclidean_coord X Y 1).trans hdist)
  have h2 := abs_le.mp ((euclidean_coord X Y 2).trans hdist)
  apply mem_box.mpr
  intro j
  fin_cases j
  · change -1 ≤ X 0 ∧ X 0 ≤ 1
    constructor <;> linarith [h0.1,h0.2,hY0.1,hY0.2]
  · change -1 ≤ X 1 ∧ X 1 ≤ 1
    constructor <;> linarith [h1.1,h1.2,hY1.1,hY1.2]
  · change -1 ≤ X 2 ∧ X 2 ≤ 0
    exact ⟨by linarith [h2.1],hupper⟩

/-- Opposite-side arrangement margins imply separation of the actual
prisms, losing at most their two radii 2lambda. -/
theorem cross_prism_gap {a M : ℝ} (ha : 0 < a) {m n Y Z u v : V}
    (hmz : 0 < m 2) (hnz : 0 < n 2)
    (hcenters : 2*M ≤ euclideanDist Y Z)
    (hu : u ∈ box rootLo rootHi) (hv : v ∈ box rootLo rootHi) :
    2*M-4*a ≤ euclideanDist (templateAffine a ha m hmz Y u) (templateAffine a ha n hnz Z v) := by
  let X := templateAffine a ha m hmz Y u
  let W := templateAffine a ha n hnz Z v
  have h1 := template_offset ha (Y := Y) hmz hu
  have h2 := template_offset ha (Y := Z) hnz hv
  have htri := euclidean_triangle Y X Z
  have htri' := euclidean_triangle X W Z
  rw [euclidean_symm Y X] at htri
  linarith

/-- Tangential coordinate of a shared-frame difference. Distinct lattice
sites with mesh 2(1+gamma)*a have at least one such coordinate gap. -/
theorem same_prism_gap {a γ : ℝ} (ha : 0 < a) {m Y Z u v : V}
    (hmz : 0 < m 2) {j : Fin 3} (hj : j = 0 ∨ j = 1)
    (hgrid : 2*(1+γ)*a ≤ |frame (m+e3) Y j-frame (m+e3) Z j|)
    (hu : u ∈ box rootLo rootHi) (hv : v ∈ box rootLo rootHi) :
    2*γ*a ≤ euclideanDist (templateAffine a ha m hmz Y u) (templateAffine a ha m hmz Z v) := by
  let X := templateAffine a ha m hmz Y u
  let W := templateAffine a ha m hmz Z v
  have huj : |u j| ≤ 1 := by
    rcases hj with rfl|rfl
    · exact (root_coordinates u hu).1
    · exact (root_coordinates u hu).2.1
  have hvj : |v j| ≤ 1 := by
    rcases hj with rfl|rfl
    · exact (root_coordinates v hv).1
    · exact (root_coordinates v hv).2.1
  have hX : frame (m+e3) X = frame (m+e3) Y + a • u := by
    change frame (m+e3) (Y+a • frame (m+e3) u) = _
    rw [show frame (m+e3) (Y+a • frame (m+e3) u) =
      frame (m+e3) Y + frame (m+e3) (a • frame (m+e3) u) from
        (frameLinear (m+e3)).map_add _ _]
    rw [show frame (m+e3) (a • frame (m+e3) u) = a • frame (m+e3) (frame (m+e3) u) from
        (frameLinear (m+e3)).map_smul _ _,
      frame_involutive (inward_frame_nonzero hmz)]
  have hW : frame (m+e3) W = frame (m+e3) Z + a • v := by
    change frame (m+e3) (Z+a • frame (m+e3) v) = _
    rw [show frame (m+e3) (Z+a • frame (m+e3) v) =
      frame (m+e3) Z + frame (m+e3) (a • frame (m+e3) v) from
        (frameLinear (m+e3)).map_add _ _]
    rw [show frame (m+e3) (a • frame (m+e3) v) = a • frame (m+e3) (frame (m+e3) v) from
        (frameLinear (m+e3)).map_smul _ _,
      frame_involutive (inward_frame_nonzero hmz)]
  have hdist := euclidean_coord (frame (m+e3) X) (frame (m+e3) W) j
  rw [frame_preserves_euclideanDist (inward_frame_nonzero hmz),hX,hW] at hdist
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hdist
  have h1 := abs_sub (u j) (v j)
  have h2 : |a*(u j-v j)| ≤ 2*a := by
    rw [abs_mul,abs_of_pos ha]
    have h12 : |u j-v j| ≤ 2 := h1.trans (by linarith)
    calc
      _ ≤ a*2 := mul_le_mul_of_nonneg_left h12 ha.le
      _ = _ := by ring
  have h3 : |frame (m+e3) Y j-frame (m+e3) Z j| ≤
      |(frame (m+e3) Y j+a*u j)-(frame (m+e3) Z j+a*v j)| + |a*(u j-v j)| := by
    calc
      _ = |((frame (m+e3) Y j+a*u j)-(frame (m+e3) Z j+a*v j))-a*(u j-v j)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  linarith

theorem grid_mesh_gap {a γ : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) {d : ℤ} (hd : d ≠ 0)
    {r : ℝ} (hr : r = 2*(1+γ)*a*(d:ℝ)) :
    2*(1+γ)*a ≤ |r| := by
  have h : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast Int.one_le_abs hd
  rw [hr,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(1+γ)*a)]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(1+γ)*a by positivity)]

/-- Distinct spherical inward normals give genuine different affine slopes. -/
theorem distinct_normals_distinct_slopes {m n : V}
    (hm : dot3 m m = 1) (hn : dot3 n n = 1) (hmz : 0 < m 2) (hnz : 0 < n 2)
    (hne : m ≠ n) : 0 < slopeNorm (diff (sphericalPlane m) (sphericalPlane n)) := by
  by_contra! h
  have hz : slopeNorm (diff (sphericalPlane m) (sphericalPlane n)) = 0 :=
    le_antisymm h (slopeNorm_nonneg _)
  have hs := slopeNorm_sq (diff (sphericalPlane m) (sphericalPlane n))
  rw [hz] at hs
  change 0^2 = (-(m 0)/(m 2) - -(n 0)/(n 2))^2 + (-(m 1)/(m 2) - -(n 1)/(n 2))^2 at hs
  have h0 : -(m 0)/(m 2) = -(n 0)/(n 2) := by
    have hh : (-(m 0)/(m 2) - -(n 0)/(n 2))^2 = 0 := by
      nlinarith [sq_nonneg (-(m 0)/(m 2) - -(n 0)/(n 2)),sq_nonneg (-(m 1)/(m 2) - -(n 1)/(n 2))]
    linear_combination (sq_eq_zero_iff.mp hh)
  have h1 : -(m 1)/(m 2) = -(n 1)/(n 2) := by
    have hh : (-(m 1)/(m 2) - -(n 1)/(n 2))^2 = 0 := by
      nlinarith [sq_nonneg (-(m 0)/(m 2) - -(n 0)/(n 2)),sq_nonneg (-(m 1)/(m 2) - -(n 1)/(n 2))]
    linear_combination (sq_eq_zero_iff.mp hh)
  let t := m 2 / n 2
  have ht : 0 < t := div_pos hmz hnz
  have he0 : m 0 = t*n 0 := by dsimp [t]; field_simp [hmz.ne',hnz.ne'] at h0 ⊢; linarith
  have he1 : m 1 = t*n 1 := by dsimp [t]; field_simp [hmz.ne',hnz.ne'] at h1 ⊢; linarith
  have he2 : m 2 = t*n 2 := by dsimp [t]; field_simp
  have he : dot3 m m = t^2 * dot3 n n := by
    unfold dot3
    rw [he0,he1,he2]
    ring
  rw [hm,hn,mul_one] at he
  have ht1 : t = 1 := by nlinarith
  apply hne
  funext j
  fin_cases j <;> simpa [ht1] using ‹m _ = t*n _›

theorem horizontal_active_slope {m Y : V}
    (hm : dot3 m m = 1) (hmz : 0 < m 2) (hY : 0 ≤ eval (sphericalPlane m) Y) :
    0 < slopeNorm (sphericalPlane m) := by
  by_contra! h
  have hz : slopeNorm (sphericalPlane m) = 0 := le_antisymm h (slopeNorm_nonneg _)
  have hs := slopeNorm_sq (sphericalPlane m)
  rw [hz] at hs
  have h0 : (sphericalPlane m).A = 0 := by
    have hh : (sphericalPlane m).A^2 = 0 := by nlinarith [sq_nonneg (sphericalPlane m).A,sq_nonneg (sphericalPlane m).B]
    exact sq_eq_zero_iff.mp hh
  have h1 : (sphericalPlane m).B = 0 := by
    have hh : (sphericalPlane m).B^2 = 0 := by nlinarith [sq_nonneg (sphericalPlane m).A,sq_nonneg (sphericalPlane m).B]
    exact sq_eq_zero_iff.mp hh
  rw [eval,h0,h1,zero_mul,zero_mul,zero_add,zero_add] at hY
  linarith [sphericalPlane_constant_neg hm hmz]

/-- A retained center lies on the upper envelope of all sloping planes,
or on the horizontal zero facet when some plane is nonnegative. -/
def OnFacet {I : Type*} (N : I → V) (label : Option I) (Y : V) : Prop :=
  match label with
  | none => Y 2 = 0 ∧ ∃ i, 0 ≤ eval (sphericalPlane (N i)) Y
  | some i => Y 2 = eval (sphericalPlane (N i)) Y ∧ Y 2 ≤ 0 ∧
      ∀ j, eval (sphericalPlane (N j)) Y ≤ Y 2

def normalFor {I : Type*} (N : I → V) (label : Option I) : V :=
  match label with
  | none => e3
  | some i => N i

def InComplement {I : Type*} (N : I → V) (X : V) : Prop :=
  X 2 ≤ 0 ∧ ∃ i, X 2 ≤ eval (sphericalPlane (N i)) X

/-- All arrangement-line tests needed in the proof, with normalized
distance-to-line encoded by |L(Y)| >= M * ||slope(L)||. The zero-slope
case is vacuous, exactly as omitting degenerate lines. -/
def ArrangementClear {I : Type*} (N : I → V) (M : ℝ) (Y : V) : Prop :=
  (∀ i, clear M (sphericalPlane (N i)) Y) ∧
  (∀ i j, clear M (diff (sphericalPlane (N i)) (sphericalPlane (N j))) Y) ∧
  (-1+M ≤ Y 0 ∧ Y 0 ≤ 1-M) ∧ (-1+M ≤ Y 1 ∧ Y 1 ≤ 1-M)

theorem normalFor_pos {I : Type*} (N : I → V) (hN : ∀ i, 0 < N i 2)
    (label : Option I) : 0 < normalFor N label 2 := by
  cases label with
  | none => change 0 < (1:ℝ); norm_num
  | some i => exact hN i

/-- Every point of a retained prism lies below the graph, and inside the
original root box. The active plane's sign and all comparisons with other
planes remain unchanged throughout the prism. -/
theorem retained_prism_contained {I : Type*} (N : I → V)
    (hunit : ∀ i, dot3 (N i) (N i) = 1) (hN : ∀ i, 0 < N i 2)
    (iz : I) (hiz : N iz = e3)
    {a M : ℝ} (ha : 0 < a) (hsmall : 2*a ≤ M) (hscale : 2*a ≤ 3/5)
    (label : Option I) (Y x : V) (hY : OnFacet N label Y)
    (hc : ArrangementClear N M Y) (hx : x ∈ box rootLo rootHi) :
    let X := templateAffine a ha (normalFor N label) (normalFor_pos N hN label) Y x
    X ∈ box rootLo rootHi ∧ InComplement N X := by
  let m := normalFor N label
  let X := templateAffine a ha m (normalFor_pos N hN label) Y x
  have hd : euclideanDist X Y ≤ M := (template_offset ha (Y := Y) (normalFor_pos N hN label) hx).trans hsmall
  have hx2 := (root_coordinates x hx).2.2.2
  have hc0 := hc.2.2.1
  have hc1 := hc.2.2.2
  cases label with
  | none =>
    obtain ⟨hy0,i,hi⟩ := hY
    have hupper : X 2 ≤ 0 := template_horizontal_below ha Y x hy0 hx2
    have hplane : 0 ≤ eval (sphericalPlane (N i)) X := clear_sign_nonneg (hc.1 i) hd hi
    have hbottom : -2/5 ≤ Y 2 := by linarith
    exact ⟨template_root_containment ha (normalFor_pos N hN none) hsmall hbottom hscale hc0 hc1 hx hupper,
      hupper, i, hupper.trans hplane⟩
  | some i =>
    obtain ⟨hYi,hy0,hcomp⟩ := hY
    have hbottom : -2/5 ≤ Y 2 := by
      have hh := hcomp iz
      rw [hiz,spherePlane_e3] at hh
      linarith
    have hp : eval (sphericalPlane (N i)) X ≤ 0 :=
      clear_sign_nonpos (hc.1 i) hd (hYi.symm ▸ hy0)
    have hbelow : X 2 ≤ eval (sphericalPlane (N i)) X :=
      template_below_own_plane ha (hunit i) (hN i) hx2 hYi
    have hupper := hbelow.trans hp
    exact ⟨template_root_containment ha (normalFor_pos N hN (some i)) hsmall hbottom hscale hc0 hc1 hx hupper,
      hupper,i,hbelow⟩

/-- The selected normal remains active over every point of the protected
neighborhood, with all other plane heights bounded above by it. -/
theorem sloping_facet_stays_active {I : Type*} (N : I → V)
    {M : ℝ} {Y X : V} {i : I} (hY : OnFacet N (some i) Y)
    (hc : ArrangementClear N M Y) (hd : euclideanDist X Y ≤ M) :
    eval (sphericalPlane (N i)) X ≤ 0 ∧
      ∀ j, eval (sphericalPlane (N j)) X ≤ eval (sphericalPlane (N i)) X := by
  obtain ⟨he,hz,hcomp⟩ := hY
  refine ⟨clear_sign_nonpos (hc.1 i) hd (he.symm ▸ hz),?_⟩
  intro j
  have hh : eval (diff (sphericalPlane (N j)) (sphericalPlane (N i))) Y ≤ 0 := by
    rw [eval_diff,← he]
    exact sub_nonpos.mpr (hcomp j)
  exact sub_nonpos.mp (by simpa only [eval_diff] using clear_sign_nonpos (hc.2.1 j i) hd hh)

theorem different_facet_centers_gap {I : Type*} (N : I → V)
    (hunit : ∀ i, dot3 (N i) (N i) = 1) (hN : ∀ i, 0 < N i 2)
    (hinj : Function.Injective N)
    {M : ℝ} {Y Z : V} {l k : Option I} (hne : l ≠ k)
    (hY : OnFacet N l Y) (hZ : OnFacet N k Z)
    (hcY : ArrangementClear N M Y) (hcZ : ArrangementClear N M Z) :
    2*M ≤ euclideanDist Y Z := by
  cases l with
  | none =>
    cases k with
    | none => exact (hne rfl).elim
    | some j =>
      obtain ⟨_,i,hi⟩ := hY
      obtain ⟨_,hz,hcomp⟩ := hZ
      rw [euclidean_symm]
      exact opposite_line_gap (horizontal_active_slope (hunit i) (hN i) hi)
        ((hcomp i).trans hz) hi (hcZ.1 i) (hcY.1 i)
  | some i =>
    cases k with
    | none =>
      obtain ⟨_,j,hj⟩ := hZ
      obtain ⟨_,hz,hcomp⟩ := hY
      exact opposite_line_gap (horizontal_active_slope (hunit j) (hN j) hj)
        ((hcomp j).trans hz) hj (hcY.1 j) (hcZ.1 j)
    | some j =>
      obtain ⟨hYi,_,hcompY⟩ := hY
      obtain ⟨hZj,_,hcompZ⟩ := hZ
      have hij : i ≠ j := fun h => hne (congrArg some h)
      have hNij : N j ≠ N i := fun h => hij (hinj h).symm
      have hL := distinct_normals_distinct_slopes (hunit j) (hunit i) (hN j) (hN i) hNij
      apply opposite_line_gap hL _ _ (hcY.2.1 j i) (hcZ.2.1 j i)
      · rw [eval_diff,← hYi]
        exact sub_nonpos.mpr (hcompY j)
      · rw [eval_diff,← hZj]
        exact sub_nonneg.mpr (hcompZ i)

/-- The integer labels on each facet determine the common frame coordinates.
Their difference gives the exact tangential mesh separation. -/
theorem same_facet_grid_gap {a γ : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ)
    {m Y Z u v : V} (hmz : 0 < m 2) (ki kj : Fin 2 → ℤ) (hne : ki ≠ kj)
    (base : Fin 2 → ℝ)
    (hY : ∀ j : Fin 2, frame (m+e3) Y (Fin.castLE (by decide : 2 ≤ 3) j) =
      base j + 2*(1+γ)*a*(ki j : ℝ))
    (hZ : ∀ j : Fin 2, frame (m+e3) Z (Fin.castLE (by decide : 2 ≤ 3) j) =
      base j + 2*(1+γ)*a*(kj j : ℝ))
    (hu : u ∈ box rootLo rootHi) (hv : v ∈ box rootLo rootHi) :
    2*γ*a ≤ euclideanDist (templateAffine a ha m hmz Y u) (templateAffine a ha m hmz Z v) := by
  obtain ⟨j,hj⟩ : ∃ j, ki j ≠ kj j := by
    by_contra! h
    exact hne (funext h)
  let k := Fin.castLE (by decide : 2 ≤ 3) j
  have hk : k = 0 ∨ k = 1 := by fin_cases j <;> decide
  have hdiff : frame (m+e3) Y k-frame (m+e3) Z k =
      2*(1+γ)*a*((ki j-kj j : ℤ):ℝ) := by
    change frame (m+e3) Y (Fin.castLE _ j)-frame (m+e3) Z (Fin.castLE _ j) = _
    rw [hY j,hZ j,Int.cast_sub]
    ring
  exact same_prism_gap ha hmz hk (grid_mesh_gap ha hγ (sub_ne_zero.mpr hj) hdiff) hu hv

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Complete first-level geometric bridge from the actual retained-center
tests and grid indices. No first-level map containment or gap is assumed.
The arithmetic certificate for the nonemptiness and size of the retained
family is independent. -/
theorem retained_effective_domain {I J : Type*} [Fintype J] [Nonempty J]
    (N : I → V) (hunit : ∀ i, dot3 (N i) (N i) = 1)
    (hN : ∀ i, 0 < N i 2) (hinj : Function.Injective N)
    (iz : I) (hiz : N iz = e3)
    (labels : J → Option I) (Y : J → V) (K : J → Fin 2 → ℤ)
    (base : Option I → Fin 2 → ℝ)
    (hY : ∀ j, OnFacet N (labels j) (Y j))
    (hc : ∀ j, ArrangementClear N (100*(2:ℝ)^12*(2:ℝ)^(-256:ℤ)) (Y j))
    (hgrid : ∀ j (k : Fin 2), frame (normalFor N (labels j)+e3) (Y j)
      (Fin.castLE (by decide : 2 ≤ 3) k) =
        base (labels j) k + 2*(1+(2:ℝ)^(-20:ℤ))*(2:ℝ)^(-256:ℤ)*(K j k : ℝ))
    (hindex : ∀ i j, i ≠ j → labels i = labels j → K i ≠ K j) :
    let S := fun j => templateAffine ((2:ℝ)^(-256:ℤ)) (by positivity)
      (normalFor N (labels j)) (normalFor_pos N hN (labels j)) (Y j)
    let F := HardyIFS.attractor (fun j => S j) (box rootLo rootHi)
    let C := periodic (2^20) F
    IsCompact F ∧ F.Nonempty ∧ IsClosed C ∧ C.Nonempty ∧ IsOpen Cᶜ ∧
      IsPathConnected Cᶜ ∧ (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, PolyJoined Cᶜ x y) := by
  let a : ℝ := (2:ℝ)^(-256:ℤ)
  let γ : ℝ := (2:ℝ)^(-20:ℤ)
  let M : ℝ := 100*(2:ℝ)^12*a
  have ha : 0 < a := by dsimp [a]; positivity
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hsmall : 2*a ≤ M := by dsimp [a,M]; norm_num
  have hscale : 2*a ≤ 3/5 := by dsimp [a]; norm_num
  have hgapEq : (2:ℝ)^(-275:ℤ) = 2*γ*a := by
    dsimp [a,γ]
    calc
      _ = (2:ℝ)^((1:ℤ)+(-20)+(-256)) := by congr 1
      _ = (2:ℝ)^(1:ℤ)*(2:ℝ)^(-20:ℤ)*(2:ℝ)^(-256:ℤ) := by
        rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      _ = _ := by rw [zpow_one]
  apply effective_template_domain (fun j => normalFor N (labels j)) Y (fun j => normalFor_pos N hN (labels j)) ?_ ?_
  · intro j x hx
    exact (retained_prism_contained N hunit hN iz hiz ha hsmall hscale (labels j) (Y j) x (hY j) (hc j) hx).1
  · intro i j hij u hu v hv
    by_cases h : labels i = labels j
    · have hnorm : normalFor N (labels i) = normalFor N (labels j) := congrArg (normalFor N) h
      have hgY : ∀ k : Fin 2, frame (normalFor N (labels i)+e3) (Y i) (Fin.castLE (by decide : 2 ≤ 3) k) =
          base (labels i) k + 2*(1+γ)*a*(K i k : ℝ) := hgrid i
      have hgZ : ∀ k : Fin 2, frame (normalFor N (labels i)+e3) (Y j) (Fin.castLE (by decide : 2 ≤ 3) k) =
          base (labels i) k + 2*(1+γ)*a*(K j k : ℝ) := by
        intro k
        rw [hnorm,h]
        exact hgrid j k
      have hh := same_facet_grid_gap ha hγ (normalFor_pos N hN (labels i))
        (K i) (K j) (hindex i j hij h) (base (labels i)) hgY hgZ hu hv
      rw [← hgapEq] at hh
      simpa only [h] using hh
    · have hcenters := different_facet_centers_gap N hunit hN hinj h (hY i) (hY j) (hc i) (hc j)
      have hh := cross_prism_gap ha (normalFor_pos N hN (labels i)) (normalFor_pos N hN (labels j))
        hcenters hu hv
      have hgap : (2:ℝ)^(-275:ℤ) ≤ 2*M-4*a := by
        rw [hgapEq]
        have hg1 : γ ≤ 1 := by dsimp [γ]; norm_num
        have hM : 3*a ≤ M := by
          change 3*a ≤ 100*(2:ℝ)^12*a
          exact mul_le_mul_of_nonneg_right (by norm_num) ha.le
        nlinarith [mul_nonneg (sub_nonneg.mpr hg1) ha.le]
      exact hgap.trans hh

/-- The actual facet-grid construction uses horizontal integer tangent
coordinates, mapped into the supporting plane by the common rational frame. -/
def mesh : ℝ := 2*(1+(2:ℝ)^(-20:ℤ))*(2:ℝ)^(-256:ℤ)
def clearance : ℝ := 100*(2:ℝ)^12*(2:ℝ)^(-256:ℤ)
def sphereCenter : V := ![0,0,(3:ℝ)/5]

def facetOrigin {I : Type*} (N : I → V) (l : Option I) : V :=
  match l with
  | none => 0
  | some i => sphereCenter - N i

def tangentVector (k : Fin 2 → ℤ) : V := ![(k 0:ℝ),(k 1:ℝ),0]

def latticeSite {I : Type*} (N : I → V) (l : Option I) (k : Fin 2 → ℤ) : V :=
  facetOrigin N l + mesh • frame (normalFor N l+e3) (tangentVector k)

theorem latticeSite_grid {I : Type*} (N : I → V) (hN : ∀ i, 0 < N i 2)
    (l : Option I) (k : Fin 2 → ℤ) (j : Fin 2) :
    frame (normalFor N l+e3) (latticeSite N l k) (Fin.castLE (by decide : 2 ≤ 3) j) =
      frame (normalFor N l+e3) (facetOrigin N l) (Fin.castLE (by decide : 2 ≤ 3) j) +
        mesh*(k j : ℝ) := by
  let v := normalFor N l+e3
  have hv := inward_frame_nonzero (normalFor_pos N hN l)
  have he : frame v (latticeSite N l k) = frame v (facetOrigin N l) + mesh • tangentVector k := by
    change frame v (facetOrigin N l + mesh • frame v (tangentVector k)) = _
    rw [show frame v (facetOrigin N l + mesh • frame v (tangentVector k)) =
      frame v (facetOrigin N l) + frame v (mesh • frame v (tangentVector k)) from
        (frameLinear v).map_add _ _]
    rw [show frame v (mesh • frame v (tangentVector k)) =
      mesh • frame v (frame v (tangentVector k)) from (frameLinear v).map_smul _ _,
      frame_involutive hv]
  change frame v (latticeSite N l k) _ = _
  rw [he]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases j <;> rfl

/-- Literal retained-site test: on its labelled facet, sufficiently far from
all nondegenerate arrangement lines, within 4 eta of the tangent point on
a sloping facet. -/
def retained {I : Type*} (N : I → V) (l : Option I) (k : Fin 2 → ℤ) : Prop :=
  OnFacet N l (latticeSite N l k) ∧ ArrangementClear N clearance (latticeSite N l k) ∧
  match l with
  | none => True
  | some _ => euclideanDist (latticeSite N l k) (facetOrigin N l) ≤ 4*(2:ℝ)^(-22:ℤ)

abbrev RetainedSites {I : Type*} (N : I → V) :=
  {z : Option I × (Fin 2 → ℤ) // retained N z.1 z.2}

theorem retained_center_root {I : Type*} (N : I → V) (iz : I) (hiz : N iz = e3)
    {l : Option I} {k : Fin 2 → ℤ} (h : retained N l k) :
    latticeSite N l k ∈ box rootLo rootHi := by
  let Y := latticeSite N l k
  have hc : ArrangementClear N clearance Y := h.2.1
  have hM : 0 ≤ clearance := by unfold clearance; positivity
  have hY0 := hc.2.2.1
  have hY1 := hc.2.2.2
  have hY : OnFacet N l Y := h.1
  have hY2 : -1 ≤ Y 2 ∧ Y 2 ≤ 0 := by
    cases l with
    | none => obtain ⟨hh,_⟩ := hY; constructor <;> linarith
    | some i =>
      obtain ⟨_,hy,hh⟩ := hY
      have hh' := hh iz
      rw [hiz,spherePlane_e3] at hh'
      exact ⟨by linarith, hy⟩
  apply mem_box.mpr
  intro j
  fin_cases j
  · change -1 ≤ Y 0 ∧ Y 0 ≤ 1
    constructor <;> linarith [hY0.1,hY0.2]
  · change -1 ≤ Y 1 ∧ Y 1 ≤ 1
    constructor <;> linarith [hY1.1,hY1.2]
  · exact hY2

theorem facetOrigin_sup_bound {I : Type*} (N : I → V) (hunit : ∀ i, dot3 (N i) (N i)=1)
    (l : Option I) : dist (facetOrigin N l) 0 ≤ 2 := by
  cases l with
  | none => change dist (0:V) 0 ≤ 2; simp
  | some i =>
    have hu := hunit i
    unfold dot3 at hu
    apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro j
    rw [Real.dist_eq]
    change |(sphereCenter j - N i j)-0| ≤ 2
    rw [sub_zero,abs_le]
    fin_cases j
    · change -2 ≤ 0-N i 0 ∧ 0-N i 0 ≤ 2
      constructor <;> nlinarith [sq_nonneg (N i 0),sq_nonneg (N i 1),sq_nonneg (N i 2)]
    · change -2 ≤ 0-N i 1 ∧ 0-N i 1 ≤ 2
      constructor <;> nlinarith [sq_nonneg (N i 0),sq_nonneg (N i 1),sq_nonneg (N i 2)]
    · change -2 ≤ 3/5-N i 2 ∧ 3/5-N i 2 ≤ 2
      constructor <;> nlinarith [sq_nonneg (N i 0),sq_nonneg (N i 1),sq_nonneg (N i 2)]

/-- Direct finite index bound for retained candidates; no enumeration or
cardinality assumption is used. -/
theorem retained_index_bound {I : Type*} (N : I → V) (hunit : ∀ i, dot3 (N i) (N i)=1)
    (hN : ∀ i, 0 < N i 2) (iz : I) (hiz : N iz = e3)
    {l : Option I} {k : Fin 2 → ℤ} (h : retained N l k) (j : Fin 2) :
    |(k j : ℝ)| ≤ 6/mesh := by
  let Y := latticeSite N l k
  let O := facetOrigin N l
  let v := normalFor N l+e3
  have hm : 0 < mesh := by unfold mesh; positivity
  have hnormY := root_euclidean_radius Y (retained_center_root N iz hiz h)
  have hnormO : euclideanDist O 0 ≤ 4 := (euclideanDist_sup_comparison _ _).2.trans (by
    linarith [facetOrigin_sup_bound N hunit l])
  have hdist : euclideanDist Y O ≤ 6 := by
    have hh := euclidean_triangle Y 0 O
    rw [euclidean_symm 0 O] at hh
    linarith
  have hcoord := euclidean_coord (frame v Y) (frame v O) (Fin.castLE (by decide : 2 ≤ 3) j)
  rw [frame_preserves_euclideanDist (inward_frame_nonzero (normalFor_pos N hN l))] at hcoord
  have hgrid : frame v Y (Fin.castLE (by decide : 2 ≤ 3) j) =
      frame v O (Fin.castLE (by decide : 2 ≤ 3) j) + mesh * (k j : ℝ) :=
    latticeSite_grid N hN l k j
  rw [hgrid,add_sub_cancel_left,abs_mul,abs_of_pos hm] at hcoord
  exact (le_div_iff₀ hm).mpr (by simpa [mul_comm] using hcoord.trans hdist)

theorem retained_sites_finite {I : Type*} [Finite I] (N : I → V)
    (hunit : ∀ i, dot3 (N i) (N i)=1) (hN : ∀ i, 0 < N i 2)
    (iz : I) (hiz : N iz = e3) : Finite (RetainedSites N) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (6/mesh)
  let A : Set ℤ := Icc (-(B:ℤ)) (B:ℤ)
  have hA : A.Finite := Set.finite_Icc _ _
  have hf : (Set.univ : Set (Option I)).Finite := Set.finite_univ
  have hk : (Set.univ.pi (fun _ : Fin 2 => A)).Finite := Set.Finite.pi (fun _ => hA)
  have hs : {z : Option I × (Fin 2 → ℤ) | retained N z.1 z.2}.Finite := by
    apply (hf.prod hk).subset
    intro z hz
    refine ⟨mem_univ _,Set.mem_pi.mpr ?_⟩
    intro j _
    have hb := (retained_index_bound N hunit hN iz hiz hz j).trans hB.le
    have hbi : |z.2 j| ≤ (B:ℤ) := by exact_mod_cast hb
    exact abs_le.mp hbi
  exact hs

/-- The actual retained-site family is finite by the bounded lattice test.
Once nonemptiness is established by the branching certificate, there are
no further topological or first-level placement hypotheses. -/
theorem actual_retained_domain {I : Type*} [Finite I] (N : I → V)
    (hunit : ∀ i, dot3 (N i) (N i) = 1) (hN : ∀ i, 0 < N i 2)
    (hinj : Function.Injective N) (iz : I) (hiz : N iz = e3)
    [Nonempty (RetainedSites N)] :
    let S := fun j : RetainedSites N => templateAffine ((2:ℝ)^(-256:ℤ)) (by positivity)
      (normalFor N j.val.1) (normalFor_pos N hN j.val.1) (latticeSite N j.val.1 j.val.2)
    let F := HardyIFS.attractor (fun j => S j) (box rootLo rootHi)
    let C := periodic (2^20) F
    IsCompact F ∧ F.Nonempty ∧ IsClosed C ∧ C.Nonempty ∧ IsOpen Cᶜ ∧
      IsPathConnected Cᶜ ∧ (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, PolyJoined Cᶜ x y) := by
  let _ : Finite (RetainedSites N) := retained_sites_finite N hunit hN iz hiz
  let _ : Fintype (RetainedSites N) := Fintype.ofFinite _
  exact retained_effective_domain N hunit hN hinj iz hiz
    (fun j : RetainedSites N => j.val.1)
    (fun j => latticeSite N j.val.1 j.val.2) (fun j => j.val.2)
    (fun l k => frame (normalFor N l+e3) (facetOrigin N l) (Fin.castLE (by decide : 2 ≤ 3) k))
    (fun j => j.property.1) (fun j => j.property.2.1)
    (fun j k => latticeSite_grid N hN j.val.1 j.val.2 k)
    (fun i j hne hl hk => hne (Subtype.ext (Prod.ext hl hk)))

/-- The actual finite dyadic stereographic grid of the downward cap. -/
def gridSpacing : ℝ := (2:ℝ)^(-26:ℤ)
abbrev NormalIndices := {ij : ℤ × ℤ //
  ((ij.1:ℝ)*gridSpacing)^2 + ((ij.2:ℝ)*gridSpacing)^2 ≤ 1/4}

def normalIndexZero : NormalIndices := ⟨(0,0),by norm_num⟩

def inwardNormal (i : NormalIndices) : V :=
  let x := (i.val.1:ℝ)*gridSpacing
  let y := (i.val.2:ℝ)*gridSpacing
  ![-HardySphereNormals.nx x y, -HardySphereNormals.ny x y, -HardySphereNormals.nz x y]

theorem normalIndices_finite : Finite NormalIndices := by
  let A : Set ℤ := Icc (-(2^25:ℤ)) (2^25:ℤ)
  have hA : A.Finite := Set.finite_Icc _ _
  have hs : {ij : ℤ × ℤ | ((ij.1:ℝ)*gridSpacing)^2+((ij.2:ℝ)*gridSpacing)^2 ≤ 1/4}.Finite := by
    apply (hA.prod hA).subset
    intro ij hij
    obtain ⟨h0,h1⟩ := HardySphereNormals.grid_index_bound ij.1 ij.2 hij
    exact ⟨abs_le.mp h0,abs_le.mp h1⟩
  exact hs

theorem inwardNormal_unit (i : NormalIndices) : dot3 (inwardNormal i) (inwardNormal i) = 1 := by
  let x := (i.val.1:ℝ)*gridSpacing
  let y := (i.val.2:ℝ)*gridSpacing
  change (-HardySphereNormals.nx x y)*(-HardySphereNormals.nx x y)+
    (-HardySphereNormals.ny x y)*(-HardySphereNormals.ny x y)+
    (-HardySphereNormals.nz x y)*(-HardySphereNormals.nz x y) = 1
  nlinarith [HardySphereNormals.unit_coords x y]

theorem inwardNormal_pos (i : NormalIndices) : 0 < inwardNormal i 2 := by
  have hh := HardySphereNormals.normal_downward _ _ i.property
  change 0 < -HardySphereNormals.nz ((i.val.1:ℝ)*gridSpacing) ((i.val.2:ℝ)*gridSpacing)
  linarith

theorem inwardNormal_zero : inwardNormal normalIndexZero = e3 := by
  funext j
  fin_cases j <;> norm_num [inwardNormal,normalIndexZero,e3,HardySphereNormals.nx,HardySphereNormals.ny,
    HardySphereNormals.nz,HardySphereNormals.denom]

/-- Exact inverse stereographic coordinates make the inward-normal labels
injective (and rule out coincident arrangement facet slopes). -/
theorem sphere_inverse_coord (x y : ℝ) :
    HardySphereNormals.nx x y/(1-HardySphereNormals.nz x y)=x ∧
    HardySphereNormals.ny x y/(1-HardySphereNormals.nz x y)=y := by
  have hd := HardySphereNormals.denom_pos x y
  have he : 1-HardySphereNormals.nz x y = 2/HardySphereNormals.denom x y := by
    unfold HardySphereNormals.nz
    field_simp [hd.ne']
    unfold HardySphereNormals.denom
    ring
  rw [he]
  constructor
  · rw [HardySphereNormals.nx]; field_simp [hd.ne']
  · rw [HardySphereNormals.ny]; field_simp [hd.ne']

theorem inwardNormal_injective : Function.Injective inwardNormal := by
  intro i j h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  let x := (i.val.1:ℝ)*gridSpacing
  let y := (i.val.2:ℝ)*gridSpacing
  let X := (j.val.1:ℝ)*gridSpacing
  let Y := (j.val.2:ℝ)*gridSpacing
  change -HardySphereNormals.nx x y = -HardySphereNormals.nx X Y at h0
  change -HardySphereNormals.ny x y = -HardySphereNormals.ny X Y at h1
  change -HardySphereNormals.nz x y = -HardySphereNormals.nz X Y at h2
  have hnx : HardySphereNormals.nx x y = HardySphereNormals.nx X Y := neg_injective h0
  have hny : HardySphereNormals.ny x y = HardySphereNormals.ny X Y := neg_injective h1
  have hnz : HardySphereNormals.nz x y = HardySphereNormals.nz X Y := neg_injective h2
  have hi := sphere_inverse_coord x y
  rw [hnx,hny,hnz] at hi
  have hj := sphere_inverse_coord X Y
  have hx : x = X := hi.1.symm.trans hj.1
  have hy : y = Y := hi.2.symm.trans hj.2
  have hs : 0 < gridSpacing := by unfold gridSpacing; positivity
  apply Subtype.ext
  apply Prod.ext
  · change (i.val.1:ℝ)*gridSpacing = (j.val.1:ℝ)*gridSpacing at hx
    exact_mod_cast mul_right_cancel₀ hs.ne' hx
  · change (i.val.2:ℝ)*gridSpacing = (j.val.2:ℝ)*gridSpacing at hy
    exact_mod_cast mul_right_cancel₀ hs.ne' hy

/-- Literal effective template, with exact finite normal and retained-site
types. Only nonemptiness of the retained family remains a prerequisite
for construction of the proper connected domain. -/
theorem literal_retained_domain (hne : Nonempty (RetainedSites inwardNormal)) :
    let S := fun j : RetainedSites inwardNormal => templateAffine ((2:ℝ)^(-256:ℤ)) (by positivity)
      (normalFor inwardNormal j.val.1) (normalFor_pos inwardNormal inwardNormal_pos j.val.1)
      (latticeSite inwardNormal j.val.1 j.val.2)
    let F := HardyIFS.attractor (fun j => S j) (box rootLo rootHi)
    let C := periodic (2^20) F
    IsCompact F ∧ F.Nonempty ∧ IsClosed C ∧ C.Nonempty ∧ IsOpen Cᶜ ∧
      IsPathConnected Cᶜ ∧ (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, PolyJoined Cᶜ x y) := by
  let _ : Finite NormalIndices := normalIndices_finite
  let _ : Nonempty (RetainedSites inwardNormal) := hne
  exact actual_retained_domain inwardNormal inwardNormal_unit inwardNormal_pos inwardNormal_injective
    normalIndexZero inwardNormal_zero

#print axioms normalIndices_finite
#print axioms inwardNormal_unit
#print axioms inwardNormal_pos
#print axioms inwardNormal_zero
#print axioms sphere_inverse_coord
#print axioms inwardNormal_injective
#print axioms literal_retained_domain
#print axioms latticeSite_grid
#print axioms retained_center_root
#print axioms facetOrigin_sup_bound
#print axioms retained_index_bound
#print axioms retained_sites_finite
#print axioms actual_retained_domain
#print axioms same_prism_gap
#print axioms grid_mesh_gap
#print axioms distinct_normals_distinct_slopes
#print axioms horizontal_active_slope
#print axioms normalFor_pos
#print axioms retained_prism_contained
#print axioms sloping_facet_stays_active
#print axioms different_facet_centers_gap
#print axioms same_facet_grid_gap
#print axioms retained_effective_domain
#print axioms line_lipschitz
#print axioms clear_sign_nonpos
#print axioms clear_sign_nonneg
#print axioms opposite_line_gap
#print axioms root_euclidean_radius
#print axioms template_offset
#print axioms frame_self_adjoint
#print axioms inward_component
#print axioms sphericalPlane_constant_neg
#print axioms spherePlane_e3
#print axioms template_below_own_plane
#print axioms template_horizontal_below
#print axioms template_root_containment
#print axioms cross_prism_gap
end
end HardyRetainedPrisms

end AvkhadievHardyProblem8
