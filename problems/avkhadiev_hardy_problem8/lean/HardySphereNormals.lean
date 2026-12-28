module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

namespace HardySphereNormals
noncomputable section

def denom (x y : ℝ) : ℝ := 1+x^2+y^2

def nx (x y : ℝ) : ℝ := 2*x/denom x y
def ny (x y : ℝ) : ℝ := 2*y/denom x y
def nz (x y : ℝ) : ℝ := (x^2+y^2-1)/denom x y

def normal (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![nx x y, ny x y, nz x y]

theorem denom_pos (x y : ℝ) : 0 < denom x y := by unfold denom; positivity

theorem unit_coords (x y : ℝ) : (nx x y)^2+(ny x y)^2+(nz x y)^2=1 := by
  unfold nx ny nz
  field_simp [ne_of_gt (denom_pos x y)]
  unfold denom
  ring

theorem normal_unit (x y : ℝ) : ‖normal x y‖=1 := by
  have h : ‖normal x y‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact unit_coords x y
  nlinarith [norm_nonneg (normal x y)]

theorem normal_downward (x y : ℝ) (h : x^2+y^2≤1/4) : nz x y≤ -(3/5) := by
  unfold nz
  apply (div_le_iff₀ (denom_pos x y)).2
  unfold denom
  linarith

/-- Exact chord identity avoids a differential Lipschitz argument. -/
theorem chord_identity (x y s t : ℝ) :
    (nx x y-nx s t)^2+(ny x y-ny s t)^2+(nz x y-nz s t)^2 =
      4*((x-s)^2+(y-t)^2)/(denom x y*denom s t) := by
  unfold nx ny nz
  field_simp [ne_of_gt (denom_pos x y),ne_of_gt (denom_pos s t)]
  unfold denom
  ring

theorem chord_bound (x y s t : ℝ) :
    (nx x y-nx s t)^2+(ny x y-ny s t)^2+(nz x y-nz s t)^2 ≤
      4*((x-s)^2+(y-t)^2) := by
  rw [chord_identity]
  apply div_le_self (by positivity)
  have h1 : 1 ≤ denom x y := by unfold denom; nlinarith [sq_nonneg x,sq_nonneg y]
  have h2 : 1 ≤ denom s t := by unfold denom; nlinarith [sq_nonneg s,sq_nonneg t]
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem normal_lipschitz_sq (x y s t : ℝ) :
    ‖normal x y-normal s t‖^2≤4*((x-s)^2+(y-t)^2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  exact chord_bound x y s t

/-- Stereographic inverse on the downward cap. -/
theorem inverse_cap (u v w : ℝ) (hu : u^2+v^2+w^2=1) (hw : w≤ -(3/5)) :
    let x := u/(1-w)
    let y := v/(1-w)
    x^2+y^2≤1/4 ∧ nx x y=u ∧ ny x y=v ∧ nz x y=w := by
  dsimp
  have hd : 0<1-w := by linarith
  have hsq : (u/(1-w))^2+(v/(1-w))^2=(1+w)/(1-w) := by
    field_simp [hd.ne']
    nlinarith [hu]
  have hr : denom (u/(1-w)) (v/(1-w)) = 2/(1-w) := by
    unfold denom
    rw [show 1+(u/(1-w))^2+(v/(1-w))^2 = 1+((u/(1-w))^2+(v/(1-w))^2) by ring,hsq]
    field_simp [hd.ne']
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [hsq]
    apply (div_le_iff₀ hd).2
    linarith
  · unfold nx
    rw [hr]
    field_simp [hd.ne']
  · unfold ny
    rw [hr]
    field_simp [hd.ne']
  · unfold nz
    rw [hr,hsq]
    field_simp [hd.ne']
    ring

/-- Truncating a scalar toward zero yields an integer-grid point without increasing
its absolute value. -/
theorem trunc_grid (a h : ℝ) (hh : 0<h) :
    ∃ k : ℤ, |(k:ℝ)*h|≤|a| ∧ |a-(k:ℝ)*h|<h := by
  by_cases ha : 0≤a
  · let k : ℤ := ⌊a/h⌋
    have hk : 0≤k := Int.floor_nonneg.mpr (div_nonneg ha hh.le)
    have hk0 : 0≤(k:ℝ)*h := mul_nonneg (by exact_mod_cast hk) hh.le
    have h1 : (k:ℝ)*h≤a := (le_div_iff₀ hh).mp (Int.floor_le (a/h))
    have h2 : a<((k:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (a/h))
    refine ⟨k,?_,?_⟩
    · simpa [abs_of_nonneg hk0,abs_of_nonneg ha] using h1
    · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith
  · have ha' : 0≤-a := by linarith
    let k : ℤ := ⌊(-a)/h⌋
    have hk : 0≤k := Int.floor_nonneg.mpr (div_nonneg ha' hh.le)
    have hk0 : 0≤(k:ℝ)*h := mul_nonneg (by exact_mod_cast hk) hh.le
    have h1 : (k:ℝ)*h≤-a := (le_div_iff₀ hh).mp (Int.floor_le ((-a)/h))
    have h2 : -a<((k:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one ((-a)/h))
    refine ⟨-k,?_,?_⟩
    · rw [Int.cast_neg,neg_mul,abs_neg,abs_of_nonneg hk0,abs_of_neg (lt_of_not_ge ha)]
      exact h1
    · rw [Int.cast_neg,neg_mul,abs_of_nonpos (by linarith : a- -((k:ℝ)*h)≤0)]
      linarith

/-- Actual downward cap net on the finite dyadic stereographic grid. -/
theorem dyadic_cap_net (u v w : ℝ) (hu : u^2+v^2+w^2=1) (hw : w≤ -(3/5)) :
    ∃ i j : ℤ,
      let x := (i:ℝ)*(2:ℝ)^(-26:ℤ)
      let y := (j:ℝ)*(2:ℝ)^(-26:ℤ)
      x^2+y^2≤1/4 ∧ nz x y≤ -(3/5) ∧
      (nx x y-u)^2+(ny x y-v)^2+(nz x y-w)^2≤((2:ℝ)^(-22:ℤ))^2 := by
  let a := u/(1-w)
  let b := v/(1-w)
  have hcap : a^2+b^2≤1/4 ∧ nx a b=u ∧ ny a b=v ∧ nz a b=w := inverse_cap u v w hu hw
  obtain ⟨i,hi,hia⟩ := trunc_grid a ((2:ℝ)^(-26:ℤ)) (by positivity)
  obtain ⟨j,hj,hjb⟩ := trunc_grid b ((2:ℝ)^(-26:ℤ)) (by positivity)
  let x := (i:ℝ)*(2:ℝ)^(-26:ℤ)
  let y := (j:ℝ)*(2:ℝ)^(-26:ℤ)
  have hix : x^2≤a^2 := by
    rw [← sq_abs x,← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hjy : y^2≤b^2 := by
    rw [← sq_abs y,← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg _) hj 2
  have hxy : x^2+y^2≤1/4 := by linarith [hcap.1]
  refine ⟨i,j,hxy,normal_downward x y hxy,?_⟩
  change (nx x y-u)^2+(ny x y-v)^2+(nz x y-w)^2≤_
  have h1 : (x-a)^2≤((2:ℝ)^(-26:ℤ))^2 := by
    rw [← sq_abs (x-a),abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hia.le 2
  have h2 : (y-b)^2≤((2:ℝ)^(-26:ℤ))^2 := by
    rw [← sq_abs (y-b),abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hjb.le 2
  have hc := chord_bound x y a b
  rw [hcap.2.1,hcap.2.2.1,hcap.2.2.2] at hc
  norm_num at h1 h2 hc ⊢
  linarith

/-- The selected indices are confined to a finite integer square. -/
theorem grid_index_bound (i j : ℤ)
    (h : ((i:ℝ)*(2:ℝ)^(-26:ℤ))^2+((j:ℝ)*(2:ℝ)^(-26:ℤ))^2≤1/4) :
    |i|≤2^25 ∧ |j|≤2^25 := by
  have hi : ((i:ℝ)*(2:ℝ)^(-26:ℤ))^2≤1/4 := by nlinarith [sq_nonneg ((j:ℝ)*(2:ℝ)^(-26:ℤ))]
  have hj : ((j:ℝ)*(2:ℝ)^(-26:ℤ))^2≤1/4 := by nlinarith [sq_nonneg ((i:ℝ)*(2:ℝ)^(-26:ℤ))]
  have ai : |(i:ℝ)|≤(2:ℝ)^25 := by
    norm_num at hi ⊢
    rw [abs_le]
    constructor <;> nlinarith
  have aj : |(j:ℝ)|≤(2:ℝ)^25 := by
    norm_num at hj ⊢
    rw [abs_le]
    constructor <;> nlinarith
  exact ⟨by exact_mod_cast ai,by exact_mod_cast aj⟩

/-- Genuine Euclidean norm formulation of the finite dyadic cap net. -/
theorem euclidean_cap_net (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖=1) (hw : u 2≤ -(3/5)) :
    ∃ i j : ℤ, |i|≤2^25 ∧ |j|≤2^25 ∧
      let x := (i:ℝ)*(2:ℝ)^(-26:ℤ)
      let y := (j:ℝ)*(2:ℝ)^(-26:ℤ)
      x^2+y^2≤1/4 ∧ ‖normal x y-u‖≤(2:ℝ)^(-22:ℤ) := by
  have hu' : (u 0)^2+(u 1)^2+(u 2)^2=1 := by
    have h : ‖u‖^2=1 := by rw [hu]; norm_num
    rwa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at h
  obtain ⟨i,j,hxy,_,hchord⟩ := dyadic_cap_net (u 0) (u 1) (u 2) hu' hw
  obtain ⟨hi,hj⟩ := grid_index_bound i j hxy
  refine ⟨i,j,hi,hj,hxy,?_⟩
  let x := (i:ℝ)*(2:ℝ)^(-26:ℤ)
  let y := (j:ℝ)*(2:ℝ)^(-26:ℤ)
  have hc : ‖normal x y-u‖^2≤((2:ℝ)^(-22:ℤ))^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    exact hchord
  change ‖normal x y-u‖≤_
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hc

/-- At the radius where a tangent plane with angular error at most eta is met,
the radius is bounded by 1+eta², and tangential displacement is at most 2eta. -/
theorem radial_bounds (η d r : ℝ) (hη : 0≤η) (hη' : η≤1/2)
    (hd : 1-η^2/2≤d) (hd' : d≤1) (hr : r*d=1) :
    1≤r ∧ r≤1+η^2 ∧ r^2-1≤(2*η)^2 := by
  have hdpos : 0<d := by nlinarith
  have h1 : 0<r := by
    by_contra! h
    have hmul := mul_nonpos_of_nonpos_of_nonneg h hdpos.le
    linarith
  have hrmin : 1≤r := by nlinarith [mul_le_mul_of_nonneg_left hd' h1.le]
  have hprod : 1≤(1+η^2)*(1-η^2/2) := by
    have hsq : η^2≤1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hsq)]
  have hrmax : r≤1+η^2 := by
    apply (le_of_mul_le_mul_right ?_ hdpos)
    rw [hr]
    exact hprod.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hs : r^2≤(1+η^2)^2 := pow_le_pow_left₀ h1.le hrmax 2
  have hs' : η^2≤1 := by nlinarith
  exact ⟨hrmin,hrmax,by nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hs')]⟩

/-- The selected supporting plane excludes all plane points beyond radius
R+3η in its rim direction. The coordinate error estimates are intentionally
weaker than the Euclidean η estimate, but still sufficient. -/
theorem rim_footprint (e₁ e₂ n₁ n₂ n₃ ρ : ℝ)
    (he : e₁^2+e₂^2=1)
    (h₁ : |n₁-4/5*e₁|≤(2:ℝ)^(-22:ℤ))
    (h₂ : |n₂-4/5*e₂|≤(2:ℝ)^(-22:ℤ))
    (h₃ : |n₃+3/5|≤(2:ℝ)^(-22:ℤ))
    (hρ : 4/5+3*(2:ℝ)^(-22:ℤ)≤ρ) :
    1<n₁*(ρ*e₁)+n₂*(ρ*e₂)+n₃*(-3/5) := by
  let η : ℝ := (2:ℝ)^(-22:ℤ)
  have he₁ : |e₁|≤1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg e₂]
  have he₂ : |e₂|≤1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg e₁]
  have h1 : |(n₁-4/5*e₁)*e₁|≤η := by
    rw [abs_mul]
    exact (mul_le_mul h₁ he₁ (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h2 : |(n₂-4/5*e₂)*e₂|≤η := by
    rw [abs_mul]
    exact (mul_le_mul h₂ he₂ (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hproj : 4/5-2*η≤n₁*e₁+n₂*e₂ := by
    have hh1 := (abs_le.mp h1).1
    have hh2 := (abs_le.mp h2).1
    nlinarith
  have hh3 := (abs_le.mp h₃).2
  have hprojpos : 0≤n₁*e₁+n₂*e₂ := by
    have : 0≤4/5-2*η := by norm_num [η]
    linarith
  have hp := mul_le_mul_of_nonneg_right hρ hprojpos
  have hp' := mul_le_mul_of_nonneg_left hproj (show 0≤4/5+3*η by positivity)
  have hnum : 1<(4/5+3*η)*(4/5-2*η)+9/25-3/5*η := by norm_num [η]
  change 4/5+3*η≤ρ at hρ
  change _ ≤ η at hh3
  nlinarith

/-- At the hit of a supporting plane, the displacement from its point of
tangency has squared Euclidean norm r²−1. -/
theorem tangent_displacement (u n : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (hu : ‖u‖=1) (hn : ‖n‖=1)
    (hit : r*(∑ i, u i*n i)=1) :
    ‖r • u-n‖^2=r^2-1 := by
  have hu' : (u 0)^2+(u 1)^2+(u 2)^2=1 := by
    have h : ‖u‖^2=1 := by rw [hu]; norm_num
    rwa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at h
  have hn' : (n 0)^2+(n 1)^2+(n 2)^2=1 := by
    have h : ‖n‖^2=1 := by rw [hn]; norm_num
    rwa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at h
  rw [Fin.sum_univ_three] at hit
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (r*u 0-n 0)^2+(r*u 1-n 1)^2+(r*u 2-n 2)^2=_
  have hmul := congrArg (fun z : ℝ => r^2*z) hu'
  dsimp at hmul
  nlinarith

/-- Euclidean point of height z on the vertical axis. -/
def axis (z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0,0,z]

/-- Every point outside the sphere and below the rim plane has the required
Euclidean distance from the axis above its center. -/
theorem vertical_distance (X : EuclideanSpace ℝ (Fin 3)) (z : ℝ)
    (hz : 3/5≤z) (hX : X 2≤0) (hout : 1≤‖X-axis (3/5)‖) :
    Real.sqrt ((4/5)^2+z^2)≤‖X-axis z‖ := by
  have hsq : 1≤‖X-axis (3/5)‖^2 := by nlinarith
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at hsq
  change 1≤(X 0-0)^2+(X 1-0)^2+(X 2-3/5)^2 at hsq
  have hsq' : (4/5)^2+z^2≤‖X-axis z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (4/5)^2+z^2≤(X 0-0)^2+(X 1-0)^2+(X 2-z)^2
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (neg_nonneg.mpr hX)]
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hsq'⟩

/-- At the shortcut chord, the length is bounded by 1.9a for a good normal. -/
theorem good_chord_length (n : EuclideanSpace ℝ (Fin 3)) (a : ℝ)
    (hn : ‖n‖=1) (hq : -(4/5)≤n 2) (ha : 0≤a) :
    ‖axis a-a • n‖≤(19/10)*a := by
  have hn' : (n 0)^2+(n 1)^2+(n 2)^2=1 := by
    have h : ‖n‖^2=1 := by rw [hn]; norm_num
    rwa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at h
  have hsq : ‖axis a-a • n‖^2≤((19/10)*a)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (0-a*n 0)^2+(0-a*n 1)^2+(a-a*n 2)^2≤_
    have hmul := congrArg (fun z : ℝ => a^2*z) hn'
    dsimp at hmul
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hq)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- A convex chord between two radius-a points has distance at most a from the
center, so its clearance from any point outside the unit sphere is at least 1-a. -/
theorem chord_clearance (O X n m : EuclideanSpace ℝ (Fin 3))
    (a t : ℝ) (ha : 0≤a) (ht : 0≤t) (ht' : t≤1)
    (hn : ‖n‖=1) (hm : ‖m‖=1) (hX : 1≤‖X-O‖) :
    1-a≤‖X-(O+((1-t)*a) • n+(t*a) • m)‖ := by
  let Y := O+((1-t)*a) • n+(t*a) • m
  have hY : ‖Y-O‖≤a := by
    have heq : Y-O=((1-t)*a) • n+(t*a) • m := by dsimp [Y]; abel
    rw [heq]
    calc
      _ ≤ ‖((1-t)*a) • n‖+‖(t*a) • m‖ := norm_add_le _ _
      _ = a := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht') ha),abs_of_nonneg (mul_nonneg ht ha),
          hn,hm]
        ring
  have htri : ‖X-O‖≤‖X-Y‖+‖Y-O‖ := by
    rw [show X-O=(X-Y)+(Y-O) by abel]
    exact norm_add_le _ _
  change 1-a≤‖X-Y‖
  linarith

#print axioms vertical_distance
#print axioms good_chord_length
#print axioms chord_clearance
#print axioms rim_footprint
#print axioms tangent_displacement
#print axioms grid_index_bound
#print axioms euclidean_cap_net
#print axioms radial_bounds
#print axioms normal_unit
#print axioms normal_downward
#print axioms chord_identity
#print axioms normal_lipschitz_sq
#print axioms inverse_cap
#print axioms trunc_grid
#print axioms dyadic_cap_net

end
end HardySphereNormals

end AvkhadievHardyProblem8
