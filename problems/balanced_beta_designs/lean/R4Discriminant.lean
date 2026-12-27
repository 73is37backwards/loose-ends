module
public import Mathlib.Tactic

@[expose] public section

namespace BalancedBeta

/-- The monic cubic required by the balanced-design parameter case `R = 4`. -/
def r4Cubic (k y : ℤ) : ℤ :=
  y^3 + (28-12*k)*y^2 + (36*k^2-156*k+156)*y - 24*(k-3)*(k-2)*(k-1)

/-- The expanded discriminant of the cubic. -/
def r4Discriminant (k : ℤ) : ℤ :=
  192*(27*k^6-432*k^5+2898*k^4-10408*k^3+21087*k^2-22892*k+10476)

/-- The ordinary discriminant of a monic cubic with coefficients `b`, `c`, `d`. -/
def monicCubicDiscriminant (b c d : ℤ) : ℤ := b^2*c^2 - 4*c^3 - 4*b^3*d - 27*d^2 + 18*b*c*d

theorem r4_discriminant_formula (k : ℤ) :
    monicCubicDiscriminant (28-12*k) (36*k^2-156*k+156) (-24*(k-3)*(k-2)*(k-1)) =
      r4Discriminant k := by
  unfold monicCubicDiscriminant r4Discriminant
  ring

/-- The discriminant of a monic cubic split over the integers is a square. -/
theorem monic_cubic_discriminant_split (x y z : ℤ) :
    monicCubicDiscriminant (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z)) =
      ((x-y)*(x-z)*(y-z))^2 := by
  unfold monicCubicDiscriminant
  ring

private theorem not_square_between {D a : ℤ} (ha : 0 ≤ a)
    (hl : a^2 < D) (hu : D < (a+1)^2) (t : ℤ) : D ≠ t^2 := by
  intro h
  let w := |t|
  have hw : 0 ≤ w := abs_nonneg _
  have hs : w^2 = D := by
    rw [h]
    dsimp [w]
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht)]
      ring
  by_cases hwa : w ≤ a
  · have hh : w^2 ≤ a^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwa) (show 0 ≤ a+w by omega)]
    linarith
  · have hh' : a+1 ≤ w := by omega
    have hh : (a+1)^2 ≤ w^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ w+(a+1) by omega)]
    linarith

/-- For `k ≥ 128`, locate the discriminant strictly between consecutive integer squares. -/
private theorem r4_discriminant_large (k : ℤ) (hk : 128 ≤ k) (t : ℤ) :
    r4Discriminant k ≠ t^2 := by
  let z := k - 128
  let T := 72*k^3-576*k^2+1560*k-1397
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hT : T = 72*z^3+27072*z^2+3393048*z+141756043 := by
    dsimp [T,z]
    ring
  have hTpos : 0 ≤ T - 1 := by
    rw [hT]
    have hp : 0 ≤ 72*z^3+27072*z^2+3393048*z := by positivity
    omega
  have hlow : r4Discriminant k - (T-1)^2 =
      96*z^3+41472*z^2+5864736*z+272592540 := by
    dsimp [r4Discriminant,T,z]
    ring
  have hup : T^2-r4Discriminant k =
      48*z^3+12672*z^2+921360*z+10919545 := by
    dsimp [r4Discriminant,T,z]
    ring
  have hlo : (T-1)^2 < r4Discriminant k := by
    have hp : 0 ≤ 96*z^3+41472*z^2+5864736*z := by positivity
    omega
  have hhi : r4Discriminant k < T^2 := by
    have hp : 0 ≤ 48*z^3+12672*z^2+921360*z := by positivity
    omega
  apply not_square_between hTpos hlo _ t
  simpa only [sub_add_cancel] using hhi

/-- The complete arithmetic exclusion for `R = 4`, under the required divisibilities. -/
theorem r4_discriminant_not_square (k : ℤ) (hk : 48 ≤ k)
    (h4 : 4 ∣ k) (h5 : 5 ∣ k+2) (t : ℤ) : r4Discriminant k ≠ t^2 := by
  by_cases hlarge : 128 ≤ k
  · exact r4_discriminant_large k hlarge t
  have hcases : k = 48 ∨ k = 68 ∨ k = 88 ∨ k = 108 := by omega
  rcases hcases with h | h | h | h
  · subst k
    exact not_square_between (a := 6709003) (by norm_num) (by norm_num [r4Discriminant]) (by norm_num [r4Discriminant]) t
  · subst k
    exact not_square_between (a := 20080363) (by norm_num) (by norm_num [r4Discriminant]) (by norm_num [r4Discriminant]) t
  · subst k
    exact not_square_between (a := 44741323) (by norm_num) (by norm_num [r4Discriminant]) (by norm_num [r4Discriminant]) t
  · subst k
    exact not_square_between (a := 84147883) (by norm_num) (by norm_num [r4Discriminant]) (by norm_num [r4Discriminant]) t

/-- Three distinct integral roots enforce the exact Vieta relations. -/
private theorem cubic_vieta_of_roots (B C D x y z : ℤ)
    (hx : x^3+B*x^2+C*x+D = 0) (hy : y^3+B*y^2+C*y+D = 0)
    (hz : z^3+B*z^2+C*z+D = 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    B = -(x+y+z) ∧ C = x*y+x*z+y*z ∧ D = -(x*y*z) := by
  have hxy' : x^2+x*y+y^2+B*(x+y)+C = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2+B*(x+y)+C) = 0 by
      linear_combination hx-hy)).resolve_left (sub_ne_zero.mpr hxy)
  have hxz' : x^2+x*z+z^2+B*(x+z)+C = 0 := by
    apply (mul_eq_zero.mp (show (x-z)*(x^2+x*z+z^2+B*(x+z)+C) = 0 by
      linear_combination hx-hz)).resolve_left (sub_ne_zero.mpr hxz)
  have hB : x+y+z+B = 0 := by
    apply (mul_eq_zero.mp (show (y-z)*(x+y+z+B)=0 by
      linear_combination hxy'-hxz')).resolve_left (sub_ne_zero.mpr hyz)
  have hb : B = -(x+y+z) := by linarith
  have hc : C = x*y+x*z+y*z := by
    rw [hb] at hxy'
    linear_combination hxy'
  have hd : D = -(x*y*z) := by
    rw [hb,hc] at hx
    linear_combination hx
  exact ⟨hb,hc,hd⟩

/-- The `R = 4` cubic cannot have three distinct integer roots. This rules out
in particular three distinct triangular-number roots. -/
theorem r4_cubic_no_three_integer_roots (k x y z : ℤ) (hk : 48 ≤ k)
    (h4 : 4 ∣ k) (h5 : 5 ∣ k+2)
    (hx : r4Cubic k x = 0) (hy : r4Cubic k y = 0) (hz : r4Cubic k z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  unfold r4Cubic at hx hy hz
  have hx' : x^3+(28-12*k)*x^2+(36*k^2-156*k+156)*x + (-24*(k-3)*(k-2)*(k-1))=0 := by
    linear_combination hx
  have hy' : y^3+(28-12*k)*y^2+(36*k^2-156*k+156)*y + (-24*(k-3)*(k-2)*(k-1))=0 := by
    linear_combination hy
  have hz' : z^3+(28-12*k)*z^2+(36*k^2-156*k+156)*z + (-24*(k-3)*(k-2)*(k-1))=0 := by
    linear_combination hz
  obtain ⟨hb,hc,hd⟩ := cubic_vieta_of_roots _ _ _ _ _ _ hx' hy' hz' hxy hxz hyz
  have hDisc : r4Discriminant k = ((x-y)*(x-z)*(y-z))^2 := by
    rw [← r4_discriminant_formula, hb,hc,hd, monic_cubic_discriminant_split]
  exact r4_discriminant_not_square k hk h4 h5 _ hDisc

#print axioms r4_discriminant_formula
#print axioms monic_cubic_discriminant_split
#print axioms r4_discriminant_not_square
#print axioms r4_cubic_no_three_integer_roots

end BalancedBeta
