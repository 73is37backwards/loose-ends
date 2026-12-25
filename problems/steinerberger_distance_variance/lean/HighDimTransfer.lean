module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimTransfer

def b (m s : ℝ) : ℝ := (3*s-m^2)/4+m/8-15/128
def a (m : ℝ) : ℝ := -(m+1/8)
def radialB (m s : ℝ) : ℝ := 7/16+s-m^2-m
def R (h m s r u : ℝ) : ℝ :=
  2*u-4*r-4*a m*b m s-2*h*(b m s)^2-4*h*a m*r-4*h^2*b m s*r-2*h^3*r^2

/-- Exact error transfer, no asymptotic approximation hidden in the proof. -/
theorem variance_expansion (h m s r u : ℝ) :
    2*((1-2*m*h+2*s*h^2+u*h^3)-(1+a m*h+b m s*h^2+r*h^3)^2)
      =h/2+radialB m s*h^2+R h m s r u*h^3 := by
  unfold R a b radialB
  ring

/-- Generic explicit bounded error after normalization by the equal-volume scale.
The three scalar error variables are those in the first, second, and scale moments. -/
theorem normalized_error (h m s r u l v : ℝ) :
    (1-2*l*h+v*h^2)*2*((1-2*m*h+2*s*h^2+u*h^3)-
      (1+a m*h+b m s*h^2+r*h^3)^2)
    = h/2+(radialB m s-l)*h^2+
        (R h m s r u-2*l*radialB m s+v/2+
          h*(-2*l*R h m s r u+v*radialB m s)+h^2*v*R h m s r u)*h^3 := by
  rw [mul_assoc,variance_expansion]
  ring

theorem normalized_remainder_bound (h a b B r u l v : ℝ) (M : ℝ)
    (hh : |h|≤1) (hM : 1≤M)
    (ha : |a|≤M) (hb : |b|≤M) (hB : |B|≤M) (hr : |r|≤M) (hu : |u|≤M)
    (hl : |l|≤M) (hv : |v|≤M) :
    let E := 2*u-4*r-4*a*b-2*h*b^2-4*h*a*r-4*h^2*b*r-2*h^3*r^2
    |E-2*l*B+v/2+h*(-2*l*E+v*B)+h^2*v*E| ≤ 100*M^3 := by
  have hM0 : 0≤M := by linarith
  have hh2 : |h^2|≤1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hh
  have hh3 : |h^3|≤1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hh
  have hb2 : |b^2|≤M^2 := by rw [abs_pow]; gcongr
  have hr2 : |r^2|≤M^2 := by rw [abs_pow]; gcongr
  have ab : |a*b|≤M^2 := by rw [abs_mul,pow_two]; gcongr
  have ar : |a*r|≤M^2 := by rw [abs_mul,pow_two]; gcongr
  have br : |b*r|≤M^2 := by rw [abs_mul,pow_two]; gcongr
  let E := 2*u-4*r-4*a*b-2*h*b^2-4*h*a*r-4*h^2*b*r-2*h^3*r^2
  have hE : |E|≤22*M^2 := by
    have e1 : |2*u-4*r|≤6*M := by
      calc
        _ ≤ |2*u|+|4*r| := abs_sub _ _
        _ = 2*|u|+4*|r| := by simp [abs_mul]
        _ ≤ 6*M := by linarith
    have h1 : |4*a*b|≤4*M^2 := by rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]; linarith
    have h2 : |2*h*b^2|≤2*M^2 := by
      rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul]
      have hp := mul_le_mul hh hb2 (abs_nonneg _) (by norm_num)
      linarith
    have h3 : |4*h*a*r|≤4*M^2 := by
      rw [mul_assoc,mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_mul]
      have hp := mul_le_mul hh ar (abs_nonneg _) (by norm_num)
      linarith
    have h4 : |4*h^2*b*r|≤4*M^2 := by
      rw [mul_assoc,mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_mul]
      have hp := mul_le_mul hh2 br (abs_nonneg _) (by norm_num)
      linarith
    have h5 : |2*h^3*r^2|≤2*M^2 := by
      rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul]
      have hp := mul_le_mul hh3 hr2 (abs_nonneg _) (by norm_num)
      linarith
    have z1 := abs_sub (2*u-4*r) (4*a*b)
    have z2 := abs_sub (2*u-4*r-4*a*b) (2*h*b^2)
    have z3 := abs_sub (2*u-4*r-4*a*b-2*h*b^2) (4*h*a*r)
    have z4 := abs_sub (2*u-4*r-4*a*b-2*h*b^2-4*h*a*r) (4*h^2*b*r)
    have z5 := abs_sub (2*u-4*r-4*a*b-2*h*b^2-4*h*a*r-4*h^2*b*r) (2*h^3*r^2)
    dsimp [E]
    nlinarith
  have lB : |2*l*B|≤2*M^2 := by
    rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul]
    nlinarith [mul_le_mul hl hB (abs_nonneg _) hM0]
  have vB : |v*B|≤M^2 := by rw [abs_mul,pow_two]; gcongr
  have lE : |2*l*E|≤44*M^3 := by
    rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul]
    nlinarith [mul_le_mul hl hE (abs_nonneg _) hM0]
  have vE : |v*E|≤22*M^3 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hv hE (abs_nonneg _) hM0]
  have hv2 : |v/2|≤M/2 := by rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  have hin : |-2*l*E+v*B|≤44*M^3+M^2 := by
    have h₀ := abs_add_le (-2*l*E) (v*B)
    rw [show -2*l*E=-(2*l*E) by ring]
    rw [show -2*l*E=-(2*l*E) by ring,abs_neg] at h₀
    linarith
  have hout : |h*(-2*l*E+v*B)|≤44*M^3+M^2 := by
    rw [abs_mul]; exact (mul_le_mul hh hin (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he2 : |h^2*v*E|≤22*M^3 := by
    rw [mul_assoc,abs_mul]; exact (mul_le_mul hh2 vE (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have j1 := abs_sub E (2*l*B)
  have j2 := abs_add_le (E-2*l*B) (v/2)
  have j3 := abs_add_le (E-2*l*B+v/2) (h*(-2*l*E+v*B))
  have j4 := abs_add_le (E-2*l*B+v/2+h*(-2*l*E+v*B)) (h^2*v*E)
  change |E-2*l*B+v/2+h*(-2*l*E+v*B)+h^2*v*E| ≤ _
  nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM),mul_nonneg hM0 (sub_nonneg.mpr hM)]

#print axioms variance_expansion
#print axioms normalized_error
#print axioms normalized_remainder_bound
end DistanceVariance.HighDimTransfer
