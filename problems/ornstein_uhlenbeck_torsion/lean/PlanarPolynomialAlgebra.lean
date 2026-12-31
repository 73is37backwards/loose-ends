module
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

/-- Fixed width parameter for the two-dimensional example. -/
def planarH : ℝ := 1 / 1048576

def planarP (h x t : ℝ) : ℝ :=
  1 - h*t/6 + h^2*(8*t^2+3)/72 + h^3*(-17*t^3/540+t/80-5*x/12)

def planarD (h x t : ℝ) : ℝ := (1+h*x)^2-t^2

def planarU (h x t : ℝ) : ℝ := planarD h x t * planarP h x t ^ 2 / 2

def planarPx (h : ℝ) : ℝ := -5*h^3/12
def planarPt (h t : ℝ) : ℝ := -h/6+2*h^2*t/9+h^3*(-17*t^2/180+1/80)
def planarPtt (h t : ℝ) : ℝ := 2*h^2/9-17*h^3*t/90

def planarUx (h x t : ℝ) : ℝ :=
  h*(1+h*x)*planarP h x t^2 + planarD h x t*planarP h x t*planarPx h

def planarUxx (h x t : ℝ) : ℝ :=
  h^2*planarP h x t^2 + 4*h*(1+h*x)*planarP h x t*planarPx h +
  planarD h x t*planarPx h^2

def planarUt (h x t : ℝ) : ℝ :=
  -t*planarP h x t^2 + planarD h x t*planarP h x t*planarPt h t

def planarUtt (h x t : ℝ) : ℝ :=
  -planarP h x t^2 - 4*t*planarP h x t*planarPt h t +
  planarD h x t*(planarPt h t^2 + planarP h x t*planarPtt h t)

def planarResidual (h x t : ℝ) : ℝ :=
  -planarUtt h x t - h^2*planarUxx h x t + h^2*x*planarUx h x t +
    h*(-1+h*t)*planarUt h x t - 1

private theorem planar_monomial_bound {x t : ℝ} (hx : |x| ≤ 2)
    (ht : |t| ≤ 2) (c : ℝ) (j k : ℕ) :
    |c*x^j*t^k| ≤ |c| * 2^j * 2^k := by
  rw [abs_mul, abs_mul, abs_pow, abs_pow]
  gcongr

private def planarFactor0 (x t : ℝ) : ℝ :=
  ((((11 / 12 : ℝ) * x ^ 2 * t ^ 0) + ((-59 / 60 : ℝ) * x ^ 1 * t ^ 1)) + (((-11 / 27 : ℝ) * x ^ 0 * t ^ 4) + (((49 / 216 : ℝ) * x ^ 0 * t ^ 2) + ((-8717 / 8640 : ℝ) * x ^ 0 * t ^ 0))))

private theorem planarFactor0_bound {x t : ℝ} (hx : |x| ≤ 2) (ht : |t| ≤ 2) :
    |planarFactor0 x t| ≤ 17 := by
  unfold planarFactor0
  calc
    _ ≤ (((|(11 / 12 : ℝ)| * 2 ^ 2 * 2 ^ 0) + (|(-59 / 60 : ℝ)| * 2 ^ 1 * 2 ^ 1)) + ((|(-11 / 27 : ℝ)| * 2 ^ 0 * 2 ^ 4) + ((|(49 / 216 : ℝ)| * 2 ^ 0 * 2 ^ 2) + (|(-8717 / 8640 : ℝ)| * 2 ^ 0 * 2 ^ 0)))) := by
      exact ((abs_add_le (((11 / 12 : ℝ) * x ^ 2 * t ^ 0) + ((-59 / 60 : ℝ) * x ^ 1 * t ^ 1)) (((-11 / 27 : ℝ) * x ^ 0 * t ^ 4) + (((49 / 216 : ℝ) * x ^ 0 * t ^ 2) + ((-8717 / 8640 : ℝ) * x ^ 0 * t ^ 0)))).trans (add_le_add ((abs_add_le ((11 / 12 : ℝ) * x ^ 2 * t ^ 0) ((-59 / 60 : ℝ) * x ^ 1 * t ^ 1)).trans (add_le_add (planar_monomial_bound hx ht (11 / 12 : ℝ) 2 0) (planar_monomial_bound hx ht (-59 / 60 : ℝ) 1 1))) ((abs_add_le ((-11 / 27 : ℝ) * x ^ 0 * t ^ 4) (((49 / 216 : ℝ) * x ^ 0 * t ^ 2) + ((-8717 / 8640 : ℝ) * x ^ 0 * t ^ 0))).trans (add_le_add (planar_monomial_bound hx ht (-11 / 27 : ℝ) 0 4) ((abs_add_le ((49 / 216 : ℝ) * x ^ 0 * t ^ 2) ((-8717 / 8640 : ℝ) * x ^ 0 * t ^ 0)).trans (add_le_add (planar_monomial_bound hx ht (49 / 216 : ℝ) 0 2) (planar_monomial_bound hx ht (-8717 / 8640 : ℝ) 0 0)))))))
    _ ≤ 17 := by norm_num

private def planarFactor1 (x t : ℝ) : ℝ :=
  ((((-9 / 20 : ℝ) * x ^ 2 * t ^ 1) + (((1813 / 1080 : ℝ) * x ^ 1 * t ^ 2) + ((-791 / 2160 : ℝ) * x ^ 1 * t ^ 0))) + (((139 / 810 : ℝ) * x ^ 0 * t ^ 5) + (((-127 / 972 : ℝ) * x ^ 0 * t ^ 3) + ((487 / 1440 : ℝ) * x ^ 0 * t ^ 1))))

private theorem planarFactor1_bound {x t : ℝ} (hx : |x| ≤ 2) (ht : |t| ≤ 2) :
    |planarFactor1 x t| ≤ 25 := by
  unfold planarFactor1
  calc
    _ ≤ (((|(-9 / 20 : ℝ)| * 2 ^ 2 * 2 ^ 1) + ((|(1813 / 1080 : ℝ)| * 2 ^ 1 * 2 ^ 2) + (|(-791 / 2160 : ℝ)| * 2 ^ 1 * 2 ^ 0))) + ((|(139 / 810 : ℝ)| * 2 ^ 0 * 2 ^ 5) + ((|(-127 / 972 : ℝ)| * 2 ^ 0 * 2 ^ 3) + (|(487 / 1440 : ℝ)| * 2 ^ 0 * 2 ^ 1)))) := by
      exact ((abs_add_le (((-9 / 20 : ℝ) * x ^ 2 * t ^ 1) + (((1813 / 1080 : ℝ) * x ^ 1 * t ^ 2) + ((-791 / 2160 : ℝ) * x ^ 1 * t ^ 0))) (((139 / 810 : ℝ) * x ^ 0 * t ^ 5) + (((-127 / 972 : ℝ) * x ^ 0 * t ^ 3) + ((487 / 1440 : ℝ) * x ^ 0 * t ^ 1)))).trans (add_le_add ((abs_add_le ((-9 / 20 : ℝ) * x ^ 2 * t ^ 1) (((1813 / 1080 : ℝ) * x ^ 1 * t ^ 2) + ((-791 / 2160 : ℝ) * x ^ 1 * t ^ 0))).trans (add_le_add (planar_monomial_bound hx ht (-9 / 20 : ℝ) 2 1) ((abs_add_le ((1813 / 1080 : ℝ) * x ^ 1 * t ^ 2) ((-791 / 2160 : ℝ) * x ^ 1 * t ^ 0)).trans (add_le_add (planar_monomial_bound hx ht (1813 / 1080 : ℝ) 1 2) (planar_monomial_bound hx ht (-791 / 2160 : ℝ) 1 0))))) ((abs_add_le ((139 / 810 : ℝ) * x ^ 0 * t ^ 5) (((-127 / 972 : ℝ) * x ^ 0 * t ^ 3) + ((487 / 1440 : ℝ) * x ^ 0 * t ^ 1))).trans (add_le_add (planar_monomial_bound hx ht (139 / 810 : ℝ) 0 5) ((abs_add_le ((-127 / 972 : ℝ) * x ^ 0 * t ^ 3) ((487 / 1440 : ℝ) * x ^ 0 * t ^ 1)).trans (add_le_add (planar_monomial_bound hx ht (-127 / 972 : ℝ) 0 3) (planar_monomial_bound hx ht (487 / 1440 : ℝ) 0 1)))))))
    _ ≤ 25 := by norm_num

private def planarFactor2 (x t : ℝ) : ℝ :=
  (((((277 / 540 : ℝ) * x ^ 2 * t ^ 2) + ((-371 / 270 : ℝ) * x ^ 2 * t ^ 0)) + (((-2683 / 4860 : ℝ) * x ^ 1 * t ^ 3) + ((47 / 480 : ℝ) * x ^ 1 * t ^ 1))) + ((((-4757 / 72900 : ℝ) * x ^ 0 * t ^ 6) + ((173 / 6480 : ℝ) * x ^ 0 * t ^ 4)) + (((-3451 / 14400 : ℝ) * x ^ 0 * t ^ 2) + ((10129 / 6400 : ℝ) * x ^ 0 * t ^ 0))))

private theorem planarFactor2_bound {x t : ℝ} (hx : |x| ≤ 2) (ht : |t| ≤ 2) :
    |planarFactor2 x t| ≤ 31 := by
  unfold planarFactor2
  calc
    _ ≤ ((((|(277 / 540 : ℝ)| * 2 ^ 2 * 2 ^ 2) + (|(-371 / 270 : ℝ)| * 2 ^ 2 * 2 ^ 0)) + ((|(-2683 / 4860 : ℝ)| * 2 ^ 1 * 2 ^ 3) + (|(47 / 480 : ℝ)| * 2 ^ 1 * 2 ^ 1))) + (((|(-4757 / 72900 : ℝ)| * 2 ^ 0 * 2 ^ 6) + (|(173 / 6480 : ℝ)| * 2 ^ 0 * 2 ^ 4)) + ((|(-3451 / 14400 : ℝ)| * 2 ^ 0 * 2 ^ 2) + (|(10129 / 6400 : ℝ)| * 2 ^ 0 * 2 ^ 0)))) := by
      exact ((abs_add_le ((((277 / 540 : ℝ) * x ^ 2 * t ^ 2) + ((-371 / 270 : ℝ) * x ^ 2 * t ^ 0)) + (((-2683 / 4860 : ℝ) * x ^ 1 * t ^ 3) + ((47 / 480 : ℝ) * x ^ 1 * t ^ 1))) ((((-4757 / 72900 : ℝ) * x ^ 0 * t ^ 6) + ((173 / 6480 : ℝ) * x ^ 0 * t ^ 4)) + (((-3451 / 14400 : ℝ) * x ^ 0 * t ^ 2) + ((10129 / 6400 : ℝ) * x ^ 0 * t ^ 0)))).trans (add_le_add ((abs_add_le (((277 / 540 : ℝ) * x ^ 2 * t ^ 2) + ((-371 / 270 : ℝ) * x ^ 2 * t ^ 0)) (((-2683 / 4860 : ℝ) * x ^ 1 * t ^ 3) + ((47 / 480 : ℝ) * x ^ 1 * t ^ 1))).trans (add_le_add ((abs_add_le ((277 / 540 : ℝ) * x ^ 2 * t ^ 2) ((-371 / 270 : ℝ) * x ^ 2 * t ^ 0)).trans (add_le_add (planar_monomial_bound hx ht (277 / 540 : ℝ) 2 2) (planar_monomial_bound hx ht (-371 / 270 : ℝ) 2 0))) ((abs_add_le ((-2683 / 4860 : ℝ) * x ^ 1 * t ^ 3) ((47 / 480 : ℝ) * x ^ 1 * t ^ 1)).trans (add_le_add (planar_monomial_bound hx ht (-2683 / 4860 : ℝ) 1 3) (planar_monomial_bound hx ht (47 / 480 : ℝ) 1 1))))) ((abs_add_le (((-4757 / 72900 : ℝ) * x ^ 0 * t ^ 6) + ((173 / 6480 : ℝ) * x ^ 0 * t ^ 4)) (((-3451 / 14400 : ℝ) * x ^ 0 * t ^ 2) + ((10129 / 6400 : ℝ) * x ^ 0 * t ^ 0))).trans (add_le_add ((abs_add_le ((-4757 / 72900 : ℝ) * x ^ 0 * t ^ 6) ((173 / 6480 : ℝ) * x ^ 0 * t ^ 4)).trans (add_le_add (planar_monomial_bound hx ht (-4757 / 72900 : ℝ) 0 6) (planar_monomial_bound hx ht (173 / 6480 : ℝ) 0 4))) ((abs_add_le ((-3451 / 14400 : ℝ) * x ^ 0 * t ^ 2) ((10129 / 6400 : ℝ) * x ^ 0 * t ^ 0)).trans (add_le_add (planar_monomial_bound hx ht (-3451 / 14400 : ℝ) 0 2) (planar_monomial_bound hx ht (10129 / 6400 : ℝ) 0 0)))))))
    _ ≤ 31 := by norm_num

private def planarFactor3 (x t : ℝ) : ℝ :=
  (((((-265 / 216 : ℝ) * x ^ 3 * t ^ 0) + ((-1097 / 4860 : ℝ) * x ^ 2 * t ^ 3)) + (((151 / 240 : ℝ) * x ^ 2 * t ^ 1) + (((2699 / 6480 : ℝ) * x ^ 1 * t ^ 4) + ((-5077 / 43200 : ℝ) * x ^ 1 * t ^ 2)))) + ((((23887 / 9600 : ℝ) * x ^ 1 * t ^ 0) + ((1037 / 36450 : ℝ) * x ^ 0 * t ^ 7)) + (((-47 / 2025 : ℝ) * x ^ 0 * t ^ 5) + (((181 / 1800 : ℝ) * x ^ 0 * t ^ 3) + ((-16619 / 57600 : ℝ) * x ^ 0 * t ^ 1)))))

private theorem planarFactor3_bound {x t : ℝ} (hx : |x| ≤ 2) (ht : |t| ≤ 2) :
    |planarFactor3 x t| ≤ 48 := by
  unfold planarFactor3
  calc
    _ ≤ ((((|(-265 / 216 : ℝ)| * 2 ^ 3 * 2 ^ 0) + (|(-1097 / 4860 : ℝ)| * 2 ^ 2 * 2 ^ 3)) + ((|(151 / 240 : ℝ)| * 2 ^ 2 * 2 ^ 1) + ((|(2699 / 6480 : ℝ)| * 2 ^ 1 * 2 ^ 4) + (|(-5077 / 43200 : ℝ)| * 2 ^ 1 * 2 ^ 2)))) + (((|(23887 / 9600 : ℝ)| * 2 ^ 1 * 2 ^ 0) + (|(1037 / 36450 : ℝ)| * 2 ^ 0 * 2 ^ 7)) + ((|(-47 / 2025 : ℝ)| * 2 ^ 0 * 2 ^ 5) + ((|(181 / 1800 : ℝ)| * 2 ^ 0 * 2 ^ 3) + (|(-16619 / 57600 : ℝ)| * 2 ^ 0 * 2 ^ 1))))) := by
      exact ((abs_add_le ((((-265 / 216 : ℝ) * x ^ 3 * t ^ 0) + ((-1097 / 4860 : ℝ) * x ^ 2 * t ^ 3)) + (((151 / 240 : ℝ) * x ^ 2 * t ^ 1) + (((2699 / 6480 : ℝ) * x ^ 1 * t ^ 4) + ((-5077 / 43200 : ℝ) * x ^ 1 * t ^ 2)))) ((((23887 / 9600 : ℝ) * x ^ 1 * t ^ 0) + ((1037 / 36450 : ℝ) * x ^ 0 * t ^ 7)) + (((-47 / 2025 : ℝ) * x ^ 0 * t ^ 5) + (((181 / 1800 : ℝ) * x ^ 0 * t ^ 3) + ((-16619 / 57600 : ℝ) * x ^ 0 * t ^ 1))))).trans (add_le_add ((abs_add_le (((-265 / 216 : ℝ) * x ^ 3 * t ^ 0) + ((-1097 / 4860 : ℝ) * x ^ 2 * t ^ 3)) (((151 / 240 : ℝ) * x ^ 2 * t ^ 1) + (((2699 / 6480 : ℝ) * x ^ 1 * t ^ 4) + ((-5077 / 43200 : ℝ) * x ^ 1 * t ^ 2)))).trans (add_le_add ((abs_add_le ((-265 / 216 : ℝ) * x ^ 3 * t ^ 0) ((-1097 / 4860 : ℝ) * x ^ 2 * t ^ 3)).trans (add_le_add (planar_monomial_bound hx ht (-265 / 216 : ℝ) 3 0) (planar_monomial_bound hx ht (-1097 / 4860 : ℝ) 2 3))) ((abs_add_le ((151 / 240 : ℝ) * x ^ 2 * t ^ 1) (((2699 / 6480 : ℝ) * x ^ 1 * t ^ 4) + ((-5077 / 43200 : ℝ) * x ^ 1 * t ^ 2))).trans (add_le_add (planar_monomial_bound hx ht (151 / 240 : ℝ) 2 1) ((abs_add_le ((2699 / 6480 : ℝ) * x ^ 1 * t ^ 4) ((-5077 / 43200 : ℝ) * x ^ 1 * t ^ 2)).trans (add_le_add (planar_monomial_bound hx ht (2699 / 6480 : ℝ) 1 4) (planar_monomial_bound hx ht (-5077 / 43200 : ℝ) 1 2))))))) ((abs_add_le (((23887 / 9600 : ℝ) * x ^ 1 * t ^ 0) + ((1037 / 36450 : ℝ) * x ^ 0 * t ^ 7)) (((-47 / 2025 : ℝ) * x ^ 0 * t ^ 5) + (((181 / 1800 : ℝ) * x ^ 0 * t ^ 3) + ((-16619 / 57600 : ℝ) * x ^ 0 * t ^ 1)))).trans (add_le_add ((abs_add_le ((23887 / 9600 : ℝ) * x ^ 1 * t ^ 0) ((1037 / 36450 : ℝ) * x ^ 0 * t ^ 7)).trans (add_le_add (planar_monomial_bound hx ht (23887 / 9600 : ℝ) 1 0) (planar_monomial_bound hx ht (1037 / 36450 : ℝ) 0 7))) ((abs_add_le ((-47 / 2025 : ℝ) * x ^ 0 * t ^ 5) (((181 / 1800 : ℝ) * x ^ 0 * t ^ 3) + ((-16619 / 57600 : ℝ) * x ^ 0 * t ^ 1))).trans (add_le_add (planar_monomial_bound hx ht (-47 / 2025 : ℝ) 0 5) ((abs_add_le ((181 / 1800 : ℝ) * x ^ 0 * t ^ 3) ((-16619 / 57600 : ℝ) * x ^ 0 * t ^ 1)).trans (add_le_add (planar_monomial_bound hx ht (181 / 1800 : ℝ) 0 3) (planar_monomial_bound hx ht (-16619 / 57600 : ℝ) 0 1)))))))))
    _ ≤ 48 := by norm_num

private def planarFactor4 (x t : ℝ) : ℝ :=
  (((((7 / 24 : ℝ) * x ^ 3 * t ^ 1) + (((461 / 6480 : ℝ) * x ^ 2 * t ^ 4) + ((-16883 / 21600 : ℝ) * x ^ 2 * t ^ 2))) + (((6661 / 57600 : ℝ) * x ^ 2 * t ^ 0) + (((-3077 / 24300 : ℝ) * x ^ 1 * t ^ 5) + ((2497 / 32400 : ℝ) * x ^ 1 * t ^ 3)))) + ((((-1361 / 3200 : ℝ) * x ^ 1 * t ^ 1) + (((-289 / 72900 : ℝ) * x ^ 0 * t ^ 8) + ((1037 / 194400 : ℝ) * x ^ 0 * t ^ 6))) + (((-6409 / 259200 : ℝ) * x ^ 0 * t ^ 4) + (((61147 / 172800 : ℝ) * x ^ 0 * t ^ 2) + ((-61 / 576 : ℝ) * x ^ 0 * t ^ 0)))))

private theorem planarFactor4_bound {x t : ℝ} (hx : |x| ≤ 2) (ht : |t| ≤ 2) :
    |planarFactor4 x t| ≤ 37 := by
  unfold planarFactor4
  calc
    _ ≤ ((((|(7 / 24 : ℝ)| * 2 ^ 3 * 2 ^ 1) + ((|(461 / 6480 : ℝ)| * 2 ^ 2 * 2 ^ 4) + (|(-16883 / 21600 : ℝ)| * 2 ^ 2 * 2 ^ 2))) + ((|(6661 / 57600 : ℝ)| * 2 ^ 2 * 2 ^ 0) + ((|(-3077 / 24300 : ℝ)| * 2 ^ 1 * 2 ^ 5) + (|(2497 / 32400 : ℝ)| * 2 ^ 1 * 2 ^ 3)))) + (((|(-1361 / 3200 : ℝ)| * 2 ^ 1 * 2 ^ 1) + ((|(-289 / 72900 : ℝ)| * 2 ^ 0 * 2 ^ 8) + (|(1037 / 194400 : ℝ)| * 2 ^ 0 * 2 ^ 6))) + ((|(-6409 / 259200 : ℝ)| * 2 ^ 0 * 2 ^ 4) + ((|(61147 / 172800 : ℝ)| * 2 ^ 0 * 2 ^ 2) + (|(-61 / 576 : ℝ)| * 2 ^ 0 * 2 ^ 0))))) := by
      exact ((abs_add_le ((((7 / 24 : ℝ) * x ^ 3 * t ^ 1) + (((461 / 6480 : ℝ) * x ^ 2 * t ^ 4) + ((-16883 / 21600 : ℝ) * x ^ 2 * t ^ 2))) + (((6661 / 57600 : ℝ) * x ^ 2 * t ^ 0) + (((-3077 / 24300 : ℝ) * x ^ 1 * t ^ 5) + ((2497 / 32400 : ℝ) * x ^ 1 * t ^ 3)))) ((((-1361 / 3200 : ℝ) * x ^ 1 * t ^ 1) + (((-289 / 72900 : ℝ) * x ^ 0 * t ^ 8) + ((1037 / 194400 : ℝ) * x ^ 0 * t ^ 6))) + (((-6409 / 259200 : ℝ) * x ^ 0 * t ^ 4) + (((61147 / 172800 : ℝ) * x ^ 0 * t ^ 2) + ((-61 / 576 : ℝ) * x ^ 0 * t ^ 0))))).trans (add_le_add ((abs_add_le (((7 / 24 : ℝ) * x ^ 3 * t ^ 1) + (((461 / 6480 : ℝ) * x ^ 2 * t ^ 4) + ((-16883 / 21600 : ℝ) * x ^ 2 * t ^ 2))) (((6661 / 57600 : ℝ) * x ^ 2 * t ^ 0) + (((-3077 / 24300 : ℝ) * x ^ 1 * t ^ 5) + ((2497 / 32400 : ℝ) * x ^ 1 * t ^ 3)))).trans (add_le_add ((abs_add_le ((7 / 24 : ℝ) * x ^ 3 * t ^ 1) (((461 / 6480 : ℝ) * x ^ 2 * t ^ 4) + ((-16883 / 21600 : ℝ) * x ^ 2 * t ^ 2))).trans (add_le_add (planar_monomial_bound hx ht (7 / 24 : ℝ) 3 1) ((abs_add_le ((461 / 6480 : ℝ) * x ^ 2 * t ^ 4) ((-16883 / 21600 : ℝ) * x ^ 2 * t ^ 2)).trans (add_le_add (planar_monomial_bound hx ht (461 / 6480 : ℝ) 2 4) (planar_monomial_bound hx ht (-16883 / 21600 : ℝ) 2 2))))) ((abs_add_le ((6661 / 57600 : ℝ) * x ^ 2 * t ^ 0) (((-3077 / 24300 : ℝ) * x ^ 1 * t ^ 5) + ((2497 / 32400 : ℝ) * x ^ 1 * t ^ 3))).trans (add_le_add (planar_monomial_bound hx ht (6661 / 57600 : ℝ) 2 0) ((abs_add_le ((-3077 / 24300 : ℝ) * x ^ 1 * t ^ 5) ((2497 / 32400 : ℝ) * x ^ 1 * t ^ 3)).trans (add_le_add (planar_monomial_bound hx ht (-3077 / 24300 : ℝ) 1 5) (planar_monomial_bound hx ht (2497 / 32400 : ℝ) 1 3))))))) ((abs_add_le (((-1361 / 3200 : ℝ) * x ^ 1 * t ^ 1) + (((-289 / 72900 : ℝ) * x ^ 0 * t ^ 8) + ((1037 / 194400 : ℝ) * x ^ 0 * t ^ 6))) (((-6409 / 259200 : ℝ) * x ^ 0 * t ^ 4) + (((61147 / 172800 : ℝ) * x ^ 0 * t ^ 2) + ((-61 / 576 : ℝ) * x ^ 0 * t ^ 0)))).trans (add_le_add ((abs_add_le ((-1361 / 3200 : ℝ) * x ^ 1 * t ^ 1) (((-289 / 72900 : ℝ) * x ^ 0 * t ^ 8) + ((1037 / 194400 : ℝ) * x ^ 0 * t ^ 6))).trans (add_le_add (planar_monomial_bound hx ht (-1361 / 3200 : ℝ) 1 1) ((abs_add_le ((-289 / 72900 : ℝ) * x ^ 0 * t ^ 8) ((1037 / 194400 : ℝ) * x ^ 0 * t ^ 6)).trans (add_le_add (planar_monomial_bound hx ht (-289 / 72900 : ℝ) 0 8) (planar_monomial_bound hx ht (1037 / 194400 : ℝ) 0 6))))) ((abs_add_le ((-6409 / 259200 : ℝ) * x ^ 0 * t ^ 4) (((61147 / 172800 : ℝ) * x ^ 0 * t ^ 2) + ((-61 / 576 : ℝ) * x ^ 0 * t ^ 0))).trans (add_le_add (planar_monomial_bound hx ht (-6409 / 259200 : ℝ) 0 4) ((abs_add_le ((61147 / 172800 : ℝ) * x ^ 0 * t ^ 2) ((-61 / 576 : ℝ) * x ^ 0 * t ^ 0)).trans (add_le_add (planar_monomial_bound hx ht (61147 / 172800 : ℝ) 0 2) (planar_monomial_bound hx ht (-61 / 576 : ℝ) 0 0)))))))))
    _ ≤ 37 := by norm_num

private def planarFactor5 (x t : ℝ) : ℝ :=
  (((((-13 / 48 : ℝ) * x ^ 3 * t ^ 2) + (((91 / 192 : ℝ) * x ^ 3 * t ^ 0) + ((-2669 / 97200 : ℝ) * x ^ 2 * t ^ 5))) + (((8627 / 64800 : ℝ) * x ^ 2 * t ^ 3) + (((-191 / 6400 : ℝ) * x ^ 2 * t ^ 1) + ((2023 / 291600 : ℝ) * x ^ 1 * t ^ 6)))) + ((((-17 / 4320 : ℝ) * x ^ 1 * t ^ 4) + (((16027 / 57600 : ℝ) * x ^ 1 * t ^ 2) + ((-15 / 16 : ℝ) * x ^ 1 * t ^ 0))) + (((17 / 2430 : ℝ) * x ^ 0 * t ^ 5) + (((-341 / 6480 : ℝ) * x ^ 0 * t ^ 3) + ((19 / 960 : ℝ) * x ^ 0 * t ^ 1)))))

private theorem planarFactor5_bound {x t : ℝ} (hx : |x| ≤ 2) (ht : |t| ≤ 2) :
    |planarFactor5 x t| ≤ 27 := by
  unfold planarFactor5
  calc
    _ ≤ ((((|(-13 / 48 : ℝ)| * 2 ^ 3 * 2 ^ 2) + ((|(91 / 192 : ℝ)| * 2 ^ 3 * 2 ^ 0) + (|(-2669 / 97200 : ℝ)| * 2 ^ 2 * 2 ^ 5))) + ((|(8627 / 64800 : ℝ)| * 2 ^ 2 * 2 ^ 3) + ((|(-191 / 6400 : ℝ)| * 2 ^ 2 * 2 ^ 1) + (|(2023 / 291600 : ℝ)| * 2 ^ 1 * 2 ^ 6)))) + (((|(-17 / 4320 : ℝ)| * 2 ^ 1 * 2 ^ 4) + ((|(16027 / 57600 : ℝ)| * 2 ^ 1 * 2 ^ 2) + (|(-15 / 16 : ℝ)| * 2 ^ 1 * 2 ^ 0))) + ((|(17 / 2430 : ℝ)| * 2 ^ 0 * 2 ^ 5) + ((|(-341 / 6480 : ℝ)| * 2 ^ 0 * 2 ^ 3) + (|(19 / 960 : ℝ)| * 2 ^ 0 * 2 ^ 1))))) := by
      exact ((abs_add_le ((((-13 / 48 : ℝ) * x ^ 3 * t ^ 2) + (((91 / 192 : ℝ) * x ^ 3 * t ^ 0) + ((-2669 / 97200 : ℝ) * x ^ 2 * t ^ 5))) + (((8627 / 64800 : ℝ) * x ^ 2 * t ^ 3) + (((-191 / 6400 : ℝ) * x ^ 2 * t ^ 1) + ((2023 / 291600 : ℝ) * x ^ 1 * t ^ 6)))) ((((-17 / 4320 : ℝ) * x ^ 1 * t ^ 4) + (((16027 / 57600 : ℝ) * x ^ 1 * t ^ 2) + ((-15 / 16 : ℝ) * x ^ 1 * t ^ 0))) + (((17 / 2430 : ℝ) * x ^ 0 * t ^ 5) + (((-341 / 6480 : ℝ) * x ^ 0 * t ^ 3) + ((19 / 960 : ℝ) * x ^ 0 * t ^ 1))))).trans (add_le_add ((abs_add_le (((-13 / 48 : ℝ) * x ^ 3 * t ^ 2) + (((91 / 192 : ℝ) * x ^ 3 * t ^ 0) + ((-2669 / 97200 : ℝ) * x ^ 2 * t ^ 5))) (((8627 / 64800 : ℝ) * x ^ 2 * t ^ 3) + (((-191 / 6400 : ℝ) * x ^ 2 * t ^ 1) + ((2023 / 291600 : ℝ) * x ^ 1 * t ^ 6)))).trans (add_le_add ((abs_add_le ((-13 / 48 : ℝ) * x ^ 3 * t ^ 2) (((91 / 192 : ℝ) * x ^ 3 * t ^ 0) + ((-2669 / 97200 : ℝ) * x ^ 2 * t ^ 5))).trans (add_le_add (planar_monomial_bound hx ht (-13 / 48 : ℝ) 3 2) ((abs_add_le ((91 / 192 : ℝ) * x ^ 3 * t ^ 0) ((-2669 / 97200 : ℝ) * x ^ 2 * t ^ 5)).trans (add_le_add (planar_monomial_bound hx ht (91 / 192 : ℝ) 3 0) (planar_monomial_bound hx ht (-2669 / 97200 : ℝ) 2 5))))) ((abs_add_le ((8627 / 64800 : ℝ) * x ^ 2 * t ^ 3) (((-191 / 6400 : ℝ) * x ^ 2 * t ^ 1) + ((2023 / 291600 : ℝ) * x ^ 1 * t ^ 6))).trans (add_le_add (planar_monomial_bound hx ht (8627 / 64800 : ℝ) 2 3) ((abs_add_le ((-191 / 6400 : ℝ) * x ^ 2 * t ^ 1) ((2023 / 291600 : ℝ) * x ^ 1 * t ^ 6)).trans (add_le_add (planar_monomial_bound hx ht (-191 / 6400 : ℝ) 2 1) (planar_monomial_bound hx ht (2023 / 291600 : ℝ) 1 6))))))) ((abs_add_le (((-17 / 4320 : ℝ) * x ^ 1 * t ^ 4) + (((16027 / 57600 : ℝ) * x ^ 1 * t ^ 2) + ((-15 / 16 : ℝ) * x ^ 1 * t ^ 0))) (((17 / 2430 : ℝ) * x ^ 0 * t ^ 5) + (((-341 / 6480 : ℝ) * x ^ 0 * t ^ 3) + ((19 / 960 : ℝ) * x ^ 0 * t ^ 1)))).trans (add_le_add ((abs_add_le ((-17 / 4320 : ℝ) * x ^ 1 * t ^ 4) (((16027 / 57600 : ℝ) * x ^ 1 * t ^ 2) + ((-15 / 16 : ℝ) * x ^ 1 * t ^ 0))).trans (add_le_add (planar_monomial_bound hx ht (-17 / 4320 : ℝ) 1 4) ((abs_add_le ((16027 / 57600 : ℝ) * x ^ 1 * t ^ 2) ((-15 / 16 : ℝ) * x ^ 1 * t ^ 0)).trans (add_le_add (planar_monomial_bound hx ht (16027 / 57600 : ℝ) 1 2) (planar_monomial_bound hx ht (-15 / 16 : ℝ) 1 0))))) ((abs_add_le ((17 / 2430 : ℝ) * x ^ 0 * t ^ 5) (((-341 / 6480 : ℝ) * x ^ 0 * t ^ 3) + ((19 / 960 : ℝ) * x ^ 0 * t ^ 1))).trans (add_le_add (planar_monomial_bound hx ht (17 / 2430 : ℝ) 0 5) ((abs_add_le ((-341 / 6480 : ℝ) * x ^ 0 * t ^ 3) ((19 / 960 : ℝ) * x ^ 0 * t ^ 1)).trans (add_le_add (planar_monomial_bound hx ht (-341 / 6480 : ℝ) 0 3) (planar_monomial_bound hx ht (19 / 960 : ℝ) 0 1)))))))))
    _ ≤ 27 := by norm_num

private def planarFactor6 (x t : ℝ) : ℝ :=
  (((((25 / 72 : ℝ) * x ^ 4 * t ^ 0) + (((17 / 216 : ℝ) * x ^ 3 * t ^ 3) + ((-1 / 48 : ℝ) * x ^ 3 * t ^ 1))) + (((289 / 72900 : ℝ) * x ^ 2 * t ^ 6) + (((-17 / 7200 : ℝ) * x ^ 2 * t ^ 4) + ((1 / 3200 : ℝ) * x ^ 2 * t ^ 2)))) + ((((-25 / 24 : ℝ) * x ^ 2 * t ^ 0) + (((-17 / 216 : ℝ) * x ^ 1 * t ^ 3) + ((1 / 32 : ℝ) * x ^ 1 * t ^ 1))) + (((-289 / 291600 : ℝ) * x ^ 0 * t ^ 6) + (((17 / 21600 : ℝ) * x ^ 0 * t ^ 4) + ((-1 / 6400 : ℝ) * x ^ 0 * t ^ 2)))))

private theorem planarFactor6_bound {x t : ℝ} (hx : |x| ≤ 2) (ht : |t| ≤ 2) :
    |planarFactor6 x t| ≤ 18 := by
  unfold planarFactor6
  calc
    _ ≤ ((((|(25 / 72 : ℝ)| * 2 ^ 4 * 2 ^ 0) + ((|(17 / 216 : ℝ)| * 2 ^ 3 * 2 ^ 3) + (|(-1 / 48 : ℝ)| * 2 ^ 3 * 2 ^ 1))) + ((|(289 / 72900 : ℝ)| * 2 ^ 2 * 2 ^ 6) + ((|(-17 / 7200 : ℝ)| * 2 ^ 2 * 2 ^ 4) + (|(1 / 3200 : ℝ)| * 2 ^ 2 * 2 ^ 2)))) + (((|(-25 / 24 : ℝ)| * 2 ^ 2 * 2 ^ 0) + ((|(-17 / 216 : ℝ)| * 2 ^ 1 * 2 ^ 3) + (|(1 / 32 : ℝ)| * 2 ^ 1 * 2 ^ 1))) + ((|(-289 / 291600 : ℝ)| * 2 ^ 0 * 2 ^ 6) + ((|(17 / 21600 : ℝ)| * 2 ^ 0 * 2 ^ 4) + (|(-1 / 6400 : ℝ)| * 2 ^ 0 * 2 ^ 2))))) := by
      exact ((abs_add_le ((((25 / 72 : ℝ) * x ^ 4 * t ^ 0) + (((17 / 216 : ℝ) * x ^ 3 * t ^ 3) + ((-1 / 48 : ℝ) * x ^ 3 * t ^ 1))) + (((289 / 72900 : ℝ) * x ^ 2 * t ^ 6) + (((-17 / 7200 : ℝ) * x ^ 2 * t ^ 4) + ((1 / 3200 : ℝ) * x ^ 2 * t ^ 2)))) ((((-25 / 24 : ℝ) * x ^ 2 * t ^ 0) + (((-17 / 216 : ℝ) * x ^ 1 * t ^ 3) + ((1 / 32 : ℝ) * x ^ 1 * t ^ 1))) + (((-289 / 291600 : ℝ) * x ^ 0 * t ^ 6) + (((17 / 21600 : ℝ) * x ^ 0 * t ^ 4) + ((-1 / 6400 : ℝ) * x ^ 0 * t ^ 2))))).trans (add_le_add ((abs_add_le (((25 / 72 : ℝ) * x ^ 4 * t ^ 0) + (((17 / 216 : ℝ) * x ^ 3 * t ^ 3) + ((-1 / 48 : ℝ) * x ^ 3 * t ^ 1))) (((289 / 72900 : ℝ) * x ^ 2 * t ^ 6) + (((-17 / 7200 : ℝ) * x ^ 2 * t ^ 4) + ((1 / 3200 : ℝ) * x ^ 2 * t ^ 2)))).trans (add_le_add ((abs_add_le ((25 / 72 : ℝ) * x ^ 4 * t ^ 0) (((17 / 216 : ℝ) * x ^ 3 * t ^ 3) + ((-1 / 48 : ℝ) * x ^ 3 * t ^ 1))).trans (add_le_add (planar_monomial_bound hx ht (25 / 72 : ℝ) 4 0) ((abs_add_le ((17 / 216 : ℝ) * x ^ 3 * t ^ 3) ((-1 / 48 : ℝ) * x ^ 3 * t ^ 1)).trans (add_le_add (planar_monomial_bound hx ht (17 / 216 : ℝ) 3 3) (planar_monomial_bound hx ht (-1 / 48 : ℝ) 3 1))))) ((abs_add_le ((289 / 72900 : ℝ) * x ^ 2 * t ^ 6) (((-17 / 7200 : ℝ) * x ^ 2 * t ^ 4) + ((1 / 3200 : ℝ) * x ^ 2 * t ^ 2))).trans (add_le_add (planar_monomial_bound hx ht (289 / 72900 : ℝ) 2 6) ((abs_add_le ((-17 / 7200 : ℝ) * x ^ 2 * t ^ 4) ((1 / 3200 : ℝ) * x ^ 2 * t ^ 2)).trans (add_le_add (planar_monomial_bound hx ht (-17 / 7200 : ℝ) 2 4) (planar_monomial_bound hx ht (1 / 3200 : ℝ) 2 2))))))) ((abs_add_le (((-25 / 24 : ℝ) * x ^ 2 * t ^ 0) + (((-17 / 216 : ℝ) * x ^ 1 * t ^ 3) + ((1 / 32 : ℝ) * x ^ 1 * t ^ 1))) (((-289 / 291600 : ℝ) * x ^ 0 * t ^ 6) + (((17 / 21600 : ℝ) * x ^ 0 * t ^ 4) + ((-1 / 6400 : ℝ) * x ^ 0 * t ^ 2)))).trans (add_le_add ((abs_add_le ((-25 / 24 : ℝ) * x ^ 2 * t ^ 0) (((-17 / 216 : ℝ) * x ^ 1 * t ^ 3) + ((1 / 32 : ℝ) * x ^ 1 * t ^ 1))).trans (add_le_add (planar_monomial_bound hx ht (-25 / 24 : ℝ) 2 0) ((abs_add_le ((-17 / 216 : ℝ) * x ^ 1 * t ^ 3) ((1 / 32 : ℝ) * x ^ 1 * t ^ 1)).trans (add_le_add (planar_monomial_bound hx ht (-17 / 216 : ℝ) 1 3) (planar_monomial_bound hx ht (1 / 32 : ℝ) 1 1))))) ((abs_add_le ((-289 / 291600 : ℝ) * x ^ 0 * t ^ 6) (((17 / 21600 : ℝ) * x ^ 0 * t ^ 4) + ((-1 / 6400 : ℝ) * x ^ 0 * t ^ 2))).trans (add_le_add (planar_monomial_bound hx ht (-289 / 291600 : ℝ) 0 6) ((abs_add_le ((17 / 21600 : ℝ) * x ^ 0 * t ^ 4) ((-1 / 6400 : ℝ) * x ^ 0 * t ^ 2)).trans (add_le_add (planar_monomial_bound hx ht (17 / 21600 : ℝ) 0 4) (planar_monomial_bound hx ht (-1 / 6400 : ℝ) 0 2)))))))))
    _ ≤ 18 := by norm_num

private def planarResidualFactor (h x t : ℝ) : ℝ :=
  ((h^0*planarFactor0 x t+(h^1*planarFactor1 x t+h^2*planarFactor2 x t))+((h^3*planarFactor3 x t+h^4*planarFactor4 x t)+(h^5*planarFactor5 x t+h^6*planarFactor6 x t)))

set_option maxHeartbeats 2000000 in
private theorem planarResidual_eq_factor (h x t : ℝ) :
    planarResidual h x t = h^4*planarResidualFactor h x t := by
  unfold planarResidual planarUtt planarUt planarUxx planarUx planarPtt planarPt
    planarPx planarD planarP planarResidualFactor planarFactor0 planarFactor1 planarFactor2 planarFactor3 planarFactor4 planarFactor5 planarFactor6
  ring

private theorem abs_hpow_mul_le {h v : ℝ} (hh : |h| ≤ 1) {C : ℝ} (hv : |v| ≤ C) (i : ℕ) :
    |h^i*v| ≤ C := by
  rw [abs_mul, abs_pow]
  have hep : |h|^i ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg h) hh i
  calc
    _ ≤ 1 * |v| := mul_le_mul_of_nonneg_right hep (abs_nonneg v)
    _ ≤ C := by simpa using hv

private theorem planarResidualFactor_bound {h x t : ℝ} (hh : |h| ≤ 1) (hx : |x| ≤ 2)
    (ht : |t| ≤ 2) : |planarResidualFactor h x t| ≤ 210 := by
  unfold planarResidualFactor
  calc
    _ ≤ (((17:ℝ)+((25:ℝ)+(31:ℝ)))+(((48:ℝ)+(37:ℝ))+((27:ℝ)+(18:ℝ)))) := by
      exact ((abs_add_le ((h^0*planarFactor0 x t+(h^1*planarFactor1 x t+h^2*planarFactor2 x t))) (((h^3*planarFactor3 x t+h^4*planarFactor4 x t)+(h^5*planarFactor5 x t+h^6*planarFactor6 x t)))).trans (add_le_add ((abs_add_le (h^0*planarFactor0 x t) ((h^1*planarFactor1 x t+h^2*planarFactor2 x t))).trans (add_le_add (abs_hpow_mul_le hh (planarFactor0_bound hx ht) 0) ((abs_add_le (h^1*planarFactor1 x t) (h^2*planarFactor2 x t)).trans (add_le_add (abs_hpow_mul_le hh (planarFactor1_bound hx ht) 1) (abs_hpow_mul_le hh (planarFactor2_bound hx ht) 2))))) ((abs_add_le ((h^3*planarFactor3 x t+h^4*planarFactor4 x t)) ((h^5*planarFactor5 x t+h^6*planarFactor6 x t))).trans (add_le_add ((abs_add_le (h^3*planarFactor3 x t) (h^4*planarFactor4 x t)).trans (add_le_add (abs_hpow_mul_le hh (planarFactor3_bound hx ht) 3) (abs_hpow_mul_le hh (planarFactor4_bound hx ht) 4))) ((abs_add_le (h^5*planarFactor5 x t) (h^6*planarFactor6 x t)).trans (add_le_add (abs_hpow_mul_le hh (planarFactor5_bound hx ht) 5) (abs_hpow_mul_le hh (planarFactor6_bound hx ht) 6)))))))
    _ ≤ 210 := by norm_num

theorem planarResidual_bound {h x t : ℝ} (h0 : 0 ≤ h) (hh : h ≤ 1)
    (hx : |x| ≤ 2) (ht : |t| ≤ 2) :
    |planarResidual h x t| ≤ 210 * h^4 := by
  rw [planarResidual_eq_factor, abs_mul, abs_pow, abs_of_nonneg h0]
  have hb := planarResidualFactor_bound (show |h| ≤ 1 by simpa [abs_of_nonneg h0]) hx ht
  calc
    _ ≤ h^4*210 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- Algebraic midpoint gap of the exact square root along the ray through the cone. -/
def planarRay (h x : ℝ) : ℝ := (1+h*x)*planarP h x (-(1+h*x)/2)

theorem planarRay_gap (h : ℝ) :
    planarRay h (-1)+planarRay h 1-2*planarRay h 0 =
      h^3*(360-1440*h+75*h^2+17*h^4)/2160 := by
  unfold planarRay planarP
  ring

theorem planarRay_gap_lower {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ 1/8) :
    h^3/12 ≤ planarRay h (-1)+planarRay h 1-2*planarRay h 0 := by
  rw [planarRay_gap]
  -- The only negative term is bounded by the chosen width.
  have hb' : (180:ℝ) ≤ 360-1440*h+75*h^2+17*h^4 := by nlinarith [sq_nonneg h, pow_nonneg h0 4]
  have hm := mul_le_mul_of_nonneg_left hb' (pow_nonneg h0 3)
  linarith

end OrnsteinUhlenbeckTorsion
