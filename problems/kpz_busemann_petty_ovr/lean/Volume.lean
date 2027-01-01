module
public import problems.kpz_busemann_petty_ovr.lean.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
open scoped ENNReal InnerProductSpace Nat
open Set MeasureTheory Module Finset

namespace KPZ

noncomputable def ballConst (n : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ n / Real.Gamma ((n:ℝ)/2+1)

theorem ballConst_pos (n : ℕ) : 0<ballConst n := by
  unfold ballConst
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))

theorem measurable_cube (n : ℕ) (r : ℝ) : MeasurableSet (cube n r) := by
  have he : cube n r = ⋂ i : Fin n, {x : E n | |x i| ≤ r} := by
    ext x; simp [cube]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (by fun_prop) measurable_const

theorem volume_cube (n : ℕ) {r : ℝ} (hr : 0≤r) :
    volume (cube n r)=ENNReal.ofReal ((2*r)^n) := by
  rw [←(PiLp.volume_preserving_toLp (Fin n)).measure_preimage (measurable_cube n r).nullMeasurableSet]
  have he : (WithLp.toLp 2 : (Fin n → ℝ) → E n) ⁻¹' cube n r =
      Set.pi Set.univ (fun _ : Fin n => Set.Icc (-r) r) := by
    ext x
    simp [cube,abs_le]
    constructor
    · intro h; exact ⟨fun i => (h i).1,fun i => (h i).2⟩
    · rintro ⟨h₁,h₂⟩ i; exact ⟨h₁ i,h₂ i⟩
  rw [he,volume_pi_pi]
  simp only [Real.volume_Icc,sub_neg_eq_add,←two_mul,prod_const,card_univ,Fintype.card_fin]
  rw [←ENNReal.ofReal_pow (by positivity : 0≤2*r)]

theorem ball_volume {n : ℕ} (hn : 0<n) (x : E n) {r : ℝ} (hr : 0≤r) :
    volume (Metric.closedBall x r)=ENNReal.ofReal (r^n*ballConst n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [EuclideanSpace.volume_closedBall,Fintype.card_fin,←ENNReal.ofReal_pow hr,
    ←ENNReal.ofReal_mul (pow_nonneg hr _)]
  rfl

theorem plane_finrank {n : ℕ} {u : E n} (hu : ‖u‖=1) :
    finrank ℝ (plane u)=n-1 := by
  have hu0 : u≠0 := by intro h; simp [h] at hu
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu0,finrank_euclideanSpace,Fintype.card_fin] at h
  unfold plane
  omega

theorem plane_ball_volume {n : ℕ} (hn : 2≤n) {u : E n} (hu : ‖u‖=1)
    (x : plane u) {r : ℝ} (hr : 0≤r) :
    volume (Metric.closedBall x r)=ENNReal.ofReal (r^(n-1)*ballConst (n-1)) := by
  have : Nontrivial (plane u) := Module.nontrivial_of_finrank_pos (R:=ℝ) (by rw [plane_finrank hu]; omega)
  rw [InnerProductSpace.volume_closedBall,plane_finrank hu,←ENNReal.ofReal_pow hr,
    ←ENNReal.ofReal_mul (pow_nonneg hr _)]
  rfl

theorem central_ball_section {n : ℕ} (hn : 2≤n) {u : E n} (hu : ‖u‖=1)
    {r : ℝ} (hr : 0≤r) :
    volume (Subtype.val ⁻¹' ball n r : Set (plane u)) =
      ENNReal.ofReal (r^(n-1)*ballConst (n-1)) := by
  have he : (Subtype.val ⁻¹' ball n r : Set (plane u)) = Metric.closedBall 0 r := by
    ext x; simp [ball,Metric.mem_closedBall,dist_eq_norm]
  rw [he,plane_ball_volume hn hu _ hr]

theorem ballConst_even (k : ℕ) :
    ballConst (2*k)=Real.pi^k/(k ! : ℝ) := by
  unfold ballConst
  rw [pow_mul,Real.sq_sqrt Real.pi_pos.le]
  congr 1
  have he : ((2*k:ℕ):ℝ)/2+1 = (k:ℝ)+1 := by push_cast; ring
  rw [he]
  exact Real.Gamma_nat_eq_factorial k

theorem factorial_bound (k : ℕ) :
    (k:ℝ)^k/(k ! : ℝ) ≤ (3:ℝ)^k := by
  calc
    _ ≤ Real.exp (k:ℝ) := Real.pow_div_factorial_le_exp (k:ℝ) (show 0≤(k:ℝ) by exact_mod_cast Nat.zero_le k) k
    _ = (Real.exp 1)^k := by rw [←Real.exp_nat_mul,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

/-- Uniform elementary estimate for even-dimensional ball volumes. -/
theorem ballConst_scaled_le (k : ℕ) (hk : 0<k) (r : ℝ) (_hr : 0≤r) :
    r^(2*k)*ballConst (2*k) ≤ (r^2*12/(k:ℝ))^k := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  rw [ballConst_even,pow_mul]
  have he : (r^2)^k*(Real.pi^k/(k ! : ℝ)) =
      (r^2*Real.pi/(k:ℝ))^k*((k:ℝ)^k/(k ! : ℝ)) := by
    rw [div_pow,mul_pow]
    field_simp [hk0]
  rw [he]
  calc
    _ ≤ (r^2*Real.pi/(k:ℝ))^k*(3:ℝ)^k :=
      mul_le_mul_of_nonneg_left (factorial_bound k) (by positivity)
    _ = (r^2*Real.pi/(k:ℝ)*3)^k := by rw [mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      have h := mul_le_mul_of_nonneg_left Real.pi_le_four (sq_nonneg r)
      calc
        _ = (r^2*Real.pi*3)/(k:ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [h]) (by positivity)

theorem small_ball_volume (m : ℕ) (hm : 0<m) :
    volume (ball (400*m^2) 4)≤ENNReal.ofReal ((2:ℝ)^(400*m^2)/4) := by
  let k := 200*m^2
  have hk : 200≤k := by
    have hm1 : 1≤m^2 := by
      have hp : 0<m^2 := pow_pos hm _
      omega
    dsimp [k]; omega
  have hk0 : 0<k := by omega
  have hn : 400*m^2=2*k := by dsimp [k]; omega
  unfold ball
  rw [ball_volume (by omega) _ (by norm_num),hn]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((4:ℝ)^2*12/(k:ℝ))^k := ballConst_scaled_le k hk0 4 (by norm_num)
    _ ≤ 1^k := by
      apply pow_le_pow_left₀ (by positivity)
      apply (div_le_one (by exact_mod_cast hk0)).2
      have hk' : (200:ℝ)≤k := by exact_mod_cast hk
      norm_num
      linarith
    _ = 1 := one_pow _
    _ ≤ (2:ℝ)^(2*k)/4 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).2
      calc
        (1:ℝ)*4 = (2:ℝ)^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem enclosing_ball_volume (m : ℕ) (hm : 0<m) :
    volume (ball (400*m^2) (20*(m:ℝ)))≤ENNReal.ofReal ((3:ℝ)^(400*m^2)*(2:ℝ)^(400*m^2)) := by
  let k := 200*m^2
  have hk : 0<k := by dsimp [k]; positivity
  have hn : 400*m^2=2*k := by dsimp [k]; omega
  have hk' : (k:ℝ)=200*(m:ℝ)^2 := by dsimp [k]; push_cast; ring
  have hm0 : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  unfold ball
  rw [ball_volume (by omega) _ (by positivity),hn]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((20*(m:ℝ))^2*12/(k:ℝ))^k := ballConst_scaled_le k hk _ (by positivity)
    _ = (24:ℝ)^k := by rw [hk']; congr 1; field_simp [hm0]; ring
    _ ≤ (36:ℝ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((3:ℝ)^2*(2:ℝ)^2)^k := by norm_num
    _ = _ := by rw [mul_pow,←pow_mul,←pow_mul]

/-- The ratio of adjacent ball volumes in the chosen dimensions exceeds m.
This uses only the log-convexity and recurrence of Gamma, already in mathlib. -/
theorem ballConst_ratio (m : ℕ) (hm : 0<m) :
    (m:ℝ)*ballConst (400*m^2)≤ballConst (400*m^2-1) := by
  let k := 200*m^2
  have hk : 0<k := by dsimp [k]; positivity
  have hn : 400*m^2=2*k := by dsimp [k]; omega
  have hk' : (k:ℝ)=200*(m:ℝ)^2 := by dsimp [k]; push_cast; ring
  have hk0 : 0<(k:ℝ) := by exact_mod_cast hk
  let G := Real.Gamma (k:ℝ)
  let H := Real.Gamma ((k:ℝ)+1)
  let J := Real.Gamma ((k:ℝ)+1/2)
  have hG : 0<G := Real.Gamma_pos_of_pos hk0
  have hH : 0<H := Real.Gamma_pos_of_pos (by positivity)
  have hJ : 0<J := Real.Gamma_pos_of_pos (by positivity)
  have hrec : H=(k:ℝ)*G := Real.Gamma_add_one hk0.ne'
  have hg := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s:=(k:ℝ)) (t:=(k:ℝ)+1) (a:=1/2) (b:=1/2) hk0 (by positivity)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1/2:ℝ)*(k:ℝ)+(1/2)*((k:ℝ)+1)=(k:ℝ)+1/2 by ring,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hg
  have hgsq : J^2≤G*H := by
    have h := pow_le_pow_left₀ hJ.le hg 2
    rw [mul_pow,Real.sq_sqrt hG.le,Real.sq_sqrt hH.le] at h
    exact h
  have hmπ : (m:ℝ)^2*Real.pi≤(k:ℝ) := by
    rw [hk']
    have h := mul_le_mul_of_nonneg_left Real.pi_le_four (sq_nonneg (m:ℝ))
    nlinarith [sq_nonneg (m:ℝ)]
  have hs : ((m:ℝ)*Real.sqrt Real.pi*J)^2≤H^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le]
    calc
      _ ≤ ((m:ℝ)^2*Real.pi)*(G*H) := mul_le_mul_of_nonneg_left hgsq (by positivity)
      _ ≤ (k:ℝ)*(G*H) := mul_le_mul_of_nonneg_right hmπ (by positivity)
      _=H^2 := by rw [←mul_assoc,←hrec]; ring
  have hratio : (m:ℝ)*Real.sqrt Real.pi*J≤H :=
    (sq_le_sq₀ (by positivity) hH.le).1 hs
  rw [hn]
  have he : ballConst (2*k)=Real.sqrt Real.pi^(2*k-1)*Real.sqrt Real.pi/H := by
    unfold ballConst H
    rw [←pow_succ,show 2*k-1+1=2*k by omega]
    congr 1
    push_cast; ring
  have ho : ballConst (2*k-1)=Real.sqrt Real.pi^(2*k-1)/J := by
    unfold ballConst J
    congr 1
    rw [Nat.cast_sub (by omega : 1≤2*k)]
    push_cast; ring
  rw [he,ho]
  apply (le_div_iff₀ hJ).2
  calc
    _=Real.sqrt Real.pi^(2*k-1)*((m:ℝ)*Real.sqrt Real.pi*J/H) := by ring
    _≤Real.sqrt Real.pi^(2*k-1)*1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hH).2 hratio) (by positivity)
    _=_ := mul_one _

/-- Every positive-radius Euclidean ball in dimension at least two has a
ball as an intersection-body witness: all its radial values equal the
central hyperplane section volumes of a suitably rescaled ball. -/
theorem ball_section_radius {n : ℕ} (hn : 2≤n) {R : ℝ} (hR : 0<R) :
    ∃ a : ℝ, 0<a ∧ ∀ u : E n, ‖u‖=1 →
      volume (Subtype.val ⁻¹' ball n a : Set (plane u)) = ENNReal.ofReal R := by
  let b := ballConst (n-1)
  have hb : 0<b := ballConst_pos _
  let a := (R/b) ^ (1/((n-1:ℕ):ℝ))
  have ha : 0<a := Real.rpow_pos_of_pos (div_pos hR hb) _
  refine ⟨a,ha,?_⟩
  intro u hu
  rw [central_ball_section hn hu ha.le]
  change ENNReal.ofReal (a^(n-1)*b)=ENNReal.ofReal R
  congr 1
  have hn0 : ((n-1:ℕ):ℝ)≠0 := by exact_mod_cast (show n-1≠0 by omega)
  dsimp [a]
  rw [←Real.rpow_mul_natCast (div_nonneg hR.le hb.le),one_div_mul_cancel hn0,Real.rpow_one,div_mul_cancel₀ _ hb.ne']

end KPZ
