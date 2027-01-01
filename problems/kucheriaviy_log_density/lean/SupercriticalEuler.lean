module
public import problems.kucheriaviy_log_density.lean.CriticalEulerTail
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter
open scoped Topology

/-- Twist the odd-only completely multiplicative weight by n^(-α). -/
noncomputable def oddTwistedWeight (z α : ℝ) : ℕ →* ℝ where
  toFun n := oddMulWeight z n * (n:ℝ)^(-α)
  map_one' := by simp
  map_mul' := by
    intro a b
    change oddMulWeight z (a*b) * ((a*b:ℕ):ℝ)^(-α) =
      (oddMulWeight z a * (a:ℝ)^(-α)) * (oddMulWeight z b * (b:ℝ)^(-α))
    rw [map_mul, Nat.cast_mul, Real.mul_rpow (by positivity : 0≤(a:ℝ)) (by positivity : 0≤(b:ℝ))]
    ring

theorem oddTwistedWeight_nonneg {z α : ℝ} (hz : 0≤z) (n : ℕ) :
    0≤oddTwistedWeight z α n :=
  mul_nonneg (oddMulWeight_nonneg hz n) (Real.rpow_nonneg (by positivity) _)

theorem oddTwistedWeight_prime (z α : ℝ) {p : ℕ} (hp : Nat.Prime p) (h2 : p≠2) :
    oddTwistedWeight z α p = z * (p:ℝ)^(-(1+α)) := by
  change oddMulWeight z p * (p:ℝ)^(-α) = _
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp.pos
  rw [oddMulWeight_prime z hp h2, div_eq_mul_inv, mul_assoc,
    ←Real.rpow_neg_one (p:ℝ), ←Real.rpow_add hp0]
  congr 2
  ring

theorem oddTwistedWeight_two (z α : ℝ) : oddTwistedWeight z α 2=0 := by
  change oddMulWeight z 2 * (2:ℝ)^(-α)=0
  rw [oddMulWeight_two, zero_mul]

/-- Each twisted prime weight is nonnegative, bounded by the summable
majorant Z p^(-1-α), and stays uniformly below one. -/
theorem oddTwisted_prime_bounds {α Z z : ℝ} (hα : 0<α) (hZ : 0<Z)
    (hz : 0≤z) (hzZ : z≤Z) {p : ℕ} (hp : Nat.Prime p) :
    0≤oddTwistedWeight z α p ∧
      oddTwistedWeight z α p≤Z*(p:ℝ)^(-(1+α)) ∧
      oddTwistedWeight z α p≤Z*(3:ℝ)^(-(1+α)) := by
  refine ⟨oddTwistedWeight_nonneg hz p, ?_, ?_⟩
  · by_cases h2 : p=2
    · rw [h2, oddTwistedWeight_two]
      positivity
    · rw [oddTwistedWeight_prime z α hp h2]
      exact mul_le_mul_of_nonneg_right hzZ (Real.rpow_nonneg (by positivity) _)
  · by_cases h2 : p=2
    · rw [h2, oddTwistedWeight_two]
      positivity
    · have hp3 : 3≤p := by have := hp.two_le; omega
      have hp3' : (3:ℝ)≤p := by exact_mod_cast hp3
      rw [oddTwistedWeight_prime z α hp h2]
      calc
        _ ≤ Z*(p:ℝ)^(-(1+α)) := mul_le_mul_of_nonneg_right hzZ (Real.rpow_nonneg (by positivity) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hp3' (by linarith)) hZ.le

theorem oddTwisted_rho_lt_one {α Z : ℝ} (hZ3 : Z < (3:ℝ)^(1+α)) :
    Z*(3:ℝ)^(-(1+α))<1 := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤3), ←div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3) _)).2 (by simpa using hZ3)

/-- A finite odd twisted sum is bounded by the Euler product over primes ≤N. -/
theorem oddTwisted_sum_euler_upper {α Z z : ℝ} (hα : 0<α) (hZ : 0<Z)
    (hZ3 : Z < (3:ℝ)^(1+α)) (hz : 0≤z) (hzZ : z≤Z) (N : ℕ) :
    (∑ a∈(Icc 1 N).filter Odd, oddTwistedWeight z α a) ≤
      ∏ p∈primeSet N, (1-oddTwistedWeight z α p)⁻¹ := by
  classical
  let S := (Icc 1 N).filter Odd
  let P := range (N+1)
  let F : ℕ →* ℝ := oddTwistedWeight z α
  have hnorm : ∀ p : ℕ, Nat.Prime p → ‖F p‖ < 1 := by
    intro p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (oddTwistedWeight_nonneg hz p)]
    exact (oddTwisted_prime_bounds hα hZ hz hzZ hp).2.2.trans_lt (oddTwisted_rho_lt_one hZ3)
  have hfact : ∀ a∈S, a∈Nat.factoredNumbers P := by
    intro a ha
    obtain ⟨ha',_⟩ := mem_filter.mp ha
    obtain ⟨h1,hN⟩ := mem_Icc.mp ha'
    apply Nat.mem_factoredNumbers_iff_forall_le.mpr
    exact ⟨by omega, fun p hp _ _ => mem_range.mpr (by omega)⟩
  let f : ↥S → Nat.factoredNumbers P := fun a => ⟨a.1,hfact a.1 a.2⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact congrArg (fun x : Nat.factoredNumbers P => (x:ℕ)) he
  let T := S.attach.map ⟨f,hf⟩
  have hEuler := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric (f:=F) (fun hp => hnorm _ hp) P
  have hsum : (∑ a∈S, F a) = ∑ a∈T, F a := by
    unfold T
    rw [sum_map, ←sum_attach S F]; rfl
  change (∑ a∈S,F a) ≤ ∏ p∈P with p.Prime,(1-F p)⁻¹
  rw [hsum, ←hEuler.2.tsum_eq]
  exact hEuler.2.summable.sum_le_tsum T (fun a _ => oddTwistedWeight_nonneg hz a)

/-- The inverse geometric factor has a uniform exponential majorant. -/
theorem inv_one_sub_le_exp_of_bound {q ρ : ℝ} (hq : 0≤q) (hqr : q≤ρ) (hr : ρ<1) :
    (1-q)⁻¹≤Real.exp (q/(1-ρ)) := by
  have hq1 : 0<1-q := by linarith
  have hr1 : 0<1-ρ := by linarith
  calc
    (1-q)⁻¹ = 1+q/(1-q) := by field_simp [hq1.ne']; ring
    _≤1+q/(1-ρ) := add_le_add_right (div_le_div_of_nonneg_left hq hr1 (by linarith : 1-ρ≤1-q)) 1
    _≤_ := by linarith [Real.add_one_le_exp (q/(1-ρ))]

/-- A summable majorant on prime weights supplies a single finite constant
for every finite Euler product in the whole bounded parameter interval. -/
theorem oddTwisted_euler_uniform_bound {α Z : ℝ} (hα : 0<α) (hZ : 0<Z)
    (hZ3 : Z < (3:ℝ)^(1+α)) :
    ∃ C>0, ∀ z : ℝ, 0≤z → z≤Z → ∀ N : ℕ,
      (∏ p∈primeSet N, (1-oddTwistedWeight z α p)⁻¹) ≤ C := by
  let ρ := Z*(3:ℝ)^(-(1+α))
  let M := Z/(1-ρ)
  let b : ℕ → ℝ := fun n => (n:ℝ)^(-(1+α))
  have hr : ρ<1 := oddTwisted_rho_lt_one hZ3
  have hr1 : 0<1-ρ := by linarith
  have hM : 0≤M := div_nonneg hZ.le hr1.le
  have hsum : Summable b := Real.summable_nat_rpow.mpr (by linarith)
  have hb (n : ℕ) : 0≤b n := Real.rpow_nonneg (by positivity) _
  refine ⟨Real.exp (M*(∑' n, b n)), Real.exp_pos _, ?_⟩
  intro z hz hzZ N
  have hlocal (p : ℕ) (hp : p∈primeSet N) :
      (1-oddTwistedWeight z α p)⁻¹ ≤ Real.exp (M*b p) := by
    have hp' := (mem_filter.mp hp).2
    obtain ⟨h0,hbnd,hρ⟩ := oddTwisted_prime_bounds hα hZ hz hzZ hp'
    refine (inv_one_sub_le_exp_of_bound h0 hρ hr).trans (Real.exp_le_exp.mpr ?_)
    calc
      _≤(Z*b p)/(1-ρ) := div_le_div_of_nonneg_right hbnd hr1.le
      _=M*b p := by unfold M; ring
  calc
    _≤∏ p∈primeSet N, Real.exp (M*b p) := Finset.prod_le_prod₀ (fun p hp => by
      have h : oddTwistedWeight z α p ≤ ρ :=
        (oddTwisted_prime_bounds hα hZ hz hzZ (mem_filter.mp hp).2).2.2
      exact inv_nonneg.mpr (by linarith)) hlocal
    _=Real.exp (∑ p∈primeSet N, M*b p) := (Real.exp_sum _ _).symm
    _=Real.exp (M*(∑ p∈primeSet N, b p)) := by rw [Finset.mul_sum]
    _≤_ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun n _=>hb n)) hM)

/-- Uniform power bound for the odd harmonic mass in a bounded supercritical
neighborhood. Only the convergent p-series theorem from Mathlib is used. -/
theorem oddWeightSum_power_bound {α Z : ℝ} (hα : 0<α) (hZ : 0<Z)
    (hZ3 : Z < (3:ℝ)^(1+α)) :
    ∃ C>0, ∀ z : ℝ, 0≤z → z≤Z → ∀ N : ℕ,
      oddWeightSum z N ≤ C*(N:ℝ)^α := by
  obtain ⟨C,hC,hbound⟩ := oddTwisted_euler_uniform_bound hα hZ hZ3
  refine ⟨C,hC,?_⟩
  intro z hz hzZ N
  let S := (Icc 1 N).filter Odd
  have hf : (∑ a∈S, oddTwistedWeight z α a) ≤ C :=
    (oddTwisted_sum_euler_upper hα hZ hZ3 hz hzZ N).trans (hbound z hz hzZ N)
  change (∑ a∈S, weight z a) ≤ C*(N:ℝ)^α
  calc
    _≤(∑ a∈S, oddTwistedWeight z α a)*(N:ℝ)^α := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨haI,hao⟩ := mem_filter.mp ha
      obtain ⟨ha1,haN⟩ := mem_Icc.mp haI
      have ha0 : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
      have hid : oddTwistedWeight z α a*(a:ℝ)^α=weight z a := by
        change (oddMulWeight z a*(a:ℝ)^(-α))*(a:ℝ)^α=weight z a
        rw [mul_assoc, ←Real.rpow_add ha0, oddMulWeight_apply_of_odd z hao]
        simp
      rw [←hid]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha0.le (by exact_mod_cast haN) hα.le)
        (oddTwistedWeight_nonneg hz a)
    _≤_ := mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg (by positivity) _)

/-- There is a strict exponent gap between the odd-prime convergence threshold
and the exponent of the dyadic top term whenever z₀>2. -/
theorem exists_supercritical_exponents {z₀ : ℝ} (hz : 2<z₀) :
    ∃ α β : ℝ, 0<α ∧ α<β ∧ z₀<(3:ℝ)^(1+α) ∧ (2:ℝ)^β<z₀/2 := by
  let b := Real.logb 2 (z₀/2)
  let a := Real.logb 3 z₀ - 1
  have hb : 0<b := Real.logb_pos (by norm_num : (1:ℝ)<2) (by linarith : 1<z₀/2)
  have h2b : (2:ℝ)^b=z₀/2 := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have h3a : (3:ℝ)^(1+a)=z₀ := by
    change (3:ℝ)^(1+(Real.logb 3 z₀-1))=z₀
    rw [show 1+(Real.logb 3 z₀-1)=Real.logb 3 z₀ by ring]
    exact Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have h3b : z₀<(3:ℝ)^(1+b) := by
    calc
      z₀=2*(z₀/2) := by ring
      _=(2:ℝ)^(1+b) := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one, h2b]
      _<_ := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)
  have hab : a<b := by
    by_contra! h
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) (show 1+b≤1+a by linarith)
    rw [h3a] at hh
    exact (not_le_of_gt h3b) hh
  let α := (max 0 a + b)/2
  let β := (α+b)/2
  have hm : max 0 a<b := max_lt_iff.mpr ⟨hb,hab⟩
  have hα : 0<α := by dsimp [α]; linarith [le_max_left (0:ℝ) a]
  have haα : a<α := by dsimp [α]; linarith [le_max_right (0:ℝ) a]
  have hαb : α<b := by dsimp [α]; linarith
  refine ⟨α,β,hα,?_,?_,?_⟩
  · dsimp [β]; linarith
  · rw [←h3a]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  · rw [←h2b]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by dsimp [β]; linarith)

end
end Kucheriaviy
