module
public import problems.kucheriaviy_log_density.lean.CriticalFinite
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Filter Finset
open scoped Topology

/-- The completely multiplicative odd-only weight. -/
noncomputable def oddMulWeight (z : ℝ) : ℕ →* ℝ where
  toFun n := if Odd n then weight z n else 0
  map_one' := by simp [weight,Omega]
  map_mul' := by
    intro a b
    by_cases ha : Odd a <;> by_cases hb : Odd b
    · have hna : a≠0 := by intro h; simp [h] at ha
      have hnb : b≠0 := by intro h; simp [h] at hb
      simp only [ha,hb,ite_true,Nat.odd_mul, true_and]
      unfold weight
      rw [omega_mul hna hnb,pow_add,Nat.cast_mul]
      rw [div_mul_div_comm]
    · simp [Nat.odd_mul,ha,hb]
    · simp [Nat.odd_mul,ha,hb]
    · simp [Nat.odd_mul,ha,hb]

theorem oddMulWeight_apply_of_odd (z : ℝ) {a : ℕ} (h : Odd a) : oddMulWeight z a=weight z a := by simp [oddMulWeight,h]

theorem oddMulWeight_nonneg {z : ℝ} (hz : 0≤z) (a : ℕ) : 0≤oddMulWeight z a := by
  by_cases h : Odd a <;> simp [oddMulWeight,h,weight_nonneg hz]

theorem oddMulWeight_prime (z : ℝ) {p : ℕ} (hp : Nat.Prime p) (h2 : p≠2) : oddMulWeight z p=z/(p:ℝ) := by
  rw [oddMulWeight_apply_of_odd z (hp.odd_of_ne_two h2)]
  simp [weight,Omega,Nat.primeFactorsList_prime hp]

theorem oddMulWeight_two (z : ℝ) : oddMulWeight z 2=0 := by simp [oddMulWeight]

theorem oddMulWeight_prime_norm {p : ℕ} (hp : Nat.Prime p) : ‖oddMulWeight (5/2) p‖ < 1 := by
  by_cases h2 : p=2
  · simp [h2,oddMulWeight_two]
  · have hp3 : 3≤p := by have := hp.two_le; omega
    rw [Real.norm_eq_abs,abs_of_nonneg (oddMulWeight_nonneg (by norm_num) p),oddMulWeight_prime _ hp h2]
    apply (div_lt_iff₀ (by positivity : 0<(p:ℝ))).2
    simpa using lt_of_lt_of_le (show (5/2:ℝ)<3 by norm_num) (show (3:ℝ)≤p by exact_mod_cast hp3)

def primeSet (N : ℕ) : Finset ℕ := (range (N+1)).filter Nat.Prime

def mertensFactor (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹

def mertensProduct (N : ℕ) : ℝ := ∏ p∈primeSet N,mertensFactor p

def oddFactor (p : ℕ) : ℝ := (1-oddMulWeight (5/2) p)⁻¹

theorem odd_sum_euler_upper (N : ℕ) : oddWeightSum (5/2) N ≤ ∏ p∈primeSet N,oddFactor p := by
  classical
  let S := (Icc 1 N).filter Odd
  let P := range (N+1)
  let F : ℕ →* ℝ := oddMulWeight (5/2)
  have hfact : ∀ a∈S,a∈Nat.factoredNumbers P := by
    intro a ha
    obtain ⟨ha',hao⟩ := mem_filter.mp ha
    obtain ⟨h1,hN⟩ := mem_Icc.mp ha'
    apply Nat.mem_factoredNumbers_iff_forall_le.mpr
    exact ⟨by omega,fun p hp _ _ => mem_range.mpr (by omega)⟩
  let f : ↥S → Nat.factoredNumbers P := fun a => ⟨a.1,hfact a.1 a.2⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact congrArg (fun x : Nat.factoredNumbers P => (x:ℕ)) he
  let T := S.attach.map ⟨f,hf⟩
  have hEuler := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric (f:=F) oddMulWeight_prime_norm P
  have hsum : oddWeightSum (5/2) N = ∑ a∈T,F a := by
    unfold T
    rw [sum_map]
    change (∑ a∈S,weight (5/2) a)= ∑ a∈S.attach,F (f a)
    rw [←sum_attach S (weight (5/2))]
    apply sum_congr rfl
    intro a ha
    exact (oddMulWeight_apply_of_odd _ (mem_filter.mp a.2).2).symm
  rw [hsum]
  change _ ≤ ∏ p∈P with p.Prime,(1-F p)⁻¹
  rw [←hEuler.2.tsum_eq]
  exact hEuler.2.summable.sum_le_tsum T (fun a _ => oddMulWeight_nonneg (by norm_num) a)

theorem mertensFactor_pos {p : ℕ} (hp : 2≤p) : 0<mertensFactor p := by
  unfold mertensFactor
  apply inv_pos.mpr
  have hp' : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hi : (p:ℝ)⁻¹<1 := (inv_lt_one₀ (by positivity)).2 hp'
  linarith

theorem mertensFactor_one_le {p : ℕ} (hp : 2≤p) : 1≤mertensFactor p := by
  unfold mertensFactor
  have hp' : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hi : (p:ℝ)⁻¹<1 := (inv_lt_one₀ (by positivity)).2 hp'
  calc
    (1:ℝ)=1⁻¹ := by norm_num
    _≤(1-(p:ℝ)⁻¹)⁻¹ := inv_anti₀ (by linarith) (by linarith [inv_nonneg.mpr (by positivity : 0≤(p:ℝ))])

theorem oddFactor_pos {p : ℕ} (hp : Nat.Prime p) : 0<oddFactor p := by
  unfold oddFactor
  apply inv_pos.mpr
  have h := oddMulWeight_prime_norm hp
  rw [Real.norm_eq_abs,abs_of_nonneg (oddMulWeight_nonneg (by norm_num) p)] at h
  linarith

theorem oddFactor_le_six {p : ℕ} (hp : Nat.Prime p) : oddFactor p≤6 := by
  by_cases h2 : p=2
  · simp [h2,oddFactor,oddMulWeight_two]
  · have hp3 : 3≤p := by have := hp.two_le; omega
    have hp' : (3:ℝ)≤p := by exact_mod_cast hp3
    have hx : (5/2:ℝ)/(p:ℝ)≤5/6 := (div_le_iff₀ (by positivity)).2 (by linarith)
    unfold oddFactor
    rw [oddMulWeight_prime _ hp h2]
    calc
      _≤(1/6:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _=6 := by norm_num

theorem large_oddFactor_le {p : ℕ} (hp : Nat.Prime p) (hl : 7≤p) : oddFactor p≤mertensFactor p^3 := by
  have hp' : (7:ℝ)≤p := by exact_mod_cast hl
  let t : ℝ := (p:ℝ)⁻¹
  have ht0 : 0<t := by unfold t; positivity
  have ht : t≤1/7 := by simpa [t,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7) hp'
  have haux : (1-t)^3≤1-(5/2)*t := by
    have h₁ : 0≤t*(1/2-3*t) := mul_nonneg ht0.le (by linarith)
    have h₂ : 0≤t^3 := by positivity
    nlinarith only [h₁,h₂]
  unfold oddFactor mertensFactor
  rw [oddMulWeight_prime _ hp (by omega),div_eq_mul_inv,inv_pow]
  change (1-(5/2)*t)⁻¹≤((1-t)^3)⁻¹
  exact inv_anti₀ (pow_pos (by linarith : 0<1-t) 3) haux

/-- Uniform cubic upper bound of the odd Euler product by the ordinary Mertens product. -/
theorem odd_euler_bound (N : ℕ) : ∏ p∈primeSet N,oddFactor p ≤ 6^6 * mertensProduct N^3 := by
  classical
  let c (p : ℕ) : ℝ := if p≤5 then 6 else 1
  have hlocal : ∀ p∈primeSet N,oddFactor p≤c p*mertensFactor p^3 := by
    intro p hp
    have hpr := (mem_filter.mp hp).2
    by_cases hsmall : p≤5
    · simp only [c,hsmall,ite_true]
      have h := oddFactor_le_six hpr
      have hm : (1:ℝ)≤mertensFactor p^3 := one_le_pow₀ (mertensFactor_one_le hpr.two_le)
      linarith
    · simp only [c,hsmall,ite_false,one_mul]
      have h7 : 7≤p := by
        by_contra! h6
        have he : p=6 := by omega
        subst p
        norm_num at hpr
      exact large_oddFactor_le hpr h7
  have hc : ∏ p∈primeSet N,c p ≤ (6:ℝ)^6 := by
    have he : ∏ p∈primeSet N,c p = ∏ _p∈(primeSet N).filter (·≤5),(6:ℝ) := (prod_filter (s:=primeSet N) (·≤5) (fun _=>(6:ℝ))).symm
    rw [he,prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    have hsub : (primeSet N).filter (·≤5) ⊆ range 6 := fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
    simpa using card_le_card hsub
  calc
    _≤∏ p∈primeSet N,c p*mertensFactor p^3 := Finset.prod_le_prod₀ (fun p hp => (oddFactor_pos (mem_filter.mp hp).2).le) hlocal
    _=(∏ p∈primeSet N,c p)*mertensProduct N^3 := by unfold mertensProduct; rw [prod_mul_distrib,prod_pow]
    _≤_ := mul_le_mul_of_nonneg_right hc (pow_nonneg (prod_nonneg (fun p hp => (mertensFactor_pos (mem_filter.mp hp).2.two_le).le)) _)

/-- The sole analytic input here is an eventual upper bound for the reciprocal
Mertens product, which follows directly from Kucheriaviy's Lemma 7.1
(Rosser–Schoenfeld Theorem 8): ∏_{p≤x}(1−1/p)⁻¹ ≤ e^γ log x(1+2/log²x)
for x≥286. Taking any fixed C>e^γ gives the stated eventual bound.
The proof below assumes no uniform Selberg–Delange estimate for the odd weights. -/
theorem odd_large_weight_O_cubic_from_bound {M : ℝ} (hM : 0<M)
    (hMertens : ∀ᶠ N : ℕ in atTop, mertensProduct N ≤ M*Real.log (N:ℝ)) :
    ∃ C>0, ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N ≤ C*((dyad N:ℝ)+1)^3 := by
  refine ⟨6^6*M^3*(Real.log 2)^3,by positivity,?_⟩
  filter_upwards [hMertens,eventually_ge_atTop (2:ℕ)] with N hm hN
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlog : Real.log (N:ℝ)≤((dyad N:ℝ)+1)*Real.log 2 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    have hr : (N:ℝ)<(2:ℝ)^(dyad N+1) := by exact_mod_cast h
    have hz := Real.log_le_log (by positivity : 0<(N:ℝ)) hr.le
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hz
    exact hz
  have hMbound : mertensProduct N≤M*(((dyad N:ℝ)+1)*Real.log 2) := hm.trans (mul_le_mul_of_nonneg_left hlog hM.le)
  have hMpos : 0≤mertensProduct N := prod_nonneg (fun p hp => (mertensFactor_pos (mem_filter.mp hp).2.two_le).le)
  calc
    _≤∏ p∈primeSet N,oddFactor p := odd_sum_euler_upper N
    _≤6^6*mertensProduct N^3 := odd_euler_bound N
    _≤6^6*(M*(((dyad N:ℝ)+1)*Real.log 2))^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMpos hMbound _) (by positivity)
    _=_ := by ring

theorem odd_large_weight_O_cubic {M : ℝ} (hM : 0<M)
    (hMertens : Tendsto (fun N : ℕ => mertensProduct N / Real.log (N:ℝ)) atTop (𝓝 M)) :
    ∃ C>0, ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N ≤ C*((dyad N:ℝ)+1)^3 := by
  apply odd_large_weight_O_cubic_from_bound (show 0<M+1 by linarith)
  filter_upwards [(tendsto_order.1 hMertens).2 (M+1) (by linarith),eventually_ge_atTop (2:ℕ)] with N hm hN
  have hl := Real.log_pos (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega))
  exact ((div_lt_iff₀ hl).1 hm).le

end
end Kucheriaviy
