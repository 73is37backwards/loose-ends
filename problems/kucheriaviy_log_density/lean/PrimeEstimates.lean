module
public import problems.kucheriaviy_log_density.lean.RoughShell
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset

def primesLE (x : ℝ) : Finset ℕ := (Icc 1 ⌊x⌋₊).filter Nat.Prime

def primeRecip (x : ℝ) : ℝ := ∑ p ∈ primesLE x,(p:ℝ)⁻¹

def primeLogSum (x : ℝ) : ℝ := ∑ p ∈ primesLE x, Real.log p / p

/-- Rosser–Schoenfeld (1962), pp. 65 and 70, Theorems 5, 6, equations
(3.17), (3.18), and Corollary (3.24). We only use their two-sided reciprocal
bound for x ≥ 319 (weaker than 286), and their logarithm-weighted upper bound. -/
structure RosserSchoenfeldBounds : Prop where
  reciprocal : ∃ B : ℝ, ∀ x : ℝ, 319 ≤ x →
    |primeRecip x - (Real.log (Real.log x)+B)| ≤ 1/(2*(Real.log x)^2)
  logarithmic : ∀ x : ℝ, 1 < x → primeLogSum x ≤ Real.log x

theorem mem_primesLE {x : ℝ} {p : ℕ} : p ∈ primesLE x ↔ p.Prime ∧ (p:ℝ) ≤ x := by
  constructor
  · intro hp
    obtain ⟨hp',hP⟩ := mem_filter.mp hp
    exact ⟨hP,(Nat.le_floor_iff' hP.ne_zero).mp (mem_Icc.mp hp').2⟩
  · rintro ⟨hp,hpx⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hp.two_le; omega,Nat.le_floor hpx⟩,hp⟩

theorem primesLE_mono : Monotone primesLE := by
  intro x y h p hp
  obtain ⟨hP,hpx⟩ := mem_primesLE.mp hp
  exact mem_primesLE.mpr ⟨hP,hpx.trans h⟩

theorem primeRecip_interval_le (rs : RosserSchoenfeldBounds) {l u : ℝ}
    (hl : 319 ≤ l) (hlu : l ≤ u) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ l < (p:ℝ) ∧ (p:ℝ) ≤ u) :
    ∑ p ∈ P,(p:ℝ)⁻¹ ≤ Real.log (Real.log u)-Real.log (Real.log l)+1/(Real.log l)^2 := by
  classical
  have hsub : P ⊆ primesLE u \ primesLE l := by
    intro p hp
    obtain ⟨hpr,hpl,hpu⟩ := hP p hp
    exact mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨hpr,hpu⟩,fun h => (not_le_of_gt hpl) (mem_primesLE.mp h).2⟩
  have hs : ∑ p ∈ primesLE u \ primesLE l,(p:ℝ)⁻¹ = primeRecip u-primeRecip l := by
    have he := sum_sdiff (f:=fun p : ℕ => (p:ℝ)⁻¹) (primesLE_mono hlu)
    unfold primeRecip
    linarith
  obtain ⟨B,hB⟩ := rs.reciprocal
  obtain ⟨hll,hlu'⟩ := abs_le.mp (hB l hl)
  obtain ⟨hul,huu⟩ := abs_le.mp (hB u (hl.trans hlu))
  have hlpos : 0 < Real.log l := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (by linarith : 0<l) hlu
  have herr : 1/(2*(Real.log u)^2) ≤ 1/(2*(Real.log l)^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (Real.log u-Real.log l), mul_nonneg hlpos.le (sub_nonneg.mpr hlog)]
  have herr2 : 1/(2*(Real.log l)^2)+1/(2*(Real.log l)^2)=1/(Real.log l)^2 := by
    field_simp [hlpos.ne']
    ring
  calc
    _ ≤ ∑ p ∈ primesLE u \ primesLE l,(p:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
    _ = _ := hs
    _ ≤ _ := by linarith

theorem primeRecip_interval_linear (rs : RosserSchoenfeldBounds) {l u : ℝ}
    (hl : 319 ≤ l) (hlu : l ≤ u) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ l < (p:ℝ) ∧ (p:ℝ) ≤ u) :
    ∑ p ∈ P,(p:ℝ)⁻¹ ≤ (Real.log u-Real.log l)/Real.log l + 1/(Real.log l)^2 := by
  have hll : 0 < Real.log l := Real.log_pos (by linarith)
  have hlu' : 0 < Real.log u := Real.log_pos (by linarith)
  have h := Real.log_le_sub_one_of_pos (div_pos hlu' hll)
  rw [Real.log_div hlu'.ne' hll.ne'] at h
  have hh : Real.log (Real.log u)-Real.log (Real.log l) ≤ (Real.log u-Real.log l)/Real.log l := by
    rw [sub_div,div_self hll.ne']
    exact h
  exact (primeRecip_interval_le rs hl hlu P hP).trans (add_le_add hh (le_refl _))

theorem shellPrimes_recip_le (rs : RosserSchoenfeldBounds) (Y M N K c : ℕ)
    (hM : 1 < M) (hMN : M ≤ N) (hK : 0 < K) (hc : 0 < c)
    (hlog : Real.log 319 ≤ Real.log (M:ℝ)/K) :
    ∑ p ∈ shellPrimes Y M N K c,(p:ℝ)⁻¹ ≤
      (Real.log N - Real.log M)/(Real.log M/K) + 1/(Real.log M/K)^2 := by
  classical
  let P := shellPrimes Y M N K c
  let v : ℝ := Real.log M / K
  let l : ℝ := max ((M:ℝ)/c) (Real.exp v)
  let u : ℝ := (N:ℝ)/c
  have hc0 : 0 < (c:ℝ) := by exact_mod_cast hc
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hK0 : 0 < (K:ℝ) := by exact_mod_cast hK
  have hv : 0 < v := div_pos (Real.log_pos (by exact_mod_cast hM)) hK0
  have hl : 319 ≤ l := by
    calc
      (319:ℝ) = Real.exp (Real.log 319) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp v := Real.exp_le_exp.mpr hlog
      _ ≤ l := le_max_right _ _
  have hlogl : v ≤ Real.log l := by
    have h := Real.log_le_log (Real.exp_pos v) (le_max_right ((M:ℝ)/c) (Real.exp v))
    rw [Real.log_exp] at h
    exact h
  have hlogl0 : 0 < Real.log l := hv.trans_le hlogl
  have hu0 : 0 < u := div_pos hN0 hc0
  have hdelta : 0 ≤ Real.log (N:ℝ) - Real.log M := sub_nonneg.mpr
    (Real.log_le_log hM0 (by exact_mod_cast hMN))
  have hplu (p : ℕ) (hp : p ∈ P) : p.Prime ∧ l < (p:ℝ) ∧ (p:ℝ) ≤ u := by
    obtain ⟨hp',hpow,hlo,hhi⟩ := mem_filter.mp hp
    have hpP : p.Prime := (mem_filter.mp hp').2
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpP.pos
    have hlogs : Real.log (M:ℝ) < (K:ℝ) * Real.log (p:ℝ) := by
      have hh := Real.log_lt_log hM0 (show (M:ℝ)<(p:ℝ)^K by exact_mod_cast hpow)
      rwa [Real.log_pow] at hh
    have hexp : Real.exp v < (p:ℝ) := by
      have h := (div_lt_iff₀ hK0).mpr (by linarith : Real.log (M:ℝ)<Real.log (p:ℝ)*(K:ℝ))
      calc
        Real.exp v < Real.exp (Real.log (p:ℝ)) := Real.exp_lt_exp.mpr h
        _ = _ := Real.exp_log hp0
    have hleft : (M:ℝ)/c < p := (div_lt_iff₀ hc0).mpr (by exact_mod_cast (show M<p*c by simpa [mul_comm] using hlo))
    have hright : (p:ℝ) ≤ u := (le_div_iff₀ hc0).mpr (by exact_mod_cast (show p*c≤N by simpa [mul_comm] using hhi))
    exact ⟨hpP,max_lt_iff.mpr ⟨hleft,hexp⟩,hright⟩
  by_cases hem : P.Nonempty
  · obtain ⟨p,hp⟩ := hem
    have hlu : l ≤ u := (hplu p hp).2.1.le.trans (hplu p hp).2.2
    have hmain := primeRecip_interval_linear rs hl hlu P hplu
    have hlogdiff : Real.log u - Real.log l ≤ Real.log (N:ℝ)-Real.log M := by
      have h := Real.log_le_log (div_pos hM0 hc0) (le_max_left ((M:ℝ)/c) (Real.exp v))
      change Real.log ((M:ℝ)/c) ≤ Real.log l at h
      rw [Real.log_div hM0.ne' hc0.ne'] at h
      change Real.log ((N:ℝ)/c)-Real.log l ≤ _
      rw [Real.log_div hN0.ne' hc0.ne']
      linarith
    have hterm : (Real.log u-Real.log l)/Real.log l ≤ (Real.log (N:ℝ)-Real.log M)/v :=
      (div_le_div_of_nonneg_right hlogdiff hlogl0.le).trans (div_le_div_of_nonneg_left hdelta hv hlogl)
    have hterm2 : 1/(Real.log l)^2 ≤ 1/v^2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ hv.le hlogl 2
    exact hmain.trans (add_le_add hterm hterm2)
  · have hemp : P=∅ := Finset.not_nonempty_iff_eq_empty.mp hem
    change ∑ p ∈ P,(p:ℝ)⁻¹ ≤ _
    rw [hemp,sum_empty]
    exact add_nonneg (div_nonneg hdelta hv.le) (by positivity)

theorem roughPrimes_moment_bound (rs : RosserSchoenfeldBounds) {z : ℝ}
    (hz : 0 ≤ z) (Y N : ℕ) (hY : 319 ≤ Y) (hYN : Y ≤ N) (hzy : 2*z ≤ (Y:ℝ)) :
    (∑ p ∈ roughPrimes Y N,z/((p:ℝ)-z)) ≤
      2*z*(Real.log (Real.log N)-Real.log (Real.log Y)+1/(Real.log Y)^2) := by
  have hsum := primeRecip_interval_le rs (l:=(Y:ℝ)) (u:=(N:ℝ)) (by exact_mod_cast hY)
    (by exact_mod_cast hYN) (roughPrimes Y N) (by
      intro p hp
      obtain ⟨hp',hpP⟩ := mem_filter.mp hp
      obtain ⟨hYp,hpN⟩ := mem_Ioc.mp hp'
      exact ⟨hpP,by exact_mod_cast hYp,by exact_mod_cast hpN⟩)
  calc
    _ ≤ ∑ p ∈ roughPrimes Y N,2*z*(p:ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have hYp := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have hpz : 2*z < (p:ℝ) := hzy.trans_lt (by exact_mod_cast hYp)
      have hp0 : 0 < (p:ℝ) := by linarith
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by linarith : 0<(p:ℝ)-z) hp0).mpr
      nlinarith [mul_nonneg hz (sub_nonneg.mpr hpz.le)]
    _ = 2*z*(∑ p ∈ roughPrimes Y N,(p:ℝ)⁻¹) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

theorem oddPrime_logMoment_bound (rs : RosserSchoenfeldBounds) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 5/2) (Y : ℕ) (hY : 1 < Y) :
    (∑ p ∈ roughPrimes 2 Y,z/((p:ℝ)-z)*Real.log p) ≤ 6*z*Real.log Y := by
  have hsub : roughPrimes 2 Y ⊆ primesLE Y := by
    intro p hp
    obtain ⟨hp',hP⟩ := mem_filter.mp hp
    exact mem_primesLE.mpr ⟨hP,by exact_mod_cast (mem_Ioc.mp hp').2⟩
  have hsum : ∑ p ∈ roughPrimes 2 Y, Real.log p / p ≤ Real.log Y :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => div_nonneg (Real.log_nonneg (by
      have := (mem_primesLE.mp hp).1.two_le
      exact_mod_cast (show 1≤p by omega))) (by positivity))).trans (rs.logarithmic Y (by exact_mod_cast hY))
  calc
    _ ≤ ∑ p ∈ roughPrimes 2 Y,6*z*(Real.log p / p) := by
      apply sum_le_sum
      intro p hp
      have hp3 : 3≤p := by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega
      have hp3' : (3:ℝ)≤p := by exact_mod_cast hp3
      have hp0 : 0<(p:ℝ) := by linarith
      have hden : 0<(p:ℝ)-z := by linarith
      have h := (div_le_div_iff₀ hden hp0).mpr (show z*(p:ℝ)≤(6*z)*((p:ℝ)-z) by
        nlinarith [mul_nonneg hz (show 0≤5*(p:ℝ)-6*z by linarith)])
      calc
        _ ≤ ((6*z)/(p:ℝ))*Real.log p := mul_le_mul_of_nonneg_right h (Real.log_nonneg (by linarith))
        _ = _ := by ring
    _ = 6*z*(∑ p ∈ roughPrimes 2 Y,Real.log p / p) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Quantitative rough-prime shell bound from the published explicit reciprocal-prime inequality. -/
theorem roughMass_shell_estimate (rs : RosserSchoenfeldBounds) {z : ℝ} (hz : 0 ≤ z)
    (Y M N K : ℕ) (hY : 319 ≤ Y) (hYN : Y ≤ N) (hzy : 2*z ≤ (Y:ℝ))
    (hM : 1 < M) (hMN : M ≤ N) (hK : 0 < K)
    (hlog : Real.log 319 ≤ Real.log (M:ℝ)/K) :
    roughMassCutoff z Y N - roughMassCutoff z Y M ≤
      (z*((Real.log N-Real.log M)/(Real.log M/K)+1/(Real.log M/K)^2)+
        (2*z*(Real.log (Real.log N)-Real.log (Real.log Y)+1/(Real.log Y)^2))/K) * roughMassCutoff z Y N := by
  have hh := roughShell_bound hz Y M N K (by linarith : z≤(Y:ℝ)) (by omega) hMN hK
    (fun c hc => shellPrimes_recip_le rs Y M N K c hM hMN hK ((mem_roughSetCutoff Y N c).mp hc).1 hlog)
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (roughMass_nonneg hz Y N))
  apply add_le_add (le_refl _)
  exact div_le_div_of_nonneg_right (roughPrimes_moment_bound rs hz Y N hY hYN hzy) (by positivity)

end
end Kucheriaviy
