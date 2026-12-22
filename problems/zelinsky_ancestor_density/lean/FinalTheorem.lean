module

public import problems.zelinsky_ancestor_density.lean.EvenBound

@[expose] public section

open Finset Filter Real
open scoped Topology
namespace ZelinskyAncestor
open ZelinskyPrimitive

/-- The lower half of Spiro's 1985 asymptotic formula, in its exact
eventual meaning. No descendant count enters the hypothesis. -/
def SpiroLower : Prop :=
  ∀ ε:ℝ, 0 < ε → ∀ᶠ X:ℕ in atTop,
    base X / (L X)^(1+ε) ≤ ((tauFinset X).card:ℝ)

theorem eventual_spiro_scale (hSpiro:SpiroLower) (C1:ℝ) (hC1:0 < C1) :
    ∀ᶠ X:ℕ in atTop,
      base X / ((262144:ℝ)^2*(scaleT (lam C1 X):ℝ)^17) ≤ ((tauFinset X).card:ℝ) := by
  filter_upwards [hSpiro (1/16) (by norm_num),eventual_hypotheses C1] with X hS h
  obtain ⟨hx,_,hl,ht,hL,htL⟩ := h
  have htR : (0:ℝ) < scaleT (lam C1 X) := by exact_mod_cast (show 0 < scaleT (lam C1 X) by omega)
  have hL1 : 1≤L X := (le_max_left _ _).trans hL
  have hLpos : 0 < L X := by linarith
  have hscale := (scaleT_bounds hl (by omega : 1≤scaleT (lam C1 X))).2
  have hLscale : L X≤262144*(scaleT (lam C1 X):ℝ)^16 := by
    change (L X+C1)/2≤131072*(scaleT (lam C1 X):ℝ)^16 at hscale
    linarith
  have hp : (L X)^(1+(1/16:ℝ))≤262144^2*(scaleT (lam C1 X):ℝ)^17 := by
    apply (Real.rpow_le_rpow hLpos.le hLscale (by norm_num)).trans
    rw [Real.mul_rpow (by norm_num : 0≤(262144:ℝ)) (by positivity)]
    rw [←Real.rpow_natCast_mul htR.le]
    norm_num
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (68719476736:ℝ)=(262144:ℝ)^2 by norm_num]
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hbase : 0≤base X := by unfold base; positivity
  exact (div_le_div_of_nonneg_left hbase (by positivity) hp).trans hS

theorem tendsto_ratio_scale (count total base' : ℕ→ℝ) (t:ℕ→ℕ)
    (ht:Tendsto t atTop atTop) (C M:ℝ) (hC:0≤C) (hM:0 < M)
    (h : ∀ᶠ X in atTop, 0≤count X ∧ 0 < base' X ∧ 0 < t X ∧
        base' X/(M*(t X:ℝ)^17)≤total X ∧ count X≤C*base' X/(t X:ℝ)^18) :
    Tendsto (fun X=>count X/total X) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have htR : Tendsto (fun X=>(t X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hlarge := htR.eventually_ge_atTop (C*M/ε+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and hlarge)
  refine ⟨N,?_⟩
  intro X hX
  obtain ⟨⟨hc,hb,htp,hl,hu⟩,hbig⟩ := hN X hX
  have htpos : (0:ℝ) < t X := by exact_mod_cast htp
  have htot : 0 < total X := (show 0 < base' X/(M*(t X:ℝ)^17) by positivity).trans_le hl
  have hratio : count X/total X≤C*M/(t X:ℝ) := by
    calc
      _ ≤ (C*base' X/(t X:ℝ)^18)/(total X) := div_le_div_of_nonneg_right hu htot.le
      _ ≤ (C*base' X/(t X:ℝ)^18)/(base' X/(M*(t X:ℝ)^17)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hl
      _ = _ := by field_simp
  have hlt : C*M/(t X:ℝ)<ε := by
    apply (div_lt_iff₀ htpos).2
    have hh := (div_le_iff₀ hε).1 (show C*M/ε≤(t X:ℝ)-1 by linarith)
    nlinarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hc htot.le)]
  exact hratio.trans_lt hlt

/-- Conjecture 35, with only two classical external estimates as hypotheses.
Every new step, including the count of odd descendants, is proved in Lean. -/
theorem conjecture35_HR_Spiro (hHR : ∃ C0 C1:ℝ, HR C0 C1) (hSpiro : SpiroLower) :
    ∀ k:ℕ, Tendsto (fun X=>((descendantFinset k X).card:ℝ)/((tauFinset X).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C0,C1,hHR⟩ := hHR
  have hC0 := hHR.1
  have hC1 := hHR.2.1
  intro k
  let t (X:ℕ) := scaleT (lam C1 X)
  let C := 4*C0*Real.exp (C1/2)*(3+36*(64*(131072:ℝ))^3)+2
  have hC : 2≤C := by dsimp [C];linarith [show 0≤4*C0*Real.exp (C1/2)*(3+36*(64*(131072:ℝ))^3) by positivity]
  apply tendsto_ratio_scale _ _ base t (t_tendsto C1) C ((262144:ℝ)^2) (by linarith) (by norm_num)
  have hUpper : ∀ᶠ X:ℕ in atTop, ((descendantFinset k X).card:ℝ)≤C*base X/(t X:ℝ)^18 := by
    by_cases hk : 2∣k
    · filter_upwards [even_eventual (k.factorization 2) C0 C1 hHR,eventual_hypotheses C1] with X he h
      have hh : ((descendantFinset k X).card:ℝ)≤((exponentFinset (k.factorization 2) X).card:ℝ) := by exact_mod_cast even_descendant_bound k X hk
      apply hh.trans (he.trans _)
      unfold base
      gcongr
    · have hko : Odd k := by rw [Nat.odd_iff]; have := Nat.dvd_iff_mod_eq_zero.not.mp hk;omega
      filter_upwards [error_eventual C1,eventual_hypotheses C1] with X he h
      obtain ⟨hx,hloglog,hl,ht,hL,htL⟩ := h
      have hh : ((descendantFinset k X).card:ℝ)≤((oddAncestorFinset X).card:ℝ) := by exact_mod_cast odd_descendant_bound k X hko
      have hb := odd_bound_explicit X C0 C1 hHR hx hloglog hl ht
      apply hh.trans (hb.trans _)
      let A : ℝ := 4*C0*Real.exp (C1/2)*(3+36*(64*(131072:ℝ))^3)
      change A*base X/(t X:ℝ)^18+error X ≤ (A+2)*base X/(t X:ℝ)^18
      calc
        _ ≤ A*base X/(t X:ℝ)^18 + base X/(t X:ℝ)^18 := add_le_add le_rfl he
        _ = (A+1)*base X/(t X:ℝ)^18 := by ring
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right (by linarith)
          unfold base;positivity
  filter_upwards [hUpper,eventual_spiro_scale hSpiro C1 hC1,eventual_hypotheses C1] with X hu hl h
  refine ⟨by positivity,?_,by dsimp [t];omega,hl,hu⟩
  unfold base
  have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by have := h.1;omega)
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by have := h.1;omega))
  positivity
#print axioms conjecture35_HR_Spiro
end ZelinskyAncestor
