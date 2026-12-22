module

public import problems.zelinsky_ancestor_density.lean.FinalTheorem

@[expose] public section
open Finset Filter Real
open scoped Topology
namespace ZelinskyAncestor
open ZelinskyPrimitive

/-- The uniform version for all odd ancestors, with the same two inputs. -/
theorem odd_ancestor_density_HR_Spiro (hHR : ∃ C0 C1:ℝ, HR C0 C1) (hSpiro : SpiroLower) :
    Tendsto (fun X=>((oddAncestorFinset X).card:ℝ)/((tauFinset X).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C0,C1,hHR⟩ := hHR
  have hC0 := hHR.1
  have hC1 := hHR.2.1
  let t (X:ℕ) := scaleT (lam C1 X)
  let A : ℝ := 4*C0*Real.exp (C1/2)*(3+36*(64*(131072:ℝ))^3)
  apply tendsto_ratio_scale _ _ base t (t_tendsto C1) (A+1) ((262144:ℝ)^2) (by dsimp [A];positivity) (by norm_num)
  filter_upwards [error_eventual C1,eventual_spiro_scale hSpiro C1 hC1,eventual_hypotheses C1] with X he hl h
  obtain ⟨hx,hloglog,hlam,ht,hL,htL⟩ := h
  have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  refine ⟨by positivity,by unfold base; positivity,by dsimp [t];omega,hl,?_⟩
  have hb := odd_bound_explicit X C0 C1 hHR hx hloglog hlam ht
  change ((oddAncestorFinset X).card:ℝ)≤A*base X/(t X:ℝ)^18+error X at hb
  calc
    _ ≤ _ := hb
    _ ≤ A*base X/(t X:ℝ)^18+base X/(t X:ℝ)^18 := add_le_add le_rfl he
    _ = _ := by ring

#print axioms odd_ancestor_density_HR_Spiro


theorem odd_ancestor_bound_HR (hHR : ∃ C0 C1:ℝ, HR C0 C1) :
    ∃ C:ℝ, 0 < C ∧ ∀ᶠ X:ℕ in atTop,
      ((oddAncestorFinset X).card:ℝ)≤C*base X/(L X)^(9/8:ℝ) := by
  obtain ⟨C0,C1,hHR⟩ := hHR
  have hC0 := hHR.1
  have hC1 := hHR.2.1
  let t (X:ℕ) := scaleT (lam C1 X)
  let A : ℝ := 4*C0*Real.exp (C1/2)*(3+36*(64*(131072:ℝ))^3)
  let M : ℝ := (262144:ℝ)^2
  have hA : 0 < A+1 := by dsimp [A];positivity
  have hM : 0 < M := by dsimp [M];norm_num
  refine ⟨(A+1)*M,mul_pos hA hM,?_⟩
  filter_upwards [error_eventual C1,eventual_hypotheses C1] with X he h
  obtain ⟨hx,hloglog,hlam,ht,hL,htL⟩ := h
  have hL1 : 1≤L X := (le_max_left _ _).trans hL
  have hLpos : 0 < L X := by linarith
  have htR : (0:ℝ) < t X := by exact_mod_cast (show 0 < scaleT (lam C1 X) by omega)
  have hscale := (scaleT_bounds hlam (by omega : 1≤scaleT (lam C1 X))).2
  have hLscale : L X≤262144*(t X:ℝ)^16 := by
    change (L X+C1)/2≤131072*(scaleT (lam C1 X):ℝ)^16 at hscale
    dsimp [t]
    linarith
  have hp : (L X)^(9/8:ℝ)≤M*(t X:ℝ)^18 := by
    apply (Real.rpow_le_rpow hLpos.le hLscale (by norm_num)).trans
    rw [Real.mul_rpow (by norm_num : 0≤(262144:ℝ)) (by positivity)]
    rw [←Real.rpow_natCast_mul htR.le]
    norm_num
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      (262144:ℝ)^(9/8:ℝ) ≤ (262144:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 68719476736 := by rw [Real.rpow_two]; norm_num
  have hb := odd_bound_explicit X C0 C1 hHR hx hloglog hlam ht
  change ((oddAncestorFinset X).card:ℝ)≤A*base X/(t X:ℝ)^18+error X at hb
  have hbase : 0≤base X := by unfold base; positivity
  calc
    _ ≤ _ := hb
    _ ≤ A*base X/(t X:ℝ)^18+base X/(t X:ℝ)^18 := add_le_add le_rfl he
    _ = (A+1)*base X/(t X:ℝ)^18 := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hh := mul_le_mul_of_nonneg_right hp (show 0≤(A+1)*base X from mul_nonneg hA.le hbase)
      convert hh using 1 <;> ring
#print axioms odd_ancestor_bound_HR
end ZelinskyAncestor
