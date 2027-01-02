module
public import problems.erdos_renyi_sos_sparse_diameter.lean.Golden
public import problems.erdos_renyi_sos_sparse_diameter.lean.Porcupine
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

namespace ERSGolden

open Filter
open scoped Topology

noncomputable section

/-- The number of clique vertices along the sharp sequence. -/
def sharpM (j : ℕ) : ℕ := j+2

/-- Leaves per hub, rounded from the golden-ratio proportion. -/
def sharpA (j : ℕ) : ℕ := ⌊(sharpM j:ℝ)/goldenR⌋₊+1

/-- Order and maximum degree of the actual graph. -/
def sharpN (j : ℕ) : ℕ := sharpM j*(sharpA j+1)
def sharpK (j : ℕ) : ℕ := sharpM j-1+sharpA j

abbrev sharpGraph (j : ℕ) := porcupine (sharpM j) (sharpA j)
def sharpE (j : ℕ) : ℕ := edgeCount (sharpGraph j)

private theorem sharpM_ge (j : ℕ) : 2 ≤ sharpM j := by simp [sharpM]
private theorem sharpA_ge (j : ℕ) : 1 ≤ sharpA j := by simp [sharpA]
private theorem sharpM_pos (j : ℕ) : (0:ℝ)<sharpM j := by exact_mod_cast (show 0<sharpM j by have := sharpM_ge j; omega)
private theorem sharpK_pos (j : ℕ) : (0:ℝ)<sharpK j := by
  have hm := sharpM_ge j
  have ha := sharpA_ge j
  exact_mod_cast (show 0<sharpK j by unfold sharpK; omega)
private theorem sharpN_pos (j : ℕ) : (0:ℝ)<sharpN j := by
  exact_mod_cast (show 0<sharpN j by
    unfold sharpN
    exact Nat.mul_pos (by have := sharpM_ge j; omega) (by omega))

/-- Every graph in the sharp sequence has the stated order, exact max degree,
and diameter exactly three. -/
theorem sharp_actual (j : ℕ) :
    Fintype.card (PorcupineV (sharpM j) (sharpA j)) = sharpN j ∧
    degreeBound (sharpGraph j) (sharpK j) ∧
    (∃ v, (sharpGraph j).degree v = sharpK j) ∧
    diameterBound (sharpGraph j) 3 ∧ ¬diameterBound (sharpGraph j) 2 := by
  obtain ⟨hb,he⟩ := porcupine_degree_exact (sharpM j) (sharpA j) (sharpM_ge j)
  obtain ⟨hd,hn⟩ := porcupine_diameter_exact (sharpM j) (sharpA j) (sharpM_ge j) (sharpA_ge j)
  exact ⟨porcupine_card _ _,hb,he,hd,hn⟩

private theorem sharpM_atTop : Tendsto sharpM atTop atTop := by
  exact tendsto_add_atTop_nat 2

/-- The graph orders tend to infinity. -/
theorem sharpN_atTop : Tendsto sharpN atTop atTop := by
  apply tendsto_atTop_mono (f := sharpM) (g := sharpN) _ sharpM_atTop
  intro j
  unfold sharpN
  calc
    sharpM j = sharpM j*1 := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem sharpInvM : Tendsto (fun j : ℕ => 1/(sharpM j:ℝ)) atTop (𝓝 0) :=
  (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp sharpM_atTop

private theorem sharp_A_ratio : Tendsto (fun j : ℕ => (sharpA j:ℝ)/(sharpM j:ℝ)) atTop (𝓝 (1/goldenR)) := by
  have hc : Tendsto (fun _ : ℕ => 1/goldenR) atTop (𝓝 (1/goldenR)) := tendsto_const_nhds
  have hu : Tendsto (fun j : ℕ => 1/goldenR+1/(sharpM j:ℝ)) atTop (𝓝 (1/goldenR)) := by
    simpa only [add_zero] using hc.add sharpInvM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hc hu ?_ ?_
  · intro j
    have hl := (Nat.lt_floor_add_one ((sharpM j:ℝ)/goldenR)).le
    have ha : (sharpM j:ℝ)/goldenR ≤ (sharpA j:ℝ) := by simpa [sharpA] using hl
    rw [le_div_iff₀ (sharpM_pos j)]
    simpa [div_eq_mul_inv,mul_comm] using ha
  · intro j
    have hf := Nat.floor_le (show 0≤(sharpM j:ℝ)/goldenR by positivity [goldenR_pos])
    have ha : (sharpA j:ℝ) ≤ (sharpM j:ℝ)/goldenR+1 := by
      simpa [sharpA] using add_le_add_right hf (1:ℝ)
    calc
      _ ≤ ((sharpM j:ℝ)/goldenR+1)/(sharpM j:ℝ) := (div_le_div_iff_of_pos_right (sharpM_pos j)).mpr ha
      _ = _ := by field_simp [(sharpM_pos j).ne',goldenR_pos.ne']

private theorem sharp_N_ratio : Tendsto (fun j : ℕ => (sharpN j:ℝ)/(sharpM j:ℝ)^2) atTop (𝓝 (1/goldenR)) := by
  have he : (fun j : ℕ => (sharpN j:ℝ)/(sharpM j:ℝ)^2) =
      (fun j => (sharpA j:ℝ)/(sharpM j:ℝ)+1/(sharpM j:ℝ)) := by
    funext j
    unfold sharpN
    push_cast
    field_simp [(sharpM_pos j).ne']
  rw [he]
  simpa only [add_zero] using sharp_A_ratio.add sharpInvM

private theorem sharp_K_ratio : Tendsto (fun j : ℕ => (sharpK j:ℝ)/(sharpM j:ℝ)) atTop (𝓝 (1+1/goldenR)) := by
  have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hc.sub sharpInvM).add sharp_A_ratio
  have he : (fun j : ℕ => (sharpK j:ℝ)/(sharpM j:ℝ)) =
      (fun j => 1-1/(sharpM j:ℝ)+(sharpA j:ℝ)/(sharpM j:ℝ)) := by
    funext j
    unfold sharpK
    rw [Nat.cast_add,Nat.cast_sub (show 1≤sharpM j by have := sharpM_ge j; omega),Nat.cast_one]
    field_simp [(sharpM_pos j).ne']
  rw [he]
  simpa only [sub_zero] using h

private theorem sharp_edge_real (j : ℕ) :
    2*(sharpE j:ℝ) = (sharpM j:ℝ)*((sharpM j:ℝ)-1)+2*(sharpM j:ℝ)*(sharpA j:ℝ) := by
  have h := congrArg (fun x : ℕ => (x:ℝ)) (porcupine_twice_edges (sharpM j) (sharpA j))
  push_cast [Nat.cast_sub (show 1≤sharpM j by have := sharpM_ge j; omega)] at h
  exact h

private theorem sharp_E_ratio : Tendsto (fun j : ℕ => (sharpE j:ℝ)/(sharpM j:ℝ)^2) atTop (𝓝 (1/goldenR+1/2)) := by
  have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ht := ((hc.sub sharpInvM).div_const 2)
  have he : (fun j : ℕ => (sharpE j:ℝ)/(sharpM j:ℝ)^2) =
      (fun j => (sharpA j:ℝ)/(sharpM j:ℝ)+(1-1/(sharpM j:ℝ))/2) := by
    funext j
    have h := sharp_edge_real j
    field_simp [(sharpM_pos j).ne']
    linarith
  rw [he]
  simpa only [sub_zero] using sharp_A_ratio.add ht

/-- The sharp family lies in the source degree/order scale. -/
theorem sharp_N_over_K_sq :
    Tendsto (fun j : ℕ => (sharpN j:ℝ)/(sharpK j:ℝ)^2) atTop (𝓝 (goldenR^3)) := by
  have h := sharp_N_ratio.div (sharp_K_ratio.pow 2) (by positivity [goldenR_pos])
  have he : (fun j : ℕ => (sharpN j:ℝ)/(sharpK j:ℝ)^2) =
      (fun j => ((sharpN j:ℝ)/(sharpM j:ℝ)^2)/((sharpK j:ℝ)/(sharpM j:ℝ))^2) := by
    funext j
    field_simp [(sharpM_pos j).ne',(sharpK_pos j).ne']
  rw [he, ← golden_sharp_order]
  exact h

/-- The maximum degree divided by the square root of the order tends to a positive constant. -/
theorem sharp_K_over_sqrt_N :
    Tendsto (fun j : ℕ => (sharpK j:ℝ)/Real.sqrt (sharpN j:ℝ)) atTop
      (𝓝 (Real.sqrt ((goldenR^3)⁻¹))) := by
  have h := (sharp_N_over_K_sq.inv₀ (by positivity [goldenR_pos])).sqrt
  have he : (fun j : ℕ => (sharpK j:ℝ)/Real.sqrt (sharpN j:ℝ)) =
      (fun j => Real.sqrt (((sharpN j:ℝ)/(sharpK j:ℝ)^2)⁻¹)) := by
    funext j
    rw [inv_div,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (le_of_lt (sharpK_pos j))]
  rw [he]
  exact h

theorem sharp_scale_positive : 0 < Real.sqrt ((goldenR^3)⁻¹) := by positivity [goldenR_pos]

theorem sharp_degree_order_scale :
    Tendsto (fun j : ℕ => (sharpK j:ℝ)/(sharpN j:ℝ)^(1/2:ℝ)) atTop
      (𝓝 (Real.sqrt ((goldenR^3)⁻¹))) := by
  simpa only [Real.sqrt_eq_rpow] using sharp_K_over_sqrt_N

/-- Sharpness of the universal calibrated lower coefficient, using actual diameter-three graphs. -/
theorem sharp_edge_ratio :
    Tendsto (fun j : ℕ => (sharpE j:ℝ)*(sharpK j:ℝ)^2/(sharpN j:ℝ)^2) atTop
      (𝓝 goldenConstant) := by
  have h := (sharp_E_ratio.mul (sharp_K_ratio.pow 2)).div (sharp_N_ratio.pow 2)
    (by positivity [goldenR_pos])
  have he : (fun j : ℕ => (sharpE j:ℝ)*(sharpK j:ℝ)^2/(sharpN j:ℝ)^2) =
      (fun j => (sharpE j:ℝ)/(sharpM j:ℝ)^2*((sharpK j:ℝ)/(sharpM j:ℝ))^2/
        ((sharpN j:ℝ)/(sharpM j:ℝ)^2)^2) := by
    funext j
    field_simp [(sharpM_pos j).ne',(sharpN_pos j).ne']
  rw [he, ← golden_sharp_ratio]
  exact h

/-- An explicit sequence of graphs attaining the golden coefficient in the
literal asymptotic scale of Problem 3 for d=3. -/
theorem sharp_diameter_three :
    (∀ j, Fintype.card (PorcupineV (sharpM j) (sharpA j)) = sharpN j ∧
      degreeBound (sharpGraph j) (sharpK j) ∧
      (∃ v, (sharpGraph j).degree v = sharpK j) ∧
      diameterBound (sharpGraph j) 3 ∧ ¬diameterBound (sharpGraph j) 2) ∧
    Tendsto sharpN atTop atTop ∧
    (∃ c : ℝ, 0<c ∧ Tendsto (fun j : ℕ => (sharpK j:ℝ)/(sharpN j:ℝ)^(1/2:ℝ)) atTop (𝓝 c)) ∧
    Tendsto (fun j : ℕ => (sharpE j:ℝ)*(sharpK j:ℝ)^2/(sharpN j:ℝ)^2) atTop
      (𝓝 goldenConstant) :=
  ⟨sharp_actual,sharpN_atTop,⟨_,sharp_scale_positive,sharp_degree_order_scale⟩,sharp_edge_ratio⟩

end
end ERSGolden
