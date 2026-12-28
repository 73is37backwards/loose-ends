module
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveGlobalCombine
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators
namespace HardyEffectivePathData
noncomputable section
open Classical HardyEffectiveFinal HardyEffectiveTransportConstants HardyEffectiveLocalConstant
open HardyGlobalAssembly HardyGlobalPathComplete HardyGlobalPathNorm HardyWeightedOperator
open HardyEffectiveGlobalCombine
set_option maxRecDepth 20000

def C : ℝ := HardyMovingBall.localConstant alpha
def edgeK : ℝ := C*Real.exp 180
def edgeM : ℝ := Real.exp (20*181)
def coverK : ℝ := Real.exp (6*(D+1))
def coverJ : ℝ := C*Real.exp (D+1)
def coverM : ℝ := Real.exp (20*(D+3))

theorem C_nonneg : 0 ≤ C := by unfold C HardyMovingBall.localConstant alpha; positivity

theorem coeff_ennreal (a b p : ℝ) (hp : 0 < p) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : b ≤ Real.exp (40*D)) :
    ((ENNReal.ofReal a)^p*ENNReal.ofReal b)^(1/p) ≤ ENNReal.ofReal (a*E p) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha hp.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ha _),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg ha _) hb) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (coefficient_root p a b hp ha hb h)

theorem edge_coefficient (a p : ℝ) (hp : 0 < p) (ha : 0 ≤ a) :
    (((ENNReal.ofReal a)^p*ENNReal.ofReal edgeK)*ENNReal.ofReal edgeM)^(1/p) ≤
      ENNReal.ofReal (a*E p) := by
  have hK : 0 ≤ edgeK := mul_nonneg C_nonneg (Real.exp_pos _).le
  have hM : 0 ≤ edgeM := (Real.exp_pos _).le
  rw [mul_assoc, ← ENNReal.ofReal_mul hK]
  exact coeff_ennreal a _ p hp ha (mul_nonneg hK hM) (edge_factor_bound C actual_local_constant_bound)

theorem cover_coefficient (a p : ℝ) (hp : 0 < p) (ha : 0 ≤ a) :
    (ENNReal.ofReal coverK*((ENNReal.ofReal a)^p*ENNReal.ofReal coverJ)*ENNReal.ofReal coverM)^(1/p) ≤
      ENNReal.ofReal (a*E p) := by
  have hK : 0 ≤ coverK := (Real.exp_pos _).le
  have hJ : 0 ≤ coverJ := mul_nonneg C_nonneg (Real.exp_pos _).le
  have hM : 0 ≤ coverM := (Real.exp_pos _).le
  have heq : ENNReal.ofReal coverK*((ENNReal.ofReal a)^p*ENNReal.ofReal coverJ)*ENNReal.ofReal coverM =
      (ENNReal.ofReal a)^p*(ENNReal.ofReal coverK*ENNReal.ofReal coverJ*ENNReal.ofReal coverM) := by ac_rfl
  rw [heq, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (mul_nonneg hK hJ)]
  exact coeff_ennreal a _ p hp ha (mul_nonneg (mul_nonneg hK hJ) hM)
    (by simpa only [coverK,coverJ,coverM,mul_assoc] using covering_factor_bound C actual_local_constant_bound)

theorem sample_coefficient (p : ℝ) (hp : 0 < p) :
    (ENNReal.ofReal coverK)^(1/p) ≤ ENNReal.ofReal (E p) := by
  have h := coeff_ennreal 1 coverK p hp zero_le_one (Real.exp_pos _).le sampling_factor_bound
  simpa using h

/-- Entire analytic implication from explicit measurable cover and path
data at the stated constants. No global D/E norm inequalities are premises.
The actual smoothing estimate and finite test/anchor norms are the only
additional analytic inputs. The geometry is left explicit. -/
theorem per_test_from_path_data {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    (u v : X → ℝ) (hv : Measurable v) (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (B CE CC : ℕ → Set X) (hB : ∀ i, MeasurableSet (B i))
    (hCE : ∀ i, MeasurableSet (CE i)) (hCC : ∀ i, MeasurableSet (CC i))
    (hcover : (⋃ i, B i) = univ)
    (t : Finset I) (child : ℕ×I ↪ ℕ) (s V : ℕ → ℝ)
    (L : I → ℝ) (Z p : ℝ) (hp : (2:ℝ)^640 ≤ p)
    (ht : t.Nonempty) (hZ : 1+(2:ℝ)^(-13:ℤ) < Z) (hZup : Real.log Z ≤ 180)
    (hs : ∀ a, 0 < s a)
    (hchild : ∀ a, ∀ i ∈ t, s (child (a,i))=(2:ℝ)^(-256:ℤ)*s a)
    (hL : ∀ i ∈ t, 0 ≤ L i ∧ L i ≤ 180)
    (hπsum : ∑ i ∈ t, gibbsWeight ((2:ℝ)^(-256:ℤ)) Z (L i) = 1)
    (hV : weightedNorm (fun a => ENNReal.ofReal (s a)) V p ≠ ⊤)
    (hG : (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p) ≠ ⊤)
    (hfE : ∀ i, IntegrableOn f (CE i) μ) (hfC : ∀ i, IntegrableOn f (CC i) μ)
    (hvol : ∀ i, μ (cell B i) ≤ ENNReal.ofReal coverK*ENNReal.ofReal (s i))
    (hoverlapE : ∀ x, (∑' i, (CE i).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ ENNReal.ofReal edgeM)
    (hoverlapC : ∀ x, (∑' i, (CC i).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ ENNReal.ofReal coverM)
    (hEdge : ∀ i j, j ∈ t →
      |V i-V (child (i,j))| ≤ A*L j*((edgeK/s i)*∫ y in CE i, f y ∂μ)^(1/p))
    (hCell : ∀ i x, x ∈ cell B i →
      |v x-V i| ≤ A*(D+1)*((coverJ/s i)*∫ y in CC i, f y ∂μ)^(1/p))
    (hSmooth : eLpNorm (u-v) (ENNReal.ofReal p) μ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p)) :
    eLpNorm u (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (p*(1-(2:ℝ)^(-24:ℤ)))*
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p) := by
  let G := (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p)
  let π := fun i : I => gibbsWeight ((2:ℝ)^(-256:ℤ)) Z (L i)
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hA0 : 0 ≤ A := by unfold A alpha; norm_num
  have hpπ : ∀ j ∈ t, 0 ≤ π j := fun j _ =>
    div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (by have := hZ; linarith [show 0 < (2:ℝ)^(-13:ℤ) by positivity])
  have hm0 : 0 ≤ meanL t π L := Finset.sum_nonneg (fun j hj => mul_nonneg (hpπ j hj) (hL j hj).1)
  have hK0 : 0 ≤ edgeK := mul_nonneg C_nonneg (Real.exp_pos _).le
  have hJ0 : 0 ≤ coverJ := mul_nonneg C_nonneg (Real.exp_pos _).le
  have hD1 : 0 ≤ A*(D+1) := mul_nonneg hA0 (by linarith [D_large])
  have hdef := weighted_defect_from_real_path CE hCE f hf hf0 hfE t π L V
    (fun i => ∑ j ∈ t, π j*V (child (i,j))) (fun i j => V (child (i,j))) p hp0 s hs
    A edgeK hA0 hK0 (ENNReal.ofReal edgeM) hpπ (fun j hj => (hL j hj).1) hπsum
    (fun _ => rfl) hoverlapE hEdge
  have hdef' := hdef.trans (mul_le_mul_left (edge_coefficient _ p hp0 (mul_nonneg hA0 hm0)) G)
  have hcel := cell_error_from_real_path B CC hB hCC f hf hf0 hfC v hv V p hp0 s hs
    (ENNReal.ofReal coverK) (ENNReal.ofReal coverM) (A*(D+1)) coverJ hD1 hJ0 hvol hoverlapC hCell
  have hcel' := hcel.trans (mul_le_mul_left (cover_coefficient _ p hp0 hD1) G)
  rw [hcover, Measure.restrict_univ] at hcel'
  have hsample := sampling_norm B V hB p hp0 (fun i => ENNReal.ofReal (s i)) (ENNReal.ofReal coverK) hvol
  have hsample' := hsample.trans (mul_le_mul_left (sample_coefficient p hp0) _)
  rw [hcover, Measure.restrict_univ] at hsample'
  apply per_test_from_components μ u v (cellSample B V) t child s V L Z p hp ht hZ hZup
    (fun i => (hs i).le) hchild hL hπsum G hG hV _ hSmooth hcel' hsample'
  simpa [π,meanL,mul_assoc,mul_comm,mul_left_comm] using hdef'

#print axioms C_nonneg
#print axioms coeff_ennreal
#print axioms edge_coefficient
#print axioms cover_coefficient
#print axioms sample_coefficient
#print axioms per_test_from_path_data
end
end HardyEffectivePathData

end AvkhadievHardyProblem8
