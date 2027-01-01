module
public import problems.erdos_nathanson_squarefree_oscillation.lean.ReservoirFinite
@[expose] public section
namespace SquarefreeOscillation
open scoped BigOperators
open Filter

/-- The probability in Erdős–Tetali (1990), p.248, with D=C^h. -/
noncomputable def etProb (h : ℕ) (D : ℝ) (Z x : ℕ) : ℝ :=
  if Z < x then (D * Real.log (x : ℝ) / (x : ℝ)^(h-1)) ^ ((h : ℝ)⁻¹) else 0

theorem etProb_nonneg {h : ℕ} {D : ℝ} (hD : 0 ≤ D) (Z x : ℕ) : 0 ≤ etProb h D Z x := by
  unfold etProb
  split_ifs with hx
  · have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    exact Real.rpow_nonneg (div_nonneg (mul_nonneg hD (Real.log_nonneg hx1)) (by positivity)) _
  · rfl

noncomputable def meanEdges (p : ℕ → ℝ) (H : Finset (Finset ℕ)) : ℝ :=
  ∑ t ∈ H, ∏ x ∈ t, p x

noncomputable def pairEdges (H : Finset (Finset ℕ)) :=
  (H ×ˢ H).filter (fun z => z.1 ≠ z.2 ∧ ¬Disjoint z.1 z.2)

noncomputable def pairMass (p : ℕ → ℝ) (H : Finset (Finset ℕ)) : ℝ :=
  ∑ z ∈ pairEdges H, ∏ x ∈ z.1 ∪ z.2, p x

theorem pairMass_mono {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x) {H G : Finset (Finset ℕ)}
    (hHG : H ⊆ G) : pairMass p H ≤ pairMass p G := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.product_subset_product hHG hHG)
  · intro a _ _
    exact Finset.prod_nonneg (fun x _ => hp x)

theorem meanEdges_mono {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x) {H G : Finset (Finset ℕ)}
    (hHG : H ⊆ G) : meanEdges p H ≤ meanEdges p G := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg hHG (fun _ _ _ => Finset.prod_nonneg (fun x _ => hp x))

/-- The expectation of the host-restricted edges has any prescribed logarithmic lower constant
    when the intensity D is large. No stochastic or additive result about the host is assumed. -/
theorem host_mean_lower {h : ℕ} (hh : 1 ≤ h) {E : Set ℕ} (rich : BalancedRich h E) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D ≥ D₀, ∀ Z : ℕ, ∀ᶠ n : ℕ in atTop,
      64 * Real.log n ≤ meanEdges (etProb h D Z) (reps h E n) := by
  classical
  obtain ⟨eta,c,heta,hc,N,hN⟩ := rich
  let M : ℝ := ((h^h : ℕ) : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨128*M/c, by positivity, ?_⟩
  intro D hD Z
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity : 0 < 128*M/c) hD
  have hcoef : 128*M ≤ D*c := (div_le_iff₀ hc).mp hD
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Z+1 : ℝ)/eta)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (-2*Real.log eta)
  filter_upwards [hlog, eventually_ge_atTop N, eventually_ge_atTop N₀, eventually_ge_atTop 2] with n hl hn hn₀ hn₂
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  change -2 * Real.log eta ≤ Real.log (n : ℝ) at hl
  have hz : (Z:ℝ)+1 < eta * n := by
    have H := (div_lt_iff₀ heta).mp hN₀
    have H' : (N₀ : ℝ) ≤ n := by exact_mod_cast hn₀
    nlinarith [mul_le_mul_of_nonneg_left H' heta.le]
  let q : ℝ := D * (Real.log (n : ℝ) / 2) / (n : ℝ)^(h-1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let B := balancedEdges h E n eta
  have edge {t : Finset ℕ} (ht : t ∈ B) : q ≤ ∏ x ∈ t, etProb h D Z x := by
    have ht' := ht
    simp only [B, balancedEdges, reps, Finset.mem_filter, Finset.mem_powersetCard] at ht'
    have hcard : t.card = h := ht'.1.1.2
    have he (x : ℕ) (hx : x ∈ t) : q^((h : ℝ)⁻¹) ≤ etProb h D Z x := by
      have hxl := ht'.2 x hx
      have hxn := ht'.1.1.1 hx
      simp only [initialSegment, Finset.mem_filter, Finset.mem_range] at hxn
      have hxle : (x : ℝ) ≤ n := by exact_mod_cast (show x ≤ n by omega)
      have hxz : Z < x := by exact_mod_cast (show (Z:ℝ)<x by linarith)
      have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0<x by omega)
      have hll := Real.log_le_log (mul_pos heta hnpos) hxl
      rw [Real.log_mul (ne_of_gt heta) (ne_of_gt hnpos)] at hll
      have hlx : Real.log (n:ℝ)/2 ≤ Real.log (x:ℝ) := by linarith
      unfold etProb
      simp only [hxz, ↓reduceIte]
      apply Real.rpow_le_rpow hq _ (by positivity)
      apply div_le_div_of_nonneg_left (mul_nonneg hDpos.le (by positivity)) (by positivity)
        (pow_le_pow_left₀ hxpos.le hxle (h-1)) |>.trans
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlx hDpos.le) (by positivity)
    calc
      q = (q^((h:ℝ)⁻¹))^t.card := by rw [hcard, Real.rpow_inv_natCast_pow hq (by omega)]
      _ = ∏ _x ∈ t, q^((h:ℝ)⁻¹) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hq _) he
  have card : c*(n:ℝ)^(h-1) ≤ (B.card : ℝ)*M := by
    have H := balancedMaps_card h n E eta
    have H' : ((balancedMaps h E n eta).card : ℝ) ≤ (B.card : ℝ)*M := by dsimp [B,M]; exact_mod_cast H
    exact (hN n hn).trans H'
  have pb : 64*Real.log (n:ℝ) ≤ (B.card : ℝ)*q := by
    have pD : 0 ≤ D * (Real.log (n:ℝ)/2) := by positivity
    have hn' : 0 < (n : ℝ)^(h-1) := by positivity
    have s1 := mul_le_mul_of_nonneg_right card pD
    have s2 := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hn'.le hnlog)
    dsimp [q]
    rw [← mul_div_assoc, le_div_iff₀ hn']
    apply le_of_mul_le_mul_right (a := M) _ hM
    nlinarith only [s1,s2]
  apply pb.trans
  calc
    (B.card:ℝ)*q = ∑ _t ∈ B, q := by simp
    _ ≤ meanEdges (etProb h D Z) B := Finset.sum_le_sum (fun _ ht => edge ht)
    _ ≤ _ := meanEdges_mono (etProb_nonneg hDpos.le Z) (Finset.filter_subset _ _)
end SquarefreeOscillation
