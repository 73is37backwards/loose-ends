module
public import problems.dense_cyclic_sums.lean.ThresholdArithmetic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

universe u

variable {G : Type u} [Fintype G] [DecidableEq G]

def heavyLabels (m : G→ℕ) (h:ℝ) : Finset G :=
  Finset.univ.filter fun x => h*(Fintype.card G:ℝ)<(m x:ℝ)

def middleLabels (m : G→ℕ) (h l:ℝ) : Finset G :=
  Finset.univ.filter fun x => l*(Fintype.card G:ℝ)<(m x:ℝ) ∧ (m x:ℝ)≤h*(Fintype.card G:ℝ)

omit [DecidableEq G] in
theorem heavyLabels_card {m:G→ℕ} (hm:∑ x:G,m x≤Fintype.card G)
    (hn:0<Fintype.card G) {h:ℝ} (hh:0<h) :
    (heavyLabels m h).card≤thresholdK h := by
  let n : ℝ := Fintype.card G
  have hnR : 0<n := by dsimp [n]; exact_mod_cast hn
  have hsum : ∑ x∈heavyLabels m h,(m x:ℝ)≤n := by
    have hu : ∑ x:G,(m x:ℝ)≤n := by dsimp [n]; exact_mod_cast hm
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by positivity)).trans hu
  have hs : ((heavyLabels m h).card:ℝ)*(h*n)≤∑ x∈heavyLabels m h,(m x:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    exact ((mem_filter.mp hx).2).le
  have hm' := hs.trans hsum
  have hcount : ((heavyLabels m h).card:ℝ)≤1/h := by
    apply (le_div_iff₀ hh).mpr
    apply (le_of_mul_le_mul_right ?_ hnR)
    nlinarith
  exact_mod_cast hcount.trans (Nat.le_ceil _)

omit [DecidableEq G] in
theorem middleLabels_band_aux (m:G→ℕ) {t:ℕ→ℝ} (ht:StrictAnti t)
    {i j : ℕ} (hij:i<j) {x:G} :
    ¬(x∈middleLabels m (t i) (t (i+1)) ∧ x∈middleLabels m (t j) (t (j+1))) := by
  rintro ⟨hi,hj⟩
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have hle : t j≤t (i+1) := ht.antitone (by omega)
  have hn : (0:ℝ)≤Fintype.card G := by positivity
  linarith [mul_le_mul_of_nonneg_right hle hn]

omit [DecidableEq G] in
theorem middleLabels_mass_sum (m:G→ℕ) {t:ℕ→ℝ} (ht:StrictAnti t) (J:ℕ) :
    (∑ j∈range J,∑ x∈middleLabels m (t j) (t (j+1)),(m x:ℝ)) ≤
      ∑ x:G,(m x:ℝ) := by
  classical
  simp only [middleLabels,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← sum_filter]
  have hc : ((range J).filter fun j =>
      t (j+1)*(Fintype.card G:ℝ)<(m x:ℝ) ∧ (m x:ℝ)≤t j*(Fintype.card G:ℝ)).card≤1 := by
    rw [card_le_one]
    intro i hi j hj
    by_contra hn
    have hxi : x∈middleLabels m (t i) (t (i+1)) := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    have hxj : x∈middleLabels m (t j) (t (j+1)) := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    rcases lt_or_gt_of_ne hn with hij|hji
    · exact middleLabels_band_aux m ht hij ⟨hxi,hxj⟩
    · exact middleLabels_band_aux m ht hji ⟨hxj,hxi⟩
  rw [sum_const,nsmul_eq_mul]
  have hcr : (((range J).filter fun j =>
      t (j+1)*(Fintype.card G:ℝ)<(m x:ℝ) ∧ (m x:ℝ)≤t j*(Fintype.card G:ℝ)).card:ℝ)≤1 := by
    exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hcr (by positivity)).trans (by simp)

omit [DecidableEq G] in
theorem middleLabels_small (m:G→ℕ) (hm:∑ x:G,m x≤Fintype.card G)
    (hn:0<Fintype.card G) {t:ℕ→ℝ} (ht:StrictAnti t) {η:ℝ}
    {J:ℕ} (hJ:1<(J:ℝ)*η) :
    ∃ j∈range J, (∑ x∈middleLabels m (t j) (t (j+1)),(m x:ℝ))≤η*(Fintype.card G:ℝ) := by
  classical
  by_contra hn'
  push Not at hn'
  have hu : ∑ x:G,(m x:ℝ)≤(Fintype.card G:ℝ) := by exact_mod_cast hm
  have hs := (middleLabels_mass_sum m ht J).trans hu
  have hl : (J:ℝ)*(η*(Fintype.card G:ℝ))≤
      ∑ j∈range J,∑ x∈middleLabels m (t j) (t (j+1)),(m x:ℝ) := by
    calc
      _ = ∑ j∈range J,η*(Fintype.card G:ℝ) := by rw [sum_const,nsmul_eq_mul,card_range]
      _ ≤ _ := sum_le_sum fun j hj=>(hn' j hj).le
  have hnR : 0<(Fintype.card G:ℝ) := by exact_mod_cast hn
  have hstrict := mul_lt_mul_of_pos_right hJ hnR
  nlinarith [hl.trans hs]

/-- Quantitative data for one selected heavy/light gap, including the asymptotic
bounds needed to repair heavy-copy capacities and clip light-copy loads. -/
structure RoundingThresholds (m:G→ℕ) (C η κ:ℝ) where
  high : ℝ
  low : ℝ
  K : ℕ
  low_pos : 0<low
  low_lt_high : low<high
  heavy_card : (heavyLabels m high).card≤K
  medium_mass : ∑ x∈middleLabels m high low,(m x:ℝ)≤η*(Fintype.card G:ℝ)
  light_mass : (clusterBound K η:ℝ)*C*low≤η
  location_variance : (clusterBound K η:ℝ)*C*low/η^2≤η^2
  light_codegree : C*low/η^2<κ
  heavy_repair : (K:ℝ)*Real.sqrt ((clusterBound K η:ℝ)*(Fintype.card G:ℝ))≤η*(Fintype.card G:ℝ)
  copy_repair : C*Real.sqrt ((4*(clusterBound K η:ℝ)+1)/(Fintype.card G:ℝ))/η^2≤η
  copy_codegree : C/((Fintype.card G:ℝ)*η^2)<κ

/-- All thresholds and the minimum ambient size are uniform over the finite group
and the multiplicity function. A finite pigeonhole chooses the one cheap band. -/
theorem rounding_thresholds (C η κ:ℝ) (hC:0≤C) (hη:0<η) (hκ:0<κ) :
    ∃ N:ℕ, 0<N ∧ ∀ {G:Type u} [Fintype G] [DecidableEq G]
      (m:G→ℕ), N≤Fintype.card G → (∑ x:G,m x≤Fintype.card G) →
      Nonempty (RoundingThresholds m C η κ) := by
  classical
  let J := ⌈1/η⌉₊+1
  let t := thresholdSequence C η κ
  let K := fun j=>thresholdK (t j)
  let N := 1+(range J).sup (fun j=>roundingSize (K j) (clusterBound (K j) η) C η κ)
  have hN : 0<N := by dsimp [N]; omega
  have hJ : 1<(J:ℝ)*η := by
    have hh := Nat.le_ceil (1/η)
    have hmul := (div_le_iff₀ hη).mp hh
    dsimp [J]
    push_cast
    nlinarith
  refine ⟨N,hN,?_⟩
  intro G _ _ m hn hm
  have hn' : 0<Fintype.card G := hN.trans_le hn
  obtain ⟨j,hj,hband⟩ := middleLabels_small m hm hn'
    (thresholdSequence_strictAnti hC hη hκ) hJ
  have hnext := nextThreshold_bounds hC hη hκ (thresholdSequence_pos hC hη hκ j)
  have hsize : roundingSize (K j) (clusterBound (K j) η) C η κ≤Fintype.card G := by
    have hh : roundingSize (K j) (clusterBound (K j) η) C η κ≤
        (range J).sup (fun j=>roundingSize (K j) (clusterBound (K j) η) C η κ) :=
      le_sup (f:=fun j=>roundingSize (K j) (clusterBound (K j) η) C η κ) hj
    dsimp [N] at hn
    omega
  have hround := roundingSize_bounds hC hη hκ hsize
  refine ⟨⟨t j,t (j+1),K j,?_,?_,?_,hband,?_,?_,?_,?_,?_,?_⟩⟩
  · exact hnext.1
  · exact hnext.2.1
  · exact heavyLabels_card hm hn' (thresholdSequence_pos hC hη hκ j)
  · exact hnext.2.2.1
  · exact hnext.2.2.2.1
  · exact hnext.2.2.2.2
  · exact hround.2.1
  · exact hround.2.2.1
  · exact hround.2.2.2

end DenseCyclicSums
