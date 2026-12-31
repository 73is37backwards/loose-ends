module

public import problems.dense_cyclic_sums.lean.LightVariance

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset FinLaw
open scoped BigOperators

variable {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
  [AddCommGroup G]

/-- Importance weighting on the locations left free by the sampled heavy matching. -/
def reweight (w : Edge G C → ℝ) (p : G → G → ℝ) (cls : G → G)
    (ω : ClusterOutcome G) (e : Edge G C) : ℝ :=
  w e/(survivalY p e.2.1 * survivalZ p e.2.2) * freeY p cls ω e.2.1 * freeZ p cls ω e.2.2

/-- Conditions guaranteed by the heavy/light split and the global slack scaling. -/
structure LightData (I : DenseInstance G C) (w : Edge G C → ℝ) (p : G → G → ℝ)
    (cls : G → G) (η b d : ℝ) (B : ℕ) : Prop where
  eta_pos : 0 < η
  edge_bound_nonneg : 0 ≤ b
  pair_bound_nonneg : 0 ≤ d
  nonneg : ∀ e, 0 ≤ w e
  zero_off : ∀ e ∉ I.edges, w e = 0
  capX : ∀ x, loadX w x ≤ 1
  edge_bound : ∀ e, w e ≤ b
  pair_bound : ∀ y z, pairMass w y z ≤ d
  across : ∀ x y z, cls y = cls z → w (x,y,z) = 0
  heavy_internal : ∀ y z, 0 < p y z → cls y = cls z
  survivalY_pos : ∀ y, η ≤ survivalY p y
  survivalZ_pos : ∀ z, η ≤ survivalZ p z
  capY : ∀ y, loadY w y ≤ survivalY p y
  capZ : ∀ z, loadZ w z ≤ survivalZ p z
  clusterCard : ∀ c, (univ.filter (fun y => cls y=c)).card≤B

namespace LightData

variable {I : DenseInstance G C} {w : Edge G C → ℝ} {p : G → G → ℝ}
  {cls : G → G} {η b d : ℝ} {B : ℕ}
  (D : LightData I w p cls η b d B)
include D

omit [Fintype C] [DecidableEq C] [AddCommGroup G] D in
lemma freeY_nonneg (ω : ClusterOutcome G) (y : G) :
    0 ≤ freeY p cls ω y := by rcases freeY_cases p cls ω y with h|h <;> norm_num [h]
omit [Fintype C] [DecidableEq C] [AddCommGroup G] D in
lemma freeY_le (ω : ClusterOutcome G) (y : G) :
    freeY p cls ω y ≤ 1 := by rcases freeY_cases p cls ω y with h|h <;> norm_num [h]
omit [DecidableEq C] in
lemma freeZ_nonneg (ω : ClusterOutcome G) (z : G) : 0 ≤ freeZ p cls ω z := by
  rcases freeZ_cases p cls ω D.heavy_internal z with h|h <;> norm_num [h]
omit [DecidableEq C] in
lemma freeZ_le (ω : ClusterOutcome G) (z : G) : freeZ p cls ω z ≤ 1 := by
  rcases freeZ_cases p cls ω D.heavy_internal z with h|h <;> norm_num [h]

omit [DecidableEq C] in
lemma denom_pos (e : Edge G C) : 0 < survivalY p e.2.1 * survivalZ p e.2.2 :=
  mul_pos (D.eta_pos.trans_le (D.survivalY_pos _)) (D.eta_pos.trans_le (D.survivalZ_pos _))

omit [DecidableEq C] in
lemma reweight_nonneg (ω : ClusterOutcome G) (e : Edge G C) : 0 ≤ reweight w p cls ω e :=
  mul_nonneg (mul_nonneg (div_nonneg (D.nonneg e) (D.denom_pos e).le) (freeY_nonneg (p:=p) (cls:=cls) ω _)) (D.freeZ_nonneg ω _)

omit [DecidableEq C] in
lemma reweight_le_ratio (ω : ClusterOutcome G) (e : Edge G C) :
    reweight w p cls ω e ≤ w e/η^2 := by
  have hn : 0 ≤ w e/(survivalY p e.2.1*survivalZ p e.2.2) := div_nonneg (D.nonneg e) (D.denom_pos e).le
  calc
    _ ≤ w e/(survivalY p e.2.1*survivalZ p e.2.2)*freeY p cls ω e.2.1 :=
      mul_le_of_le_one_right (mul_nonneg hn (freeY_nonneg (p:=p) (cls:=cls) ω _)) (D.freeZ_le ω _)
    _ ≤ w e/(survivalY p e.2.1*survivalZ p e.2.2) := mul_le_of_le_one_right hn (freeY_le (p:=p) (cls:=cls) ω _)
    _ ≤ _ := ratio_bound _ _ _ _ _ (D.nonneg e) le_rfl D.eta_pos (D.survivalY_pos _) (D.survivalZ_pos _)

omit [DecidableEq C] in
lemma reweight_edge_bound (ω : ClusterOutcome G) (e : Edge G C) :
    reweight w p cls ω e ≤ b/η^2 :=
  (D.reweight_le_ratio ω e).trans (div_le_div_of_nonneg_right (D.edge_bound e) (sq_nonneg _))

omit [DecidableEq C] in
lemma reweight_zero_off (ω : ClusterOutcome G) (e : Edge G C) (he : e ∉ I.edges) :
    reweight w p cls ω e = 0 := by simp [reweight, D.zero_off _ he]

omit [DecidableEq C] in
lemma reweight_expect (L : ClusterLaw p cls) (e : Edge G C) :
    (productLaw L.localLaw).expect (fun ω => reweight w p cls ω e) = w e := by
  by_cases h : cls e.2.1 = cls e.2.2
  · have hh : w e = 0 := D.across e.1 e.2.1 e.2.2 h
    simp [reweight, hh]
  · have hfac := expect_mul_of_disjoint L.localLaw (freeY_depends p cls e.2.1)
      (freeZ_depends p cls D.heavy_internal e.2.2) (by simp [h])
    unfold reweight
    have hh : (fun ω : ClusterOutcome G => w e / (survivalY p e.2.1 * survivalZ p e.2.2) *
        freeY p cls ω e.2.1 * freeZ p cls ω e.2.2) =
        fun ω : ClusterOutcome G => w e / (survivalY p e.2.1 * survivalZ p e.2.2) *
          (freeY p cls ω e.2.1 * freeZ p cls ω e.2.2) := by funext ω; ring
    rw [hh, expect_const_mul, hfac, freeY_expect, freeZ_expect]
    exact div_mul_cancel₀ _ (D.denom_pos e).ne'

omit [DecidableEq C] in
lemma reweight_mass_expect (L : ClusterLaw p cls) :
    (productLaw L.localLaw).expect (fun ω => mass (reweight w p cls ω)) = mass w := by
  simp only [mass, expect_sum, D.reweight_expect]

omit [DecidableEq C] in
lemma reweight_depends (e : Edge G C) :
    dependsOn ({cls e.2.1, cls e.2.2}:Finset G) (fun ω => reweight w p cls ω e) := by
  intro ω ω' ha
  have hy := freeY_depends p cls e.2.1 ω ω' (fun c hc => ha c (by simp_all))
  have hz := freeZ_depends p cls D.heavy_internal e.2.2 ω ω' (fun c hc => ha c (by simp_all))
  simp [reweight, hy, hz]

omit [DecidableEq C] in
lemma reweight_pair_bound (ω : ClusterOutcome G) (y z : G) :
    pairMass (reweight w p cls ω) y z ≤ d/η^2 := by
  calc
    _ ≤ ∑ x : C, w (x,y,z)/η^2 := sum_le_sum (fun x _ => D.reweight_le_ratio ω (x,y,z))
    _ = pairMass w y z/η^2 := by simp [pairMass, sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (D.pair_bound y z) (sq_nonneg _)

omit [DecidableEq G] [DecidableEq C] [AddCommGroup G] D in
lemma loadY_reweight (ω : ClusterOutcome G) (y : G) :
    loadY (reweight w p cls ω) y = ∑ z, pairMass w y z/(survivalY p y*survivalZ p z)*
      freeY p cls ω y*freeZ p cls ω z := by
  unfold loadY
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [reweight, pairMass, sum_div, sum_mul]

omit [DecidableEq G] [DecidableEq C] [AddCommGroup G] D in
lemma loadZ_reweight (ω : ClusterOutcome G) (z : G) :
    loadZ (reweight w p cls ω) z = ∑ y, pairMass w y z/(survivalZ p z*survivalY p y)*
      freeZ p cls ω z*freeY p cls ω y := by
  unfold loadZ
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [reweight, pairMass, sum_div, sum_mul]
  apply sum_congr rfl
  intro x _
  ring

omit [DecidableEq C] in
lemma loadY_overrun (L : ClusterLaw p cls) (y : G) :
    (productLaw L.localLaw).expect (fun ω => max (loadY (reweight w p cls ω) y - 1) 0) ≤
      Real.sqrt ((B:ℝ)*d/η^2) := by
  simp_rw [loadY_reweight]
  apply location_overrun L.localLaw cls (cls y) η (survivalY p y) d B
    (pairMass w y) (survivalZ p) (fun ω => freeY p cls ω y) (fun z ω => freeZ p cls ω z)
    D.eta_pos (D.survivalY_pos y) D.survivalZ_pos
    (fun z => sum_nonneg (fun x _ => D.nonneg (x,y,z))) (D.pair_bound y) D.pair_bound_nonneg
  · rw [pairMass_row]
    exact D.capY y
  · intro z hz
    exact sum_eq_zero (fun x _ => D.across x y z hz.symm)
  · exact D.clusterCard
  · exact fun ω => freeY_nonneg (p:=p) (cls:=cls) ω y
  · exact fun ω => freeY_le (p:=p) (cls:=cls) ω y
  · exact freeY_depends p cls y
  · exact fun z ω => D.freeZ_nonneg ω z
  · exact fun z ω => D.freeZ_le ω z
  · exact freeZ_depends p cls D.heavy_internal
  · exact freeZ_expect L

omit [DecidableEq C] in
lemma loadZ_overrun (L : ClusterLaw p cls) (z : G) :
    (productLaw L.localLaw).expect (fun ω => max (loadZ (reweight w p cls ω) z - 1) 0) ≤
      Real.sqrt ((B:ℝ)*d/η^2) := by
  simp_rw [loadZ_reweight]
  apply location_overrun L.localLaw cls (cls z) η (survivalZ p z) d B
    (fun y => pairMass w y z) (survivalY p) (fun ω => freeZ p cls ω z) (fun y ω => freeY p cls ω y)
    D.eta_pos (D.survivalZ_pos z) D.survivalY_pos
    (fun y => sum_nonneg (fun x _ => D.nonneg (x,y,z))) (fun y => D.pair_bound y z) D.pair_bound_nonneg
  · rw [pairMass_col]
    exact D.capZ z
  · intro y hy
    exact sum_eq_zero (fun x _ => D.across x y z hy)
  · exact D.clusterCard
  · exact fun ω => D.freeZ_nonneg ω z
  · exact fun ω => D.freeZ_le ω z
  · exact freeZ_depends p cls D.heavy_internal z
  · exact fun y ω => freeY_nonneg (p:=p) (cls:=cls) ω y
  · exact fun y ω => freeY_le (p:=p) (cls:=cls) ω y
  · exact freeY_depends p cls
  · exact freeY_expect L

omit [Fintype C] [DecidableEq C] D in
lemma loadX_translation {v : Edge G C → ℝ} (hoff : ∀ e ∉ I.edges, v e=0) (x : C) :
    loadX v x = ∑ y, v (x,y,I.label x+y) := by
  unfold loadX
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ z : G, if z=I.label x+y then v (x,y,z) else 0 := by
      apply sum_congr rfl
      intro z _
      by_cases hz : z=I.label x+y
      · simp [hz]
      · simp [hz, hoff (x,y,z) (fun he => hz ((I.mem_edges _).mp he).2.2.2.symm)]
    _ = _ := by simp

omit [DecidableEq C] in
lemma loadX_overrun (L : ClusterLaw p cls) (x : C) :
    (productLaw L.localLaw).expect (fun ω => max (loadX (reweight w p cls ω) x - 1) 0) ≤
      Real.sqrt ((Fintype.card G:ℝ)*(4*(B:ℝ))*(b/η^2)^2) := by
  have h (ω : ClusterOutcome G) := loadX_translation (I := I) (D.reweight_zero_off ω) x
  simp_rw [h]
  apply copy_overrun L.localLaw cls (I.label x) B (b/η^2)
    (fun y ω => reweight w p cls ω (x,y,I.label x+y)) (div_nonneg D.edge_bound_nonneg (sq_nonneg _))
    D.clusterCard (fun y ω => D.reweight_nonneg ω _) (fun y ω => D.reweight_edge_bound ω _)
    (fun y => D.reweight_depends (x,y,I.label x+y))
  rw [expect_sum]
  simp only [D.reweight_expect]
  rw [← loadX_translation (I:=I) D.zero_off]
  exact D.capX x

omit [DecidableEq C] in
/-- Total expected excess before clipping. -/
lemma total_overrun (L : ClusterLaw p cls) :
    (productLaw L.localLaw).expect (fun ω => ∑ v : RoundingVertex G C,
      max (load (reweight w p cls ω) v-1) 0) ≤
      (Fintype.card C:ℝ)*Real.sqrt ((Fintype.card G:ℝ)*(4*(B:ℝ))*(b/η^2)^2) +
      2*(Fintype.card G:ℝ)*Real.sqrt ((B:ℝ)*d/η^2) := by
  rw [expect_sum]
  simp only [Fintype.sum_sum_type, load]
  have hX := sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset C)) => D.loadX_overrun L x)
  have hY := sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset G)) => D.loadY_overrun L y)
  have hZ := sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset G)) => D.loadZ_overrun L z)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hX hY hZ
  linarith

end LightData
end DenseCyclicSums
