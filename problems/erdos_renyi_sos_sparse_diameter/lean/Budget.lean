module
public import problems.erdos_renyi_sos_sparse_diameter.lean.Good
public import problems.erdos_renyi_sos_sparse_diameter.lean.Golden
@[expose] public section

namespace ERSGolden
open Finset SimpleGraph
variable {V:Type*} [Fintype V] [DecidableEq V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]

/-- Every neighbor lies in exactly one of the two parts. -/
theorem degree_partition (H:Finset V) (v:V) :
    lowDegree G H v + highDegree G H v = G.degree v := by
  unfold lowDegree highDegree
  rw [card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree]

theorem lowDegree_eq_sum (H:Finset V) (v:V) :
    lowDegree G H v = ∑ w∈(univ:Finset V)\H, (if G.Adj v w then 1 else 0 : ℕ) := by
  have he : G.neighborFinset v\H=((univ:Finset V)\H).filter (fun w=>G.Adj v w) := by
    ext w
    simp [and_comm]
  unfold lowDegree
  rw [he,card_eq_sum_ones,sum_filter]

theorem highDegree_eq_sum (H:Finset V) (v:V) :
    highDegree G H v=∑ w∈H,(if G.Adj v w then 1 else 0 : ℕ) := by
  have he : G.neighborFinset v ∩ H=H.filter (fun w=>G.Adj v w) := by
    ext w
    simp [and_comm]
  unfold highDegree
  rw [he,card_eq_sum_ones,sum_filter]

/-- Edges between the two parts can be counted from either end. -/
theorem cross_degree_sum (H:Finset V) :
    ∑ u∈H,lowDegree G H u=∑ v∈(univ:Finset V)\H,highDegree G H v := by
  simp_rw [lowDegree_eq_sum G H,highDegree_eq_sum G H]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro u hu
  by_cases h:G.Adj u v
  · simp only [ite_eq_left h,ite_eq_left h.symm]
  · have hh : ¬G.Adj v u := fun h'=>h h'.symm
    simp only [ite_eq_right h,ite_eq_right hh]

/-- Cross edges use one unit, high-high edges half a unit when charged to their
high endpoint. Their total is at most the graph's edge count. -/
theorem edge_degree_budget (H:Finset V) :
    ∑ x : {v:V // v∈H}, (2*lowDegree G H x.val + highDegree G H x.val) ≤ 2*edgeCount G := by
  rw [Finset.sum_coe_sort H (fun x=>2*lowDegree G H x+highDegree G H x)]
  calc
    _ = ∑ x∈H,G.degree x + ∑ x∈H,lowDegree G H x := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      rw [←degree_partition G H x]
      ring
    _ = ∑ x∈H,G.degree x + ∑ x∈(univ:Finset V)\H,highDegree G H x := by rw[cross_degree_sum G H]
    _ ≤ ∑ x∈H,G.degree x + ∑ x∈(univ:Finset V)\H,G.degree x := by
      apply Nat.add_le_add_left
      apply sum_le_sum
      intro x hx
      have hh:=degree_partition G H x
      omega
    _ = ∑ x:V,G.degree x := by
      rw [add_comm,sum_sdiff (subset_univ H)]
    _ = _ := G.sum_degrees_eq_twice_card_edges

/-- Summing the optimal golden-ratio pointwise bound under the exact edge budget. -/
theorem goodWeight_calibrated {k:ℕ} (hG:degreeBound G k) (H:Finset V) (j:ℕ) :
    (goodWeight G H (j+1):ℝ) ≤
      2*goldenR^5*(k:ℝ)^(j+2)*(edgeCount G:ℝ) := by
  let a : {v:V // v∈H}→ℕ := fun x=>lowDegree G H x.val
  let b : {v:V // v∈H}→ℕ := fun x=>highDegree G H x.val
  have hg : (goodWeight G H (j+1):ℝ) ≤ (k:ℝ)^j *
      ∑ x : {v:V // v∈H}, (b x:ℝ)*(a x:ℝ)^2 := by
    exact_mod_cast goodWeight_le G hG H j
  have hB : ∑ x : {v:V // v∈H}, (2*(a x:ℝ)+(b x:ℝ)) ≤ 2*(edgeCount G:ℝ) := by
    exact_mod_cast edge_degree_budget G H
  have hscaled : ∑ x : {v:V // v∈H}, (b x:ℝ)*(a x:ℝ)^2 ≤
      goldenR^5*(k:ℝ)^2*(2*(edgeCount G:ℝ)) := by
    calc
      _ ≤ ∑ x : {v:V // v∈H}, goldenR^5*(k:ℝ)^2*(2*(a x:ℝ)+(b x:ℝ)) := by
        apply sum_le_sum
        intro x hx
        have hab : a x + b x ≤ k := by
          change lowDegree G H x.val + highDegree G H x.val≤k
          rw[degree_partition G H]
          exact hG x.val
        have h := golden_scaled (a x) (b x) k hab
        convert h using 1; ring
      _ = goldenR^5*(k:ℝ)^2*(∑ x : {v:V // v∈H}, (2*(a x:ℝ)+(b x:ℝ))) := by rw[mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity [goldenR_pos])
  calc
    _ ≤ (k:ℝ)^j * ∑ x : {v:V // v∈H}, (b x:ℝ)*(a x:ℝ)^2 := hg
    _ ≤ (k:ℝ)^j * (goldenR^5*(k:ℝ)^2*(2*(edgeCount G:ℝ))) :=
      mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = _ := by rw[pow_add]; ring

end ERSGolden
