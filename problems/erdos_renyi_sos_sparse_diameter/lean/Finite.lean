module
public import problems.erdos_renyi_sos_sparse_diameter.lean.Cover
public import problems.erdos_renyi_sos_sparse_diameter.lean.Budget
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace ERSGolden
open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem shortPairs_zero_card_le : (shortPairs G 0).card ≤ Fintype.card V := by
  calc
    _ ≤ ∑ u : V, (({u} : Finset V) ×ˢ reachSet G 0 u).card := Finset.card_biUnion_le
    _ = _ := by simp [reachSet_zero]

theorem shortUnion_card_le {d k : ℕ} (hk : 1≤k) (hG : degreeBound G k) :
    ((Finset.range (d-1)).biUnion (fun j => shortPairs G (j+1))).card ≤
      (d-1) * (2 * edgeCount G * k^(d-2)) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (d-1), (shortPairs G (j+1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (d-1), 2 * edgeCount G * k^(d-2) := by
      apply Finset.sum_le_sum
      intro j hj
      refine (shortPairs_card_le G hG j).trans ?_
      have hj' : j≤d-2 := by have := Finset.mem_range.mp hj; omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk hj')
    _ = _ := by simp

theorem badUnion_card_le {d k T : ℕ} (hG : degreeBound G k) :
    ((Finset.range (d-1)).biUnion (fun j => badPairs G d T (j+1))).card ≤
      (d-1) * (2 * edgeCount G * T * k^(d-2)) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (d-1), (badPairs G d T (j+1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (d-1), 2 * edgeCount G * T * k^(d-2) := by
      apply Finset.sum_le_sum
      intro j hj
      exact badPairs_card_le G hG (by omega) (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by simp

/-- The diagonal, high-endpoint pairs, short pairs, low-interior pairs and good
pairs together cover every ordered pair. This is the finite combinatorial bound. -/
theorem raw_pair_bound {d k T : ℕ} (hd : 3≤d) (hk : 1≤k)
    (hG : degreeBound G k) (hD : diameterBound G d) :
    (Fintype.card V)^2 ≤ Fintype.card V +
      (highSet G T).card * Fintype.card V + Fintype.card V * (highSet G T).card +
      (d-1)*(2*edgeCount G*k^(d-2)) + (d-1)*(2*edgeCount G*T*k^(d-2)) +
      goodWeight G (highSet G T) (d-2) := by
  have he : (coverPairs G d T).card = (Fintype.card V)^2 := by
    rw [coverPairs_univ G hd hD, Finset.card_univ, Fintype.card_prod, pow_two]
  rw [← he]
  unfold coverPairs
  calc
    _ ≤ (shortPairs G 0).card + ((highSet G T) ×ˢ (Finset.univ : Finset V)).card +
        ((Finset.univ : Finset V) ×ˢ highSet G T).card +
        ((Finset.range (d-1)).biUnion (fun j => shortPairs G (j+1))).card +
        ((Finset.range (d-1)).biUnion (fun j => badPairs G d T (j+1))).card +
        (goodPairs G (highSet G T) (d-2)).card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    _ ≤ _ := by
      simp only [Finset.card_product, Finset.card_univ]
      gcongr
      · exact shortPairs_zero_card_le G
      · exact shortUnion_card_le G hk hG
      · exact badUnion_card_le G hG
      · exact goodPairs_card_le G _ _

/-- Finite inequality implying the universal asymptotic golden-ratio lower bound. -/
theorem finite_golden_bound {d k T : ℕ} (hd : 3≤d) (hk : 1≤k) (hT : 1≤T)
    (hG : degreeBound G k) (hD : diameterBound G d) :
    (Fintype.card V : ℝ)^2 ≤ (Fintype.card V : ℝ) + (edgeCount G : ℝ) *
      (4*(Fintype.card V : ℝ)/(T:ℝ) +
      2*((d-1:ℕ):ℝ)*(1+(T:ℝ))*(k:ℝ)^(d-2) + 2*goldenR^5*(k:ℝ)^(d-1)) := by
  let n : ℝ := Fintype.card V
  let e : ℝ := edgeCount G
  let H := highSet G T
  have hraw := raw_pair_bound G (T := T) hd hk hG hD
  have hraw' : n^2 ≤ n + (H.card:ℝ)*n + n*(H.card:ℝ) +
      ((d-1:ℕ):ℝ)*(2*e*(k:ℝ)^(d-2)) +
      ((d-1:ℕ):ℝ)*(2*e*(T:ℝ)*(k:ℝ)^(d-2)) +
      (goodWeight G H (d-2):ℝ) := by
    dsimp [n,e,H]
    exact_mod_cast hraw
  have hH := highSet_card_mul_le G T
  have hH' : (H.card:ℝ)*(T:ℝ)≤2*e := by
    dsimp [H,e]
    exact_mod_cast hH
  have hT' : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  have hHdiv : (H.card:ℝ) ≤ 2*e/(T:ℝ) := (le_div_iff₀ hT').mpr hH'
  have hcal := goodWeight_calibrated G hG H (d-3)
  rw [show d-3+1=d-2 by omega, show d-3+2=d-1 by omega] at hcal
  have hn : 0≤n := Nat.cast_nonneg _
  change n^2 ≤ n + e*(4*n/(T:ℝ)+2*((d-1:ℕ):ℝ)*(1+(T:ℝ))*(k:ℝ)^(d-2)+2*goldenR^5*(k:ℝ)^(d-1))
  calc
    _ ≤ n + (H.card:ℝ)*n + n*(H.card:ℝ) +
      ((d-1:ℕ):ℝ)*(2*e*(k:ℝ)^(d-2)) +
      ((d-1:ℕ):ℝ)*(2*e*(T:ℝ)*(k:ℝ)^(d-2)) + (goodWeight G H (d-2):ℝ) := hraw'
    _ ≤ n + (2*e/(T:ℝ))*n + n*(2*e/(T:ℝ)) +
      ((d-1:ℕ):ℝ)*(2*e*(k:ℝ)^(d-2)) +
      ((d-1:ℕ):ℝ)*(2*e*(T:ℝ)*(k:ℝ)^(d-2)) + 2*goldenR^5*(k:ℝ)^(d-1)*e := by gcongr
    _ = _ := by ring

/-- The zero-degree case is harmless: a graph of finite diameter with no edges
has at most one vertex. This allows arbitrary initial sequence terms. -/
theorem finite_golden_bound_all {d k T : ℕ} (hd : 3≤d) (hT : 1≤T)
    (hG : degreeBound G k) (hD : diameterBound G d) :
    (Fintype.card V : ℝ)^2 ≤ (Fintype.card V : ℝ) + (edgeCount G : ℝ) *
      (4*(Fintype.card V : ℝ)/(T:ℝ) +
      2*((d-1:ℕ):ℝ)*(1+(T:ℝ))*(k:ℝ)^(d-2) + 2*goldenR^5*(k:ℝ)^(d-1)) := by
  by_cases hk : 1≤k
  · exact finite_golden_bound G hd hk hT hG hD
  have hno : ∀ u v, ¬ G.Adj u v := by
    intro u v ha
    have := hG u
    have := ha.degree_pos_left
    omega
  have hsub : Subsingleton V := ⟨fun u v => by
    obtain ⟨p,_⟩ := hD u v
    cases p with
    | nil => rfl
    | cons h q => exact (hno _ _ h).elim⟩
  have hn := Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hnR : (Fintype.card V : ℝ) ≤ 1 := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hnonneg : 0 ≤ (edgeCount G : ℝ) *
      (4*(Fintype.card V : ℝ)/(T:ℝ) +
      2*((d-1:ℕ):ℝ)*(1+(T:ℝ))*(k:ℝ)^(d-2) + 2*goldenR^5*(k:ℝ)^(d-1)) := by
    positivity [goldenR_pos]
  nlinarith [mul_le_mul_of_nonneg_left hnR hn0]

end ERSGolden
