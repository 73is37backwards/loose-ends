module
public import problems.lew_compound_laplacian.lean.LowerState
import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
open Finset Matrix
namespace LewLower
open Lew.Bits Lew.Fermion
noncomputable section

def edgeSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2 ∧ A ij.1 ij.2 = 1)

theorem edgeSet_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n)
    (he : e ∈ edgeSet A) : e.1 < e.2 := (Finset.mem_filter.mp he).2.1

theorem adjacency_formula {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsAdjMatrix)
    (i j : Fin n) : A i j = (if i < j ∧ A i j = 1 then 1 else 0) +
      (if j < i ∧ A j i = 1 then 1 else 0) := by
  by_cases h : i=j
  · subst j; simp [hA.apply_diag]
  · have hs : A j i = A i j := hA.symm.apply _ _
    rcases lt_or_gt_of_ne h with hh|hh <;>
      rcases hA.zero_or_one i j with hz|ho <;> simp_all [not_lt.mpr hh.le]

theorem hop_edge_set {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsAdjMatrix) :
    hop A = ∑ e ∈ edgeSet A, (C e.1 * D e.2 + C e.2 * D e.1) := by
  classical
  unfold hop edgeSet
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  conv_lhs =>
    congr
    · skip
    · ext i
      congr
      · skip
      · ext j
        rw [adjacency_formula hA i j,add_smul]
  simp only [Finset.sum_add_distrib,ite_smul,one_smul,zero_smul,ite_add_zero]
  congr 1
  rw [Finset.sum_comm]

theorem occupation_cap {n h : ℕ} (x : Config n) (hx : weight x=h)
    (T : Finset (Fin n × Fin n)) (ht : ∀ e∈T, e.1<e.2) :
    ∑ e ∈ T, occ e.1 x * occ e.2 x ≤ (h:ℝ)*(h-1:ℕ)/2 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
  have hc : S.card = h := by simpa [S,weight] using hx
  let U : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun ij => ij.1 < ij.2 ∧ ij.1 ∈ S ∧ ij.2 ∈ S)
  have he (e : Fin n × Fin n) : occ e.1 x * occ e.2 x =
      if e.1 ∈ S ∧ e.2 ∈ S then 1 else 0 := by
    cases h1 : x e.1 <;> cases h2 : x e.2 <;> simp [S,occ,h1,h2]
  simp only [he]
  have hsub : (T.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)) ⊆ U := by
    intro e he
    have H := Finset.mem_filter.mp he
    simp [U,ht _ H.1,H.2]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have hle := Finset.card_le_card hsub
  have hcard : 2 * U.card = h * (h-1) := by
    have hu : U = (S×ˢS).filter (fun ij => ij.1 < ij.2) := by
      ext e
      simp [U,and_comm]
    rw [hu,Finset.card_product_filter_lt,hc]
    exact (Nat.choose_two_right h) ▸ by
      have H : 2 ∣ h*(h-1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self h)
      omega
  have hR : ((T.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card : ℝ) ≤ U.card := by exact_mod_cast hle
  have hEq : 2 * (U.card:ℝ) = h * (h-1:ℕ) := by exact_mod_cast hcard
  linarith

theorem wave_lower {n h : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsAdjMatrix)
    (ψ : WF n) (hs : sector h ψ) (he : hop A ψ = ((h:ℝ)*q) • ψ) :
    ((h:ℝ)*q-(h:ℝ)*(h-1:ℕ)/2) * dotF ψ ψ ≤
      ∑ e ∈ edgeSet A, dotF ψ (holeEdge e.1 e.2 ψ) := by
  classical
  have H (x : Config n) : (h*q) * ψ x =
      ∑ e ∈ edgeSet A, (op true e.1 (op false e.2 ψ) x + op true e.2 (op false e.1 ψ) x) := by
    rw [hop_edge_set hA] at he
    have hh := congrFun he x
    simpa [LinearMap.sum_apply,Finset.sum_apply,C,D,opL] using hh.symm
  unfold dotF holeEdge
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : weight x=h
  · simp only [mul_add,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp_rw [←mul_add]
    rw [← Finset.mul_sum,← H x]
    have hc := occupation_cap x hx (edgeSet A) (edgeSet_lt A)
    have hcap : (∑ e ∈ edgeSet A, occ e.1 x * occ e.2 x * ψ x) = ψ x * ∑ e ∈ edgeSet A, occ e.1 x * occ e.2 x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [hcap]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (ψ x))]
  · rw [hs x hx]
    simp

end
end LewLower
#print axioms LewLower.wave_lower
