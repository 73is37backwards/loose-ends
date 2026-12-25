module

public import problems.simplex_shadow_covering.lean.Volume
public import problems.simplex_shadow_covering.lean.Chart
public import problems.simplex_shadow_covering.lean.Projection
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
namespace SimplexShadow
open Set MeasureTheory MeasureTheory.Measure Finset
open scoped ENNReal BigOperators

theorem chart_model_eq (n : ℕ) (a c : ℝ) (hc : 2*c=((n:ℝ)-1)*a) :
    Chart.bary ⁻¹' Body (Fin (n+1)) a = Chart.body n a c := by
  ext x
  simp only [Set.mem_preimage, Body, Chart.body, Set.mem_ofPred_eq, Chart.bary_sum,
    true_and, Fintype.card_fin, Nat.cast_add, Nat.cast_one, hc]
  ring_nf

theorem chart_simplex_eq (n : ℕ) :
    Chart.bary ⁻¹' Simplex (Fin (n+1)) = Volume.unit n := by
  ext x
  change ((∑i,Chart.bary x i)=1 ∧ ∀i,0≤Chart.bary x i) ↔ _
  simp only [Chart.bary_sum, eq_self, true_and, Fin.forall_fin_succ]
  change (0≤1-∑j,x j ∧ ∀j,0≤x j) ↔ ((∀j,0≤x j) ∧ ∑j,x j≤1)
  rw [sub_nonneg]; exact and_comm

theorem chart_model_volume (n : ℕ) (hn : 2 ≤ n) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 2*c=((n:ℝ)-1)*a) :
    volume.real (Chart.body n a c) / volume.real (Volume.unit n) =
      (2*(n:ℝ) * (max (1-((n:ℝ)+1)*c) 0)^n -
        ((n:ℝ)+1)*(max (1-2*(((n:ℝ)+1)*c)) 0)^n) / ((n:ℝ)-1) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hc' : -a ≤ c := by nlinarith [mul_nonneg (sub_nonneg.mpr hn'.le) ha]
  have H := Chart.body_real n a c hc'
  change volume.real (Chart.body n a c) =
    volume.real (Volume.central n c) + ((n:ℝ)+1)*volume.real (Volume.cap0 n a c) at H
  rw [H,Volume.central_real n (by omega),Volume.cap0_real n hn ha hc]
  rw [max_comm (0:ℝ) _, max_comm (0:ℝ) _, mul_assoc 2 ((n:ℝ)+1) c]
  field_simp [ne_of_gt (sub_pos.mpr hn'), (Volume.unit_pos n (by omega)).ne']
  ring

theorem bary_model_volume (n : ℕ) (hn : 2 ≤ n) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 2*c=((n:ℝ)-1)*a) :
    volume.real (Chart.bary ⁻¹' Body (Fin (n+1)) a) /
      volume.real (Chart.bary ⁻¹' Simplex (Fin (n+1))) =
      (2*(n:ℝ) * (max (1-((n:ℝ)+1)*c) 0)^n -
        ((n:ℝ)+1)*(max (1-2*(((n:ℝ)+1)*c)) 0)^n) / ((n:ℝ)-1) := by
  rw [chart_model_eq n a c hc,chart_simplex_eq,chart_model_volume n hn ha hc]

theorem chart_bary_continuous {n : ℕ} (i : Fin (n+1)) :
    Continuous (fun x : Chart.X n ↦ Chart.bary x i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Chart.bary,Fin.cons_zero]; fun_prop
  · simp only [Chart.bary,Fin.cons_succ]; exact continuous_apply j

theorem chart_model_closed (n : ℕ) (a c : ℝ) : IsClosed (Chart.body n a c) := by
  rw [Chart.body,Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (chart_bary_continuous i)
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    by_cases h : i = j
    · subst j; simp
    · simpa [h] using (isClosed_le continuous_const ((chart_bary_continuous i).add (chart_bary_continuous j)) :
        IsClosed {x : Chart.X n | 2*c ≤ Chart.bary x i + Chart.bary x j})

theorem chart_model_compact (n : ℕ) (a c : ℝ) : IsCompact (Chart.body n a c) := by
  apply IsCompact.of_isClosed_subset (s:=Set.Icc (fun _ : Fin n ↦ -a) (fun _ ↦ 1+(n:ℝ)*a))
    isCompact_Icc (chart_model_closed n a c)
  intro x hx
  refine ⟨fun i ↦ hx.1 i.succ, ?_⟩
  intro i
  have H := Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ Chart.bary x j + a)
    (fun j _ ↦ by linarith [hx.1 j]) (Finset.mem_univ i.succ)
  rw [Finset.sum_add_distrib, Chart.bary_sum] at H
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, Chart.bary, Fin.cons_succ] at H
  change x i ≤ 1 + (n:ℝ)*a
  nlinarith

theorem chart_bary_mix {n : ℕ} (x y : Chart.X n) {p q : ℝ} (hpq : p+q=1) (i : Fin (n+1)) :
    Chart.bary (p • x + q • y) i = p * Chart.bary x i + q * Chart.bary y i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Chart.bary,Fin.cons_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      sum_add_distrib, ← mul_sum]; linarith
  · rfl

theorem chart_model_convex (n : ℕ) (a c : ℝ) : Convex ℝ (Chart.body n a c) := by
  intro x hx y hy p q hp hq hpq
  constructor
  · intro i
    rw [chart_bary_mix x y hpq]
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr (hx.1 i)), mul_nonneg hq (sub_nonneg.mpr (hy.1 i)),
      congrArg (· * a) hpq]
  · intro i j hij
    rw [chart_bary_mix x y hpq,chart_bary_mix x y hpq]
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr (hx.2 i j hij)),
      mul_nonneg hq (sub_nonneg.mpr (hy.2 i j hij)), congrArg (· * c) hpq]

theorem chart_model_interior (n : ℕ) {a c : ℝ} (hac : -a ≤ c) (ht : ((n:ℝ)+1)*c < 1) :
    (interior (Chart.body n a c)).Nonempty := by
  let k := ((n:ℝ)+1)⁻¹
  have hNp : 0 < (n:ℝ)+1 := by positivity
  have hk : c < k := by
    dsimp [k]; rw [← one_div,lt_div_iff₀ hNp]; linarith
  let s : Set (Chart.X n) := {x | ∀i,c<Chart.bary x i}
  have hs : IsOpen s := by
    dsimp only [s]; rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (chart_bary_continuous i)
  have hsub : s ⊆ Chart.body n a c := by
    intro x hx
    exact ⟨fun i ↦ hac.trans (hx i).le, fun i j _ ↦ by linarith [hx i,hx j]⟩
  refine ⟨fun _ ↦ k, hs.subset_interior_iff.mpr hsub ?_⟩
  have H : ((n:ℝ)+1)*k=1 := mul_inv_cancel₀ hNp.ne'
  intro i; refine Fin.cases ?_ (fun j ↦ hk) i
  simp only [Chart.bary,Fin.cons_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

end SimplexShadow
