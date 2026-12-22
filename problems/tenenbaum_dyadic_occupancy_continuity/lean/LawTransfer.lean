module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.DivisorGrowth
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PhaseCrosswalk
public import Mathlib.Tactic

@[expose] public section

open Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace Occupancy
noncomputable section

def naturalAverage (f : ℕ→ℝ) (N:ℕ) : ℝ := (∑ n∈Icc 1 N,f n)/(N:ℝ)

def exceptionCount (a b : ℕ→ℝ) (η:ℝ) (N:ℕ) : ℕ :=
  ((Icc 1 N).filter (fun n=>η < |a n-b n|)).card

theorem average_lipschitz_error (a b:ℕ→ℝ) (f:ℝ→ℝ) (L B η δ:ℝ)
    (hL:0≤L) (hB:0≤B) (hη:0≤η) (_hδ:0≤δ)
    (hLip:∀ x y,|f x-f y|≤L*|x-y|) (hbound:∀ x,|f x|≤B)
    (N:ℕ) (hN:0<N) (hbad:(exceptionCount a b η N:ℝ)≤N*δ) :
    |naturalAverage (f∘a) N-naturalAverage (f∘b) N|≤L*η+2*B*δ := by
  let S:=Icc 1 N
  let E:=S.filter (fun n=>η < |a n-b n|)
  have hcard : S.card=N := by simp [S,Nat.card_Icc]
  have hcardE : (E.card:ℝ)≤N*δ := hbad
  have he : |∑ n∈S,(f (a n)-f (b n))|≤(N:ℝ)*(L*η)+E.card*(2*B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have H : ∀ n∈S,|f (a n)-f (b n)|≤L*η+(if n∈E then 2*B else 0) := by
      intro n hn
      by_cases h : n∈E
      · rw [ite_eq_left h]
        have H := abs_sub (f (a n)) (f (b n))
        linarith [hbound (a n),hbound (b n),mul_nonneg hL hη]
      · rw [ite_eq_right h,add_zero]
        have H : |a n-b n|≤η := by
          by_contra! h'
          exact h (mem_filter.mpr ⟨hn,h'⟩)
        exact (hLip _ _).trans (mul_le_mul_of_nonneg_left H hL)
    refine (Finset.sum_le_sum H).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hcard,←Finset.sum_filter]
    have hS : S.filter (·∈E)=E := by ext n; simp [E]
    rw [hS,Finset.sum_const,nsmul_eq_mul]
  have H : |∑ n∈S,(f (a n)-f (b n))|≤(N:ℝ)*(L*η)+(N*δ)*(2*B) :=
    he.trans (by linarith [mul_le_mul_of_nonneg_right hcardE (show 0≤2*B by positivity)])
  unfold naturalAverage
  rw [←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos (show (0:ℝ)<N by exact_mod_cast hN)]
  apply (div_le_iff₀ (by exact_mod_cast hN)).mpr
  convert H using 1
  · rfl
  · ring

theorem approximate_means_limit (a : ℕ→ℝ) (b : ℕ→ℕ→ℝ) (f:ℝ→ℝ)
    (L B : ℝ) (hL:0≤L) (hB:0≤B)
    (hLip:∀ x y,|f x-f y|≤L*|x-y|) (hbound:∀ x,|f x|≤B)
    (m:ℕ→ℝ) (z:ℝ)
    (happrox:∀ η δ:ℝ,0<η → 0<δ → ∀ K:ℕ,∃ j≥K,∀ᶠ N in atTop,
        (exceptionCount a (b j) η N:ℝ)≤N*δ)
    (hfinite:∀ j,Tendsto (naturalAverage (f∘b j)) atTop (𝓝 (m j)))
    (hlimit:Tendsto m atTop (𝓝 z)) :
    Tendsto (naturalAverage (f∘a)) atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop] at hlimit ⊢
  intro ε hε
  let η:=ε/(8*(L+1))
  let δ:=ε/(16*(B+1))
  have hη : 0<η := by dsimp [η];positivity
  have hδ : 0<δ := by dsimp [δ];positivity
  obtain ⟨K,hK⟩:=hlimit (ε/4) (by positivity)
  obtain ⟨j,hj,happrox⟩:=happrox η δ hη hδ K
  have h1 := hK j hj
  specialize hfinite j
  rw [Metric.tendsto_atTop] at hfinite
  obtain ⟨N1,hN1⟩:=hfinite (ε/4) (by positivity)
  obtain ⟨N2,hN2⟩:=eventually_atTop.mp happrox
  refine ⟨max 1 (max N1 N2),fun N hN=>?_⟩
  have hpos : 0<N := by omega
  have h1N : N1≤N := by omega
  have h2N : N2≤N := by omega
  have he := average_lipschitz_error a (b j) f L B η δ hL hB hη.le hδ.le hLip hbound N hpos (hN2 N h2N)
  have heL : L*η≤ε/8 := by
    dsimp [η]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have heB : 2*B*δ≤ε/8 := by
    dsimp [δ]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have h2 := hN1 N h1N
  simp only [Real.dist_eq] at h1 h2 ⊢
  calc
    _ ≤ |naturalAverage (f∘a) N-naturalAverage (f∘b j) N| +
        |naturalAverage (f∘b j) N-m j| + |m j-z| := by
      have H1 := abs_sub_le (naturalAverage (f∘a) N) (naturalAverage (f∘b j) N) z
      have H2 := abs_sub_le (naturalAverage (f∘b j) N) (m j) z
      linarith
    _ < ε := by linarith

def upperDyadicRatio (n:ℕ) : ℝ := ((phaseBins (divisorCenters n) 0).card:ℝ)/(n.divisors.card:ℝ)
def lowerDyadicRatio (n:ℕ) : ℝ := ((lowerBins n).card:ℝ)/(n.divisors.card:ℝ)

theorem dyadic_lipschitz_average_diff (f:ℝ→ℝ) (L:ℝ) (hL:0≤L)
    (hLip:∀ x y,|f x-f y|≤L*|x-y|) :
    Tendsto (fun N=>naturalAverage (f∘upperDyadicRatio) N-
      naturalAverage (f∘lowerDyadicRatio) N) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) ?_
    (by simpa only [mul_zero] using (tendsto_const_nhds (x:=L)).mul reciprocalTau_mean_zero_unconditional)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  unfold naturalAverage
  rw [←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos (show (0:ℝ)<N by exact_mod_cast hN)]
  rw [←mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  exact (hLip _ _).trans (mul_le_mul_of_nonneg_left
    (normalized_dyadic_error n (by have := (mem_Icc.mp hn).1;omega)) hL)

theorem lower_law_from_upper (f:ℝ→ℝ) (L:ℝ) (hL:0≤L)
    (hLip:∀ x y,|f x-f y|≤L*|x-y|) (z:ℝ)
    (h:Tendsto (naturalAverage (f∘upperDyadicRatio)) atTop (𝓝 z)) :
    Tendsto (naturalAverage (f∘lowerDyadicRatio)) atTop (𝓝 z) := by
  have H:=h.sub (dyadic_lipschitz_average_diff f L hL hLip)
  simpa only [sub_sub_cancel,sub_zero] using H

#print axioms approximate_means_limit
#print axioms lower_law_from_upper
end
end Occupancy
