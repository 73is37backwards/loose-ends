module
public import problems.erdos_nathanson_squarefree_oscillation.lean.Defs
@[expose] public section

namespace SquarefreeOscillation
open scoped BigOperators

/-- The sparse reservoir leaves arbitrarily large targets on which all representations
using old data have distinct entries and use only the reservoir (in fact avoid V). -/
theorem old_only_target (h : ℕ) (hh : 1 ≤ h) (X : Set ℕ) (res : Reservoir h X)
    (V : Finset ℕ) (B : ℕ) : ∃ w > B, ∀ a : Fin h → ℕ,
      (∀ i, a i ∈ X ∨ a i ∈ V) → ∑ i, a i = w →
        Function.Injective a ∧ ∀ i, a i ∈ X := by
  classical
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, h = k+1 := ⟨h-1, by omega⟩
  have hsparse := res.2.2.2 V.card (1/(4*((V.card+k+1 : ℕ):ℝ))) (by positivity)
  obtain ⟨N,hN⟩ := hsparse
  let W := max (B+1) (N+1)
  have hWB : B < W := by dsimp [W]; omega
  have hWN : N ≤ 2*W := by dsimp [W]; omega
  let M := initialSegment X (2*W) ∪ V
  let U : Finset (Fin k → ↥M) := Finset.univ
  let S1 := (V ×ˢ U).image (fun z => z.1 + ∑ i, (z.2 i).val)
  let S2 := ((Finset.univ : Finset (Fin k)) ×ˢ U).image (fun z => (z.2 z.1).val + ∑ i, (z.2 i).val)
  let S := S1 ∪ S2
  have hU : U.card = M.card^k := by simp [U]
  have hS1 : S1.card ≤ V.card*M.card^k := by
    calc
      S1.card ≤ (V ×ˢ U).card := Finset.card_image_le
      _ = _ := by simp [hU]
  have hS2 : S2.card ≤ k*M.card^k := by
    calc
      S2.card ≤ ((Finset.univ : Finset (Fin k)) ×ˢ U).card := Finset.card_image_le
      _ = _ := by simp [hU]
  have hS : S.card ≤ (V.card+k)*M.card^k := by
    exact (Finset.card_union_le _ _).trans (by rw [add_mul]; exact add_le_add hS1 hS2)
  have hM : M.card ≤ (initialSegment X (2*W)).card + V.card := Finset.card_union_le _ _
  have hMR : (M.card : ℝ)^k ≤ ((initialSegment X (2*W)).card+V.card : ℝ)^k := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast hM
  have hPow := hMR.trans (by simpa only [Nat.add_sub_cancel] using hN (2*W) hWN)
  have hSreal : (S.card : ℝ) ≤ (V.card+k : ℝ)*(M.card : ℝ)^k := by exact_mod_cast hS
  have hSp : (S.card : ℝ) ≤ (W:ℝ)/2 := by
    have H := hSreal.trans (mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ (V.card+k:ℝ)))
    push_cast at H
    have hC : (0:ℝ) < (V.card:ℝ)+k+1 := by positivity
    have hratio : ((V.card:ℝ)+k) * (1/(4*((V.card:ℝ)+k+1)) * (2*(W:ℝ))) ≤ (W:ℝ)/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr

      field_simp
      nlinarith [show (0:ℝ) ≤ W by positivity]
    exact H.trans hratio
  let interval := Finset.Icc W (2*W)
  have hI : interval.card = W+1 := by simp [interval, Nat.card_Icc]; omega
  have hex : ∃ w ∈ interval, w ∉ S := by
    by_contra H
    push Not at H
    have hsub : interval ⊆ S := H
    have Hc := Finset.card_le_card hsub
    rw [hI] at Hc
    have Hc' : (W:ℝ)+1 ≤ S.card := by exact_mod_cast Hc
    linarith
  obtain ⟨w, hwI, hwS⟩ := hex
  have hw : W ≤ w ∧ w ≤ 2*W := Finset.mem_Icc.mp hwI
  refine ⟨w, hWB.trans_le hw.1, ?_⟩
  intro a ha hsum
  have hMemb (i : Fin (k+1)) : a i ∈ M := by
    have hai : a i ≤ w := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rcases ha i with hx | hv
    · apply Finset.mem_union.mpr; left
      simp [initialSegment, hx, Nat.lt_succ_of_le (hai.trans hw.2)]
    · exact Finset.mem_union.mpr (Or.inr hv)
  have hnoV (i : Fin (k+1)) : a i ∉ V := by
    intro hv
    let b : Fin k → ↥M := fun j => ⟨a (i.succAbove j), hMemb _⟩
    have heq : a i + ∑ j, (b j).val = w := by
      rw [← hsum]
      exact (Fin.sum_univ_succAbove a i).symm
    apply hwS
    apply Finset.mem_union.mpr; left
    apply Finset.mem_image.mpr
    exact ⟨(a i,b), Finset.mem_product.mpr ⟨hv, Finset.mem_univ b⟩, heq⟩
  refine ⟨?_, fun i => (ha i).resolve_right (hnoV i)⟩
  intro i j hij
  by_contra hne
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  let b : Fin k → ↥M := fun t => ⟨a (i.succAbove t), hMemb _⟩
  have heq : (b l).val + ∑ t, (b t).val = w := by
    change a (i.succAbove l) + ∑ t, a (i.succAbove t) = w
    rw [hl, ← hij, ← hsum]
    exact (Fin.sum_univ_succAbove a i).symm
  apply hwS
  apply Finset.mem_union.mpr; right
  apply Finset.mem_image.mpr
  exact ⟨(l,b), Finset.mem_product.mpr ⟨Finset.mem_univ l, Finset.mem_univ b⟩, heq⟩

end SquarefreeOscillation
