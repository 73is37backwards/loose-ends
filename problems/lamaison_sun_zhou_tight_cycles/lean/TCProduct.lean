module
public import Mathlib
@[expose] public section
namespace LSZTightCycles.ShortCycle

variable {ι : Type*} [DecidableEq ι]

theorem partial_prod_bound (S J : Finset ι) (f : ι → ℝ) (b : ℝ)
    (hJS : J ⊆ S) (hf0 : ∀ i ∈ S, 0 ≤ f i)
    (hf1 : ∀ i ∈ S, f i ≤ 1) (_hb : 0 ≤ b)
    (hJ : ∀ i ∈ J, f i ≤ b) :
    ∏ i ∈ S, f i ≤ b ^ J.card := by
  have hP : (∏ i ∈ J, f i) ≤ b ^ J.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · exact fun i hi => hf0 i (hJS hi)
    · exact hJ
  have hQ : (∏ i ∈ S \ J, f i) ≤ 1 := by
    rw [← Finset.prod_const_one (s := S \ J)]
    exact Finset.prod_le_prod₀
      (fun i hi => hf0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1)
  have hQ0 : 0 ≤ ∏ i ∈ S \ J, f i :=
    Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_sdiff.mp hi).1)
  calc
    ∏ i ∈ S, f i = (∏ i ∈ S \ J, f i) * ∏ i ∈ J, f i :=
      (Finset.prod_sdiff hJS).symm
    _ ≤ 1 * b ^ J.card :=
      mul_le_mul hQ hP (Finset.prod_nonneg (fun i hi => hf0 i (hJS hi))) (by norm_num)
    _ = _ := one_mul _

theorem prod_fixed_bound (S D J : Finset ι) (f : ι → ℝ) (b : ℝ)
    (hD : D ⊆ S) (hJ : J ⊆ S \ D)
    (hf0 : ∀ i ∈ S, 0 ≤ f i) (hf1 : ∀ i ∈ S, f i ≤ 1)
    (hb : 0 ≤ b) (hB : ∀ i ∈ J, f i ≤ b) :
    ∏ i ∈ S, f i ≤ (∏ i ∈ D, f i) * b ^ J.card := by
  have H := partial_prod_bound (S \ D) J f b hJ
    (fun i hi => hf0 i (Finset.mem_sdiff.mp hi).1)
    (fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1) hb hB
  have hD0 := Finset.prod_nonneg (fun i hi => hf0 i (hD hi))
  calc
    ∏ i ∈ S, f i = (∏ i ∈ S \ D, f i) * ∏ i ∈ D, f i :=
      (Finset.prod_sdiff hD).symm
    _ ≤ b ^ J.card * ∏ i ∈ D, f i := mul_le_mul_of_nonneg_right H hD0
    _ = _ := mul_comm _ _

end LSZTightCycles.ShortCycle
