module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeBits
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
open scoped BigOperators
open MeasureTheory Set
namespace Occupancy
noncomputable section
def triSign (j:Fin 3) : ℝ := (j.val:ℝ)-1
def signedShift (P:Finset ℕ) (ω:PrimeBits P) (σ:P→Fin 3) : ℝ :=
  ∑ i:P, if chosen ω i then triSign (σ i)*Real.log i.val else 0
def selectedLogMass (P:Finset ℕ) (ω:PrimeBits P) : ℝ :=
  ∑ i:P, if chosen ω i then Real.log i.val else 0
def ratioSet (P:Finset ℕ) (ω:PrimeBits P) (η:ℝ) : Set ℝ :=
  ⋃ σ : P→Fin 3, Icc (signedShift P ω σ-η) (signedShift P ω σ+η)
def ratioLength (P:Finset ℕ) (ω:PrimeBits P) (η:ℝ) : ℝ :=
  volume.real (ratioSet P ω η)
theorem ratioSet_measurable (P:Finset ℕ) (ω:PrimeBits P) (η:ℝ) :
    MeasurableSet (ratioSet P ω η) := MeasurableSet.iUnion (fun _=>measurableSet_Icc)
theorem triSign_abs_le (j:Fin 3) : |triSign j|≤1 := by
  fin_cases j <;> norm_num [triSign]
theorem signedShift_abs_le (P:Finset ℕ) (ω:PrimeBits P) (σ:P→Fin 3)
    (hp:∀i:P,1 ≤ i.val) : |signedShift P ω σ|≤selectedLogMass P ω := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases hi:chosen ω i
  · have hl : 0≤Real.log i.val := Real.log_nonneg (by exact_mod_cast hp i)
    simp only [hi,ite_true,abs_mul,abs_of_nonneg hl]
    exact mul_le_of_le_one_left hl (triSign_abs_le _)
  · simp [hi]
theorem ratioSet_bounded (P:Finset ℕ) (ω:PrimeBits P) (η:ℝ)
    (hp:∀i:P,1 ≤ i.val) :
    ratioSet P ω η ⊆ Icc (-(selectedLogMass P ω)-η) (selectedLogMass P ω+η) := by
  intro x hx
  obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hx
  have H := abs_le.mp (signedShift_abs_le P ω σ hp)
  exact ⟨by linarith [hσ.1,H.1],by linarith [hσ.2,H.2]⟩
def negSigns {P:Finset ℕ} (σ:P→Fin 3) : P→Fin 3 :=
  fun i=>⟨2-(σ i).val,by omega⟩
theorem triSign_neg {P:Finset ℕ} (σ:P→Fin 3) (i:P) :
    triSign (negSigns σ i) = -triSign (σ i) := by
  unfold triSign negSigns
  dsimp
  have hi : (σ i).val≤2 := by omega
  rw [Nat.cast_sub hi]
  norm_num
  ring
theorem signedShift_neg (P:Finset ℕ) (ω:PrimeBits P) (σ:P→Fin 3) :
    signedShift P ω (negSigns σ) = -signedShift P ω σ := by
  unfold signedShift
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:chosen ω i <;> simp [hi,triSign_neg]
theorem ratioSet_symmetric (P:Finset ℕ) (ω:PrimeBits P) (η x:ℝ) :
    x∈ratioSet P ω η ↔ -x∈ratioSet P ω η := by
  constructor <;> intro hx
  · obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨negSigns σ,?_⟩
    rw [Set.mem_Icc,signedShift_neg]
    exact ⟨by linarith [hσ.2],by linarith [hσ.1]⟩
  · obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨negSigns σ,?_⟩
    rw [Set.mem_Icc,signedShift_neg]
    exact ⟨by linarith [hσ.2],by linarith [hσ.1]⟩

theorem tri_exp_sum (u:ℝ) :
    (∑ j:Fin 3,Complex.exp ((triSign j*u:ℝ)*Complex.I)) = 1+2*(Real.cos u:ℂ) := by
  rw [Fin.sum_univ_three]
  norm_num [triSign,Complex.ofReal_cos,Complex.cos]
  ring

theorem ratioChar_expansion (P:Finset ℕ) (ω:PrimeBits P) (θ:ℝ) :
    (ratioChar P ω θ:ℂ) =
      (∑ σ : P→Fin 3, Complex.exp ((θ*signedShift P ω σ:ℝ)*Complex.I)) /
      (Fintype.card (P→Fin 3):ℂ) := by
  classical
  let f : P→Fin 3→ℂ := fun i j=>Complex.exp
    ((θ*(if chosen ω i then triSign j*Real.log i.val else 0):ℝ)*Complex.I)
  have he (σ:P→Fin 3) :
      Complex.exp ((θ*signedShift P ω σ:ℝ)*Complex.I) = ∏ i,f i (σ i) := by
    unfold signedShift f
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum,Finset.sum_mul]
  simp only [he]
  have hsum : (∑ σ : P→Fin 3, ∏ i,f i (σ i)) = ∏ i,∑ j:Fin 3,f i j := by
    symm
    simpa using Finset.prod_univ_sum (fun _ : P => (Finset.univ : Finset (Fin 3))) f
  rw [hsum,Fintype.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  unfold ratioChar
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi:chosen ω i
  · simp only [hi,ite_true,f,Fintype.card_fin,Nat.cast_ofNat]
    have H (j:Fin 3) :
      Complex.exp ((θ*(triSign j*Real.log i.val):ℝ)*Complex.I) =
      Complex.exp ((triSign j*(θ*Real.log i.val):ℝ)*Complex.I) := by congr 1; push_cast; ring
    simp only [H]
    rw [tri_exp_sum]
    unfold primeWeight
    push_cast
    ring
  · simp [hi,f]

def ratioCenters (P:Finset ℕ) (ω:PrimeBits P) : Finset ℝ :=
  Finset.univ.image (signedShift P ω)
theorem ratioCenters_symmetric (P:Finset ℕ) (ω:PrimeBits P) (x:ℝ) :
    x∈ratioCenters P ω → -x∈ratioCenters P ω := by
  intro hx
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨negSigns σ,Finset.mem_univ _,signedShift_neg P ω σ⟩
theorem ratioCenters_abs_le (P:Finset ℕ) (ω:PrimeBits P) (hp:∀i:P,1 ≤ i.val)
    (x:ℝ) (hx:x∈ratioCenters P ω) : |x|≤selectedLogMass P ω := by
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hx
  exact signedShift_abs_le P ω σ hp
theorem ratioSet_volume_eq_halfopen (P:Finset ℕ) (ω:PrimeBits P) (η:ℝ) :
    volume (ratioSet P ω η) = volume (⋃ t ∈ ratioCenters P ω,Ico (t-η) (t+η)) := by
  classical
  have H : ∀ᵐ x ∂(volume:Measure ℝ), ∀ σ:P→Fin 3,
      x∈Ico (signedShift P ω σ-η) (signedShift P ω σ+η) ↔
      x∈Icc (signedShift P ω σ-η) (signedShift P ω σ+η) := by
    rw [Filter.eventually_all]
    intro σ
    filter_upwards [Ico_ae_eq_Icc (μ:=volume) (a:=signedShift P ω σ-η) (b:=signedShift P ω σ+η)] with x hx
    exact hx
  apply measure_congr
  filter_upwards [H] with x hx
  constructor
  · intro hm
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hm
    exact Set.mem_iUnion.mpr ⟨signedShift P ω σ,Set.mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩,(hx σ).mpr hσ⟩⟩
  · intro hm
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hm
    obtain ⟨ht',htx⟩ := Set.mem_iUnion.mp ht
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp ht'
    exact Set.mem_iUnion.mpr ⟨σ,(hx σ).mp htx⟩

end
end Occupancy

