module

public import problems.maximal_kernel_instability.lean.DensityTransfer
public import problems.maximal_kernel_instability.lean.KernelOpenness
public import problems.maximal_kernel_instability.lean.TailDecay

@[expose] public section

set_option warningAsError true
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace KernelInstability.TwoWall
open KernelInstability
noncomputable section

/-- The pedestal changes the input variation by exactly twice its height. -/
theorem F_variation_eq {B : ℝ} (hB : 0 ≤ B) :
    eVariationOn (F B) univ = ENNReal.ofReal (3+2*B) := by
  apply le_antisymm (F_variation hB)
  have he : score (F B)-F B (-42)-F B 42 = 3+2*B := by
    norm_num [score,F,input,pad,heav]; ring
  rw [← he]
  exact partition_lower (F B) (-42) 42 (by norm_num) (by norm_num)

theorem input_variation_eq : eVariationOn input univ = 3 := by
  have h0 : F 0 = input := by funext t; simp [F]
  simpa only [h0,mul_zero,add_zero,ENNReal.ofReal_ofNat] using (F_variation_eq (B := 0) (by norm_num))

/-- A strict signed score above the input-variation bound already suffices.
The two tail endpoints may be adapted to the individual kernel. -/
theorem strict_of_score {H : ℝ → ℝ} (hH : RadialKernel H) {B : ℝ} (hB : 0 ≤ B)
    (hs : 3+2*B < score (Maximal H (F B))) :
    eVariationOn (F B) univ < eVariationOn (Maximal H (F B)) univ := by
  let g := Maximal H (F B)
  let ε := (score g-(3+2*B))/3
  have he : 0 < ε := by dsimp [ε,g]; linarith
  obtain ⟨R,hR,ht⟩ := maximal_tail_threshold hH (F B) (B+1) 40 ε (by norm_num)
    (by linarith) he (F_measurable B) (F_norm hB) (fun x => (F_bound hB x).1) (F_support B)
  have hh : 0 ≤ R+1 := by linarith
  have hhi := (ht (R+1) (by rw [abs_of_nonneg hh]; linarith)).2
  have hlo := (ht (-(R+1)) (by rw [abs_neg,abs_of_nonneg hh]; linarith)).2
  have e : 3+2*B < score g-g (-(R+1))-g (R+1) := by
    change g (-(R+1)) < ε at hlo; change g (R+1) < ε at hhi
    dsimp only [ε] at hlo hhi he; linarith
  apply (F_variation hB).trans_lt
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mpr e).trans_le
    (partition_lower g (-(R+1)) (R+1) (by linarith) (by linarith))

theorem bad_of_score {H : ℝ → ℝ} (hH : RadialKernel H) {B : ℝ} (hB : 0 ≤ B)
    (hs : 3+2*B < score (Maximal H (F B))) : BadKernel H :=
  ⟨F B,F_measurable B,fun x => (F_bound hB x).1,⟨B+1,F_norm hB⟩,strict_of_score hH hB hs⟩

theorem score_l1 {G H : ℝ → ℝ} (hG : RadialKernel G) (hH : RadialKernel H) {B : ℝ} (hB : 0 ≤ B) :
  score (Maximal G (F B)) - 10*(B+1)*L1Distance G H ≤ score (Maximal H (F B)) := by
  have h (x : ℝ) := abs_le.mp (maximal_lipschitz hG hH (F B) x (B+1) (F_measurable B)
    (F_norm hB) (fun t => (F_bound hB t).1))
  unfold score
  linarith [(h (-(25/2))).2,(h (-1)).1,(h 0).2,(h 1).1,(h (25/2)).2]

/-- Every metric L1 neighborhood has an explicitly large hole in the
contractive set: at cost 2η, a ball of radius η²/10000 consists wholly
of strict counterexamples. This is quadratic, not linear porosity. -/
theorem quadratic_holes (ψ : ℝ → ℝ) (hψ : RadialKernel ψ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
  ∃ S > 0, RadialKernel (MixKernel ψ K η S) ∧ L1Distance (MixKernel ψ K η S) ψ ≤ 2*η ∧
    BadKernel (MixKernel ψ K η S) ∧
    ∀ H, RadialKernel H → L1Distance (MixKernel ψ K η S) H ≤ η^2/10000 →
        eVariationOn (F (1/η)) univ < eVariationOn (Maximal H (F (1/η))) univ := by
  obtain ⟨S,hS,hs⟩ := score_transfer ψ hψ.integrable hψ.mass hψ.nonnegative η hη hη1
  let G := MixKernel ψ K η S
  let B : ℝ := 1/η
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have eB : η*B=1 := by dsimp [B]; field_simp
  have hG := mix_radial hψ K_radial η S hη.le hη1 hS
  have bad : BadKernel G := bad_of_score hG hb (by dsimp [G,B]; linarith)
  refine ⟨S,hS,hG,l1_mix_close hψ K_radial η S hη.le hS,bad,?_⟩
  intro H hH hclose
  change L1Distance G H ≤ _ at hclose
  change 3+2*B+η/200 < score (Maximal G (F B)) at hs
  have hdist := mul_le_mul_of_nonneg_left hclose (show 0 ≤ 10*(B+1) by positivity)
  have hscale : 10*(B+1)*(η^2/10000) ≤ η/500 := by
    have hh : η^2 ≤ η := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
    have hb2 : B*η^2=η := by calc
      B*η^2 = (η*B)*η := by ring
      _ = η := by rw [eB,one_mul]
    nlinarith
  apply strict_of_score hH hb
  linarith [score_l1 hG hH hb]

theorem bad_kernel_dense (ψ : ℝ → ℝ) (hψ : RadialKernel ψ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ G : ℝ → ℝ, RadialKernel G ∧ L1Distance G ψ < ρ ∧ BadKernel G := by
  let η := min 1 (ρ/4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨S,_,hG,hd,hbad,_⟩ := quadratic_holes ψ hψ η hη (min_le_left _ _)
  have he : η ≤ ρ/4 := min_le_right _ _
  exact ⟨MixKernel ψ K η S,hG,by linarith,hbad⟩

end
end KernelInstability.TwoWall
