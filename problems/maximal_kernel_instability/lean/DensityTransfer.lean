module

public import problems.maximal_kernel_instability.lean.PaddedInput
public import problems.maximal_kernel_instability.lean.KernelNorm

@[expose] public section

set_option warningAsError true
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace KernelInstability.TwoWall
open KernelInstability
noncomputable section

def pts : Fin 5 → ℝ := ![-(25/2),-1,0,1,25/2]
def score (g : ℝ → ℝ) : ℝ :=
    2*g (-(25/2))-2*g (-1)+2*g 0-2*g 1+2*g (25/2)
def part (lo hi : ℝ) : ℕ → ℝ
  | 0 => lo | 1 => -(25/2) | 2 => -1 | 3 => 0 | 4 => 1 | 5 => 25/2 | _ => hi

theorem part_mono {lo hi : ℝ} (hl : lo ≤ -(25/2)) (hr : 25/2 ≤ hi) : Monotone (part lo hi) := by
  apply monotone_nat_of_le_succ; intro i
  rcases i with _|i
  · exact hl
  rcases i with _|i <;> norm_num [part]
  rcases i with _|i <;> norm_num [part]
  rcases i with _|i <;> norm_num [part]
  rcases i with _|i <;> norm_num [part]
  rcases i with _|i
  · exact hr
  · exact le_rfl

theorem partition_lower (g : ℝ → ℝ) (lo hi : ℝ) (hl : lo ≤ -(25/2)) (hr : 25/2 ≤ hi) :
    ENNReal.ofReal (score g-g lo-g hi) ≤ eVariationOn g univ := by
  let p := part lo hi
  have hh : score g-g lo-g hi ≤ ∑ i ∈ Finset.range 6, |g (p (i+1))-g (p i)| := by
    simp [Finset.sum_range_succ,score,p,part]
    linarith [le_abs_self (g (-(25/2))-g lo),neg_le_abs (g (-1)-g (-(25/2))),
      le_abs_self (g 0-g (-1)),neg_le_abs (g 1-g 0),
      le_abs_self (g (25/2)-g 1),neg_le_abs (g hi-g (25/2))]
  calc _ ≤ _ := ENNReal.ofReal_le_ofReal hh
       _ = ∑ i ∈ Finset.range 6, edist (g (p (i+1))) (g (p i)) := by
         rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
         simp only [edist_dist,Real.dist_eq]
       _ ≤ eVariationOn g univ := eVariationOn.sum_le (part_mono hl hr) (by simp)

theorem K_radial : RadialKernel K :=
  ⟨K_qualifies.1,K_qualifies.2.1,K_qualifies.2.2.1,K_qualifies.2.2.2.1,
    fun _ _ hx hxy => K_qualifies.2.2.2.2 hx.le (le_trans hx.le hxy) hxy⟩

theorem score_transfer (ψ : ℝ → ℝ) (hψ : Integrable ψ) (hm : ∫ t, ψ t = 1)
    (hn : ∀ t, 0 ≤ ψ t) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ S > 0, 3+2*(1/η)+η/200 < score (Maximal (MixKernel ψ K η S) (F (1/η))) := by
  let B : ℝ := 1/η
  let δ : ℝ := η/10000
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have eB : η*B=1 := by dsimp [B]; field_simp
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : 0 ≤ 1-η := by linarith
  let v : ℝ → ℝ := fun x => max ((1-η)*Maximal ψ (F B) x) ((1-η)*F B x+η*Maximal K (F B) x)
  have hc (i : Fin 5) : ContinuousAt (F B) (pts i) := by
    fin_cases i <;> apply F_cont <;> norm_num [pts]
  have hpoint (i : Fin 5) : ∀ᶠ S : ℝ in atTop,
      |Maximal (MixKernel ψ K η S) (F B) (pts i) - v (pts i)| ≤ δ := by
    obtain ⟨S,_,hh⟩ := kernel_normalized_maximal_split ψ K (F B) (pts i) (B+1) 40 η
      hψ K_qualifies.1 hm K_qualifies.2.1 hn K_qualifies.2.2.1
      (F_measurable B) (F_norm hB) (fun t => (F_bound hB t).1) (F_support B)
      (hc i) hη.le hη1 δ hδ
    exact (eventually_gt_atTop S).mono (fun s hs => hh s hs)
  have hall := (Filter.eventually_all.mpr hpoint).and (eventually_gt_atTop (0:ℝ))
  obtain ⟨S,hs,hS⟩ := hall.exists
  let g := Maximal (MixKernel ψ K η S) (F B)
  have eg (i : Fin 5) : -δ ≤ g (pts i)-v (pts i) ∧ g (pts i)-v (pts i) ≤ δ := abs_le.mp (hs i)
  have hpri (x : ℝ) : (1-η)*Maximal ψ (F B) x ≤ B := by
    have hu : Maximal ψ (F B) x ≤ B+1 := posSup_le _ _ (fun r _ =>
      avg_le ψ (F B) x r (B+1) hψ hm hn (F_measurable B) (F_norm hB) (fun t => (F_bound hB t).1))
    nlinarith [mul_le_mul_of_nonneg_left hu he]
  have wall (x : ℝ) (hv : F B x=B+1) (hw : B+1 ≤ Maximal K (F B) x) : B+1 ≤ v x := by
    apply le_trans _ (le_max_right _ _)
    rw [hv]; nlinarith [mul_le_mul_of_nonneg_left hw hη.le]
  have valley' (x : ℝ) (hv : F B x=B+1/2) (hw : Maximal K (F B) x ≤ B+589/1152) :
      v x ≤ B+(1-η)/2+η*(589/1152) := by
    apply max_le
    · nlinarith [hpri x]
    · rw [hv]; nlinarith [mul_le_mul_of_nonneg_left hw hη.le]
  have c : B+(1-η)/2+η*(329/624) ≤ v 0 := by
    apply le_trans _ (le_max_right _ _)
    have h0 : F B 0 = B+1/2 := by norm_num [F,input,pad,heav]; ring
    rw [h0]; nlinarith [mul_le_mul_of_nonneg_left (padded_centre hB) hη.le]
  have w1 := wall (-(25/2)) (by norm_num [F,input,pad,heav]; ring) (padded_walls hB).1
  have w2 := wall (25/2) (by norm_num [F,input,pad,heav]; ring) (padded_walls hB).2
  have v1 := valley' (-1) (by norm_num [F,input,pad,heav]; ring) (padded_valleys hB).1
  have v2 := valley' 1 (by norm_num [F,input,pad,heav]; ring) (padded_valleys hB).2
  refine ⟨S,hS,?_⟩
  change 3+2*B+η/200 < score g
  have e0 := (eg (0:Fin 5)).1
  have e1 := (eg (1:Fin 5)).2
  have e2 := (eg (2:Fin 5)).1
  have e3 := (eg (3:Fin 5)).2
  have e4 := (eg (4:Fin 5)).1
  norm_num [pts] at e0 e1 e2 e3 e4
  dsimp only [score]; dsimp only [δ] at e0 e1 e2 e3 e4
  linarith

end
end KernelInstability.TwoWall
