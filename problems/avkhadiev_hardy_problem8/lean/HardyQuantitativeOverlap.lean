module
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open MeasureTheory Set Metric ENNReal
open scoped ENNReal BigOperators
namespace HardyQuantitativeOverlap
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Finite disjoint equal-radius balls in one bounding ball. Genuine dimension-three
volume packing: no unspecified proper-space compactness constant. -/
theorem ball_packing {ι : Type*} [Fintype ι] (z : ι → E) (x : E) (r R : ℝ)
    (hr : 0<r) (hR : 0≤R)
    (hpair : Pairwise (fun i j => Disjoint (ball (z i) r) (ball (z j) r)))
    (hsub : ∀ i, ball (z i) r ⊆ ball x R) :
    (Fintype.card ι : ℝ) ≤ (R/r)^3 := by
  classical
  have hvol : volume (⋃ i,ball (z i) r) =
      (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal r)^3 * ENNReal.ofReal (Real.pi*4/3) := by
    rw [measure_iUnion hpair (fun i => measurableSet_ball)]
    simp only [EuclideanSpace.volume_ball_fin_three,tsum_fintype,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  have hle : volume (⋃ i,ball (z i) r) ≤ volume (ball x R) := measure_mono (iUnion_subset hsub)
  rw [hvol,EuclideanSpace.volume_ball_fin_three] at hle
  have hfinite1 : (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal r)^3 *
      ENNReal.ofReal (Real.pi*4/3) ≠ ⊤ := by finiteness
  have hfinite2 : (ENNReal.ofReal R)^3 * ENNReal.ofReal (Real.pi*4/3) ≠ ⊤ := by finiteness
  have hh := (ENNReal.toReal_le_toReal hfinite1 hfinite2).mpr hle
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (show 0≤Real.pi*4/3 by positivity)] at hh
  have hc : (Fintype.card ι : ℝ)*r^3 ≤ R^3 :=
    le_of_mul_le_mul_right hh (by positivity)
  rw [div_pow]
  exact (le_div_iff₀ (by positivity)).2 hc

/-- Window in possible integer generations, with l=log(1/λ)>1 and ratio
of upper to lower anchor distances bounded by exp(1). -/
theorem depth_count (S : Finset ℕ) (l D T H H' : ℝ)
    (hl : 1<l) (hD : 0<D) (hT : 0≤T) (hH : 0<H) (hH' : 0<H')
    (hHratio : Real.log H'-Real.log H≤1)
    (hS : ∀ k∈S, D*Real.exp (-T)/H' ≤ Real.exp (-l*(k:ℝ)) ∧
                           Real.exp (-l*(k:ℝ)) ≤ D*Real.exp T/H) :
    (S.card : ℝ) ≤ 3+2*T := by
  by_cases hn : S.Nonempty
  · let a := S.min' hn
    let b := S.max' hn
    have ha := S.min'_mem hn
    have hb := S.max'_mem hn
    have hab : a≤b := S.min'_le _ hb
    have h1 := (hS a ha).2
    have h2 := (hS b hb).1
    have h1log := Real.log_le_log (Real.exp_pos _) h1
    have h2log := Real.log_le_log (by positivity : 0<D*Real.exp (-T)/H') h2
    rw [Real.log_div (by positivity) hH.ne',Real.log_mul hD.ne' (Real.exp_pos _).ne',
      Real.log_exp,Real.log_exp] at h1log
    rw [Real.log_div (by positivity) hH'.ne',Real.log_mul hD.ne' (Real.exp_pos _).ne',
      Real.log_exp,Real.log_exp] at h2log
    have hdiff : l*((b:ℝ)-(a:ℝ))≤1+2*T := by nlinarith
    have hba : (a:ℝ)≤b := by exact_mod_cast hab
    have hdiff' : (b:ℝ)-(a:ℝ)≤1+2*T := by nlinarith [mul_nonneg (by linarith : 0≤l-1) (sub_nonneg.mpr hba)]
    have hcard : S.card ≤ b+1-a := by
      have hsub : S ⊆ Finset.Icc a b := by
        intro x hx
        exact Finset.mem_Icc.mpr ⟨S.min'_le x hx,S.le_max' x hx⟩
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    have hcast : ((S.card:ℕ):ℝ) ≤ (b:ℝ)+1-a := by
      have h : (S.card:ℝ) ≤ ((b+1-a:ℕ):ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega : a≤b+1),Nat.cast_add,Nat.cast_one] at h
      exact h
    linarith
  · have hs : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hs]
    linarith

/-- The conservative explicit multiplicity upper bound used in the effective proof. -/
theorem count_arithmetic (T : ℝ) (hT : 180≤T) :
    (3+2*T)*(6*(4096+3)*Real.exp (2*T))^3 < Real.exp (20*T) := by
  have ht : 0≤T := by linarith
  have hlin : 3+2*T≤Real.exp (3*T) := by linarith [Real.add_one_le_exp (3*T)]
  have he2 : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hC : (6*(4096+3):ℝ)^3≤Real.exp T := by
    calc
      _ ≤ (2:ℝ)^45 := by norm_num
      _ ≤ (Real.exp 1)^45 := pow_le_pow_left₀ (by norm_num) he2 _
      _ = Real.exp 45 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have he : (Real.exp (2*T))^3=Real.exp (6*T) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  calc
    _ = (3+2*T)*((6*(4096+3):ℝ)^3*Real.exp (6*T)) := by rw [mul_pow,he]
    _ ≤ Real.exp (3*T)*(Real.exp T*Real.exp (6*T)) := by gcongr
    _ = Real.exp (10*T) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ < _ := Real.exp_lt_exp.mpr (by linarith)

/-- Weighted quasihyperbolic ball volume from Euclidean radius and
clearance bounds, with the dimension-three exponent five. -/
theorem weighted_ball_volume (d : E → ℝ) (z : E) (B : Set E)
    (d0 T : ℝ) (hd0 : 0<d0)
    (hsub : B ⊆ ball z (d0*Real.exp T))
    (hclear : ∀ x∈B, d0*Real.exp (-T)≤d x) :
    (∫⁻ x in B, ENNReal.ofReal ((d x)⁻¹^2)) ≤
      ENNReal.ofReal ((4*Real.pi/3)*d0*Real.exp (5*T)) := by
  have hp : 0<d0*Real.exp (-T) := by positivity
  calc
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal ((d0*Real.exp (-T))⁻¹^2) := by
      apply setLIntegral_mono measurable_const
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans (hclear x hx)))
        (inv_anti₀ hp (hclear x hx)) 2
    _ = ENNReal.ofReal ((d0*Real.exp (-T))⁻¹^2)*volume B := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal ((d0*Real.exp (-T))⁻¹^2)*
        volume (ball z (d0*Real.exp T)) := by gcongr
    _ = _ := by
      rw [EuclideanSpace.volume_ball_fin_three,← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      apply congrArg ENNReal.ofReal
      rw [mul_inv,Real.exp_neg,inv_inv,mul_pow,mul_pow,
        ← Real.exp_nat_mul,← Real.exp_nat_mul]
      have h : Real.exp ((2:ℝ)*T)*Real.exp ((3:ℝ)*T)=Real.exp (5*T) := by
        rw [← Real.exp_add]
        congr 1
        ring
      norm_num
      field_simp
      simpa only [mul_comm T 3,mul_comm T 5] using h

/-- Actual dimension-three bound for each finite subfamily of anchors whose
inscribed balls are disjoint at equal depths and lie within the global radius. -/
theorem finite_anchor_overlap {ι : Type*} [Fintype ι] (depth : ι → ℕ)
    (z : ι → E) (x : E) (l D T : ℝ)
    (hl : 1<l) (hD : 0<D) (hT : 180≤T)
    (hS : ∀ i, D*Real.exp (-T)/4099≤Real.exp (-l*(depth i:ℝ)) ∧
                           Real.exp (-l*(depth i:ℝ))≤D*Real.exp T/4096)
    (hpair : ∀ i j, i ≠ j → depth i=depth j →
       Disjoint (ball (z i) (Real.exp (-l*(depth i:ℝ))/2))
                (ball (z j) (Real.exp (-l*(depth j:ℝ))/2)))
    (hsub : ∀ i, ball (z i) (Real.exp (-l*(depth i:ℝ))/2) ⊆ ball x (3*D*Real.exp T)) :
    (Fintype.card ι : ℝ) < Real.exp (20*T) := by
  classical
  let S := (Finset.univ : Finset ι).image depth
  have hratio : Real.log 4099-Real.log 4096≤1 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (x:=4099/4096) (by norm_num)]
  have hs : (S.card:ℝ)≤3+2*T := by
    apply depth_count S l D T 4096 4099 hl hD (by linarith) (by norm_num) (by norm_num) hratio
    intro k hk
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hk
    simpa [he] using hS i
  have hp (k : ℕ) (hk : k∈S) :
      (((Finset.univ : Finset ι).filter (fun i=>depth i=k)).card:ℝ)≤
          (6*4099*Real.exp (2*T))^3 := by
    obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp hk
    let r := Real.exp (-l*(k:ℝ))/2
    have hr : 0<r := by unfold r; positivity
    have hc : (Fintype.card {i : ι // depth i=k}:ℝ)≤(3*D*Real.exp T/r)^3 := by
      apply ball_packing (fun i : {i : ι // depth i=k} => z i.1) x r (3*D*Real.exp T)
        hr (by positivity)
      · intro i j hij
        have hne : i.1 ≠ j.1 := fun h=>hij (Subtype.ext h)
        simpa [r,i.2,j.2] using hpair i.1 j.1 hne (i.2.trans j.2.symm)
      · intro i
        simpa [r,i.2] using hsub i.1
    have hlow : D*Real.exp (-T)/4099≤Real.exp (-l*(k:ℝ)) := by simpa [hje] using (hS j).1
    have hfrac : 3*D*Real.exp T/r≤6*4099*Real.exp (2*T) := by
      apply (div_le_iff₀ hr).2
      have hh := mul_le_mul_of_nonneg_left hlow (show 0≤(3*4099*Real.exp (2*T):ℝ) by positivity)
      have hleft : (3*4099*Real.exp (2*T))*(D*Real.exp (-T)/4099)=3*D*Real.exp T := by
        rw [show (2*T:ℝ)=T+T by ring,Real.exp_add]
        field_simp
        rw [Real.exp_neg]
        field_simp
      rw [hleft] at hh
      unfold r
      nlinarith
    rw [← Fintype.card_subtype]
    exact hc.trans (pow_le_pow_left₀ (by positivity) hfrac 3)
  calc
    _ = ∑ k∈S, (((Finset.univ : Finset ι).filter (fun i=>depth i=k)).card:ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image (f:=depth) Finset.univ
    _ ≤ ∑ _k∈S, (6*4099*Real.exp (2*T))^3 := Finset.sum_le_sum hp
    _ = (S.card:ℝ)*(6*4099*Real.exp (2*T))^3 := by simp
    _ ≤ (3+2*T)*(6*4099*Real.exp (2*T))^3 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ < _ := by convert count_arithmetic T hT using 1; norm_num

/-- Exact e^(20T) overlap for an arbitrary indexed family, via finite subsums. -/
theorem countable_anchor_overlap {ι : Type*} (depth : ι → ℕ)
    (z : ι → E) (x : E) (l D T : ℝ) (P : ι → Prop) [DecidablePred P]
    (hl : 1<l) (hD : 0<D) (hT : 180≤T)
    (hS : ∀ i, P i → D*Real.exp (-T)/4099≤Real.exp (-l*(depth i:ℝ)) ∧
                           Real.exp (-l*(depth i:ℝ))≤D*Real.exp T/4096)
    (hpair : ∀ i j, P i → P j → i ≠ j → depth i=depth j →
       Disjoint (ball (z i) (Real.exp (-l*(depth i:ℝ))/2))
                (ball (z j) (Real.exp (-l*(depth j:ℝ))/2)))
    (hsub : ∀ i, P i → ball (z i) (Real.exp (-l*(depth i:ℝ))/2) ⊆ ball x (3*D*Real.exp T)) :
    (∑' i, if P i then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (Real.exp (20*T)) := by
  classical
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let s' := s.filter P
  have hc : (s'.card:ℝ) < Real.exp (20*T) := by
    have hh := finite_anchor_overlap (ι:=s') (fun i=>depth i.1) (fun i=>z i.1)
       x l D T hl hD hT
       (fun i=>hS i.1 (Finset.mem_filter.mp i.2).2)
       (fun i j hne he=>hpair i.1 j.1 (Finset.mem_filter.mp i.2).2
          (Finset.mem_filter.mp j.2).2 (fun h=>hne (Subtype.ext h)) he)
       (fun i=>hsub i.1 (Finset.mem_filter.mp i.2).2)
    simpa using hh
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  change ((s'.card:ℕ):ℝ≥0∞)≤_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hc.le

/-- This specializes the weighted mass ball bound to the anchor scale. -/
theorem weighted_anchor_ball (d : E → ℝ) (z : E) (B : Set E)
    (d0 s T : ℝ) (hd0 : 0<d0) (hs : 0<s) (hT : 180≤T)
    (hd0s : d0≤4099*s)
    (hsub : B ⊆ ball z (d0*Real.exp T))
    (hclear : ∀ x∈B, d0*Real.exp (-T)≤d x) :
    (∫⁻ x in B, ENNReal.ofReal ((d x)⁻¹^2)) ≤ ENNReal.ofReal (s*Real.exp (6*T)) := by
  apply (weighted_ball_volume d z B d0 T hd0 hsub hclear).trans
  apply ENNReal.ofReal_le_ofReal
  have hC : (4*Real.pi/3)*4099≤Real.exp T := by
    have hpi := Real.pi_le_four
    calc
      _ ≤ (2:ℝ)^15 := by nlinarith
      _ ≤ (Real.exp 1)^15 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ (4*Real.pi/3)*(4099*s)*Real.exp (5*T) := by gcongr
    _ = s*((4*Real.pi/3)*4099)*Real.exp (5*T) := by ring
    _ ≤ s*Real.exp T*Real.exp (5*T) := by gcongr
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

end
end HardyQuantitativeOverlap
#print axioms HardyQuantitativeOverlap.ball_packing
#print axioms HardyQuantitativeOverlap.depth_count

#print axioms HardyQuantitativeOverlap.count_arithmetic
#print axioms HardyQuantitativeOverlap.weighted_ball_volume

#print axioms HardyQuantitativeOverlap.finite_anchor_overlap

#print axioms HardyQuantitativeOverlap.countable_anchor_overlap
#print axioms HardyQuantitativeOverlap.weighted_anchor_ball

end AvkhadievHardyProblem8
