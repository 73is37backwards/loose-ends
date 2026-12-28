module
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open scoped BigOperators
namespace HardyWeightedOperator
noncomputable section

/-- Contraction factor to the p-th power for one generation with weights π. -/
def massFactor {I : Type*} (t : Finset I) (π : I → ℝ) (p l : ℝ) : ℝ :=
  ((∑ i ∈ t, (π i)^(p/(p-1)))^(p-1))/l

/-- Exact one-row weighted Hölder inequality. -/
theorem weighted_row {I : Type*} (t : Finset I) (π v : I → ℝ) (p : ℝ)
    (hp : 1 < p) (hπ : ∀ i ∈ t, 0 ≤ π i) :
    |∑ i ∈ t, π i*v i|^p ≤ (∑ i ∈ t, (π i)^(p/(p-1)))^(p-1) * ∑ i ∈ t, |v i|^p := by
  let q := p/(p-1)
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  have hc : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hs₁ : |∑ i ∈ t, π i*v i| ≤ ∑ i ∈ t, π i*|v i| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    rw [abs_mul, abs_of_nonneg (hπ i hi)]
  have hs₂ : (∑ i ∈ t, π i*|v i|) ≤ (∑ i ∈ t, (π i)^q)^(1/q) * (∑ i ∈ t, |v i|^p)^(1/p) := by
    have hh := Real.inner_le_Lp_mul_Lq t π (fun i => |v i|) hc.symm
    have heq : ∑ i ∈ t, |π i|^q = ∑ i ∈ t, (π i)^q := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_of_nonneg (hπ i hi)]
    simpa only [heq, abs_abs] using hh
  have hh := Real.rpow_le_rpow (abs_nonneg _) (hs₁.trans hs₂) hp0.le
  have hsum₁ : 0 ≤ ∑ i ∈ t, (π i)^q := Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hπ i hi) _)
  have hsum₂ : 0 ≤ ∑ i ∈ t, |v i|^p := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.mul_rpow (Real.rpow_nonneg hsum₁ _) (Real.rpow_nonneg hsum₂ _),
    ← Real.rpow_mul hsum₁, ← Real.rpow_mul hsum₂] at hh
  have hqp : 1/q*p=p-1 := by dsimp [q]; field_simp
  have hpp : 1/p*p=1 := by field_simp
  rw [hqp,hpp, Real.rpow_one] at hh
  exact hh

/-- Actual weighted tree averaging contraction on finite parent families,
with unique descendant indexing. This gives B_p^p as `massFactor`. -/
theorem finite_weighted_operator {W I : Type*} [DecidableEq W]
    (s : Finset W) (t : Finset I) (T : Finset W) (child : W × I ↪ W)
    (w v : W → ℝ) (π : I → ℝ) (l p : ℝ) (hl : 0 < l) (hp : 1 < p)
    (hw : ∀ a, 0 ≤ w a) (hπ : ∀ i ∈ t, 0 ≤ π i)
    (hchild : ∀ a ∈ s, ∀ b ∈ t, w (child (a,b))=l*w a)
    (hsub : (s.product t).map child ⊆ T) :
    ∑ a ∈ s, w a*|∑ i ∈ t, π i*v (child (a,i))|^p ≤
      massFactor t π p l * ∑ a ∈ T, w a*|v a|^p := by
  let B := (∑ i ∈ t, (π i)^(p/(p-1)))^(p-1)
  have hB : 0 ≤ B := Real.rpow_nonneg (Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hπ i hi) _)) _
  have hmass : massFactor t π p l = B/l := rfl
  calc
    _ ≤ ∑ a ∈ s, w a*(B*∑ i ∈ t, |v (child (a,i))|^p) := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (weighted_row t π (fun i => v (child (a,i))) p hp hπ) (hw a)
    _ = massFactor t π p l * ∑ a ∈ (s.product t).map child, w a*|v a|^p := by
      rw [hmass, Finset.sum_map]
      have hprod := Finset.sum_product s t (fun z => w (child z)*|v (child z)|^p)
      change (∑ z ∈ s.product t,w (child z)*|v (child z)|^p) = _ at hprod
      rw [hprod, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have heq : (∑ i ∈ t, w (child (a,i))*|v (child (a,i))|^p) =
          l*(w a*(∑ i ∈ t, |v (child (a,i))|^p)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hchild a ha i hi]
        ring
      rw [heq]
      field_simp [hl.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a _ _ => mul_nonneg (hw a) (Real.rpow_nonneg (abs_nonneg _) _))) (div_nonneg hB hl.le)

/-- Infinite weighted one-generation contraction, via actual finite-sum
summability criterion. No hidden multiplicity loss from each generation. -/
theorem tsum_weighted_operator {W I : Type*} [DecidableEq W]
    (t : Finset I) (child : W×I ↪ W) (w v : W → ℝ) (π : I → ℝ)
    (l p : ℝ) (hl : 0 < l) (hp : 1 < p) (hw : ∀ a, 0 ≤ w a)
    (hπ : ∀ i ∈ t, 0 ≤ π i) (hchild : ∀ a, ∀ i ∈ t, w (child (a,i))=l*w a)
    (hS : Summable (fun a => w a*|v a|^p)) :
    Summable (fun a => w a*|∑ i ∈ t, π i*v (child (a,i))|^p) ∧
      (∑' a, w a*|∑ i ∈ t, π i*v (child (a,i))|^p) ≤ massFactor t π p l*(∑' a, w a*|v a|^p) := by
  have hB : 0 ≤ massFactor t π p l := div_nonneg (Real.rpow_nonneg
    (Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hπ i hi) _)) _) hl.le
  have hb : ∀ s : Finset W, ∑ a ∈ s, w a*|∑ i ∈ t, π i*v (child (a,i))|^p ≤
      massFactor t π p l*(∑' a, w a*|v a|^p) := by
    intro s
    let T := (s.product t).map child
    apply (finite_weighted_operator s t T child w v π l p hl hp hw hπ
      (fun a _ i hi => hchild a i hi) (Finset.Subset.refl _)).trans
    exact mul_le_mul_of_nonneg_left (hS.sum_le_tsum T (fun a _ => mul_nonneg (hw a) (Real.rpow_nonneg (abs_nonneg _) _))) hB
  have hf : 0 ≤ (fun a => w a*|∑ i ∈ t, π i*v (child (a,i))|^p) :=
    fun a => mul_nonneg (hw a) (Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨summable_of_sum_le hf hb, Real.tsum_le_of_sum_le hf hb⟩

/-- The probability weights used in the effective tree argument. -/
def gibbsWeight (l Z L : ℝ) : ℝ := l * Real.exp (-L) / Z

def expSum {I : Type*} (t : Finset I) (π L : I → ℝ) (p : ℝ) : ℝ :=
  ∑ i ∈ t, π i * Real.exp (-L i/(p-1))

def meanL {I : Type*} (t : Finset I) (π L : I → ℝ) : ℝ := ∑ i ∈ t, π i*L i

def expFactor {I : Type*} (t : Finset I) (π L : I → ℝ) (p Z : ℝ) : ℝ :=
  Real.exp (-Real.log Z/p + (p-1)/p * Real.log (expSum t π L p))

/-- The exact Gibbs-weight algebra, before applying Taylor estimates. -/
theorem gibbs_power (l Z L p : ℝ) (hl : 0 < l) (hZ : 0 < Z) (hp : 1 < p) :
    gibbsWeight l Z L ^ (p/(p-1)) =
      (l/Z)^(1/(p-1)) * (gibbsWeight l Z L * Real.exp (-L/(p-1))) := by
  have hw : 0 < gibbsWeight l Z L := div_pos (mul_pos hl (Real.exp_pos _)) hZ
  have hlZ : 0 < l/Z := div_pos hl hZ
  have hpow : p/(p-1)=1+1/(p-1) := by field_simp; ring
  rw [hpow, Real.rpow_add hw, Real.rpow_one]
  have heq : gibbsWeight l Z L = (l/Z)*Real.exp (-L) := by unfold gibbsWeight; ring
  have hh : gibbsWeight l Z L ^ (1/(p-1)) = (l/Z)^(1/(p-1))*Real.exp (-L/(p-1)) := by
    rw [heq, Real.mul_rpow hlZ.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  rw [hh]
  ring

/-- The contraction factor from weighted Hölder equals the exponential log
formula used in Section 6, for Gibbs weights. -/
theorem massFactor_root_eq_expFactor {I : Type*} (t : Finset I) (L : I → ℝ)
    (l Z p : ℝ) (hl : 0 < l) (hZ : 0 < Z) (hp : 1 < p)
    (ht : t.Nonempty) :
    (massFactor t (fun i => gibbsWeight l Z (L i)) p l)^(1/p) =
      expFactor t (fun i => gibbsWeight l Z (L i)) L p Z := by
  let π := fun i : I => gibbsWeight l Z (L i)
  let S := expSum t π L p
  have hw : ∀ i, 0 < π i := fun i => div_pos (mul_pos hl (Real.exp_pos _)) hZ
  have hS : 0 < S := by
    obtain ⟨i,hi⟩ := ht
    exact Finset.sum_pos' (fun j _ => (mul_pos (hw j) (Real.exp_pos _)).le) ⟨i,hi,mul_pos (hw i) (Real.exp_pos _)⟩
  have hlZ : 0 < l/Z := div_pos hl hZ
  have hsum : (∑ i ∈ t, (π i)^(p/(p-1))) = (l/Z)^(1/(p-1))*S := by
    unfold S expSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact gibbs_power l Z (L i) p hl hZ hp
  change (((∑ i ∈ t, (π i)^(p/(p-1)))^(p-1))/l)^(1/p) = _
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg hlZ.le _) hS.le, ← Real.rpow_mul hlZ.le,
    div_mul_cancel₀ _ (by linarith : p-1 ≠ 0), Real.rpow_one]
  have hlS : 0 < S^(p-1) := Real.rpow_pos_of_pos hS _
  rw [Real.div_rpow (mul_nonneg hlZ.le hlS.le) hl.le,
    Real.mul_rpow hlZ.le hlS.le, Real.div_rpow hl.le hZ.le, ← Real.rpow_mul hS.le]
  unfold expFactor
  change ((l^(1/p)/Z^(1/p))*S^((p-1)*(1/p)))/l^(1/p) = _
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hZ, Real.rpow_def_of_pos hS]
  have he : -Real.log Z/p + (p-1)/p*Real.log S =
      -(Real.log Z*(1/p)) + Real.log S*((p-1)*(1/p)) := by ring
  change _ = Real.exp (-Real.log Z/p + (p-1)/p*Real.log S)
  rw [he, Real.exp_add, Real.exp_neg]
  field_simp [(Real.exp_pos _).ne']

/-- Effective decay estimate for the exponential factor from Section 6.
Mathlib's Taylor bound uses x² rather than x²/2; the ample 2^22 constant still
suffices. We assume only p≥2^20, stronger than needed at p≥2^640. -/
theorem effective_C {I : Type*} (t : Finset I) (π L : I → ℝ) (p Z : ℝ)
    (hp : (2:ℝ)^20 ≤ p) (hZ : 1 < Z) (hZup : Real.log Z ≤ 180)
    (hπ : ∀ i ∈ t, 0 ≤ π i) (hnorm : ∑ i ∈ t, π i = 1)
    (hL : ∀ i ∈ t, 0 ≤ L i ∧ L i ≤ 180) :
    (meanL t π L + Real.log Z - (2:ℝ)^22/p)/p ≤ 1 - expFactor t π L p Z := by
  have hp1 : 1 < p := by norm_num at hp; linarith
  have hp2 : 2 ≤ p := by norm_num at hp; linarith
  have hp0 : 0 < p := by linarith
  have hden : 0 < p-1 := by linarith
  let m := meanL t π L
  let a := m+Real.log Z
  let S := expSum t π L p
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun i hi => mul_nonneg (hπ i hi) (hL i hi).1)
  have hm1 : m ≤ 180 := by
    calc
      m ≤ ∑ i ∈ t, π i*180 := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hL i hi).2 (hπ i hi))
      _ = 180 := by rw [← Finset.sum_mul, hnorm, one_mul]
  have ha0 : 0 ≤ a := add_nonneg hm0 (Real.log_pos hZ).le
  have ha1 : a ≤ 360 := by dsimp [a]; linarith
  have hS : 0 < S := by
    by_contra! h
    have hpos : ∀ i ∈ t, π i=0 := by
      intro i hi
      have hh := Finset.single_le_sum (fun j hj => mul_nonneg (hπ j hj) (Real.exp_pos (-L j/(p-1))).le) hi
      have hz : π i*Real.exp (-L i/(p-1)) ≤ 0 := hh.trans h
      apply le_antisymm _ (hπ i hi)
      by_contra! hpi
      exact (not_lt_of_ge hz) (mul_pos hpi (Real.exp_pos _))
    have heq : ∑ i ∈ t, π i=0 := Finset.sum_eq_zero hpos
    linarith
  have hexp (r : ℝ) (hr : |r| ≤ 1) : Real.exp r ≤ 1+r+r^2 := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hr)).2
    linarith
  have hbound : S ≤ 1-m/(p-1)+32400/(p-1)^2 := by
    have hh : S ≤ ∑ i ∈ t, π i*(1+(-L i/(p-1))+(180/(p-1))^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have habs : |-L i/(p-1)| ≤ 1 := by
        rw [abs_div, abs_of_nonneg hden.le, abs_neg, abs_of_nonneg (hL i hi).1]
        apply (div_le_iff₀ hden).2
        norm_num at hp
        linarith [(hL i hi).2]
      have hh := hexp _ habs
      have hsq : (-L i/(p-1))^2 ≤ (180/(p-1))^2 := by
        rw [neg_div, neg_sq]
        exact pow_le_pow_left₀ (div_nonneg (hL i hi).1 hden.le)
          (div_le_div_of_nonneg_right (hL i hi).2 hden.le) 2
      exact mul_le_mul_of_nonneg_left (by linarith : Real.exp (-L i/(p-1)) ≤ 1+(-L i/(p-1))+(180/(p-1))^2) (hπ i hi)
    apply hh.trans_eq
    calc
      _ = (∑ i ∈ t, π i) - (∑ i ∈ t, π i*L i/(p-1)) + (∑ i ∈ t, π i)*(180/(p-1))^2 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [hnorm, one_mul, ← Finset.sum_div]
        dsimp [m, meanL]
        field_simp [hden.ne']
        ring
  have hlog := (Real.log_le_sub_one_of_pos hS).trans (sub_le_sub_right hbound 1)
  let δ := 32400/(p-1)
  let x := (a-δ)/p
  have hδ0 : 0 ≤ δ := div_nonneg (by norm_num) hden.le
  have hδ1 : δ ≤ 360 := by
    dsimp [δ]
    apply (div_le_iff₀ hden).2
    norm_num at hp
    linarith
  have hδp : δ ≤ 64800/p := by
    dsimp [δ]
    apply (div_le_div_iff₀ hden hp0).2
    linarith
  have hlogB : -Real.log Z/p+(p-1)/p*Real.log S ≤ -x := by
    have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hden.le hp0.le)
    dsimp [x,a,δ]
    calc
      _ ≤ -Real.log Z/p+(p-1)/p*(1-m/(p-1)+32400/(p-1)^2-1) := by linarith
      _ = _ := by field_simp; ring
  have hxabs : |x| ≤ 360/p := by
    apply abs_le.mpr
    dsimp [x]
    constructor
    · simpa only [neg_div] using div_le_div_of_nonneg_right (show -360 ≤ a-δ by linarith) hp0.le
    · exact div_le_div_of_nonneg_right (by linarith) hp0.le
  have hx1 : |x| ≤ 1 := hxabs.trans ((div_le_iff₀ hp0).2 (by norm_num at hp; linarith))
  have hxpow : x^2 ≤ (360/p)^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hxabs 2
  have hsmall : expFactor t π L p Z ≤ Real.exp (-x) := Real.exp_le_exp.mpr hlogB
  have hTaylor : Real.exp (-x) ≤ 1-x+x^2 := by
    have hh := hexp (-x) (by rwa [abs_neg])
    linarith
  have hloss : x-x^2 ≤ 1-expFactor t π L p Z := by linarith
  have hxmul : p*x=a-δ := by dsimp [x]; field_simp
  have hmul : p*x^2 ≤ 129600/p := by
    calc
      _ ≤ p*(360/p)^2 := mul_le_mul_of_nonneg_left hxpow hp0.le
      _ = _ := by field_simp; ring
  have hsum : a-(2:ℝ)^22/p ≤ p*(x-x^2) := by
    rw [mul_sub,hxmul]
    have hn : (64800:ℝ)/p+129600/p ≤ (2:ℝ)^22/p := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hp0.le
    linarith
  apply (div_le_iff₀ hp0).2
  have hfinal := hsum.trans (mul_le_mul_of_nonneg_left hloss hp0.le)
  simpa [a,m,mul_comm] using hfinal

#print axioms effective_C
#print axioms gibbs_power
#print axioms massFactor_root_eq_expFactor
#print axioms weighted_row
#print axioms finite_weighted_operator
#print axioms tsum_weighted_operator
end
end HardyWeightedOperator

end AvkhadievHardyProblem8
