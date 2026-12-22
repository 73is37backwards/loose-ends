module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FourierGrid
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

open scoped BigOperators
open Filter Finset MeasureTheory Set
namespace Occupancy
noncomputable section
open ErdosHall

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [Fintype ι] [DecidableEq ι]

def halfEnergy (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) (T : ℝ) : ℝ :=
  ∫ θ in 0..T,sqChar B ell ω θ

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
theorem sqChar_continuous (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) :
    Continuous (sqChar B ell ω) := by
  unfold sqChar
  apply continuous_finsetProd
  intro i _
  by_cases hb:B ω i=true
  · simp only [hb,ite_true,sqLocal]
    fun_prop
  · simpa [hb] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
theorem halfEnergy_nonneg (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) {T : ℝ} (hT:0≤T) :
    0≤halfEnergy B ell ω T := by
  unfold halfEnergy
  exact intervalIntegral.integral_nonneg hT (fun θ _=>sqChar_nonneg B ell ω θ)

def maskedMean (B : Ω→ι→Bool) (ell : ι→ℝ) (E : Finset Ω) (θ : ℝ) : ℝ :=
  ErdosHall.expect (fun ω=>ind E ω*sqChar B ell ω θ)

omit [Nonempty Ω] [DecidableEq ι] in
theorem maskedMean_continuous (B : Ω→ι→Bool) (ell : ι→ℝ) (E : Finset Ω) :
    Continuous (maskedMean B ell E) := by
  unfold maskedMean ErdosHall.expect
  apply Continuous.div_const
  apply continuous_finsetSum
  intro ω _
  exact continuous_const.mul (sqChar_continuous B ell ω)

omit [DecidableEq ι] in
theorem maskedMean_le_one (B : Ω→ι→Bool) (ell : ι→ℝ) (E : Finset Ω) (θ : ℝ) :
    maskedMean B ell E θ≤1 := by
  rw [maskedMean,←expect_const (Ω:=Ω) 1]
  apply expect_mono
  intro ω
  by_cases h:ω∈E
  · simpa [ind,h] using sqChar_le_one B ell ω θ
  · simp [ind,h]

omit [Nonempty Ω] [DecidableEq ι] in
theorem masked_energy_expect_eq (B : Ω→ι→Bool) (ell : ι→ℝ) (E : Finset Ω) (T : ℝ) :
    ErdosHall.expect (fun ω=>ind E ω*halfEnergy B ell ω T)
      = ∫ θ in 0..T,maskedMean B ell E θ := by
  unfold maskedMean ErdosHall.expect halfEnergy
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
  · intro ω _
    exact (continuous_const.mul (sqChar_continuous B ell ω)).intervalIntegrable _ _

theorem integral_tail_bound (K β t a T : ℝ) (hK:0≤K) (hβ:1<β)
    (ht:0<t) (ha:0<a) (haT:a≤T) (hat:t⁻¹≤a) :
    (∫ θ in a..T,K*(θ*t)^(-β)) ≤ K/(β-1)/t := by
  have hT : 0<T := ha.trans_le haT
  have hpow : IntervalIntegrable (fun θ:ℝ=>θ^(-β)) volume a T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le haT]
    exact continuousOn_id.rpow_const (fun x hx=>Or.inl (ne_of_gt (ha.trans_le hx.1)))
  have he : (∫ θ in a..T,K*(θ*t)^(-β)) =
      (K*t^(-β))*(∫ θ in a..T,θ^(-β)) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le haT] at hθ
    change K*(θ*t)^(-β)=K*t^(-β)*θ^(-β)
    rw [Real.mul_rpow (ha.trans_le hθ.1).le ht.le]
    ring
  have hI : (∫ θ in a..T,θ^(-β)) = (a^(1-β)-T^(1-β))/(β-1) := by
    rw [integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le haT]; exact fun hz=>not_le_of_gt ha hz.1⟩)]
    have h1 : -β+1=1-β := by ring
    rw [h1]
    field_simp [show 1-β≠0 by linarith,show β-1≠0 by linarith]
    ring
  have hIle : (∫ θ in a..T,θ^(-β))≤ a^(1-β)/(β-1) := by
    rw [hI]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have hpos := Real.rpow_nonneg hT.le (1-β)
    linarith
  have hp : a^(1-β)≤(t⁻¹)^(1-β) :=
    Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ht) hat (by linarith)
  rw [he]
  refine (mul_le_mul_of_nonneg_left hIle (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (by linarith)) (by positivity)).trans_eq ?_
  rw [←Real.rpow_neg_eq_inv_rpow,show -(1-β)=β-1 by ring]
  calc
    _ = K/(β-1)*(t^(-β)*t^(β-1)) := by ring
    _ = _ := by
      rw [←Real.rpow_add ht,show -β+(β-1)= -1 by ring,Real.rpow_neg_one]
      simp [div_eq_mul_inv]

omit [DecidableEq ι] in
/-- Masked half-energy bound: low frequencies are bounded by one; the
all-cut event gives an integrable high-frequency power tail. -/
theorem masked_energy_bound (B : Ω→ι→Bool) (ell : ι→ℝ) (E : Finset Ω)
    (K β t A T : ℝ) (hK:0≤K) (hβ:1<β) (ht:0<t) (hA:1≤A)
    (hAT:A/t≤T)
    (hhigh:∀θ∈Icc (A/t) T,maskedMean B ell E θ≤K*(θ*t)^(-β)) :
    ErdosHall.expect (fun ω=>ind E ω*halfEnergy B ell ω T)
      ≤ (A+K/(β-1))/t := by
  let a := A/t
  have ha : 0<a := div_pos (by linarith) ht
  have haT : a≤T := hAT
  have hat : t⁻¹≤a := by
    rw [←one_div]
    exact div_le_div_of_nonneg_right hA ht.le
  let f := maskedMean B ell E
  have hf := maskedMean_continuous B ell E
  rw [masked_energy_expect_eq,←intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a T)]
  have hlow : (∫ θ in 0..a,f θ)≤a := by
    calc
      _ ≤ ∫ _ in 0..a,(1:ℝ) := intervalIntegral.integral_mono_on ha.le
        (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun θ _=>maskedMean_le_one B ell E θ)
      _ = a := by simp
  have hint : IntervalIntegrable (fun θ:ℝ=>K*(θ*t)^(-β)) volume a T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le haT]
    apply continuousOn_const.mul
    exact (continuous_id.mul continuous_const).continuousOn.rpow_const
      (fun x hx=>Or.inl (ne_of_gt (mul_pos (ha.trans_le hx.1) ht)))
  have htail : (∫ θ in a..T,f θ)≤K/(β-1)/t :=
    (intervalIntegral.integral_mono_on haT (hf.intervalIntegrable _ _) hint hhigh).trans
      (integral_tail_bound K β t a T hK hβ ht ha haT hat)
  calc
    _ ≤ a+K/(β-1)/t := add_le_add hlow htail
    _ = _ := by dsimp [a]; ring

omit [DecidableEq ι] in
/-- Turn the masked expectation estimate into a high-probability bound,
using only uniform finite Markov and a union bound. -/
theorem energy_bad_probability (B : Ω→ι→Bool) (ell : ι→ℝ) (E : Finset Ω)
    (T C t ε : ℝ) (hT:0≤T) (hC:0<C) (ht:0<t) (hε:0<ε)
    (hbad:eventProb (univ\E)≤ε/2)
    (hE:ErdosHall.expect (fun ω=>ind E ω*halfEnergy B ell ω T)≤C/t) :
    eventProb (univ.filter (fun ω=>2*C/(ε*t)<halfEnergy B ell ω T))≤ε := by
  classical
  let b := 2*C/(ε*t)
  let F := E.filter (fun ω=>b<halfEnergy B ell ω T)
  have hb : 0<b := by dsimp [b]; positivity
  have hF : eventProb F≤ε/2 := by
    have H := expect_markov F (fun ω=>ind E ω*halfEnergy B ell ω T) b
      (fun ω=>mul_nonneg (ind_nonneg E ω) (halfEnergy_nonneg B ell ω hT))
      hb.le (fun ω hω=>by
        obtain ⟨he,hb'⟩:=mem_filter.mp hω
        simpa [ind,he] using hb'.le)
    have H' := H.trans hE
    have heq : b*(ε/2)=C/t := by dsimp [b]; field_simp
    rw [←heq] at H'
    exact le_of_mul_le_mul_left H' hb
  have hsub : univ.filter (fun ω=>b<halfEnergy B ell ω T) ⊆ (univ\E)∪F := by
    intro ω hω
    by_cases he:ω∈E
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨he,(mem_filter.mp hω).2⟩))
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨mem_univ _,he⟩))
  exact (eventProb_mono hsub).trans ((eventProb_union_le _ _).trans (by linarith))

#print axioms masked_energy_bound
#print axioms energy_bad_probability

end
end Occupancy

