module
public import problems.erdos_0983.lean.growth.WideScalar
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem polyExponent_le_add_abs {a b:ℝ} (_ha:1/2≤a) (hb:1/2≤b) :
    polyExponent a≤polyExponent b+|a-b| := by
  apply csSup_le (polyRates_nonempty a)
  rintro x ⟨d,hd,rfl⟩
  have hdR : (3:ℝ)≤d := by exact_mod_cast hd
  have hD : 0<(d:ℝ)-2 := by linarith
  have H := wideRate_le_exponent hb hd
  have h : polyRate a d-polyRate b d≤|a-b| := by
    unfold polyRate
    rw [←sub_div]
    apply (div_le_iff₀ hD).mpr
    have H := neg_abs_le (a-b)
    nlinarith [mul_nonneg (abs_nonneg (a-b)) (show 0≤(d:ℝ)-3 by linarith)]
  linarith

theorem polyExponent_lipschitz {a b:ℝ} (ha:1/2≤a) (hb:1/2≤b) :
    |polyExponent a-polyExponent b|≤|a-b| := by
  rw [abs_le]
  have h1 := polyExponent_le_add_abs ha hb
  have h2 := polyExponent_le_add_abs hb ha
  rw [abs_sub_comm b a] at h2
  constructor <;> linarith

theorem polyExponent_small_lower {δ:ℝ} (hδ:0<δ) (hδ2:δ<1/2) :
    δ^2/4≤polyExponent (1-δ) := by
  let d : ℕ := ⌈2/δ⌉₊
  have hdlo : 2/δ≤(d:ℝ) := Nat.le_ceil _
  have hdhi : (d:ℝ)<2/δ+1 := Nat.ceil_lt_add_one (by positivity)
  have h4 : 4<2/δ := (lt_div_iff₀ hδ).mpr (by linarith)
  have hd : 3≤d := by exact_mod_cast (show (3:ℝ)≤d by linarith)
  apply le_trans _ (wideRate_le_exponent (by linarith : 1/2≤1-δ) hd)
  have hdR : 0<(d:ℝ) := by linarith
  have hD : 0<(d:ℝ)-2 := by linarith
  have hA := (div_le_iff₀ hδ).mp hdlo
  have hB := (lt_div_iff₀ hδ).mp (show (d:ℝ)-1<2/δ by linarith)
  have hC : 1/(d:ℝ)≤δ/2 := (div_le_iff₀ hdR).mpr (by nlinarith)
  have hE : δ*((d:ℝ)-2)≤2 := by linarith
  unfold polyRate
  apply (le_div_iff₀ hD).mpr
  nlinarith [mul_le_mul_of_nonneg_left hE hδ.le]

theorem polyExponent_small_upper {δ:ℝ} (hδ:0<δ) (hδ2:δ<1/2) :
    polyExponent (1-δ)≤δ^2/(4*(1-2*δ)) := by
  apply csSup_le (polyRates_nonempty _)
  rintro x ⟨d,hd,rfl⟩
  have hdR : (3:ℝ)≤d := by exact_mod_cast hd
  have hdp : 0<(d:ℝ) := by linarith
  have hD : 0<(d:ℝ)-2 := by linarith
  have hδp : 0<1-2*δ := by linarith
  have hnum : 1-(1-δ)-1/(d:ℝ)=δ-1/(d:ℝ) := by ring
  unfold polyRate; rw [hnum]
  by_cases hn : δ-1/(d:ℝ)≤0
  · exact (div_nonpos_of_nonpos_of_nonneg hn hD.le).trans (by positivity)
  have hdδ : 1<δ*(d:ℝ) := by
    have H := (div_lt_iff₀ hdp).mp (show 1/(d:ℝ)<δ by linarith)
    exact H
  have hbase : (δ-1/(d:ℝ))/(d:ℝ)≤δ^2/4 := by
    apply (div_le_iff₀ hdp).mpr
    apply (mul_le_mul_iff_right₀ hdp).mp
    have H : (δ-1/(d:ℝ))*(d:ℝ)=δ*(d:ℝ)-1 := by field_simp
    rw [mul_comm (d:ℝ) (δ-1/(d:ℝ)),H]
    nlinarith [sq_nonneg (δ*(d:ℝ)-2)]
  have hD2 : (d:ℝ)*(1-2*δ)≤(d:ℝ)-2 := by nlinarith
  calc
    _ ≤ (δ-1/(d:ℝ))/((d:ℝ)*(1-2*δ)) := by gcongr; linarith
    _ = ((δ-1/(d:ℝ))/(d:ℝ))/(1-2*δ) := by rw [div_div]
    _ ≤ (δ^2/4)/(1-2*δ) := by gcongr
    _ = _ := by rw [div_div]

#print axioms polyExponent_small_lower
#print axioms polyExponent_small_upper
#print axioms polyExponent_lipschitz
end Erdos983Intermediate.Growth
