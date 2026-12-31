module
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import problems.erdos_0983.lean.phase.Parameters
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped BigOperators
open scoped Topology

noncomputable def X (n : ℕ) : ℝ := Real.log n
noncomputable def H (S:ℕ→ℝ) (n:ℕ) : ℝ := (S n)^2/X n
noncomputable def L (n : ℕ) : ℝ := Real.log (X n)

theorem X_tendsto : Tendsto X atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem L_tendsto : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp X_tendsto

/-- A weighted inclusion product has a lower bound controlled solely by
the logarithmic product and a uniform upper logarithm of its prime factors. -/
theorem weighted_product_lower (F : Finset ℕ) {K Z V : ℝ} (hK : 1≤K)
    (hZ : 0<Z) (hKZ : log K≤Z)
    (hF : ∀ p∈F, 0<p ∧ log p≤Z)
    (hV : ∑ p∈F, log (p:ℝ) ≤ V) :
    exp (-(1-log K/Z)*V) ≤ ∏ p∈F, K/(p:ℝ) := by
  have hc : 0≤1-log K/Z := by
    exact sub_nonneg.mpr ((div_le_iff₀ hZ).mpr (by simpa using hKZ))
  have hK0 : 0<K := by linarith
  calc
    _ ≤ exp (-(1-log K/Z)*(∑ p∈F, log (p:ℝ))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hV (by linarith)
    _ = ∏ p∈F, exp (-(1-log K/Z)*log (p:ℝ)) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := by
      gcongr with p hp
      have hp0 : 0<(p:ℝ) := by exact_mod_cast (hF p hp).1
      rw [← Real.exp_log (div_pos hK0 hp0),Real.log_div hK0.ne' hp0.ne']
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (hF p hp).2 (show 0≤log K/Z from div_nonneg (Real.log_nonneg hK) hZ.le)
      have h' : log K/Z*Z=log K := div_mul_cancel₀ _ hZ.ne'
      linarith

theorem support_product_bound {a q : ℕ} (ha : 0<a)
    (hq : q∈a.primeFactors) (F : Finset ℕ) (hF : F⊆a.primeFactors)
    (hqF : q∉F) : q*(∏ p∈F, p)≤a := by
  rw [← Finset.prod_insert (f := fun p : ℕ => p) hqF]
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le ?_ ?_)
    (Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a))
  · exact Finset.insert_subset_iff.mpr ⟨hq,hF⟩
  · intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.le

/-- Two cofactors at the same prime have at most (n/P)^2 as their combined
distinct-factor product, even when the cofactors' supports overlap. -/
theorem union_support_log_bound {n a b q P : ℕ} (ha : 0<a) (hb : 0<b)
    (han : a≤n) (hbn : b≤n) (hP : 0<P) (hPq : P≤q)
    (hqa : q∈a.primeFactors) (hqb : q∈b.primeFactors)
    (F G : Finset ℕ) (hF : F⊆a.primeFactors) (hG : G⊆b.primeFactors)
    (hqF : q∉F) (hqG : q∉G) :
    ∑ p∈F∪G, log (p:ℝ) ≤ 2*(log (n:ℝ)-log (P:ℝ)) := by
  have hpos : ∀ p∈F∪G, 0<p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hf|hg
    · exact (Nat.prime_of_mem_primeFactors (hF hf)).pos
    · exact (Nat.prime_of_mem_primeFactors (hG hg)).pos
  have hI : 1≤∏ p∈F∩G, p := by
    exact Finset.one_le_prod (fun p hp => (hpos p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1)))
  have hU : (∏ p∈F∪G, p) ≤ (∏ p∈F, p)*(∏ p∈G, p) := by
    rw [← Finset.prod_union_inter]
    conv_lhs => rw [← mul_one (∏ p∈F∪G,p)]
    exact Nat.mul_le_mul_left _ hI
  have h1 := (support_product_bound ha hqa F hF hqF).trans han
  have h2 := (support_product_bound hb hqb G hG hqG).trans hbn
  have hprod : P^2 * (∏ p∈F∪G,p)≤n^2 := by
    calc
      _ ≤ q^2 * (∏ p∈F∪G,p) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hPq 2)
      _ ≤ q^2*((∏ p∈F,p)*(∏ p∈G,p)) := Nat.mul_le_mul_left _ hU
      _ = (q*(∏ p∈F,p))*(q*(∏ p∈G,p)) := by ring
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul h1 h2
  have hPR : 0<(P:ℝ) := by exact_mod_cast hP
  have hnR : 0<(n:ℝ) := by exact_mod_cast (ha.trans_le han)
  have hpR : 0<∏ p∈F∪G,(p:ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast hpos p hp)
  have hprodR : (P:ℝ)^2*(∏ p∈F∪G,(p:ℝ))≤(n:ℝ)^2 := by
    have H : ((P^2 * (∏ p∈F∪G,p):ℕ):ℝ)≤((n^2:ℕ):ℝ) := by exact_mod_cast hprod
    push_cast at H
    exact H
  have hratio : (∏ p∈F∪G,(p:ℝ)) ≤ ((n:ℝ)/(P:ℝ))^2 := by
    rw [div_pow]
    exact (le_div_iff₀ (by positivity : 0<(P:ℝ)^2)).mpr (by nlinarith)
  rw [← Real.log_prod (s:=F∪G) (f:=fun p:ℕ => (p:ℝ)) (fun p hp => (by exact_mod_cast (hpos p hp).ne' : (p:ℝ)≠0))]
  calc
    _ ≤ log (((n:ℝ)/(P:ℝ))^2) := Real.log_le_log hpR hratio
    _ = _ := by rw [Real.log_pow,Real.log_div hnR.ne' hPR.ne']; norm_num

noncomputable def pairV (n P : ℕ) (K : ℝ) : ℝ :=
  exp (-(1-log K/log (2*(P:ℝ)))*2*(log (n:ℝ)-log (P:ℝ)))

end Erdos983Intermediate.Growth
