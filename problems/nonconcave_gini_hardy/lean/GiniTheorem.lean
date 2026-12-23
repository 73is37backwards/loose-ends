module
public import problems.nonconcave_gini_hardy.lean.GiniDiagonalOptimal
set_option warningAsError true
@[expose] public section
open Set
open scoped BigOperators

namespace GiniHardy

/-- Literal Gini mean of equation (2.2), Páles–Pasteczka (2023), p. 198.
The sequence is zero-indexed and n is the prefix length. -/
noncomputable def gini (p q : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if p=q then
    Real.exp ((∑ i ∈ Finset.range n, x i ^ p * Real.log (x i)) /
      (∑ i ∈ Finset.range n, x i ^ p))
  else
    ((∑ i ∈ Finset.range n, x i ^ p) / (∑ i ∈ Finset.range n, x i ^ q)) ^ (1/(p-q))

/-- The asserted formula, in the original signs and with the full diagonal. -/
noncomputable def hardyFormula (p q : ℝ) : ℝ :=
  if p=q then Real.exp (1/(1-p))
  else ((1-q)/(1-p))^(1/(p-q))

theorem gini_power {p q : ℝ} (h : p≠q) (x : ℕ → ℝ) (n:ℕ) :
    gini p q x n=G (-p) (-q) x n := by
  simp only [gini,ite_eq_right h,G,ratio,S,neg_neg]
  congr 1
  ring

theorem gini_diagonal (p : ℝ) (x : ℕ → ℝ) (n:ℕ) :
    gini p p x n=Gdiag (-p) x n := by
  simp [gini,Gdiag,L,S]

theorem formula_power {p q : ℝ} (h : p≠q) :
    hardyFormula p q=C (-p) (-q) := by
  simp only [hardyFormula,ite_eq_right h,C]
  congr 1 <;> ring

theorem formula_diagonal (p : ℝ) : hardyFormula p p=Cdiag (-p) := by
  simp [hardyFormula,Cdiag,sub_eq_add_neg,add_comm]

theorem gini_symm {p q : ℝ} (x : ℕ → ℝ) (hx : ∀ i, 0<x i) {n : ℕ} (hn:0<n) :
    gini p q x n=gini q p x n := by
  by_cases h : p=q
  · subst q; rfl
  · have h' : p≠q := h
    rw [gini_power h',gini_power h'.symm]
    unfold G ratio
    have hp := S_pos hx (-p) hn
    have hq := S_pos hx (-q) hn
    rw [Real.rpow_def_of_pos (div_pos hp hq),Real.rpow_def_of_pos (div_pos hq hp),
      Real.log_div hp.ne' hq.ne',Real.log_div hq.ne' hp.ne']
    congr 1
    rw [show -q - -p=p-q by ring, show -p - -q=q-p by ring]
    field_simp [sub_ne_zero.mpr h',sub_ne_zero.mpr h'.symm]
    ring

theorem formula_symm {p q : ℝ} (hp:p<0) (hq:q<0) :
    hardyFormula p q=hardyFormula q p := by
  by_cases h:p=q
  · subst q; rfl
  · have h' : p≠q := h
    simp only [hardyFormula,ite_eq_right h',ite_eq_right h'.symm]
    have h1 : 0<1-p := by linarith
    have h2 : 0<1-q := by linarith
    rw [Real.rpow_def_of_pos (div_pos h2 h1),Real.rpow_def_of_pos (div_pos h1 h2),
      Real.log_div h2.ne' h1.ne',Real.log_div h1.ne' h2.ne']
    congr 1
    field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr h'.symm]
    ring

/-- Complete exact finite Hardy constant in the previously open negative quadrant. -/
theorem optimal_gini_finite {p q : ℝ} (hp:p<0) (hq:q<0) :
    IsLeast {M : ℝ | ∀ (x : ℕ → ℝ), (∀ i, 0 < x i) → ∀ N : ℕ,
      ∑ i ∈ Finset.range N, gini p q x (i+1) ≤ M * ∑ i ∈ Finset.range N, x i}
      (hardyFormula p q) := by
  have directed (hqp:q<p) : IsLeast {M : ℝ | ∀ (x : ℕ → ℝ), (∀ i, 0<x i) → ∀ N : ℕ,
      ∑ i ∈ Finset.range N, gini p q x (i+1) ≤ M*∑ i ∈ Finset.range N, x i}
      (hardyFormula p q) := by
    rw [formula_power hqp.ne']
    simp_rw [gini_power hqp.ne']
    exact optimal_finite_hardy_constant (by linarith) (by linarith)
  rcases lt_trichotomy q p with h|h|h
  · exact directed h
  · subst q
    rw [formula_diagonal]
    simp_rw [gini_diagonal]
    exact optimal_diagonal_finite (by linarith)
  · have hh := optimal_finite_hardy_constant (u:=-q) (v:=-p) (by linarith) (by linarith)
    rw [formula_symm hp hq,formula_power h.ne']
    convert hh using 1
    ext M
    simp only [mem_ofPred_eq]
    constructor <;> intro H x hx N
    · have he (i:ℕ) : gini p q x (i+1)=G (-q) (-p) x (i+1) :=
        (gini_symm x hx (Nat.succ_pos i)).trans (gini_power h.ne' x _)
      simpa only [he] using H x hx N
    · have he (i:ℕ) : gini p q x (i+1)=G (-q) (-p) x (i+1) :=
        (gini_symm x hx (Nat.succ_pos i)).trans (gini_power h.ne' x _)
      simpa only [he] using H x hx N

/-- Complete exact infinite Hardy constant on the domain left open in 2023. -/
theorem optimal_gini_infinite {p q : ℝ} (hp:p<0) (hq:q<0) :
    IsLeast {M : ℝ | ∀ (x : ℕ → ℝ), (∀ i, 0 < x i) → Summable x →
      Summable (fun i => gini p q x (i+1)) ∧
      (∑' i, gini p q x (i+1)) ≤ M*(∑' i, x i)}
      (hardyFormula p q) := by
  rcases lt_trichotomy q p with h|h|h
  · rw [formula_power h.ne']
    simp_rw [gini_power h.ne']
    exact optimal_infinite_hardy_constant (by linarith) (by linarith)
  · subst q
    rw [formula_diagonal]
    simp_rw [gini_diagonal]
    exact optimal_diagonal_infinite (by linarith)
  · rw [formula_symm hp hq,formula_power h.ne']
    have hh := optimal_infinite_hardy_constant (u:=-q) (v:=-p) (by linarith) (by linarith)
    convert hh using 1
    ext M
    simp only [mem_ofPred_eq]
    constructor <;> intro H x hx hs
    · have he (i:ℕ) : gini p q x (i+1)=G (-q) (-p) x (i+1) :=
        (gini_symm x hx (Nat.succ_pos i)).trans (gini_power h.ne' x _)
      simpa only [he] using H x hx hs
    · have he (i:ℕ) : gini p q x (i+1)=G (-q) (-p) x (i+1) :=
        (gini_symm x hx (Nat.succ_pos i)).trans (gini_power h.ne' x _)
      simpa only [he] using H x hx hs

end GiniHardy
