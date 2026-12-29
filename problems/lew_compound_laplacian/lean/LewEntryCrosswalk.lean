module
public import problems.lew_compound_laplacian.lean.LewSpectralUpper
@[expose] public section
open scoped BigOperators
namespace Lew.Fermion
open Bits
noncomputable section

/-- Literal number of occupied integer positions strictly between the two labels;
the upper bound on the range excludes the upper endpoint before filtering. -/
def betweenCount {n} (i j : Fin n) (x : Config n) : ℕ :=
  if i<j then ((Finset.range j.val).filter (fun z => i.val < z ∧ Bits.ext x z = true)).card
  else ((Finset.range i.val).filter (fun z => j.val < z ∧ Bits.ext x z = true)).card

theorem signed_par_count (f : ℕ → Bool) (b : ℕ) :
    signed (par f b) (1:ℝ) = (-1:ℝ)^((Finset.range b).filter (fun r => f r = true)).card := by
  induction b with
  | zero => simp [par,signed]
  | succ b ih =>
    rw [Finset.range_add_one,Finset.filter_insert]
    have hn : b ∉ (Finset.range b).filter (fun r => f r = true) := by simp
    cases hb : f b
    · simpa [par,hb] using ih
    · simp [par,hb,hn,pow_succ,← ih,signed]
      cases par f b <;> simp

theorem signed_between_count {n} (i j : Fin n) (x : Config n) :
    signed (betweenBit i j x) (1:ℝ) = (-1:ℝ)^(betweenCount i j x) := by
  unfold betweenBit betweenCount
  split <;> unfold betweenNat <;> rw [signed_par_count] <;> simp

theorem betweenCount_symm {n} (i j : Fin n) (x : Config n) :
    betweenCount i j x = betweenCount j i x := by
  by_cases he : i=j
  · subst j; rfl
  · rcases lt_or_gt_of_ne he with h|h <;> simp [betweenCount,h,not_lt.mpr h.le]

theorem flip_diff_iff {n} {i j : Fin n} (h : i ≠ j) (x : Config n) (r : Fin n) :
    flip j (flip i x) r ≠ x r ↔ r=i ∨ r=j := by
  by_cases hr : r=i <;> by_cases hs : r=j
  · exact False.elim (h (hr.symm.trans hs))
  · simp [Bits.flip,hr,h]
  · simp [Bits.flip,hs,Ne.symm h]
  · simp [Bits.flip,hr,hs]

theorem doubleFlip_ne {n} {i j : Fin n} (h : i ≠ j) (x : Config n) : flip j (flip i x) ≠ x := by
  intro e; exact ((flip_diff_iff h x i).mpr (Or.inl rfl)) (congrFun e i)

/-- Distinct increasing pairs never represent the same exchanged configurations. -/
theorem swap_unique {n} {i j k l : Fin n} (h : i<j) (g : k<l) (x : Config n)
    (e : flip j (flip i x) = flip l (flip k x)) : i=k ∧ j=l := by
  have H (r : Fin n) : (r=i ∨ r=j) ↔ (r=k ∨ r=l) := by
    rw [← flip_diff_iff (ne_of_lt h) x,← flip_diff_iff (ne_of_lt g) x,e]
  rcases (H i).mp (Or.inl rfl) with he|he <;> rcases (H j).mp (Or.inr rfl) with hf|hf <;>
    first | exact ⟨he,hf⟩ | subst_vars; omega

/-- Literal term of Lemma 4.1, with no creation or annihilation notation. -/
def literalEntry {n k} (i j : Fin n) (x y : SectorCfg n k) : ℝ :=
  if x=y then (if x.val i || x.val j then 1 else 0)
  else if flip j (flip i x.val) = y.val ∧ x.val i ≠ x.val j then
    -((-1:ℝ)^betweenCount i j x.val) else 0

theorem particleK_literal {n k} {i j : Fin n} (h : i≠j) (x y : SectorCfg n k) :
    particleK i j x y = literalEntry i j x y := by
  rw [particleK,literalEntry,Bits.flip_comm i j x.val]
  by_cases he : x=y
  · subst y
    simp [kronecker,doubleFlip_ne h]
  · have hn : x.val ≠ y.val := fun e => he (Subtype.ext e)
    simp only [he,ite_false,kronecker,hn,mul_zero,zero_sub]
    by_cases hw : flip j (flip i x.val)=y.val
    · simp only [hw,ite_true,true_and,mul_one]
      cases hi : x.val i <;> cases hj : x.val j <;>
        simp [hopCoeff,hi,hj,signed_between_count,betweenCount_symm j i]
    · simp [hw]

end
end Lew.Fermion

namespace LewSharpOrder
open Lew.Fermion Lew.Bits
noncomputable section

theorem graphM_literal {n k : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A]
    (x y : SectorCfg n k) :
    graphM A x y = ∑ e∈graphEdges A, literalEntry e.1 e.2 x y := by
  apply Finset.sum_congr rfl; intro e he
  exact particleK_literal (ne_of_lt (Finset.mem_filter.mp he).2.1) x y

theorem graphM_diag {n k : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A]
    (x : SectorCfg n k) :
    graphM A x x =
      (((graphEdges A).filter (fun e => x.val e.1 || x.val e.2)).card : ℝ) := by
  simp [graphM_literal,literalEntry]

theorem graphM_swap {n k : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A]
    {i j : Fin n} (hlt : i<j) (x y : SectorCfg n k)
    (hs : flip j (flip i x.val) = y.val) (hd : x.val i ≠ x.val j) :
    graphM A x y = if A i j then -((-1:ℝ)^betweenCount i j x.val) else 0 := by
  have hxy : x≠y := by
    intro e; subst y; exact doubleFlip_ne (ne_of_lt hlt) _ hs
  rw [graphM_literal]
  have H0 (e : Fin n × Fin n) (he : e ∈ graphEdges A) (hne : e ≠ (i,j)) :
      literalEntry e.1 e.2 x y=0 := by
    have H : flip e.2 (flip e.1 x.val) ≠ y.val := by
      intro hw
      have hh := swap_unique (Finset.mem_filter.mp he).2.1 hlt _ (hw.trans hs.symm)
      exact hne (Prod.ext hh.1 hh.2)
    simp [literalEntry,hxy,H]
  by_cases ha : A i j
  · have hm : (i,j) ∈ graphEdges A := by simp [graphEdges,hlt,ha]
    rw [Finset.sum_eq_single_of_mem (i,j) hm H0]
    simp [literalEntry,hxy,hs,hd,ha]
  · have hnot : (i,j) ∉ graphEdges A := by simp [graphEdges,ha]
    rw [Finset.sum_eq_zero (fun e he => H0 e he (fun eq => hnot (eq ▸ he)))]
    simp [ha]

theorem graphM_other {n k : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A]
    {x y : SectorCfg n k} (hxy : x≠y)
    (h : ∀ i j, i<j → A i j → x.val i ≠ x.val j → flip j (flip i x.val) ≠ y.val) :
    graphM A x y = 0 := by
  rw [graphM_literal]
  apply Finset.sum_eq_zero; intro e he
  have H := (Finset.mem_filter.mp he).2
  have hn : ¬ (flip e.2 (flip e.1 x.val) = y.val ∧ x.val e.1 ≠ x.val e.2) :=
    fun p => h _ _ H.1 H.2 p.2 p.1
  simp [literalEntry,hxy,hn]

end
end LewSharpOrder
