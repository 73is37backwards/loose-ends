module
public import Mathlib.Tactic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
set_option warningAsError true
@[expose] public section

open scoped BigOperators
namespace LassakWidth.Farkas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A finite family of one-variable inequalities is feasible if zero
coefficients are harmless and every lower bound is at most every upper bound. -/
theorem one_dim_feasible (a b : ι→ℝ)
    (hz:∀ i, a i=0 → 0≤b i)
    (hp:∀ i j, 0<a i → a j<0 → b j/a j≤b i/a i) :
    ∃ x:ℝ, ∀ i, a i*x≤b i := by
  let L : Finset ι := Finset.univ.filter (fun j => a j<0)
  let U : Finset ι := Finset.univ.filter (fun i => 0<a i)
  by_cases hL:L.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image L (fun k => b k/a k) hL
    have hj0 : a j<0 := (Finset.mem_filter.mp hj).2
    refine ⟨b j/a j,?_⟩
    intro i
    rcases lt_trichotomy (a i) 0 with hi|hi|hi
    · have h := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      simpa only [mul_comm] using (div_le_iff_of_neg hi).mp h
    · simpa only [hi,zero_mul] using hz i hi
    · have h := hp i j hi hj0
      simpa only [mul_comm] using (le_div_iff₀ hi).mp h
  · by_cases hU:U.Nonempty
    · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image U (fun k => b k/a k) hU
      refine ⟨b i/a i,?_⟩
      intro j
      rcases lt_trichotomy (a j) 0 with hj|hj|hj
      · exact False.elim (hL ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩)
      · simpa only [hj,zero_mul] using hz j hj
      · have h := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
        simpa only [mul_comm] using (le_div_iff₀ hj).mp h
    · refine ⟨0,?_⟩
      intro i
      have h : a i=0 := by
        rcases lt_trichotomy (a i) 0 with hi|hi|hi
        · exact False.elim (hL ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
        · exact hi
        · exact False.elim (hU ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
      simpa only [mul_zero] using hz i h

/-- A scaled coordinate vector of nonnegative weights. -/
def singleWeight (i:ι) (c:ℝ) (k:ι) : ℝ := if k=i then c else 0

omit [Fintype ι] in
theorem single_nonneg (i:ι) {c:ℝ} (hc:0≤c) (k:ι) :
    0≤singleWeight i c k := by
  unfold singleWeight
  split_ifs
  · exact hc
  · exact le_rfl

theorem sum_single_mul (i:ι) (c:ℝ) (f:ι→ℝ) :
    ∑ k, singleWeight i c k*f k=c*f i := by
  simp [singleWeight,ite_mul,Finset.sum_ite_eq']

/-- The nonnegative combination that eliminates opposing coefficients. -/
def pairWeight (a:ι→ℝ) (i j k:ι) : ℝ :=
  singleWeight i (-a j) k+singleWeight j (a i) k

omit [Fintype ι] in
theorem pair_nonneg {a:ι→ℝ} {i j:ι} (hi:0<a i) (hj:a j<0) (k:ι) :
    0≤pairWeight a i j k :=
  add_nonneg (single_nonneg i (neg_nonneg.mpr hj.le) k) (single_nonneg j hi.le k)

theorem sum_pair_mul (a f:ι→ℝ) (i j:ι) :
    ∑ k, pairWeight a i j k*f k=(-a j)*f i+a i*f j := by
  simp_rw [pairWeight,add_mul,Finset.sum_add_distrib,sum_single_mul]

/-- One-dimensional Farkas alternative, with explicit certificate. -/
theorem farkas_one_dim (a b:ι→ℝ) (h:¬∃ x:ℝ,∀ i,a i*x≤b i) :
    ∃ l:ι→ℝ,(∀ i,0≤l i)∧(∑ i,l i*a i)=0∧(∑ i,l i*b i)<0 := by
  classical
  by_cases hz:∀ i,a i=0→0≤b i
  · by_cases hp:∀ i j,0<a i→a j<0→b j/a j≤b i/a i
    · exact False.elim (h (one_dim_feasible a b hz hp))
    · push Not at hp
      obtain ⟨i,j,hi,hj,hlt⟩ := hp
      refine ⟨pairWeight a i j,pair_nonneg hi hj,?_,?_⟩
      · rw [sum_pair_mul]; ring
      · rw [sum_pair_mul]
        have h1 := (div_lt_iff₀ hi).mp hlt
        -- Alternative multiplication by the negative coefficient.
        have h3 := mul_lt_mul_of_neg_right h1 hj
        have hEq : (b j/a j*a i)*a j=b j*a i := by
          rw [mul_right_comm,div_mul_cancel₀ _ hj.ne]
        rw [hEq] at h3
        linarith
  · push Not at hz
    obtain ⟨i,hi,hbi⟩ := hz
    refine ⟨singleWeight i 1,single_nonneg i zero_le_one,?_,?_⟩
    · rw [sum_single_mul,hi,mul_zero]
    · simpa only [sum_single_mul,one_mul] using hbi

/-- All rows of a Fourier–Motzkin elimination are nonnegative linear
combinations of the original inequalities. Harmless rows are zero. -/
noncomputable def eliminationWeight (a:ι→ℝ) : (ι ⊕ ι×ι)→ι→ℝ
  | .inl i => if a i=0 then singleWeight i 1 else fun _ => 0
  | .inr (i,j) => if 0<a i ∧ a j<0 then pairWeight a i j else fun _ => 0

omit [Fintype ι] in
theorem elimination_nonneg (a:ι→ℝ) (j:ι ⊕ ι×ι) (i:ι) :
    0≤eliminationWeight a j i := by
  cases j with
  | inl j =>
    simp only [eliminationWeight]
    split_ifs
    · exact single_nonneg j zero_le_one i
    · exact le_rfl
  | inr ij =>
    rcases ij with ⟨j,k⟩
    simp only [eliminationWeight]
    split_ifs with h
    · exact pair_nonneg h.1 h.2 i
    · exact le_rfl

theorem elimination_zero (a:ι→ℝ) (j:ι ⊕ ι×ι) :
    (∑ i,eliminationWeight a j i*a i)=0 := by
  cases j with
  | inl j =>
    simp only [eliminationWeight]
    split_ifs with h
    · rw [sum_single_mul,h,mul_zero]
    · simp
  | inr ij =>
    rcases ij with ⟨j,k⟩
    simp only [eliminationWeight]
    split_ifs
    · rw [sum_pair_mul]; ring
    · simp

/-- A feasible choice of the remaining variable lifts to some choice
of the eliminated variable. -/
theorem elimination_lift (a b c:ι→ℝ) (y:ℝ)
    (h:∀ j:ι ⊕ ι×ι, (∑ i,eliminationWeight a j i*b i)*y≤∑ i,eliminationWeight a j i*c i) :
    ∃ x:ℝ,∀ i,a i*x+b i*y≤c i := by
  have hz (i:ι) (hi:a i=0) : 0≤c i-b i*y := by
    have hh := h (.inl i)
    simp only [eliminationWeight,ite_eq_left hi,sum_single_mul,one_mul] at hh
    linarith
  have hp (i j:ι) (hi:0<a i) (hj:a j<0) : (c j-b j*y)/a j≤(c i-b i*y)/a i := by
    have hh := h (.inr (i,j))
    simp only [eliminationWeight,ite_eq_left (And.intro hi hj),sum_pair_mul] at hh
    apply (le_div_iff₀ hi).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff_of_neg hj).mpr
    nlinarith only [hh]
  obtain ⟨x,hx⟩ := one_dim_feasible a (fun i => c i-b i*y) hz hp
  exact ⟨x,fun i => by linarith [hx i]⟩

theorem farkas_two_dim (a b c : ι→ℝ) (h:¬∃ x y:ℝ,∀ i,a i*x+b i*y≤c i) :
    ∃ l:ι→ℝ, (∀ i,0≤l i)∧(∑ i,l i*a i)=0∧(∑ i,l i*b i)=0∧(∑ i,l i*c i)<0 := by
  let B (j:ι ⊕ ι×ι) := ∑ i,eliminationWeight a j i*b i
  let C (j:ι ⊕ ι×ι) := ∑ i,eliminationWeight a j i*c i
  have hn : ¬∃ y:ℝ,∀ j,B j*y≤C j := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := elimination_lift a b c y hy
    exact h ⟨x,y,hx⟩
  obtain ⟨m,hm,hmB,hmC⟩ := farkas_one_dim B C hn
  let l (i:ι) := ∑ j,m j*eliminationWeight a j i
  have hl (i:ι) : 0≤l i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hm j) (elimination_nonneg a j i)
  have he (f:ι→ℝ) : ∑ i,l i*f i=∑ j,m j*(∑ i,eliminationWeight a j i*f i) := by
    unfold l
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc,Finset.mul_sum]
  refine ⟨l,hl,?_,?_,?_⟩
  · rw [he]
    simp_rw [elimination_zero,mul_zero,Finset.sum_const_zero]
  · rw [he]; exact hmB
  · rw [he]; exact hmC

/-- Requested Farkas certificate for three (or any finitely many)
linear inequalities in the plane. -/
theorem farkas_plane (n:ι→ℝ×ℝ) (b:ι→ℝ)
    (h:¬∃ x:ℝ×ℝ,∀ i,(n i).1*x.1+(n i).2*x.2≤b i) :
    ∃ l:ι→ℝ,(∀ i,0≤l i)∧(∑ i,l i•n i)=0∧(∑ i,l i*b i)<0 := by
  have hn : ¬∃ x y:ℝ,∀ i,(n i).1*x+(n i).2*y≤b i := by
    rintro ⟨x,y,hxy⟩
    exact h ⟨(x,y),hxy⟩
  obtain ⟨l,hl,h1,h2,hb⟩ := farkas_two_dim (fun i => (n i).1) (fun i => (n i).2) b hn
  refine ⟨l,hl,?_,hb⟩
  ext
  · rw [Prod.fst_sum]
    change (∑ i,l i*(n i).1)=0
    exact h1
  · rw [Prod.snd_sum]
    change (∑ i,l i*(n i).2)=0
    exact h2

end LassakWidth.Farkas
