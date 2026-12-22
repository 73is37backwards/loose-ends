module

public import problems.nathanson_linear_forms_comparison.lean.Probability
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Finset
namespace DenseBinary.Fringe
open NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
set_option linter.style.haveILetI false
local instance fringePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Product rule for independent coordinates with possibly different finite sample spaces. -/
theorem prob_all_dep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι→Type*} [∀ i,Fintype (Ω i)]
    (P : ∀ i,Ω i→Prop) [∀ i,DecidablePred (P i)]
    [DecidablePred (fun ω : ∀ i,Ω i => ∀ i,P i (ω i))] :
    prob (fun ω : ∀ i,Ω i => ∀ i,P i (ω i)) = ∏ i,prob (P i) := by
  classical
  let S : ∀ i,Finset (Ω i) := fun i=>univ.filter (P i)
  have heq : (univ.filter (fun ω : ∀ i,Ω i => ∀ i,P i (ω i))) =
      Fintype.piFinset S := by
    ext ω
    simp [Fintype.mem_piFinset,S]
  simp_rw [prob_eq_card]
  rw [heq,Fintype.card_piFinset,Fintype.card_pi,prod_div_distrib]
  push_cast
  rfl

theorem prob_congr {Ω : Type*} [Fintype Ω] (P Q : Ω→Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω,P ω ↔ Q ω) : prob P=prob Q := by
  classical
  have he : (univ : Finset Ω).filter P = univ.filter Q := by
    ext ω
    simp [h ω]
  rw [prob_eq_card,prob_eq_card,he]

theorem prob_mono {Ω : Type*} [Fintype Ω] (P Q : Ω→Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω,P ω → Q ω) : prob P≤prob Q := by
  classical
  rw [prob_eq_card,prob_eq_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (by intro ω hω; exact mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp hω).2⟩ :
    (univ : Finset Ω).filter P ⊆ univ.filter Q)

theorem prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    prob (fun _ : Ω => True)=1 := by
  rw [prob_eq_card]
  simp [Fintype.card_ne_zero]

/-- Events on pairwise disjoint sets of coordinates are independent. -/
theorem prob_disjoint_blocks {V ι Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (S : ι→Finset V) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (A : ∀ i,(↥(S i)→Ω)→Prop) [∀ i,DecidablePred (A i)]
    [DecidablePred (fun ω : V→Ω=>∀ i,A i (fun v=>ω v.val))] :
    prob (fun ω : V→Ω => ∀ i,A i (fun v => ω v.val)) = ∏ i,prob (A i) := by
  classical
  let tag : V→Option ι := fun v =>
    if h : ∃ i,v∈S i then some h.choose else none
  have htag : ∀ v i,tag v=some i ↔ v∈S i := by
    intro v i
    unfold tag
    by_cases h : ∃ i,v∈S i
    · simp only [dite_eq_left h,Option.some.injEq]
      constructor
      · intro he
        rw [← he]
        exact h.choose_spec
      · intro hi
        by_contra hn
        exact (disjoint_left.mp (hS hn)) h.choose_spec hi
    · simp [h]
      exact fun hi => h ⟨i,hi⟩
  let eqv : ∀ i,{v : V// tag v=some i} ≃ ↥(S i) :=
    fun i => {
      toFun := fun v=>⟨v.val,(htag _ i).mp v.property⟩
      invFun := fun v=>⟨v.val,(htag _ i).mpr v.property⟩
      left_inv := fun _=>Subtype.ext rfl
      right_inv := fun _=>Subtype.ext rfl }
  let E : (V→Ω) ≃ (∀ o : Option ι,{v : V//tag v=o}→Ω) :=
    Equiv.piCongrFiberwise (f:=tag) (fun _=>Equiv.refl _)
  let B : ∀ o : Option ι,({v : V//tag v=o}→Ω)→Prop :=
    fun o => match o with
    | none => fun _=>True
    | some i => fun ω=>A i ((Equiv.arrowCongr (eqv i) (Equiv.refl Ω)) ω)
  letI blockFintype : ∀ o : Option ι,Fintype ({v : V//tag v=o}→Ω) := fun _=>inferInstance
  letI blockDecidable : ∀ o,DecidablePred (B o) := fun _ _=>Classical.propDecidable _
  have hE : ∀ (ω : V→Ω) (i : ι),
      ((Equiv.arrowCongr (eqv i) (Equiv.refl Ω)) (E ω (some i))) = fun v : ↥(S i)=>ω v.val := by
    intro ω i
    rfl
  have hb : ∀ ω : V→Ω, (∀ i,A i (fun v=>ω v.val)) ↔ ∀ o,B o (E ω o) := by
    intro ω
    constructor
    · intro h o
      cases o with
      | none => trivial
      | some i =>
        change A i ((Equiv.arrowCongr (eqv i) (Equiv.refl Ω)) (E ω (some i)))
        rw [hE]; exact h i
    · intro h i
      have hh := h (some i)
      change A i ((Equiv.arrowCongr (eqv i) (Equiv.refl Ω)) (E ω (some i))) at hh
      rw [hE] at hh; exact hh
  let pb : Option ι→ℝ := fun o => @prob ({v : V//tag v=o}→Ω) (blockFintype o) (B o) (blockDecidable o)
  have hn : pb none=1 := by
    unfold pb
    exact (@prob_congr _ (blockFintype none) (B none) (fun _=>True)
      (blockDecidable none) (fun _=>instDecidableTrue) (by intro ω; rfl)).trans prob_true
  have hs : ∀ i,pb (some i)=prob (A i) := by
    intro i
    unfold pb
    exact @prob_equiv _ _ (blockFintype (some i)) inferInstance
      (Equiv.arrowCongr (eqv i) (Equiv.refl Ω)) (A i) inferInstance (blockDecidable (some i))
  calc
    _ = prob (fun ω : V→Ω=>∀ o,B o (E ω o)) := prob_congr _ _ hb
    _ = prob (fun ω : ∀ o : Option ι,{v : V//tag v=o}→Ω=>∀ o,B o (ω o)) :=
      prob_equiv E (fun ω : ∀ o : Option ι,{v : V//tag v=o}→Ω=>∀ o,B o (ω o))
    _ = ∏ o,pb o := by
      unfold pb
      exact prob_all_dep B
    _ = _ := by
      rw [Fintype.prod_option,hn,one_mul]
      exact prod_congr rfl fun i _=>hs i

/-- A fair bit takes either prescribed value with probability one half. -/
theorem fair_bit (b : Bool) : prob (fun x : Bool=>x=b)=(1/2:ℝ) := by
  have h : (univ : Finset Bool).filter (fun x=>x=b)={b} := by
    ext x; simp
  rw [prob_eq_card,h,card_singleton]
  norm_num

/-- No prescribed pattern occurs among independent disjoint coordinate blocks. -/
theorem prob_no_patterns {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (S : ι→Finset V) (bits : ι→V→Bool)
    (hS : Pairwise (fun i j=>Disjoint (S i) (S j)))
    [DecidablePred (fun ω : V→Bool=>∀ i,¬∀ v∈S i,ω v=bits i v)] :
    prob (fun ω : V→Bool=>∀ i,¬∀ v∈S i,ω v=bits i v) =
      ∏ i,(1-(1/2:ℝ)^(S i).card) := by
  classical
  let A : ∀ i,(↥(S i)→Bool)→Prop := fun i ω=>¬∀ v,ω v=bits i v.val
  have he : ∀ ω : V→Bool,
      (∀ i,¬∀ v∈S i,ω v=bits i v) ↔ ∀ i,A i (fun v=>ω v.val) := by
    intro ω
    simp [A,Subtype.forall]
  rw [prob_congr _ _ he,prob_disjoint_blocks S hS A]
  apply prod_congr rfl
  intro i hi
  unfold A
  rw [prob_compl,prob_all_dep (fun v : ↥(S i) => fun b : Bool=>b=bits i v.val)]
  simp only [fair_bit,prod_const,card_univ,Fintype.card_coe]

theorem prob_no_patterns_le {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (S : ι→Finset V) (bits : ι→V→Bool)
    (hS : Pairwise (fun i j=>Disjoint (S i) (S j))) (r : ℕ)
    (hsize : ∀ i,(S i).card≤r)
    [DecidablePred (fun ω : V→Bool=>∀ i,¬∀ v∈S i,ω v=bits i v)] :
    prob (fun ω : V→Bool=>∀ i,¬∀ v∈S i,ω v=bits i v) ≤
      (1-(1/2:ℝ)^r)^(Fintype.card ι) := by
  rw [prob_no_patterns S bits hS]
  calc
    _ ≤ ∏ i : ι,(1-(1/2:ℝ)^r) := by
      apply prod_le_prod₀
      · intro i hi
        have h : (1/2:ℝ)^(S i).card≤1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      · intro i hi
        have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2)
          (by norm_num : (1/2:ℝ)≤1) (hsize i)
        linarith
    _ = _ := by simp

/-- A finite collection of events with total failure probability less than one
admits a sample avoiding every failure. -/
theorem exists_no_bad {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (bad : ι→Ω→Prop) [∀ i,DecidablePred (bad i)]
    [DecidablePred (fun ω=>∃ i,bad i ω)] (h : (∑ i,prob (bad i))<1) :
    ∃ ω : Ω,∀ i,¬bad i ω := by
  classical
  by_contra! hno
  have he : prob (fun ω=>∃ i,bad i ω)=1 := by
    rw [prob_congr _ (fun _=>True) (fun ω=>iff_true_intro (hno ω)),prob_true]
  have hb := prob_exists_le bad
  linarith

#print axioms prob_disjoint_blocks
#print axioms prob_no_patterns
#print axioms prob_no_patterns_le
#print axioms exists_no_bad
end
end DenseBinary.Fringe
