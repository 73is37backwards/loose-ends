module

public import problems.pure_sparse_gapsets_growth.lean.Params
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

open Finset
open scoped BigOperators
namespace GapsetGrowth
namespace Param

/-- Fixed positive onset and width. -/
def Positive (p : Param) (v d : ℕ) : Prop :=
  p.Valid ∧ p.H = ∅ ∧ p.v = (v : ℤ) ∧ p.u = (v+d : ℕ) ∧ 0 < v

lemma pos_C_nonempty {p : Param} {v d : ℕ} (h : p.Positive v d) : p.C.Nonempty := by
  obtain ⟨hv, hh, _, _, _⟩ := h
  rcases hv.2.2.2.1 with hH | hC
  · simp [hh] at hH
  · exact hC

lemma pos_C_min {p : Param} {v d : ℕ} (h : p.Positive v d) :
    p.C.min' (pos_C_nonempty h) = v := by
  have hh := h.2.1
  have hv := h.2.2.1
  have hC := pos_C_nonempty h
  simp [Param.v,hh,hC] at hv
  exact_mod_cast hv

lemma pos_v_mem {p : Param} {v d : ℕ} (h : p.Positive v d) : v ∈ p.C := by
  rw [←pos_C_min h]
  exact min'_mem p.C (pos_C_nonempty h)

lemma pos_L_nonempty {p : Param} {v d : ℕ} (h : p.Positive v d) : p.L.Nonempty :=
  ⟨v,h.1.2.2.1 (pos_v_mem h)⟩

lemma pos_L_sup {p : Param} {v d : ℕ} (h : p.Positive v d) : p.L.sup id = v+d := by
  have hu := h.2.2.2.1
  simp [Param.u,pos_L_nonempty h] at hu
  exact_mod_cast hu

lemma pos_L_range {p : Param} {v d n : ℕ} (h : p.Positive v d) (hn : n ∈ p.L) :
    0 < n ∧ n ≤ v+d := by
  refine ⟨Nat.pos_of_ne_zero ?_, ?_⟩
  · intro hn0; exact h.1.1 (hn0 ▸ hn)
  · rw [←pos_L_sup h]
    exact le_sup (f:=id) hn

lemma pos_C_range {p : Param} {v d n : ℕ} (h : p.Positive v d) (hn : n ∈ p.C) :
    v ≤ n ∧ n ≤ v+d := by
  refine ⟨?_,(pos_L_range h (h.1.2.2.1 hn)).2⟩
  rw [←pos_C_min h]
  exact min'_le p.C n hn

lemma pos_hit {p : Param} {v d a b : ℕ} (h : p.Positive v d)
    (ha : 0<a) (hb : 0<b) (hab : a+b=v) : a∈p.L ∨ b∈p.L :=
  h.1.2.2.2.2 v (pos_v_mem h) a b ha hb hab

def left (v : ℕ) (i : Fin ((v-1)/2)) : ℕ := i.val+1
def right (v : ℕ) (i : Fin ((v-1)/2)) : ℕ := v-left v i

lemma left_pos (v : ℕ) (i : Fin ((v-1)/2)) : 0<left v i := by
  unfold left; omega
lemma left_lt_right (v : ℕ) (i : Fin ((v-1)/2)) : left v i < right v i := by
  simp only [right,left]
  have := i.isLt
  omega
lemma right_lt (v : ℕ) (i : Fin ((v-1)/2)) : right v i < v := by
  unfold right left; have := i.isLt; omega
lemma pair_sum (v : ℕ) (i : Fin ((v-1)/2)) : left v i + right v i=v := by
  unfold right left; have := i.isLt; omega

def lowState (p : Param) (v : ℕ) (i : Fin ((v-1)/2)) : Fin 3 :=
  if left v i ∈ p.L then if right v i ∈ p.L then 2 else 0 else 1

def upperState (p : Param) (v d : ℕ) (k : Fin d) : Fin 3 :=
  if v+k.val+1 ∈ p.C then 2 else if v+k.val+1 ∈ p.L then 1 else 0

def pairSet (v : ℕ) (i : Fin ((v-1)/2)) (s : Fin 3) : Finset ℕ :=
  if s=0 then {left v i} else if s=1 then {right v i} else {left v i,right v i}

lemma pairSet_mem_left {p : Param} {v d : ℕ} (_h : p.Positive v d) (i : Fin ((v-1)/2)) :
  left v i ∈ pairSet v i (lowState p v i) ↔ left v i∈p.L := by
  have hne := ne_of_lt (left_lt_right v i)
  by_cases hl : left v i ∈ p.L <;> by_cases hr : right v i ∈ p.L <;>
      simp [pairSet,lowState,hl,hr,hne]

lemma pairSet_mem_right {p : Param} {v d : ℕ} (h : p.Positive v d) (i : Fin ((v-1)/2)) :
  right v i ∈ pairSet v i (lowState p v i) ↔ right v i∈p.L := by
  have hne := ne_of_gt (left_lt_right v i)
  have hhit := pos_hit h (left_pos v i) (lt_trans (left_pos v i) (left_lt_right v i)) (pair_sum v i)
  by_cases hl : left v i ∈ p.L <;> by_cases hr : right v i ∈ p.L <;>
      simp [pairSet,lowState,hl,hr,hne] at *

lemma pos_midpoint {p : Param} {v d : ℕ} (h : p.Positive v d) (he : v%2=0) :
    v/2 ∈ p.L := by
  have hv := h.2.2.2.2
  exact (pos_hit h (show 0<v/2 by omega) (show 0<v/2 by omega)
    (show v/2+v/2=v by omega)).elim id id


def lowSet (v : ℕ) (s : Fin ((v-1)/2) → Fin 3) : Finset ℕ :=
  univ.biUnion (fun i => pairSet v i (s i))

def midV (v : ℕ) : Finset ℕ :=
  if v%2=0 then {v/2,v} else {v}

def upperL (v d : ℕ) (s : Fin d → Fin 3) : Finset ℕ :=
  (univ.filter (fun k : Fin d => s k ≠ 0)).map ⟨fun k => v+k.val+1, by
    intro a b hab; change v+a.val+1=v+b.val+1 at hab; apply Fin.ext; omega⟩

def upperC (v d : ℕ) (s : Fin d → Fin 3) : Finset ℕ :=
  (univ.filter (fun k : Fin d => s k = 2)).map ⟨fun k => v+k.val+1, by
    intro a b hab; change v+a.val+1=v+b.val+1 at hab; apply Fin.ext; omega⟩

def decode (v d : ℕ) (lo : Fin ((v-1)/2)→Fin 3) (up : Fin d→Fin 3) : Param :=
  ⟨lowSet v lo ∪ midV v ∪ upperL v d up,∅,insert v (upperC v d up)⟩

lemma pairSet_mem {v : ℕ} {i : Fin ((v-1)/2)} {s : Fin 3} {n : ℕ}
    (hn : n∈ pairSet v i s) : n=left v i ∨ n=right v i := by
  unfold pairSet at hn
  split at hn
  · exact Or.inl (by simpa using hn)
  split at hn
  · exact Or.inr (by simpa using hn)
  · simpa using hn

lemma pairSet_subset_range {v : ℕ} {i : Fin ((v-1)/2)} {s : Fin 3} {n : ℕ}
    (hn : n ∈ pairSet v i s) : 0<n ∧ n<v ∧ n+n≠v := by
  rcases pairSet_mem hn with rfl | rfl
  · have := left_pos v i; have := left_lt_right v i; have := right_lt v i; have := pair_sum v i; omega
  · have := left_pos v i; have := left_lt_right v i; have := right_lt v i; have := pair_sum v i; omega

lemma pair_disjoint (v : ℕ) (s : Fin ((v-1)/2)→Fin 3) :
    ((univ : Finset (Fin ((v-1)/2))) : Set (Fin ((v-1)/2))).PairwiseDisjoint (fun i => pairSet v i (s i)) := by
  intro i _ j _ hij
  change Disjoint (pairSet v i (s i)) (pairSet v j (s j))
  rw [disjoint_left]
  intro n hn hm
  have hli := left_lt_right v i; have hlj := left_lt_right v j
  have hsi := pair_sum v i; have hsj := pair_sum v j
  rcases pairSet_mem hn with hi | hi <;> rcases pairSet_mem hm with hj | hj
  · apply hij; apply Fin.ext; unfold left at *; omega
  · omega
  · omega
  · apply hij; apply Fin.ext; unfold left at *; omega

lemma lowSet_sub_range {v : ℕ} {s : Fin ((v-1)/2)→Fin 3} {n : ℕ}
    (hn : n ∈ lowSet v s) : 0<n ∧ n<v ∧ n+n≠v := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
  exact pairSet_subset_range hi

lemma upperL_sub_range {v d : ℕ} {s : Fin d→Fin 3} {n : ℕ} (hn : n∈upperL v d s) :
    v<n ∧ n≤v+d := by
  obtain ⟨i,_,hi⟩ := mem_map.mp hn
  change v+i.val+1=n at hi
  have := i.isLt
  omega

lemma upperC_sub_range {v d : ℕ} {s : Fin d→Fin 3} {n : ℕ} (hn : n∈upperC v d s) :
    v<n ∧ n≤v+d := by
  obtain ⟨i,_,hi⟩ := mem_map.mp hn
  change v+i.val+1=n at hi
  have := i.isLt
  omega

lemma pos_upperL_mem_iff {p : Param} {v d : ℕ} (h : p.Positive v d)
    (k : Fin d) : v+k.val+1 ∈ upperL v d (upperState p v d) ↔ v+k.val+1 ∈ p.L := by
  simp only [upperL,mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,hje⟩
    change v+j.val+1=v+k.val+1 at hje
    have hjk : j=k := Fin.ext (by omega)
    subst j
    by_cases hC : v+k.val+1∈p.C
    · exact h.1.2.2.1 hC
    · simpa [upperState,hC] using hj
  · intro hk
    refine ⟨k,?_,rfl⟩
    by_cases hc : v+k.val+1∈p.C <;> simp [upperState,hc,hk]

lemma pos_upperC_mem_iff {p : Param} {v d : ℕ}
    (k : Fin d) : v+k.val+1 ∈ upperC v d (upperState p v d) ↔ v+k.val+1 ∈ p.C := by
  simp only [upperC,mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,hje⟩
    change v+j.val+1=v+k.val+1 at hje
    have hjk : j=k := Fin.ext (by omega)
    subst j
    by_cases hc : v+k.val+1 ∈ p.C
    · exact hc
    · by_cases hl : v+k.val+1∈p.L <;> simp [upperState,hc,hl] at hj
  · intro hk
    refine ⟨k,?_,rfl⟩
    simp [upperState,hk]

lemma decode_encode {p : Param} {v d : ℕ} (h : p.Positive v d) :
    decode v d (lowState p v) (upperState p v d) = p := by
  have hv := h.2.2.2.2
  have hC := pos_v_mem h
  have hL := h.1.2.2.1 hC
  have hLset : lowSet v (lowState p v) ∪ midV v ∪ upperL v d (upperState p v d)=p.L := by
    ext n
    constructor
    · intro hn
      rcases mem_union.mp hn with hn | hn
      · rcases mem_union.mp hn with hn | hn
        · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
          rcases pairSet_mem hi with rfl | rfl
          · exact (pairSet_mem_left h i).mp hi
          · exact (pairSet_mem_right h i).mp hi
        · unfold midV at hn
          split at hn
          · rename_i he
            simp only [mem_insert, mem_singleton] at hn
            rcases hn with rfl|rfl
            · exact pos_midpoint h he
            · exact hL
          · have hn' : n=v := by simpa using hn
            simpa [hn'] using hL
      · obtain ⟨j,_,hj⟩ := mem_map.mp hn
        change v+j.val+1=n at hj
        subst n
        exact (pos_upperL_mem_iff h j).mp hn
    · intro hn
      have hh := pos_L_range h hn
      by_cases hn' : n>v
      · let k : Fin d := ⟨n-v-1, by omega⟩
        have hkn : v+k.val+1=n := by dsimp [k];omega
        apply mem_union.mpr; right
        rw [←hkn] at hn ⊢
        exact (pos_upperL_mem_iff h k).mpr hn
      · apply mem_union.mpr; left
        by_cases hnv : n=v
        · apply mem_union.mpr; right; subst n; unfold midV; split <;> simp
        · by_cases hm : n+n=v
          · apply mem_union.mpr; right
            have he : v%2=0 := by omega
            have hm' : n=v/2 := by omega
            rw [hm']; simp [midV,he]
          · apply mem_union.mpr; left
            have hmin : 0 < min n (v-n) := by omega
            have hmin_lt : min n (v-n) - 1 < (v-1)/2 := by omega
            let i : Fin ((v-1)/2) := ⟨min n (v-n)-1,hmin_lt⟩
            apply mem_biUnion.mpr
            refine ⟨i,mem_univ i,?_⟩
            by_cases hleft : n < v-n
            · have hni : left v i=n := by dsimp [left,i]; rw [min_eq_left (by omega)]; omega
              rw [←hni] at hn ⊢
              exact (pairSet_mem_left h i).mpr hn
            · have hni : right v i=n := by dsimp [right,left,i]; rw [min_eq_right (by omega)]; omega
              rw [←hni] at hn ⊢
              exact (pairSet_mem_right h i).mpr hn
  have hCset : insert v (upperC v d (upperState p v d))=p.C := by
    ext n
    constructor
    · intro hn
      rcases mem_insert.mp hn with rfl | hn
      · exact hC
      · obtain ⟨j,_,hj⟩ := mem_map.mp hn
        change v+j.val+1=n at hj
        subst n
        exact (pos_upperC_mem_iff j).mp hn
    · intro hn
      have hh := pos_C_range h hn
      by_cases hnv : n=v
      · subst n; exact mem_insert_self _ _
      · let k : Fin d := ⟨n-v-1,by omega⟩
        have hkn : v+k.val+1=n := by dsimp [k];omega
        apply mem_insert_of_mem
        rw [←hkn] at hn ⊢
        exact (pos_upperC_mem_iff k).mpr hn
  cases p
  simp only [decode] at *
  congr 1
  exact h.2.1.symm

theorem states_injective {p q : Param} {v d : ℕ}
    (hp : p.Positive v d) (hq : q.Positive v d)
    (hl : lowState p v=lowState q v) (hu : upperState p v d=upperState q v d) : p=q := by
  rw [←decode_encode hp,←decode_encode hq,hl,hu]


def lowCost (s : Fin 3) : ℕ := if s=2 then 2 else 1
def upperCost (s : Fin 3) : ℕ := s.val
def midpoint (v : ℕ) : ℕ := if v%2=0 then 1 else 0

def pairWeight (x : ℝ) (s : Fin 3) : ℝ := x^lowCost s
def upperWeight (x : ℝ) (s : Fin 3) : ℝ := x^upperCost s

lemma card_pairSet {v : ℕ} (i : Fin ((v-1)/2)) (s : Fin 3) :
    (pairSet v i s).card=lowCost s := by
  have hh := ne_of_lt (left_lt_right v i)
  by_cases hs : s=0
  · subst s; simp [pairSet,lowCost]
  · by_cases ht : s=1
    · subst s; simp [pairSet,lowCost]
    · have h2 : s=2 := by
        apply Fin.ext
        have h0 : s.val≠0 := by intro h; exact hs (Fin.ext h)
        have h1 : s.val≠1 := by intro h; exact ht (Fin.ext h)
        have := s.isLt
        omega
      subst s; simp [pairSet,lowCost,hh]

lemma card_lowSet (v : ℕ) (s : Fin ((v-1)/2)→Fin 3) :
    (lowSet v s).card = ∑ i,lowCost (s i) := by
  unfold lowSet
  rw [card_biUnion (pair_disjoint v s)]
  apply sum_congr rfl
  intro i _
  exact card_pairSet i (s i)

lemma card_midV {v : ℕ} (hv:0<v) : (midV v).card=1+midpoint v := by
  by_cases h : v%2=0
  · have hh : v/2≠v := by omega
    simp [midV,midpoint,h,hh]
  · simp [midV,midpoint,h]

lemma lowSet_midV_disjoint (v : ℕ) (s : Fin ((v-1)/2)→Fin 3) :
  Disjoint (lowSet v s) (midV v) := by
  rw [disjoint_left]
  intro n hn hm
  obtain ⟨_,hlt,hneq⟩:=lowSet_sub_range hn
  unfold midV at hm
  split at hm
  · rename_i hev
    simp only [mem_insert, mem_singleton] at hm
    omega
  · simp at hm
    omega

lemma left_upper_disjoint (v d : ℕ) (lo : Fin ((v-1)/2)→Fin 3) (up : Fin d→Fin 3) :
    Disjoint (lowSet v lo ∪ midV v) (upperL v d up) := by
  rw [disjoint_left]
  intro n hn hu
  obtain ⟨hgt,_⟩ := upperL_sub_range hu
  rcases mem_union.mp hn with hn|hn
  · have := (lowSet_sub_range hn).2.1; omega
  · unfold midV at hn
    split at hn
    · simp only [mem_insert,mem_singleton] at hn; omega
    · simp at hn; omega

lemma card_upperL (v d : ℕ) (s : Fin d→Fin 3) :
    (upperL v d s).card=∑ k,if s k≠0 then 1 else 0 := by
  unfold upperL
  rw [card_map,card_filter]

lemma card_upperC (v d : ℕ) (s : Fin d→Fin 3) :
    (upperC v d s).card=∑ k,if s k=2 then 1 else 0 := by
  unfold upperC
  rw [card_map,card_filter]

lemma upper_cost (s : Fin 3) :
    (if s≠0 then 1 else 0) + (if s=2 then 1 else 0) = upperCost s := by
  fin_cases s <;> decide

lemma weight_exponents {p : Param} {v d : ℕ} (h : p.Positive v d) :
    p.weight = 1+midpoint v+d+(∑ i,lowCost (lowState p v i))+(∑ k,upperCost (upperState p v d k)) := by
  have hL : p.L.card=(∑ i, lowCost (lowState p v i))+(1+midpoint v)+(upperL v d (upperState p v d)).card := by
    conv_lhs => rw [←decode_encode h]
    simp only [decode]
    rw [card_union_of_disjoint (left_upper_disjoint _ _ _ _),
      card_union_of_disjoint (lowSet_midV_disjoint _ _),card_lowSet,card_midV h.2.2.2.2]
  have hC : p.C.card=1+(upperC v d (upperState p v d)).card := by
    conv_lhs => rw [←decode_encode h]
    simp only [decode]
    rw [card_insert_of_notMem]
    · omega
    · intro hc
      have := (upperC_sub_range hc).1; omega
  rw [Param.weight,Param.a,h.2.1,card_empty,hL,hC,h.2.2.1,h.2.2.2.1]
  have hdiff : ((↑(v+d:ℕ):ℤ)-(v:ℤ)).toNat=d := by omega
  rw [hdiff]
  have hu : (upperL v d (upperState p v d)).card+(upperC v d (upperState p v d)).card
    = ∑ k,upperCost (upperState p v d k) := by
    rw [card_upperL,card_upperC,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    exact upper_cost _
  omega

theorem weight_factorization {p : Param} {v d : ℕ} (h : p.Positive v d) (x : ℝ) :
   x^p.weight = x^(1+midpoint v+d) * (∏ i,pairWeight x (lowState p v i)) *
     (∏ k,upperWeight x (upperState p v d k)) := by
  rw [weight_exponents h]
  simp only [pairWeight,upperWeight,prod_pow_eq_pow_sum,pow_add]

def blockIndex (v n : ℕ) (hn:0<n) (hlt:n<v) (hmid:n+n≠v) : Fin ((v-1)/2) :=
  ⟨min n (v-n)-1,by omega⟩

lemma low_omission {p : Param} {v d n : ℕ} (h:p.Positive v d)
    (hn:0<n) (hlt:n<v) (hmid:n+n≠v) :
    n∉p.L ↔ lowState p v (blockIndex v n hn hlt hmid) =
      (if n < v-n then 1 else 0) := by
  let i := blockIndex v n hn hlt hmid
  change n∉p.L ↔ lowState p v i=(if n<v-n then 1 else 0)
  by_cases hcmp : n<v-n
  · have he : left v i=n := by dsimp [i,blockIndex,left]; rw [min_eq_left (by omega)]; omega
    rw [ite_eq_left hcmp,←he]
    by_cases hl : left v i ∈ p.L <;> by_cases hr : right v i ∈ p.L <;> simp [lowState,hl,hr]
  · have he : right v i=n := by dsimp [i,blockIndex,left,right]; rw [min_eq_right (by omega)]; omega
    rw [ite_eq_right hcmp,←he]
    have hhit := pos_hit h (left_pos v i) (lt_trans (left_pos v i) (left_lt_right v i)) (pair_sum v i)
    by_cases hl : left v i ∈ p.L <;> by_cases hr : right v i ∈ p.L <;> simp [lowState,hl,hr] at *



#print axioms states_injective
#print axioms weight_factorization
#print axioms low_omission

end Param
end GapsetGrowth
