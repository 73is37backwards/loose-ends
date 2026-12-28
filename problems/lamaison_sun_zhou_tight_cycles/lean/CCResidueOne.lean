module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRankTape
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCComplementRank
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRotation
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCAdjacentRank
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset

/-- The order from LSZ (5.10), expressed directly as its rank permutation.
The direct calculation below does not require the even-k restriction of the
context in which the source uses that order. -/
def ccResidueRank (k i : ℕ) : ℕ :=
  if i=0 then 1 else if i<k then 2*k+1-2*i else
  if i=k then 2*k else if i=k+1 then 2 else
  if i<2*k then 4*k+2-2*i else 2*k+1

set_option maxHeartbeats 1000000 in
theorem ccResidueRank_order (k : ℕ) (hk : 3≤k) : RankOrder (2*k+1) (ccResidueRank k) := by
  constructor
  · intro i
    have hi := i.isLt
    unfold ccResidueRank
    split_ifs <;> omega
  · intro i j h
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    change ccResidueRank k i.val = ccResidueRank k j.val at h
    unfold ccResidueRank at h
    split_ifs at h <;> omega

private theorem ccResidue_mod (k x : ℕ) (hx : x<2*(2*k+1)) :
    x%(2*k+1)=if x<2*k+1 then x else x-(2*k+1) := by
  by_cases h : x<2*k+1
  · rw [ite_eq_left h,Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h,Nat.mod_eq_sub_mod (by omega : 2*k+1≤x),Nat.mod_eq_of_lt (by omega)]

-- Exact values at the three exceptional positions of LSZ (5.10).
def ccResiduePairActual (k i : ℕ) : ℕ×ℕ :=
  rankPair k (ccResidueRank k) (⟨i%(2*k+1),Nat.mod_lt _ (by omega)⟩ : Fin (2*k+1))

theorem ccResiduePairActual_eq (k i : ℕ) (hi : i<2*k+1) :
    ccResiduePairActual k i=rankPair k (ccResidueRank k) (⟨i,hi⟩ : Fin (2*k+1)) := by
  unfold ccResiduePairActual
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hi)

set_option maxHeartbeats 1000000 in
theorem ccResidue_special (k : ℕ) (hk : 3≤k) :
    ccResiduePairActual k 0=(1,k) ∧ ccResiduePairActual k 1=(k-1,1) ∧
      ccResiduePairActual k (2*k)=(k,2) := by
  have rankForm (i : ℕ) (hi : i<2*k+1) : ccResiduePairActual k i =
      (((range k).filter (fun b=>ccResidueRank k ((i+b)%(2*k+1))<ccResidueRank k i)).card+1,
       ((range k).filter (fun b=>ccResidueRank k ((i+1+b)%(2*k+1))<ccResidueRank k ((i+k)%(2*k+1)))).card+1) := by
    rw [ccResiduePairActual_eq k i hi,rankPair_eq_rankAt hk (by omega : k+2≤2*k+1)]
    unfold rankAt
    simp only [Nat.add_zero,Nat.mod_eq_of_lt hi,Nat.mod_add_mod]
    rw [show i+1+(k-1)=i+k by omega]
  have L0 : (range k).filter (fun b=>ccResidueRank k ((0+b)%(2*k+1))<ccResidueRank k 0) = ∅ := by
    ext b
    simp only [mem_filter,mem_range,Nat.zero_add,notMem_empty,iff_false]
    rintro ⟨hb,hp⟩
    rw [Nat.mod_eq_of_lt (by omega : b<2*k+1)] at hp
    have H := (ccResidueRank_order k hk).1 (⟨b,by omega⟩ : Fin (2*k+1))
    change 1≤ccResidueRank k b ∧ _ at H
    have H0 : ccResidueRank k 0=1 := by simp [ccResidueRank]
    omega
  have R0 : (range k).filter (fun b=>ccResidueRank k ((0+1+b)%(2*k+1))<ccResidueRank k ((0+k)%(2*k+1))) = range (k-1) := by
    ext b
    simp only [mem_filter,mem_range,Nat.zero_add]
    by_cases hb : b<k
    · simp only [hb,true_and]
      rw [Nat.mod_eq_of_lt (by omega : 1+b<2*k+1),Nat.mod_eq_of_lt (by omega : k<2*k+1)]
      unfold ccResidueRank
      split_ifs <;> first | contradiction | omega
    · simp only [hb,false_and]
      constructor <;> intro H <;> first | contradiction | omega
  have L1 : (range k).filter (fun b=>ccResidueRank k ((1+b)%(2*k+1))<ccResidueRank k 1) = Ico 1 (k-1) := by
    ext b
    simp only [mem_filter,mem_range,mem_Ico]
    by_cases hb : b<k
    · simp only [hb,true_and]
      rw [Nat.mod_eq_of_lt (by omega : 1+b<2*k+1)]
      unfold ccResidueRank
      split_ifs <;> first | contradiction | omega
    · simp only [hb,false_and]
      constructor <;> intro H <;> first | contradiction | omega
  have R1 : (range k).filter (fun b=>ccResidueRank k ((1+1+b)%(2*k+1))<ccResidueRank k ((1+k)%(2*k+1))) = ∅ := by
    ext b
    simp only [mem_filter,mem_range,notMem_empty,iff_false]
    rintro ⟨hb,hp⟩
    rw [Nat.mod_eq_of_lt (by omega : 1+1+b<2*k+1),Nat.mod_eq_of_lt (by omega : 1+k<2*k+1)] at hp
    unfold ccResidueRank at hp
    split_ifs at hp <;> omega
  have L2 : (range k).filter (fun b=>ccResidueRank k ((2*k+b)%(2*k+1))<ccResidueRank k (2*k)) = Ico 1 k := by
    ext b
    simp only [mem_filter,mem_range,mem_Ico]
    by_cases hb : b<k
    · simp only [hb,true_and]
      rw [ccResidue_mod k (2*k+b) (by omega)]
      unfold ccResidueRank
      split_ifs <;> first | omega | (constructor <;> intro H <;> first | omega | (simp_all; omega))
    · simp only [hb,false_and]
      constructor <;> intro H <;> first | contradiction | simp_all
  have R2 : (range k).filter (fun b=>ccResidueRank k ((2*k+1+b)%(2*k+1))<ccResidueRank k ((2*k+k)%(2*k+1))) = {0} := by
    ext b
    simp only [mem_filter,mem_range,mem_singleton]
    by_cases hb : b<k
    · simp only [hb,true_and]
      rw [ccResidue_mod k (2*k+1+b) (by omega),ccResidue_mod k (2*k+k) (by omega)]
      rw [ite_eq_right (by omega : ¬2*k+1+b<2*k+1),ite_eq_right (by omega : ¬2*k+k<2*k+1)]
      rw [show 2*k+1+b-(2*k+1)=b by omega,show 2*k+k-(2*k+1)=k-1 by omega]
      unfold ccResidueRank
      split_ifs <;> omega
    · simp only [hb,false_and]
      constructor <;> intro H <;> first | contradiction | omega
  refine ⟨?_,?_,?_⟩
  · rw [rankForm 0 (by omega),L0,R0]
    simp; omega
  · rw [rankForm 1 (by omega),L1,R1]
    simp [Nat.card_Ico]; omega
  · rw [rankForm (2*k) (by omega),L2,R2]
    simp [Nat.card_Ico]; omega

set_option maxHeartbeats 1000000 in
theorem ccResidue_middle_adjacent (k i : ℕ) (hk : 3 ≤ k) (hlo : 2 ≤ i) (hhi : i < 2 * k) :
    (ccResiduePairActual k i).1=(ccResiduePairActual k i).2 := by
  rw [ccResiduePairActual_eq k i (by omega)]
  apply rankPair_adjacent_numeric hk (by omega) (ccResidueRank_order k hk)
  change ccResidueRank k i+1=ccResidueRank k ((i+k)%(2*k+1)) ∨
    ccResidueRank k ((i+k)%(2*k+1))+1=ccResidueRank k i
  rw [ccResidue_mod k (i+k) (by omega)]
  unfold ccResidueRank
  split_ifs <;> omega

def ccResidueTape (k : ℕ) : List (ℕ×ℕ) := (List.range (2*k+1)).map (ccResiduePairActual k)

def ccResidueMiddle (k : ℕ) : List ℕ :=
  (List.range' 2 (2*k-2)).map (fun i=>(ccResiduePairActual k i).1)

theorem ccResidueTape_realized (k : ℕ) (hk : 3≤k) :
    WordRealized (2*k+1) k (ccResidueTape k) := by
  refine ⟨ccResidueRank k,ccResidueRank_order k hk,?_⟩
  apply List.ext_getElem
  · simp [tape_length,ccResidueTape]
  · intro j hj hj'
    have hj0 : j<2*k+1 := by simpa [tape_length] using hj
    let i : Fin (2*k+1) := ⟨j,hj0⟩
    have H := tape_get (2*k+1) k (ccResidueRank k) i
    change (tape (2*k+1) k (ccResidueRank k))[j] = rankPair k (ccResidueRank k) i at H
    rw [H]
    simp [ccResidueTape,ccResiduePairActual_eq k j hj0,i]

theorem ccResidueTape_decomp (k : ℕ) (hk : 3≤k) :
    ccResidueTape k = [(1,k),(k-1,1)] ++ (ccResidueMiddle k).map diagPair ++ [(k,2)] := by
  unfold ccResidueTape ccResidueMiddle
  have hRange : List.range (2*k+1) = [0,1] ++ List.range' 2 (2*k-2) ++ [2*k] := by
    rw [List.range_eq_range']
    have h₁ := List.range'_append_1 (s:=0) (m:=2) (n:=2*k-2)
    have h₂ := List.range'_append_1 (s:=0) (m:=2*k) (n:=1)
    simp only [zero_add] at h₁ h₂
    rw [show 2+(2*k-2)=2*k by omega] at h₁
    rw [←h₂,←h₁]
    rfl
  rw [hRange,List.map_append,List.map_append,List.map_map]
  have hmid : (List.range' 2 (2*k-2)).map (ccResiduePairActual k) =
      (List.range' 2 (2*k-2)).map (diagPair ∘ fun i=>(ccResiduePairActual k i).1) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range'] at hi
    obtain ⟨j,hj,rfl⟩ := hi
    have H := ccResidue_middle_adjacent k (2+1*j) hk (by omega) (by omega)
    exact Prod.ext rfl H.symm
  rw [hmid]
  obtain ⟨h0,h1,h2⟩ := ccResidue_special k hk
  simp [h0,h1,h2]


end LSZTightCycles.GeneralCycle
