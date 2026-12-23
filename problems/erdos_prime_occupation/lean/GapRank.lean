module

public import problems.erdos_prime_occupation.lean.JointCore
public import problems.erdos_prime_occupation.lean.Convolution
public import problems.erdos_prime_occupation.lean.OrderedTuples

@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy ErdosPrimeTargets
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def extTuple {r:ℕ} (d:Fin r→ℕ) (j:ℕ) : ℕ :=
  if h:j<r then d ⟨j,h⟩ else 0

def prefixTuple {r:ℕ} (d:Fin r→ℕ) (i:Fin r) : ℕ :=
  ∑ j∈range (i.val+1),extTuple d j

theorem extTuple_val {r:ℕ} (d:Fin r→ℕ) (i:Fin r) :
    extTuple d i.val=d i := by simp [extTuple,i.isLt]

theorem prefixTuple_step {r:ℕ} (d:Fin r→ℕ) (i:Fin r) :
    prefixTuple d i=(∑ j∈range i.val,extTuple d j)+d i := by
  unfold prefixTuple
  rw [sum_range_succ,extTuple_val]

theorem prefix_gapSize {r:ℕ} (d:Fin r→ℕ) (i:Fin r) :
    gapSize (prefixTuple d) i=d i := by
  rw [gapSize,prefixTuple_step]
  unfold prevValue
  split_ifs with h
  · have he:i.val-1+1=i.val := by omega
    unfold prefixTuple
    change (∑j∈range i.val,extTuple d j)+d i-(∑j∈range (i.val-1+1),extTuple d j)=d i
    rw [he]
    omega
  · have he:i.val=0 := by omega
    simp [he]

theorem prefixTuple_mono {r:ℕ} (d:Fin r→ℕ) (hd:∀i,0<d i) :
    StrictMono (prefixTuple d) := by
  intro i j hij
  have H : range (i.val+1) ⊆ range j.val := range_mono (by omega)
  have H' := sum_le_sum_of_subset_of_nonneg H (fun x _ _=>Nat.zero_le (extTuple d x))
  rw [prefixTuple_step d j]
  exact Nat.lt_of_le_of_lt H' (Nat.lt_add_of_pos_right (hd j))

theorem prefixTuple_pos {r:ℕ} (d:Fin r→ℕ) (hd:∀i,0<d i) (i:Fin r) :
    0<prefixTuple d i := by
  rw [prefixTuple_step]
  exact Nat.lt_of_lt_of_le (hd i) (Nat.le_add_left _ _)

theorem sum_extTuple {r:ℕ} (d:Fin r→ℕ) :
    (∑j∈range r,extTuple d j)=∑j,d j := by
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp [extTuple,j.isLt]

theorem prefixTuple_le_sum {r:ℕ} (d:Fin r→ℕ) (i:Fin r) :
    prefixTuple d i≤∑ j,d j := by
  unfold prefixTuple
  rw [←sum_extTuple]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun x _ _=>Nat.zero_le _)

theorem gap_prefixTuple {r:ℕ} (k:Fin r→ℕ) (hk:StrictMono k) (hpos:∀ i,0<k i) :
    prefixTuple (gapSize k) = k := by
  funext i
  have H(n:ℕ) (hn:n<r) : prefixTuple (gapSize k) ⟨n,hn⟩=k ⟨n,hn⟩ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let i:Fin r:=⟨n,hn⟩
      change prefixTuple (gapSize k) i=k i
      have hh := prefix_gapSize (gapSize k) i
      have hprev : prevValue (prefixTuple (gapSize k)) i=prevValue k i := by
        unfold prevValue
        split_ifs with h
        · exact ih (n-1) (by change 0<n at h;omega) (by omega)
        · rfl
      change prefixTuple (gapSize k) i-prevValue (prefixTuple (gapSize k)) i=k i-prevValue k i at hh
      rw [hprev] at hh
      have hp := prefixTuple_mono (gapSize k) (fun j=>Nat.sub_pos_of_lt (prevValue_lt k hk hpos j))
      have hp' := prefixTuple_pos (gapSize k) (fun j=>Nat.sub_pos_of_lt (prevValue_lt k hk hpos j))
      have hpp := prevValue_lt (prefixTuple (gapSize k)) hp hp' i
      rw [hprev] at hpp
      have hlt:=prevValue_lt k hk hpos i
      omega
  exact H i.val i.isLt

theorem gapTuple_sum_le {r N:ℕ} (k:Fin r→ℕ)
    (hk:StrictMono k) (hpos:∀ i,0<k i) (hle:∀ i,k i≤N) :
    (∑ i,gapSize k i)≤N := by
  by_cases hr:r=0
  · subst r; simp
  · let i:Fin r:=⟨r-1,by omega⟩
    have H:=congrFun (gap_prefixTuple k hk hpos) i
    unfold prefixTuple at H
    have he:i.val+1=r := by dsimp [i];omega
    rw [he,sum_extTuple] at H
    rw [H]
    exact hle i

theorem prefixTuple_mem_ordered {r N:ℕ} (d:Fin r→ℕ) (hd:d∈gapTuples r N) :
    prefixTuple d∈orderedTuples (Icc 1 N) r := by
  obtain ⟨hpos,hsum⟩:=mem_gapTuples.mp hd
  refine mem_orderedTuples.mpr ⟨fun i=>mem_Icc.mpr ⟨prefixTuple_pos d hpos i,
    (prefixTuple_le_sum d i).trans hsum⟩,prefixTuple_mono d hpos⟩

theorem gapSize_mem_gapTuples {r N:ℕ} (k:Fin r→ℕ)
    (hk:k∈orderedTuples (Icc 1 N) r) :
    gapSize k∈gapTuples r N := by
  obtain ⟨hA,hm⟩:=mem_orderedTuples.mp hk
  have hpos:∀i,0<k i:=fun i=>(mem_Icc.mp (hA i)).1
  exact mem_gapTuples.mpr ⟨fun i=>Nat.sub_pos_of_lt (prevValue_lt k hm hpos i),
    gapTuple_sum_le k hm hpos (fun i=>(mem_Icc.mp (hA i)).2)⟩

theorem sum_orderedTuples_gaps {r N:ℕ} (f:(Fin r→ℕ)→ℝ) :
    (∑ k∈orderedTuples (Icc 1 N) r,f k)=
      ∑ d∈gapTuples r N,f (prefixTuple d) := by
  symm
  apply sum_bij (fun d _=>prefixTuple d)
  · exact fun d hd=>prefixTuple_mem_ordered d hd
  · intro d hd e he h
    funext i
    rw [←prefix_gapSize d i,←prefix_gapSize e i,h]
  · intro k hk
    have h:=mem_orderedTuples.mp hk
    exact ⟨gapSize k,gapSize_mem_gapTuples k hk,gap_prefixTuple k h.2 (fun i=>(mem_Icc.mp (h.1 i)).1)⟩
  · intros; rfl

#print axioms sum_orderedTuples_gaps
end
end PrimeOccupation

