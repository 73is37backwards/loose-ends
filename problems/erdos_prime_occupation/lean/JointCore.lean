module
public import problems.erdos_prime_occupation.lean.Cutoff

@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def openCount (A:Finset ℕ) (p q:ℕ) : ℕ :=
  (A.filter (fun t=>p<t ∧ t<q)).card

theorem rankLE_openCount {A:Finset ℕ} {p q:ℕ} (hpq:p<q) (hq:q∈A) :
    rankLE A q=rankLE A p+openCount A p q+1 := by
  let L:=A.filter (·≤p)
  let R:=A.filter (fun t=>p<t ∧ t<q)
  have he : A.filter (·≤q)=insert q (L∪R) := by
    ext x
    simp only [mem_filter,mem_insert,mem_union,L,R]
    constructor
    · rintro ⟨hx,hxq⟩
      rcases lt_or_eq_of_le hxq with hlt|rfl
      · by_cases hxp:x≤p
        · exact Or.inr (Or.inl ⟨hx,hxp⟩)
        · exact Or.inr (Or.inr ⟨hx,by omega,hlt⟩)
      · exact Or.inl rfl
    · rintro (rfl|⟨hx,hxp⟩|⟨hx,_,hxq⟩)
      · exact ⟨hq,le_rfl⟩
      · exact ⟨hx,hxp.trans hpq.le⟩
      · exact ⟨hx,hxq.le⟩
  have hnot:q∉L∪R:=by
    simp only [mem_union,L,R,mem_filter]
    omega
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hL hR
    have H := (mem_filter.mp hL).2
    have J := (mem_filter.mp hR).2.1
    omega
  unfold rankLE openCount
  rw [he,card_insert_of_notMem hnot,card_union_of_disjoint hdis]

theorem rankLE_zero_of_pos (A:Finset ℕ) (h:∀ p∈A,0<p) :
    rankLE A 0=0 := by
  unfold rankLE
  rw [card_eq_zero]
  ext p
  simp only [mem_filter,notMem_empty,iff_false]
  intro hp
  exact (not_le_of_gt (h p hp.1)) hp.2

def prevValue {r:ℕ} (f:Fin r→ℕ) (i:Fin r) : ℕ :=
  if h:0 < i.val then f ⟨i.val-1,by omega⟩ else 0

def gapSize {r:ℕ} (f:Fin r→ℕ) (i:Fin r) := f i-prevValue f i

theorem prevValue_lt {r:ℕ} (f:Fin r→ℕ) (hf:StrictMono f) (hpos:∀ i,0 < f i) (i:Fin r) :
    prevValue f i<f i := by
  unfold prevValue
  split_ifs with h
  · exact hf (by change i.val-1 < i.val; omega)
  · exact hpos i

theorem tuple_ranks_iff {r:ℕ} (A:Finset ℕ) (q k:Fin r→ℕ)
    (hq:StrictMono q) (hk:StrictMono k) (hqpos:∀ i,0 < q i)
    (hkpos:∀ i,0 < k i) (hA:∀ p∈A,0<p) (hmem:∀ i,q i∈A) :
    (∀ i,rankLE A (q i)=k i) ↔
      (∀ i,openCount A (prevValue q i) (q i)=gapSize k i-1) := by
  constructor
  · intro H i
    have hd := rankLE_openCount (prevValue_lt q hq hqpos i) (hmem i)
    have hp : rankLE A (prevValue q i)=prevValue k i := by
      unfold prevValue
      split_ifs
      · exact H _
      · exact rankLE_zero_of_pos A hA
    rw [H i,hp] at hd
    unfold gapSize
    omega
  · intro H i
    have G (n:ℕ) (hn:n<r) : rankLE A (q ⟨n,hn⟩)=k ⟨n,hn⟩ := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        let j:Fin r:=⟨n,hn⟩
        have hd := rankLE_openCount (prevValue_lt q hq hqpos j) (hmem j)
        have hp : rankLE A (prevValue q j)=prevValue k j := by
          unfold prevValue
          split_ifs with hh
          · exact ih (n-1) (by have :0 < n:=hh;omega) (by omega)
          · exact rankLE_zero_of_pos A hA
        rw [hp,H j] at hd
        have hkl := prevValue_lt k hk hkpos j
        unfold gapSize at hd
        change rankLE A (q j)=k j
        omega
    exact G i.val i.isLt

def chosenRankEvent {P:Finset ℕ} {r:ℕ} (q:Fin r→P) (k:Fin r→ℕ) : Finset (PrimeBits P) :=
  univ.filter (fun ω=>∀ i,chosen ω (q i) ∧ rankLE (modelMask ω) (q i).val=k i)

def intervalLocalEvent {P:Finset ℕ} {r:ℕ} (q:Fin r→P) (k:Fin r→ℕ) (i:Fin r) : Finset (PrimeBits P) :=
  univ.filter (fun ω=>chosen ω (q i) ∧
    openCount (modelMask ω) (prevValue (fun j=>(q j).val) i) (q i).val=gapSize k i-1)

theorem modelMask_iff_chosen {P:Finset ℕ} (ω:PrimeBits P) (p:P) :
    p.val∈modelMask ω ↔ chosen ω p := by
  unfold modelMask
  constructor
  · intro h
    obtain ⟨q,hq,h⟩:=mem_image.mp h
    have E:q=p:=Subtype.ext h
    subst q
    exact (mem_filter.mp hq).2
  · intro h
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem modelMask_subset {P:Finset ℕ} (ω:PrimeBits P) : modelMask ω⊆P := by
  intro p hp
  obtain ⟨q,_,rfl⟩:=mem_image.mp hp
  exact q.property

theorem chosenRankEvent_eq_local {P:Finset ℕ} (hp:∀ p∈P,p.Prime)
    {r:ℕ} (q:Fin r→P) (k:Fin r→ℕ)
    (hq:StrictMono (fun i=>(q i).val)) (hk:StrictMono k) (hkpos:∀ i,0 < k i) :
    chosenRankEvent q k=univ.filter (fun ω=>∀ i,ω∈intervalLocalEvent q k i) := by
  ext ω
  simp only [chosenRankEvent,intervalLocalEvent,mem_filter,mem_univ,true_and]
  constructor
  · intro H i
    have Hsel : ∀ i,(q i).val∈modelMask ω := fun j=>(modelMask_iff_chosen _ _).mpr (H j).1
    have Hpos : ∀ p∈modelMask ω,0<p:=fun p h=>(hp p (modelMask_subset ω h)).pos
    have J := (tuple_ranks_iff (modelMask ω) (fun j=>(q j).val) k hq hk
      (fun j=>(hp _ (q j).property).pos) hkpos Hpos Hsel).mp (fun j=>(H j).2)
    exact ⟨(H i).1,J i⟩
  · intro H i
    have Hsel : ∀ i,(q i).val∈modelMask ω := fun j=>(modelMask_iff_chosen _ _).mpr (H j).1
    have Hpos : ∀ p∈modelMask ω,0<p:=fun p h=>(hp p (modelMask_subset ω h)).pos
    have J := (tuple_ranks_iff (modelMask ω) (fun j=>(q j).val) k hq hk
      (fun j=>(hp _ (q j).property).pos) hkpos Hpos Hsel).mpr (fun j=>(H j).2)
    exact ⟨(H i).1,J i⟩

#print axioms tuple_ranks_iff
#print axioms chosenRankEvent_eq_local
end
end PrimeOccupation

