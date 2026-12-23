module
public import problems.erdos_prime_occupation.lean.JointCore
public import problems.erdos_hall_separable_density.lean.RestrictedBlocks

@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def intervalSupport {P:Finset ℕ} (a b:ℕ) : Finset P :=
  univ.filter (fun p:P=>a<p.val ∧ p.val≤b)

theorem modelMask_mem_iff {P:Finset ℕ} (ω:PrimeBits P) {p:ℕ} (hp:p∈P) :
    p∈modelMask ω ↔ chosen ω ⟨p,hp⟩ := modelMask_iff_chosen ω ⟨p,hp⟩

theorem openCount_depends {P:Finset ℕ} (a b:ℕ) (x y:PrimeBits P)
    (h:∀ p:P,a<p.val→p.val<b→x p=y p) :
    openCount (modelMask x) a b=openCount (modelMask y) a b := by
  unfold openCount
  congr 1
  ext p
  simp only [mem_filter]
  constructor <;> rintro ⟨hp,ha,hb⟩
  · have hP:=modelMask_subset x hp
    have H := (modelMask_mem_iff x hP).mp hp
    exact ⟨(modelMask_mem_iff y hP).mpr (by simpa only [chosen,←h ⟨p,hP⟩ ha hb] using H),ha,hb⟩
  · have hP:=modelMask_subset y hp
    have H := (modelMask_mem_iff y hP).mp hp
    exact ⟨(modelMask_mem_iff x hP).mpr (by simpa only [chosen,h ⟨p,hP⟩ ha hb] using H),ha,hb⟩

theorem localEvent_depends {P:Finset ℕ} {r:ℕ} (q:Fin r→P) (k:Fin r→ℕ)
    (hq:StrictMono (fun i=>(q i).val)) (hpos:∀ i,0 < (q i).val) (i:Fin r)
    (x y:PrimeBits P)
    (h:∀ p∈intervalSupport (prevValue (fun j=>(q j).val) i) (q i).val,x p=y p) :
    (x∈intervalLocalEvent q k i ↔ y∈intervalLocalEvent q k i) := by
  have H := prevValue_lt (fun j=>(q j).val) hq hpos i
  have hq' := h (q i) (mem_filter.mpr ⟨mem_univ _,H,le_rfl⟩)
  have hc := openCount_depends (prevValue (fun j=>(q j).val) i) (q i).val x y
    (fun p ha hb=>h p (mem_filter.mpr ⟨mem_univ _,ha,hb.le⟩))
  have E (w:PrimeBits P) : w∈intervalLocalEvent q k i ↔ chosen w (q i) ∧
      openCount (modelMask w) (prevValue (fun j=>(q j).val) i) (q i).val=gapSize k i-1 := by
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [E x,E y,hc]
  simp only [chosen,hq']

theorem le_prevValue_of_lt {r:ℕ} (f:Fin r→ℕ) (hf:Monotone f) {i j:Fin r} (hij:i<j) :
    f i≤prevValue f j := by
  unfold prevValue
  have hj:0 < j.val := by have H : i.val<j.val := hij; omega
  rw [dite_eq_left hj]
  apply hf
  change i.val≤j.val-1
  have H : i.val<j.val := hij
  omega

theorem intervalSupport_pairwise {P:Finset ℕ} {r:ℕ} (q:Fin r→P)
    (hq:StrictMono (fun i=>(q i).val)) :
    Pairwise (fun i j=>Disjoint
      (intervalSupport (P:=P) (prevValue (fun t=>(q t).val) i) (q i).val)
      (intervalSupport (P:=P) (prevValue (fun t=>(q t).val) j) (q j).val)) := by
  have J {i j:Fin r} (h:i<j) : Disjoint
      (intervalSupport (P:=P) (prevValue (fun t=>(q t).val) i) (q i).val)
      (intervalSupport (P:=P) (prevValue (fun t=>(q t).val) j) (q j).val) := by
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have H := le_prevValue_of_lt (fun t=>(q t).val) hq.monotone h
    have hi := (mem_filter.mp hpi).2.2
    have hj := (mem_filter.mp hpj).2.1
    omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact J h
  · exact (J h).symm

theorem prob_inter_family {ι τ:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
    (X:ι→Type*) [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]
    (S:τ→Finset ι) (E:τ→Finset (∀ i,X i))
    (hS:Pairwise (fun i j=>Disjoint (S i) (S j)))
    (hE:∀ t x y,(∀ i∈S t,x i=y i)→(x∈E t ↔ y∈E t))
    (T:Finset τ) :
    eventProb (univ.filter (fun ω=>∀ t∈T,ω∈E t))=∏ t∈T,eventProb (E t) := by
  induction T using Finset.induction_on with
  | empty => simpa only [notMem_empty,false_implies,implies_true,filter_true,prod_empty] using (eventProb_univ (A:=∀i,X i))
  | insert t T ht ih =>
    have he : univ.filter (fun ω=>∀ u∈insert t T,ω∈E u)=
      E t ∩ univ.filter (fun ω=>∀ u∈T,ω∈E u) := by ext ω; simp
    rw [he,prod_insert ht,← ih]
    apply cylinder_independent X (S t) _ _ (hE t)
    intro x y heq
    simp only [mem_filter,mem_univ,true_and]
    apply forall₂_congr
    intro u hu
    apply hE u
    intro i hi
    exact heq i (fun hit=>Finset.disjoint_left.mp (hS (show t≠u from fun h=>ht (h.symm ▸ hu))) hit hi)

theorem chosenRankEvent_product_local {P:Finset ℕ} (hp:∀ p∈P,p.Prime)
    {r:ℕ} (q:Fin r→P) (k:Fin r→ℕ)
    (hq:StrictMono (fun i=>(q i).val)) (hk:StrictMono k) (hkpos:∀ i,0 < k i) :
    eventProb (chosenRankEvent q k)=∏ i, eventProb (intervalLocalEvent q k i) := by
  let : ∀ i:P,Nonempty (Fin i.val) := fun i=>⟨⟨0,(hp _ i.property).pos⟩⟩
  rw [chosenRankEvent_eq_local hp q k hq hk hkpos]
  have H := prob_inter_family (fun i:P=>Fin i.val)
    (fun i:Fin r=>intervalSupport (prevValue (fun j=>(q j).val) i) (q i).val)
    (intervalLocalEvent q k) (intervalSupport_pairwise q hq)
    (localEvent_depends q k hq (fun j=>(hp _ (q j).property).pos)) univ
  simpa only [mem_univ,true_implies] using H

def openCountEvent (P:Finset ℕ) (a b m:ℕ) : Finset (PrimeBits P) :=
  univ.filter (fun ω=>openCount (modelMask ω) a b=m)

def chosenEvent {P:Finset ℕ} (q:P) : Finset (PrimeBits P) :=
  univ.filter (fun ω=>chosen ω q)

theorem chosenEvent_prob {P:Finset ℕ} (hp:∀ p∈P,p.Prime) (q:P) :
    eventProb (chosenEvent q)=1/(q.val:ℝ) := by
  have he : chosenEvent q=box (fun i:P=>Fin i.val) (fun i=>if i=q then localYes i.val else univ) := by
    ext ω
    simp only [chosenEvent,mem_filter,mem_univ,true_and,box]
    constructor
    · intro H i
      by_cases hi:i=q
      · subst i; simpa [localYes,chosen] using H
      · simp [hi]
    · intro H
      specialize H q
      simpa [localYes,chosen] using H
  rw [he,box_probability]
  rw [Finset.prod_eq_single q]
  · simp [localYes_mass (hp _ q.property).pos]
  · intro i _ hi
    have : Nonempty (Fin i.val) := ⟨⟨0,(hp _ i.property).pos⟩⟩
    simp [hi,eventProb_univ]
  · simp

theorem intervalLocalEvent_prob {P:Finset ℕ} (hp:∀ p∈P,p.Prime)
    {r:ℕ} (q:Fin r→P) (k:Fin r→ℕ) (i:Fin r) :
    eventProb (intervalLocalEvent q k i)=(1/(q i).val:ℝ)*
      eventProb (openCountEvent P (prevValue (fun j=>(q j).val) i) (q i).val (gapSize k i-1)) := by
  let : ∀ i:P,Nonempty (Fin i.val) := fun j=>⟨⟨0,(hp _ j.property).pos⟩⟩
  have he : intervalLocalEvent q k i=chosenEvent (q i)∩
      openCountEvent P (prevValue (fun j=>(q j).val) i) (q i).val (gapSize k i-1) := by
    ext ω; simp [intervalLocalEvent,chosenEvent,openCountEvent]
  rw [he,←chosenEvent_prob hp (q i)]
  apply cylinder_independent (fun j:P=>Fin j.val) {q i}
  · intro x y h
    have E (w:PrimeBits P) : w∈chosenEvent (q i) ↔ chosen w (q i) := by
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    rw [E x,E y]
    simp only [chosen,h _ (mem_singleton_self _)]
  · intro x y h
    have H := openCount_depends (prevValue (fun j=>(q j).val) i) (q i).val x y
      (fun p _ hb=>h p (by simp; intro E; rw [E] at hb; omega))
    simp [openCountEvent,H]

theorem chosenRankEvent_prob {P:Finset ℕ} (hp:∀ p∈P,p.Prime)
    {r:ℕ} (q:Fin r→P) (k:Fin r→ℕ)
    (hq:StrictMono (fun i=>(q i).val)) (hk:StrictMono k) (hkpos:∀ i,0 < k i) :
    eventProb (chosenRankEvent q k)=∏ i,(1/(q i).val:ℝ)*
      eventProb (openCountEvent P (prevValue (fun j=>(q j).val) i) (q i).val (gapSize k i-1)) := by
  rw [chosenRankEvent_product_local hp q k hq hk hkpos]
  exact prod_congr rfl fun i _=>intervalLocalEvent_prob hp q k i

#print axioms chosenRankEvent_prob
end
end PrimeOccupation

