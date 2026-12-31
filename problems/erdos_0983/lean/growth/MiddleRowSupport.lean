module
public import problems.erdos_0983.lean.Core
public import Mathlib.Data.Nat.Log
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

def rowRough (y:ℕ) (s:Finset ℕ) : Finset ℕ := s.filter (fun p=>y<p)
def rowFirst (y:ℕ) (s:Finset ℕ) : ℕ := (rowRough y s).sup id
def rowSecond (y:ℕ) (s:Finset ℕ) : ℕ := ((rowRough y s).erase (rowFirst y s)).sup id
def rowRest (y:ℕ) (s:Finset ℕ) : Finset ℕ := ((rowRough y s).erase (rowFirst y s)).erase (rowSecond y s)

theorem rowFirst_mem {y:ℕ} {s:Finset ℕ} (h:0<rowFirst y s) : rowFirst y s∈rowRough y s := by
  unfold rowFirst at h ⊢
  have H : (rowRough y s).Nonempty := by
    by_contra! h'
    rw [h',sup_empty] at h
    exact (lt_irrefl 0) h
  simpa only [Set.image_id,Finset.mem_coe] using (sup_mem_of_nonempty (f:=id) H)

theorem rowSecond_mem {y:ℕ} {s:Finset ℕ} (h:0<rowSecond y s) :
    rowSecond y s∈(rowRough y s).erase (rowFirst y s) := by
  unfold rowSecond at h ⊢
  have H : ((rowRough y s).erase (rowFirst y s)).Nonempty := by
    by_contra! h'
    rw [h',sup_empty] at h
    exact (lt_irrefl 0) h
  simpa only [Set.image_id,Finset.mem_coe] using (sup_mem_of_nonempty (f:=id) H)

theorem rowFirst_ge {y p:ℕ} {s:Finset ℕ} (hp:p∈rowRough y s) : p≤rowFirst y s :=
  le_sup (f:=fun p:ℕ=>p) hp

theorem rowSecond_ge {y p:ℕ} {s:Finset ℕ} (hp:p∈(rowRough y s).erase (rowFirst y s)) :
    p≤rowSecond y s := le_sup (f:=fun p:ℕ=>p) hp

theorem rowSecond_le_first (y:ℕ) (s:Finset ℕ) : rowSecond y s≤rowFirst y s := by
  apply Finset.sup_le
  intro p hp
  exact rowFirst_ge (mem_erase.mp hp).2

theorem rowRest_subset {y:ℕ} {s:Finset ℕ} : rowRest y s⊆rowRough y s :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem rowRest_le_second {y p:ℕ} {s:Finset ℕ} (hp:p∈rowRest y s) : p≤rowSecond y s :=
  rowSecond_ge (mem_erase.mp hp).2

theorem rowFirst_le {B y:ℕ} {s:Finset ℕ} (h:∀ p∈s,p≤B) : rowFirst y s≤B := by
  apply Finset.sup_le
  intro p hp
  exact h p (mem_filter.mp hp).1

theorem rowRest_pos_second {y:ℕ} {s:Finset ℕ} (h:0<(rowRest y s).card) : y<rowSecond y s := by
  obtain ⟨p,hp⟩:=card_pos.mp h
  exact (mem_filter.mp (rowRest_subset hp)).2.trans_le (rowRest_le_second hp)

theorem row_cover {y:ℕ} {s U:Finset ℕ} (hprime:∀ p∈s,p.Prime)
    (hU:rowRest y s⊆U) :
    s⊆insert (rowFirst y s) (insert (rowSecond y s) (y.primesLE∪U)) := by
  intro p hp
  by_cases hy:p≤y
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (Nat.mem_primesLE.mpr ⟨hy,hprime p hp⟩)))
  have hpR : p∈rowRough y s := mem_filter.mpr ⟨hp,by omega⟩
  by_cases h₁:p=rowFirst y s
  · exact mem_insert.mpr (Or.inl h₁)
  apply mem_insert.mpr; right
  by_cases h₂:p=rowSecond y s
  · exact mem_insert.mpr (Or.inl h₂)
  apply mem_insert.mpr; right
  exact mem_union_right _ (hU (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hpR⟩⟩))

theorem rowRough_decompose {y:ℕ} {s:Finset ℕ} (h:0<rowSecond y s) :
    insert (rowFirst y s) (insert (rowSecond y s) (rowRest y s))=rowRough y s := by
  have h₂ := rowSecond_mem h
  have h₁ := rowFirst_mem (h.trans_le (rowSecond_le_first y s))
  unfold rowRest
  rw [insert_erase h₂,insert_erase h₁]

theorem rowRough_product {y:ℕ} {s:Finset ℕ} (h:0<rowSecond y s) :
    ∏ p∈rowRough y s,p=rowFirst y s*rowSecond y s*(∏ p∈rowRest y s,p) := by
  have h₂ := rowSecond_mem h
  have hne := (mem_erase.mp h₂).1
  have hr₂ : rowSecond y s∉rowRest y s := notMem_erase _ _
  have hr₁ : rowFirst y s∉insert (rowSecond y s) (rowRest y s) := by
    intro hm
    rcases mem_insert.mp hm with H|H
    · exact hne H.symm
    · exact (mem_erase.mp (mem_erase.mp H).2).1 rfl
  calc
    _=∏ p∈insert (rowFirst y s) (insert (rowSecond y s) (rowRest y s)),p := by rw [rowRough_decompose h]
    _=_ := by rw [prod_insert hr₁,prod_insert hr₂]; ring

/-- Abstract dyadic pigeonhole step for rows, even when supports repeat. -/
theorem row_cells {ι:Type*} [DecidableEq ι] {C:Finset ι}
    {f g h:ι→ℕ} {n u m:ℕ}
    (hm:0<m) (hcode:∀ e∈C,f e<Nat.log 2 n+2 ∧ g e<Nat.log 2 n+2 ∧ h e≤u)
    (hcount:m*(Nat.log 2 n+2)^2*(u+1)≤C.card) :
    ∃ i j d:ℕ,i<Nat.log 2 n+2 ∧ j<Nat.log 2 n+2 ∧ d≤u ∧
      ∃ E⊆C,m≤E.card ∧ ∀ e∈E,f e=i ∧ g e=j ∧ h e=d := by
  classical
  let I := range (Nat.log 2 n+2) ×ˢ range (Nat.log 2 n+2) ×ˢ range (u+1)
  let ix := fun e => (f e,g e,h e)
  have hmap : ∀ e∈C,ix e∈I := by
    intro e he
    obtain ⟨h₁,h₂,h₃⟩ := hcode e he
    exact mem_product.mpr ⟨mem_range.mpr h₁,mem_product.mpr ⟨mem_range.mpr h₂,mem_range.mpr (Nat.lt_succ_of_le h₃)⟩⟩
  have hIc : I.card=(Nat.log 2 n+2)^2*(u+1) := by simp [I,pow_two]; ring
  have hIp : 0<I.card := by rw [hIc]; positivity
  have hcell : ∃ ij∈I,m≤(C.filter (fun e=>ix e=ij)).card := by
    by_contra! hno
    have H:=card_le_mul_card_image_of_maps_to hmap (m-1) (fun ij hij=>by have := hno ij hij; omega)
    have H':=(Nat.mul_lt_mul_of_pos_right (show m-1<m by omega) hIp)
    have hc : m*I.card≤C.card := by rw [hIc]; simpa [Nat.mul_assoc] using hcount
    omega
  obtain ⟨ij,hij,hic⟩:=hcell
  have H := mem_product.mp hij
  have H' := mem_product.mp H.2
  refine ⟨ij.1,ij.2.1,ij.2.2,mem_range.mp H.1,mem_range.mp H'.1,by have := mem_range.mp H'.2; omega,
    C.filter (fun e=>ix e=ij),filter_subset _ _,hic,?_⟩
  intro e he
  have hh : ix e=ij := (mem_filter.mp he).2
  exact ⟨congrArg Prod.fst hh,congrArg (fun z=>z.2.1) hh,congrArg (fun z=>z.2.2) hh⟩

#print axioms row_cover
#print axioms rowRough_product
#print axioms row_cells
end Erdos983Intermediate.Growth
