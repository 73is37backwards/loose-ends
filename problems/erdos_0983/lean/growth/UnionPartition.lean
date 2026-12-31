module
public import problems.erdos_0983.lean.growth.PairGraph
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

/-- Disjoint pairs whose remaining support is contained in the common
small-prime pool plus a single pair label give a witness when the label
space is small, by pairing the pairs inside their label fibers. -/
theorem one_union_label_witness {A : Finset ℕ} {E : Finset (ℕ×ℕ)}
    {W : Finset ℕ} {p q : ℕ×ℕ→ℕ} {n R : ℕ}
    (hA : A⊆Icc 1 n)
    (hE : ∀ e∈E,e.1∈A ∧ e.2∈A)
    (hf : Set.InjOn Prod.fst (E:Set (ℕ×ℕ)))
    (hs : Set.InjOn Prod.snd (E:Set (ℕ×ℕ)))
    (hd : Disjoint (E.image Prod.fst) (E.image Prod.snd))
    (hsupp : ∀ e∈E,e.1.primeFactors⊆W∪{p e,q e} ∧ e.2.primeFactors⊆W∪{p e,q e})
    (hcount : 2*(R+1)+(E.image q).card≤E.card)
    (hW : W.card+3≤R) (hrn : 4*R≤n.primeCounting) : Witness A (4*R) := by
  classical
  obtain ⟨G,hG,hGf,hGs,hGd,hGcount⟩ := exists_fiber_pairs E q
  obtain ⟨G',hG',hGc⟩ := Finset.exists_subset_card_eq (show R+1≤G.card by omega)
  let F := pairUsed G'
  have hFE : F⊆E := by
    intro e he
    rcases mem_union.mp he with he|he <;> obtain ⟨z,hz,rfl⟩:=mem_image.mp he
    · exact (hG z (hG' hz)).1
    · exact (hG z (hG' hz)).2.1
  have hFc : F.card=2*(R+1) := by
    unfold F
    rw [pairUsed_card G' (hGf.mono hG') (hGs.mono hG')
      (hGd.mono (image_mono Prod.fst hG') (image_mono Prod.snd hG')),hGc]
  have hqF : F.image q⊆G'.image (fun z=>q z.1) := by
    intro x hx
    obtain ⟨e,he,rfl⟩:=mem_image.mp hx
    rcases mem_union.mp he with he|he <;> obtain ⟨z,hz,rfl⟩:=mem_image.mp he
    · exact mem_image_of_mem _ hz
    · exact mem_image.mpr ⟨z,hz,(hG z (hG' hz)).2.2.1⟩
  have hqc : (F.image q).card≤R+1 := ((card_le_card hqF).trans card_image_le).trans_eq hGc
  let C := pairUsed F
  have hCA : C⊆A := by
    intro a ha
    rcases mem_union.mp ha with ha|ha <;> obtain ⟨e,he,rfl⟩:=mem_image.mp ha
    · exact (hE e (hFE he)).1
    · exact (hE e (hFE he)).2
  have hCc : C.card=4*R+4 := by
    unfold C
    rw [pairUsed_card F (hf.mono hFE) (hs.mono hFE)
      (hd.mono (image_mono Prod.fst hFE) (image_mono Prod.snd hFE)),hFc]
    omega
  let V := W∪F.image p∪F.image q
  have hVc : V.card≤4*R := by
    have H := card_union_le W (F.image p)
    have J := card_union_le (W∪F.image p) (F.image q)
    have hpc : (F.image p).card≤F.card := card_image_le
    dsimp [V]
    omega
  apply witness_of_small_cover hA hCA (by omega : 4*R<C.card) hVc hrn
  intro a ha z hz
  have H : ∃ e∈F,z∈W∪{p e,q e} := by
    rcases mem_union.mp ha with h|h <;> obtain ⟨e,he,rfl⟩:=mem_image.mp h
    · exact ⟨e,he,(hsupp e (hFE he)).1 hz⟩
    · exact ⟨e,he,(hsupp e (hFE he)).2 hz⟩
  obtain ⟨e,he,H⟩:=H
  rcases mem_union.mp H with H|H
  · exact mem_union_left _ (mem_union_left _ H)
  · rcases mem_insert.mp H with rfl|H
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he))
    · have hq := mem_singleton.mp H
      subst z
      exact mem_union_right _ (mem_image_of_mem _ he)

/-- Pigeonhole partition of pairs by two dyadic band codes and one
remaining-support cardinality. -/
theorem union_pair_cell {E : Finset (ℕ×ℕ)} {f g h : ℕ×ℕ→ℕ} {n u m : ℕ}
    (hm:0<m) (hcode : ∀ e∈E,f e<Nat.log 2 n+2 ∧ g e<Nat.log 2 n+2 ∧ h e≤2*u)
    (hcount : m*(Nat.log 2 n+2)^2*(2*u+1)≤E.card) :
    ∃ i j d : ℕ, i<Nat.log 2 n+2 ∧ j<Nat.log 2 n+2 ∧ d≤2*u ∧
      ∃ F⊆E,m≤F.card ∧ ∀ e∈F, f e=i ∧ g e=j ∧ h e=d := by
  classical
  let I := range (Nat.log 2 n+2) ×ˢ range (Nat.log 2 n+2) ×ˢ range (2*u+1)
  let ix := fun e => (f e,g e,h e)
  have hmap : ∀ e∈E,ix e∈I := by
    intro e he
    obtain ⟨h₁,h₂,h₃⟩:=hcode e he
    exact mem_product.mpr ⟨mem_range.mpr h₁,mem_product.mpr ⟨mem_range.mpr h₂,mem_range.mpr (Nat.lt_succ_of_le h₃)⟩⟩
  have hIc : I.card=(Nat.log 2 n+2)^2*(2*u+1) := by simp [I,pow_two]; ring
  have hIp : 0<I.card := by rw [hIc]; positivity
  have hcell : ∃ ij∈I,m≤(E.filter (fun e=>ix e=ij)).card := by
    by_contra! hno
    have H:=card_le_mul_card_image_of_maps_to hmap (m-1) (fun ij hij=>by have := hno ij hij; omega)
    have H':=(Nat.mul_lt_mul_of_pos_right (show m-1<m by omega) hIp)
    have hc : m*I.card≤E.card := by rw [hIc]; simpa [Nat.mul_assoc] using hcount
    omega
  obtain ⟨ij,hij,hic⟩:=hcell
  have H := mem_product.mp hij
  have H' := mem_product.mp H.2
  refine ⟨ij.1,ij.2.1,ij.2.2,mem_range.mp H.1,mem_range.mp H'.1,by have := mem_range.mp H'.2; omega,
    E.filter (fun e=>ix e=ij),filter_subset _ _,hic,?_⟩
  intro e he
  have hh : ix e=ij := (mem_filter.mp he).2
  exact ⟨congrArg Prod.fst hh,congrArg (fun z=>z.2.1) hh,congrArg (fun z=>z.2.2) hh⟩

#print axioms one_union_label_witness
#print axioms union_pair_cell
end Erdos983Intermediate.Growth
