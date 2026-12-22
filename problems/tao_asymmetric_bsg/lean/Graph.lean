module

public import problems.tao_asymmetric_bsg.lean.Digits
public import problems.tao_asymmetric_bsg.lean.Moment

@[expose] public section

open Finset Function
namespace CrootBSG
noncomputable section

/-- The good edges are those decreasing a strictly positive digit. -/
def graphPairs (n L:ℕ) : Finset (Cube n L × Fin n) :=
  univ.filter (fun p => 0<(p.1 p.2).val)

def G (n L:ℕ) : Finset (ℤ × ℤ) :=
  (graphPairs n L).image (fun p => (encode p.1,negBasis L p.2))

theorem graph_subset (n L:ℕ) : G n L ⊆ (A n L).product (B n L) := by
  intro p hp
  obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp hp
  exact mem_product.mpr ⟨mem_image.mpr ⟨a,mem_univ _,rfl⟩,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem graph_sums_subset (n L:ℕ) : (G n L).image (fun p=>p.1+p.2) ⊆ A n L := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨a,i⟩,ha,rfl⟩ := mem_image.mp hp
  exact encode_add_basis_mem_A a i (mem_filter.mp ha).2

theorem positive_digit_card {n L:ℕ} (hL:0<L) (i:Fin n) :
    ((univ : Finset (Cube n L)).filter (fun a => 0<(a i).val)).card = (L-1)*L^(n-1) := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s:=(univ : Finset (Cube n L))) (fun a => (a i).val=0)
  have he : (univ.filter (fun a : Cube n L => ¬(a i).val=0)) = univ.filter (fun a => 0<(a i).val) := by
    ext a
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [single_zero_card hL i,he,cube_card] at h
  have hn : n-1+1=n := by have hi := i.isLt; omega
  have hp : L^n=L^(n-1)*L := by rw [←pow_succ,hn]
  rw [hp,Nat.mul_comm (L^(n-1)) L] at h
  have hx : L-1+1=L := by omega
  have hm : (L-1)*L^(n-1)+L^(n-1)=L*L^(n-1) := by
    calc
      _ = ((L-1)+1)*L^(n-1) := by rw [add_mul,one_mul]
      _ = _ := by rw [hx]
  omega

theorem graph_card_exact (n L:ℕ) (hL:2≤L) : (G n L).card=(L-1)*L^(n-1)*n := by
  classical
  have hi : Injective (fun p:Cube n L × Fin n => (encode p.1, negBasis L p.2)) := by
    intro p q eq
    exact Prod.ext (encode_injective n L hL (congrArg Prod.fst eq)) (negBasis_injective n L hL (congrArg Prod.snd eq))
  unfold G
  rw [card_image_of_injective _ hi]
  let S : Fin n→Finset (Cube n L × Fin n) := fun i=>
    ((univ : Finset (Cube n L)).filter (fun a=>0<(a i).val)).image (fun a=>(a,i))
  have hS : graphPairs n L = (univ : Finset (Fin n)).biUnion S := by
    ext p
    rcases p with ⟨a,i⟩
    simp [graphPairs,S]
  rw [hS,card_biUnion]
  · have hh (i : Fin n) : (S i).card=(L-1)*L^(n-1) := by
      dsimp [S]
      rw [card_image_of_injective _ (fun a b eq => congrArg Prod.fst eq),positive_digit_card (by omega)]
    simp [hh,Nat.mul_comm]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,he⟩ := mem_image.mp hp
    obtain ⟨b,_,h'e⟩ := mem_image.mp hq
    exact hij (congrArg Prod.snd (he.trans h'e.symm))

theorem graph_card (n L:ℕ) (hL:2≤L) :
    L*(G n L).card=(L-1)*(A n L).card*(B n L).card := by
  rw [graph_card_exact n L hL,card_A n L hL,card_B n L hL]
  by_cases hn : n=0
  · simp [hn]
  · have hp : L^n=L^(n-1)*L := by rw [←pow_succ,show n-1+1=n by omega]
    rw [hp]
    ring

#print axioms graph_subset
#print axioms graph_sums_subset
#print axioms graph_card_exact
#print axioms graph_card
end
end CrootBSG
