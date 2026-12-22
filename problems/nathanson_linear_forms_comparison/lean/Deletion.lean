module

public import problems.nathanson_linear_forms_comparison.lean.Pattern

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def eval {h : ℕ} (u x : Fin h→K) : K := ∑ i,u i*x i

def edges {h : ℕ} (u : Fin h→K) (y : K) (B : Finset K) : Finset (Finset K) :=
  by
    classical
    exact (univ.filter (fun x : Fin h→K => Injective x ∧
        (∀ i,x i∈B) ∧ eval u x=y)).image (fun x => univ.image x)

theorem mem_edges {h : ℕ} (u : Fin h→K) (y : K) (B S : Finset K) :
    S∈edges u y B ↔ ∃ x : Fin h→K, Injective x ∧
    (∀ i,x i∈B) ∧ eval u x=y ∧ univ.image x=S := by
  classical
  simp [edges,and_assoc]

theorem edge_card {h : ℕ} {u : Fin h→K} {y : K} {B S : Finset K}
    (hs : S∈edges u y B) : S.card=h := by
  obtain ⟨x,hx,_,_,rfl⟩ := (mem_edges u y B S).mp hs
  rw [card_image_of_injective _ hx,card_univ,Fintype.card_fin]

theorem edge_subset {h : ℕ} {u : Fin h→K} {y : K} {B S : Finset K}
    (hs : S∈edges u y B) : S⊆B := by
  obtain ⟨x,_,hx,_,rfl⟩ := (mem_edges u y B S).mp hs
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  exact hx i

/-- A matching of r edges can be constructed if every small hitting set can be avoided. -/
theorem exists_matching {h r : ℕ} (u : Fin h→K) (y : K) (B : Finset K)
    (havoid : ∀ U : Finset K,U.card≤h*r → ∃ S∈edges u y B,Disjoint S U) :
    ∃ a : Fin r→Fin h→K, (∀ j,Injective (a j)) ∧ (∀ j i,a j i∈B) ∧
      (∀ j,eval u (a j)=y) ∧
      ∀ j j',j≠j' → Disjoint (Set.range (a j)) (Set.range (a j')) := by
  classical
  have H : ∀ k≤r, ∃ a : Fin k→Fin h→K,
      (∀ j,Injective (a j)) ∧ (∀ j i,a j i∈B) ∧
      (∀ j,eval u (a j)=y) ∧
      ∀ j j',j≠j' → Disjoint (Set.range (a j)) (Set.range (a j')) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0,?_,?_,?_,?_⟩ <;> intro j <;> exact Fin.elim0 j
    | succ k ih =>
      intro hk
      obtain ⟨a,ha,hab,hav,had⟩ := ih (by omega)
      let U := (univ : Finset (Fin k)).biUnion (fun j => univ.image (a j))
      have hU : U.card≤h*r := by
        calc
          U.card ≤ ∑ j : Fin k, (univ.image (a j)).card := card_biUnion_le
          _ = h*k := by
            simp_rw [card_image_of_injective _ (ha _),card_univ,Fintype.card_fin]
            simp [Nat.mul_comm]
          _ ≤ h*r := Nat.mul_le_mul_left h (by omega)
      obtain ⟨S,hS,hSD⟩ := havoid U hU
      obtain ⟨x,hx,hxb,hxv,hxS⟩ := (mem_edges u y B S).mp hS
      refine ⟨Fin.cases x a,?_,?_,?_,?_⟩
      · intro j; exact Fin.cases hx ha j
      · intro j; exact Fin.cases hxb hab j
      · intro j; exact Fin.cases hxv hav j
      · intro j j'
        refine Fin.cases ?_ (fun i => ?_) j
        · refine Fin.cases ?_ (fun i => ?_) j'
          · intro hne; exact (hne rfl).elim
          · intro _
            apply Set.disjoint_left.mpr
            intro z hz hz'
            obtain ⟨l,rfl⟩ := hz
            obtain ⟨l',he⟩ := hz'
            have h1 : x l∈S := by rw [←hxS]; exact mem_image.mpr ⟨l,mem_univ _,rfl⟩
            have h2 : x l∈U := by
              apply mem_biUnion.mpr
              exact ⟨i,mem_univ _,mem_image.mpr ⟨l',mem_univ _,he⟩⟩
            exact Finset.disjoint_left.mp hSD h1 h2
        · refine Fin.cases ?_ (fun i' => ?_) j'
          · intro _
            apply Set.disjoint_left.mpr
            intro z hz hz'
            obtain ⟨l,rfl⟩ := hz
            obtain ⟨l',he⟩ := hz'
            have h1 : a i l∈U := by
              exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨l,mem_univ _,rfl⟩⟩
            have h2 : a i l∈S := by
              rw [←hxS]
              exact mem_image.mpr ⟨l',mem_univ _,he⟩
            exact Finset.disjoint_left.mp hSD h2 h1
          · intro hne
            exact had i i' (fun he => hne (congrArg Fin.succ he))
  exact H r le_rfl

def deleteBad {h : ℕ} (w : Fin h→K) (B : Finset K) : Finset K :=
  B \ (edges w 1 B).biUnion id

/-- Deterministic last step: delete every vertex in a bad support. -/
theorem deletion_succeeds {h r : ℕ} (u w : Fin h→K) (B : Finset K)
    (havoid : ∀ y : K,∀ U : Finset K,U.card≤h*r → ∃ S∈edges u y B,Disjoint S U)
    (hrep : ∀ x : Fin h→K,(∀ i,x i∈B) → eval w x=1 → Injective x)
    (hbad : ¬∃ (y : K) (a b : Fin r→Fin h→K),
      (∀ j,Injective (a j)) ∧ (∀ j,Injective (b j)) ∧
      (∀ j i,a j i∈B) ∧ (∀ j i,b j i∈B) ∧
      (∀ j,eval u (a j)=y) ∧ (∀ j,eval w (b j)=1) ∧
      (∀ j j',j≠j' → Disjoint (Set.range (a j)) (Set.range (a j'))) ∧
      (∀ j,∃ i i',a j i=b j i')) :
    (∀ y : K,∃ x : Fin h→K,(∀ i,x i∈deleteBad w B) ∧ eval u x=y) ∧
    ¬∃ x : Fin h→K,(∀ i,x i∈deleteBad w B) ∧ eval w x=1 := by
  classical
  constructor
  · intro y
    obtain ⟨a,ha,hab,hay,had⟩ := exists_matching u y B (havoid y)
    by_contra H
    push Not at H
    have H' : ∀ j,∃ i,a j i∉deleteBad w B := by
      intro j
      by_contra hn
      push Not at hn
      exact H (a j) hn (hay j)
    choose i hi using H'
    have hW : ∀ j,∃ b : Fin h→K,Injective b ∧ (∀ i,b i∈B) ∧
        eval w b=1 ∧ ∃ i',a j (i j)=b i' := by
      intro j
      have hh := hi j
      simp only [deleteBad,mem_sdiff,hab, true_and,not_not] at hh
      obtain ⟨S,hS,hx⟩ := mem_biUnion.mp hh
      obtain ⟨b,hb,hbb,hbv,hbe⟩ := (mem_edges w 1 B S).mp hS
      rw [←hbe] at hx
      obtain ⟨i',_,hi'⟩ := mem_image.mp hx
      exact ⟨b,hb,hbb,hbv,i',hi'.symm⟩
    choose b hb using hW
    exact hbad ⟨y,a,b,ha,fun j => (hb j).1,hab,fun j => (hb j).2.1,hay,
      fun j => (hb j).2.2.1,had,fun j => ⟨i j,(hb j).2.2.2.choose,(hb j).2.2.2.choose_spec⟩⟩
  · rintro ⟨x,hx,hval⟩
    have hxb : ∀ i,x i∈B := fun i => (mem_sdiff.mp (hx i)).1
    have hi := hrep x hxb hval
    have S : univ.image x∈edges w 1 B := (mem_edges w 1 B _).mpr ⟨x,hi,hxb,hval,rfl⟩
    have hpos : 0<h := by
      by_contra hn
      have hz : h=0 := by omega
      subst h
      simp [eval] at hval
    let j : Fin h := ⟨0,hpos⟩
    have hn := (mem_sdiff.mp (hx j)).2
    exact hn (mem_biUnion.mpr ⟨_,S,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩)

#print axioms deletion_succeeds
end
end NathansonComparison
