module
public import problems.dense_cyclic_sums.lean.MatchingOperations

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {P : Type*} [DecidableEq P]

/-- The two sides of a bipartite graph are distinct tagged vertex classes,
regardless of their labels. A robust matching is given by its bijection
between the undeleted parts. -/
structure RobustBipartiteTemplate (A B FA FB : Finset P) (m : ℕ)
    (E : Finset (P × P)) : Prop where
  edges : E ⊆ A ×ˢ B
  leftDegree : ∀ a ∈ A, (E.filter fun e => e.1 = a).card = 256
  rightDegree : ∀ b ∈ B, (E.filter fun e => e.2 = b).card = 256
  robust : ∀ X Y : Finset P, X ⊆ FA → Y ⊆ FB → X.card = Y.card → X.card ≤ m →
    ∃ f : P → P, Set.InjOn f (↑(A \ X) : Set P) ∧
      (A \ X).image f = B \ Y ∧ ∀ x ∈ A \ X, (x, f x) ∈ E

/-- Published LWZ Lemma 2.16 (their Montgomery template formulation),
transported by relabelling each side and its designated flexible vertices.
Only this generic bipartite graph existence theorem is an external premise. -/
def MontgomeryTemplateInputs (P : Type*) [DecidableEq P] : Prop :=
  ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∀ A B FA FB : Finset P,
    A.card = 7*m → B.card = 7*m → FA ⊆ A → FB ⊆ B →
    FA.card = 2*m → FB.card = 2*m →
    ∃ E, RobustBipartiteTemplate A B FA FB m E

/-- Combine two bipartite graphs by joining their two edges at a common
first vertex. This is the three-partite graph in LWZ §7.3. -/
def templateTriples (A B D : Finset P) (E F : Finset (P × P)) : Finset (Edge P P) :=
  (A ×ˢ (B ×ˢ D)).filter fun e => (e.1,e.2.1) ∈ E ∧ (e.1,e.2.2) ∈ F

@[simp] theorem mem_templateTriples {A B D : Finset P} {E F : Finset (P×P)}
    {e : Edge P P} : e ∈ templateTriples A B D E F ↔
    e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ D ∧ (e.1,e.2.1) ∈ E ∧ (e.1,e.2.2) ∈ F := by
  simp [templateTriples,and_assoc]

def bipartiteNeighbor (E : Finset (P×P)) (x : P) : Finset P :=
  (E.filter fun e => e.1 = x).image Prod.snd

theorem bipartiteNeighbor_card {E : Finset (P×P)} {x : P} :
    (bipartiteNeighbor E x).card ≤ (E.filter fun e => e.1 = x).card := card_image_le

theorem templateTriples_card {A B D FA FB FD : Finset P} {m : ℕ} {E F : Finset (P×P)}
    (hE : RobustBipartiteTemplate A B FA FB m E)
    (hF : RobustBipartiteTemplate A D FA FD m F) :
    (templateTriples A B D E F).card ≤ A.card * 256^2 := by
  classical
  let S := fun x => ((bipartiteNeighbor E x) ×ˢ (bipartiteNeighbor F x)).image (fun yz => (x,yz))
  have hs : templateTriples A B D E F ⊆ A.biUnion S := by
    intro e he
    obtain ⟨ha,_,_,he,hf⟩ := mem_templateTriples.mp he
    apply mem_biUnion.mpr
    refine ⟨e.1,ha,mem_image.mpr ⟨e.2,?_,rfl⟩⟩
    apply mem_product.mpr
    constructor
    · exact mem_image.mpr ⟨(e.1,e.2.1),mem_filter.mpr ⟨he,rfl⟩,rfl⟩
    · exact mem_image.mpr ⟨(e.1,e.2.2),mem_filter.mpr ⟨hf,rfl⟩,rfl⟩
  calc
    _ ≤ (A.biUnion S).card := card_le_card hs
    _ ≤ ∑ x ∈ A, (S x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ A, 256^2 := by
      apply sum_le_sum
      intro x hx
      have he := (bipartiteNeighbor_card (E:=E) (x:=x)).trans (le_of_eq (hE.leftDegree x hx))
      have hf := (bipartiteNeighbor_card (E:=F) (x:=x)).trans (le_of_eq (hF.leftDegree x hx))
      calc
        (S x).card ≤ ((bipartiteNeighbor E x) ×ˢ (bipartiteNeighbor F x)).card := card_image_le
        _ = _ := card_product _ _
        _ ≤ 256^2 := by simpa [pow_two] using Nat.mul_le_mul he hf
    _ = _ := by simp

theorem template_remaining_matching {A B D FA FB FD : Finset P} {m : ℕ} {E F : Finset (P×P)}
    (hE : RobustBipartiteTemplate A B FA FB m E)
    (hF : RobustBipartiteTemplate A D FA FD m F)
    {X Y Z : Finset P} (hx : X ⊆ FA) (hy : Y ⊆ FB) (hz : Z ⊆ FD)
    (hxy : X.card = Y.card) (hxz : X.card = Z.card) (hm : X.card ≤ m) :
    ∃ M : Finset (Edge P P), M ⊆ templateTriples A B D E F ∧ IsMatching M ∧
      coveredX M = A \ X ∧ coveredY M = B \ Y ∧ coveredZ M = D \ Z := by
  obtain ⟨f,hfi,hf,hfe⟩ := hE.robust X Y hx hy hxy hm
  obtain ⟨g,hgi,hg,hge⟩ := hF.robust X Z hx hz hxz hm
  let t : P → Edge P P := fun x => (x,f x,g x)
  let M := (A \ X).image t
  have hM : IsMatching M := by
    constructor
    · intro a ha b hb hab
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := mem_image.mp hb
      change x = y at hab
      subst y
      rfl
    · intro a ha b hb hab
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      change f x = f y at hab
      have h := hfi hx hy hab
      subst y
      rfl
    · intro a ha b hb hab
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      change g x = g y at hab
      have h := hgi hx hy hab
      subst y
      rfl
  refine ⟨M,?_,hM,?_,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have hb : f x ∈ B \ Y := hf ▸ mem_image_of_mem f hx
    have hd : g x ∈ D \ Z := hg ▸ mem_image_of_mem g hx
    exact mem_templateTriples.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hb).1,
      (mem_sdiff.mp hd).1,hfe x hx,hge x hx⟩
  · simp [M,t,coveredX,image_image,Function.comp_def]
  · simpa [M,t,coveredY,image_image,Function.comp_def] using hf
  · simpa [M,t,coveredZ,image_image,Function.comp_def] using hg

end DenseCyclicSums
