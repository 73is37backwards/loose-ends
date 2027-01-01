module
public import problems.chouinard_graphical_balanced.lean.Matching
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

/-- Edges of a matching have pairwise disjoint endpoint sets. -/
def IsMatching {n : ℕ} (G : Graph n) : Prop :=
  ∀ e∈G, ∀ f∈G, e≠f → Disjoint e.val f.val

noncomputable def endpoint {n : ℕ} (e : Edge n) (i : Fin 2) : Fin n :=
  ((Finset.equivFinOfCardEq e.property).symm i).val

theorem endpoint_mem {n : ℕ} (e : Edge n) (i : Fin 2) :
    endpoint e i ∈ e.val :=
  ((Finset.equivFinOfCardEq e.property).symm i).property

theorem endpoint_exhaust {n : ℕ} (e : Edge n) {x : Fin n} (hx : x∈e.val) :
    ∃ i : Fin 2, endpoint e i=x := by
  let i := Finset.equivFinOfCardEq e.property ⟨x,hx⟩
  refine ⟨i,?_⟩
  simp [i,endpoint]

theorem endpoint_injective {n : ℕ} (e : Edge n) : Function.Injective (endpoint e) := by
  intro i j h
  apply (Finset.equivFinOfCardEq e.property).symm.injective
  exact Subtype.ext h

theorem matching_endpoints_injective {n : ℕ} {G : Graph n} (hG : IsMatching G) :
    Function.Injective (fun a : G × Fin 2 => endpoint a.1.val a.2) := by
  intro a b he
  change endpoint a.1.val a.2=endpoint b.1.val b.2 at he
  have hedge : a.1.val=b.1.val := by
    by_contra hn
    have hh := Finset.disjoint_left.mp (hG _ a.1.property _ b.1.property hn)
    exact hh (endpoint_mem _ a.2) (by rw [he]; exact endpoint_mem _ _)
  have heq : a.1=b.1 := Subtype.ext hedge
  have hj : a.2=b.2 := by
    apply endpoint_injective a.1.val
    rw [hedge] at he ⊢
    exact he
  exact Prod.ext heq hj

set_option maxHeartbeats 1000000 in
/-- Any two equal-sized matchings are in the same vertex-permutation orbit. -/
theorem matching_iso {n : ℕ} {G H : Graph n} (hG : IsMatching G) (hH : IsMatching H)
    (hc : G.card=H.card) : ∃ p : Equiv.Perm (Fin n), relabel p G=H := by
  let e := Finset.equivOfCardEq hc
  let f (a : G × Fin 2) := endpoint a.1.val a.2
  let g (a : G × Fin 2) := endpoint (e a.1).val a.2
  have hf : Function.Injective f := matching_endpoints_injective hG
  have hg : Function.Injective g := by
    intro a b he
    have h : (e a.1,a.2) = (e b.1,b.2) := matching_endpoints_injective hH (by exact he)
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun z : H × Fin 2 => z.2) h)
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have hEdge (a : G) : edgePerm p a.val=(e a).val := by
    apply Subtype.ext
    change a.val.val.map p.toEmbedding = (e a).val.val
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      obtain ⟨i,rfl⟩ := endpoint_exhaust a.val hv
      have hh := hp (a,i)
      change p (endpoint a.val i)=endpoint (e a).val i at hh
      change p (endpoint a.val i) ∈ (e a).val.val
      rw [hh]; exact endpoint_mem _ _
    · intro hx
      obtain ⟨i,rfl⟩ := endpoint_exhaust (e a).val hx
      exact mem_map.mpr ⟨endpoint a.val i,endpoint_mem _ _,hp (a,i)⟩
  refine ⟨p,?_⟩
  rw [relabel_eq_map]
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    have hh := hEdge ⟨a,ha⟩
    change edgePerm p a ∈ H
    rw [hh]
    exact (e ⟨a,ha⟩).property
  · intro hx
    let a := e.symm ⟨x,hx⟩
    have hh := hEdge a
    refine mem_map.mpr ⟨a.val,a.property,?_⟩
    change edgePerm p a.val=x
    rw [hh]
    simp [a]

theorem matching_value_invariant {n : ℕ} {G H : Graph n} (hG : IsMatching G)
    (hH : IsMatching H) (hc : G.card=H.card) {α : Type*} (F : Graph n→α)
    (hF : ∀ p B,F (relabel p B)=F B) : F G=F H := by
  obtain ⟨p,hp⟩ := matching_iso hG hH hc
  rw [←hp,hF]

noncomputable def canonicalMatching {n r : ℕ} (h : 2*r≤n) : Graph n :=
  univ.map (pairEdge (pairEmb h))

theorem canonicalMatching_card {n r : ℕ} (h : 2*r≤n) :
    (canonicalMatching h).card=r := by simp [canonicalMatching]

theorem canonicalMatching_isMatching {n r : ℕ} (h : 2*r≤n) :
    IsMatching (canonicalMatching h) := by
  intro a ha b hb hne
  obtain ⟨i,_,rfl⟩ := mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := mem_map.mp hb
  have hij : i≠j := fun he => hne (congrArg (pairEdge (pairEmb h)) he)
  apply Finset.disjoint_left.mpr
  intro x hx hy
  change x∈({pairEmb h (i,0),pairEmb h (i,1)} : Finset (Fin n)) at hx
  change x∈({pairEmb h (j,0),pairEmb h (j,1)} : Finset (Fin n)) at hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with he|he <;>
    exact hij (congrArg Prod.fst ((pairEmb h).injective he))

end Chouinard
