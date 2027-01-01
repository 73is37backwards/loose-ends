module
public import problems.chouinard_graphical_balanced.lean.TestGraph
@[expose] public section
namespace Chouinard.TestGraph
open Finset
open scoped Classical

def counts (n t : ℕ) (i : Fin 3) : ℕ :=
  if i=0 then (n-t)+8*((t+6)/7)-t else if i=1 then t-6*((t+6)/7) else (t+6)/7
def sizes (i : Fin 3) : ℕ := if i=0 then 1 else if i=1 then 2 else 4

theorem count_bounds {n t : ℕ} (ht : 72≤t) (_hn : t≤n) :
    ∀ i, 2≤counts n t i ∧ t≤14*counts n t i := by
  intro i
  fin_cases i <;> simp [counts] <;> omega
theorem vertex_total {n t : ℕ} (ht : 72≤t) (hn : t≤n) :
    Fintype.card (Vertex (counts n t) sizes)=n := by
  unfold Vertex
  rw [Fintype.card_sigma]
  rw [Fin.sum_univ_three]
  simp only [Fintype.card_prod,Fintype.card_fin]
  simp [counts,sizes]
  omega
theorem edge_total {n t : ℕ} (ht : 72≤t) (_hn : t≤n) :
    (∑ k : Fin 3, counts n t k * (sizes k).choose 2)=t := by
  have hchoose : Nat.choose 4 2=6 := by decide
  simp [Fin.sum_univ_three,counts,sizes,hchoose]
  omega

end Chouinard.TestGraph

namespace Chouinard.TestGraph
open Finset
open scoped Classical

def placedEdge {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n)
    (i j : Fin 3) (a : Fin (m i)) (b : Fin (m j))
    (u : Fin (s i)) (v : Fin (s j)) (hd : (⟨i,a⟩ : Key m) ≠ ⟨j,b⟩) : Edge n :=
  ⟨{E ⟨i,a,u⟩,E ⟨j,b,v⟩},by
    have hne : E ⟨i,a,u⟩≠E ⟨j,b,v⟩ := fun h => hd (congrArg key (E.injective h))
    simp [hne]⟩

theorem placed_in_orbit {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n)
    {i j : Fin 3} {a a' : Fin (m i)} {b b' : Fin (m j)} (u : Fin (s i)) (v : Fin (s j))
    (hd : (⟨i,a⟩ : Key m)≠⟨j,b⟩)
    (hd' : (⟨i,a'⟩ : Key m)≠⟨j,b'⟩) :
    placedEdge E i j a' b' u v hd' ∈ edgeOrbit (test E) (placedEdge E i j a b u v hd) := by
  obtain ⟨p,hpa,hpb⟩ := key_pair_perm hd hd'
  apply mem_filter.mpr
  refine ⟨mem_univ _,perm E p,perm_test E p,?_⟩
  apply Subtype.ext
  change ({E ⟨i,a,u⟩,E ⟨j,b,v⟩}:Finset (Fin n)).map (perm E p).toEmbedding =
    {E ⟨i,a',u⟩,E ⟨j,b',v⟩}
  simp [perm,vperm,Equiv.permCongr,hpa,hpb]

noncomputable def keySet {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n) (e : Edge n) :
    Finset (Key m) := e.val.image (key ∘ E.symm)

theorem keySet_placed {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n)
    (i j : Fin 3) (a : Fin (m i)) (b : Fin (m j)) (u : Fin (s i)) (v : Fin (s j))
    (hd : (⟨i,a⟩ : Key m)≠⟨j,b⟩) :
    keySet E (placedEdge E i j a b u v hd) = {⟨i,a⟩,⟨j,b⟩} := by
  change ({E ⟨i,a,u⟩,E ⟨j,b,v⟩}:Finset (Fin n)).image (key ∘ E.symm) = _
  simp only [Finset.image_insert,Finset.image_singleton,Function.comp_apply, Equiv.symm_apply_apply]
  rfl

theorem orbit_diff_kind {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n)
    {i j : Fin 3} (hij : i≠j) (a : Fin (m i)) (b : Fin (m j))
    (u : Fin (s i)) (v : Fin (s j)) :
    m i * m j ≤ (edgeOrbit (test E)
      (placedEdge E i j a b u v (fun he=>hij (congrArg Sigma.fst he)))).card := by
  let d (a' : Fin (m i)) (b' : Fin (m j)) : (⟨i,a'⟩ : Key m)≠⟨j,b'⟩ :=
    fun he => hij (congrArg Sigma.fst he)
  let F (z : Fin (m i) × Fin (m j)) := placedEdge E i j z.1 z.2 u v (d _ _)
  have maps : Set.MapsTo F (↑(univ : Finset (Fin (m i) × Fin (m j)))) (↑(edgeOrbit (test E) (placedEdge E i j a b u v (d _ _)))) :=
    fun z _ => placed_in_orbit E u v (d _ _) (d _ _)
  have inj : (↑(univ : Finset (Fin (m i) × Fin (m j))) : Set _).InjOn F := by
    intro x _ y _ he
    have hs := congrArg (keySet E) he
    change keySet E (placedEdge E i j x.1 x.2 u v (d _ _)) =
      keySet E (placedEdge E i j y.1 y.2 u v (d _ _)) at hs
    rw [keySet_placed,keySet_placed] at hs
    have ha : (⟨i,x.1⟩:Key m) ∈ ({⟨i,y.1⟩,⟨j,y.2⟩} : Finset (Key m)) := by rw [←hs]; simp
    have hb : (⟨j,x.2⟩:Key m) ∈ ({⟨i,y.1⟩,⟨j,y.2⟩} : Finset (Key m)) := by rw [←hs]; simp
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with ha|ha
    · rcases hb with hb|hb
      · exact False.elim (hij ((congrArg Sigma.fst hb).symm))
      · exact Prod.ext (by simpa using ha) (by simpa using hb)
    · exact False.elim (hij (congrArg Sigma.fst ha))
  have hh := card_le_card_of_injOn F maps inj
  simpa using hh

theorem orbit_same_kind {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n)
    {i : Fin 3} {a b : Fin (m i)} (hab : a≠b) (u v : Fin (s i)) :
    (m i).choose 2 ≤ (edgeOrbit (test E)
      (placedEdge E i i a b u v (by simpa using hab))).card := by
  let S := (univ : Finset (Fin (m i))).powersetCard 2
  have pick : ∀ z : S, ∃ a b : Fin (m i), a≠b ∧ z.val={a,b} :=
    fun z => card_eq_two.mp (mem_powersetCard.mp z.property).2
  choose A B hne he using pick
  let F (z : S) := placedEdge E i i (A z) (B z) u v (by simpa using hne z)
  have Gmem (z : S) : F z ∈ edgeOrbit (test E) (placedEdge E i i a b u v (by simpa using hab)) :=
    placed_in_orbit E u v (by simpa using hab) (by simpa using hne z)
  have hinj : Function.Injective F := by
    intro x y heq
    have hk := congrArg (keySet E) heq
    change keySet E (placedEdge E i i (A x) (B x) u v _) =
      keySet E (placedEdge E i i (A y) (B y) u v _) at hk
    rw [keySet_placed,keySet_placed] at hk
    let emb : Fin (m i) ↪ Key m := ⟨fun z => ⟨i,z⟩,by simp [Function.Injective]⟩
    have heq' : x.val.map emb = y.val.map emb := by rw [he x,he y,map_insert,map_insert,map_singleton,map_singleton]; exact hk
    exact Subtype.ext (Finset.map_injective emb heq')
  let FF : S → ↥(edgeOrbit (test E) (placedEdge E i i a b u v (by simpa using hab))) :=
    fun z => ⟨F z,Gmem z⟩
  have hFF : Function.Injective FF := fun x y he => hinj (congrArg Subtype.val he)
  have hc := Finset.card_le_card_of_injective hFF
  simpa [S,card_powersetCard] using hc

end Chouinard.TestGraph

namespace Chouinard.TestGraph
open Finset
open scoped Classical

theorem square_le_choose (m : ℕ) (hm : 2≤m) : m*m≤4*(m.choose 2) := by
  by_cases h : m=2
  · subst m; decide
  · rw [Nat.choose_two_right, Nat.mul_sub_left_distrib]
    simp only [Nat.mul_one]
    have hlo := Nat.mul_le_mul_right m (show 3≤m by omega)
    omega

theorem all_edge_orbits {n t : ℕ} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n)
    (bounds : ∀ i,2≤m i ∧ t≤14*m i) (e : Edge n) (he : e∉test E) :
    t*t ≤ 784*(edgeOrbit (test E) e).card := by
  obtain ⟨x,y,hxy,hpair⟩ := card_eq_two.mp e.property
  rcases hx : E.symm x with ⟨i,a,u⟩
  rcases hy : E.symm y with ⟨j,b,v⟩
  have hx' : x=E ⟨i,a,u⟩ := by rw [←hx,Equiv.apply_symm_apply]
  have hy' : y=E ⟨j,b,v⟩ := by rw [←hy,Equiv.apply_symm_apply]
  have hd : (⟨i,a⟩ : Key m) ≠ ⟨j,b⟩ := by
    intro hn
    apply he
    apply (mem_test E e).mpr
    refine ⟨⟨i,a⟩,?_⟩
    intro z hz
    rw [hpair] at hz
    rcases (show z=x ∨ z=y by simpa using hz) with rfl|rfl
    · rw [hx]; rfl
    · rw [hy]; exact hn.symm
  have heq : e=placedEdge E i j a b u v hd := by
    apply Subtype.ext
    rw [hpair,hx',hy']
    rfl
  by_cases hij : i=j
  · subst j
    have hab : a≠b := by simpa using hd
    rw [heq]
    have hbound := orbit_same_kind E hab u v
    have hm := square_le_choose (m i) (bounds i).1
    have ht := Nat.mul_le_mul (bounds i).2 (bounds i).2
    calc
      t*t ≤ (14*m i)*(14*m i) := ht
      _ = 196*(m i*m i) := by ring
      _ ≤ 196*(4*((m i).choose 2)) := Nat.mul_le_mul_left _ hm
      _ = 784*((m i).choose 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hbound
  · rw [heq]
    have hbound := orbit_diff_kind E hij a b u v
    have ht := Nat.mul_le_mul (bounds i).2 (bounds j).2
    calc
      t*t ≤ (14*m i)*(14*m j) := ht
      _ = 196*(m i*m j) := by ring
      _ ≤ 784*(m i*m j) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ hbound

end Chouinard.TestGraph

namespace Chouinard
open TestGraph
/-- Chee's 2026 three-size complete-component test graph, proved here. -/
theorem published_test_graph : PublishedTestGraph := by
  intro n t ht hn
  let E : Vertex (counts n t) sizes ≃ Fin n := Fintype.equivFinOfCardEq (vertex_total ht hn)
  refine ⟨test E,?_,?_⟩
  · rw [card_test]
    exact edge_total ht hn
  · intro e he
    exact all_edge_orbits E (count_bounds ht hn) e he

end Chouinard
