module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic

@[expose] public section

namespace AdmissibleCliqueCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The component of x after deleting U, recorded as a finset in the original type.
It is empty if the root x itself was deleted. -/
noncomputable def component (G : SimpleGraph V) (U : Finset V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun y =>
    ∃ (hx : x ∉ U) (hy : y ∉ U),
      (G.induce {z | z ∉ U}).Reachable ⟨x,hx⟩ ⟨y,hy⟩

private theorem mem_component {G : SimpleGraph V} {U : Finset V} {x y : V} :
    y ∈ component G U x ↔ ∃ (hx : x ∉ U) (hy : y ∉ U),
      (G.induce {z | z ∉ U}).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  classical
  simp [component]

private theorem root_mem {G : SimpleGraph V} {U : Finset V} {x : V} (hx : x ∉ U) :
    x ∈ component G U x :=
  mem_component.mpr ⟨hx,hx,SimpleGraph.Reachable.rfl⟩

private theorem step {G : SimpleGraph V} {U : Finset V} {x a b : V}
    (ha : a ∈ component G U x) (hb : b ∉ U) (h : G.Adj a b) :
    b ∈ component G U x := by
  obtain ⟨hx,haa,hxa⟩ := mem_component.mp ha
  have hh : (G.induce {z | z ∉ U}).Adj ⟨a,haa⟩ ⟨b,hb⟩ := h
  exact mem_component.mpr ⟨hx,hb,hxa.trans hh.reachable⟩

private theorem reachable_closed {W : Type*} {G : SimpleGraph W} {P : W → Prop}
    {x y : W} (h : G.Reachable x y)
    (closed : ∀ ⦃a b⦄, P a → G.Adj a b → P b) :
    P x → P y := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  intro hx
  induction h with
  | refl => exact hx
  | tail _ hab ih => exact closed ih hab

private theorem component_subset_of_closed {G : SimpleGraph V} {D E : Finset V} {x : V}
    (hx : x ∈ E) (closed : ∀ ⦃a b⦄, a ∈ E → G.Adj a b → b ∈ E) :
    component G D x ⊆ E := by
  intro y hy
  obtain ⟨_,_,p⟩ := mem_component.mp hy
  exact reachable_closed (P := fun (z : {a : V // a ∉ D}) => z.val ∈ E) p
    (by intro a b h e; exact closed h e) hx

/-- Pairwise adjacency of distinct vertices of the finite set. -/
def IsClique (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ ⦃a b⦄, a ∈ U → b ∈ U → a ≠ b → G.Adj a b

private theorem clique_subset_component {G : SimpleGraph V} {U D : Finset V} {x : V}
    (hC : IsClique G U) (hxU : x ∈ U) (hsub : ∀ y ∈ U, y ∉ D) :
    U ⊆ component G D x := by
  intro y hy
  by_cases h : x = y
  · subst y
    exact root_mem (hsub x hxU)
  · exact step (root_mem (hsub x hxU)) (hsub y hy) (hC hxU hy h)

/-- A graph with enough vertices, all covered by admissible t-cliques, each of
whose deletions leaves no component larger than s, already has no component
larger than s, under the stated degree bound. The numerical assumption is
implied by `Fintype.card V = q*s+t` with q ≥ 2 and s ≥ 1. -/
theorem components_small_of_clique_covers (G : SimpleGraph V)
    [DecidableRel G.Adj] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (large : 2*s+t ≤ Fintype.card V)
    (deg : ∀ x, G.degree x ≤ s+t-1)
    (admissible : Finset V → Prop)
    (clique : ∀ ⦃U⦄, admissible U → U.card = t ∧ IsClique G U)
    (cover : ∀ x, ∃ U, admissible U ∧ x ∈ U)
    (delete_small : ∀ ⦃U⦄, admissible U → ∀ x ∉ U, (component G U x).card ≤ s)
    (x : V) : (component G ∅ x).card ≤ s := by
  classical
  by_contra hn
  let K := component G ∅ x
  have hK : s < K.card := by
    change s < (component G ∅ x).card
    omega
  have KClosed : ∀ ⦃a b⦄, a ∈ K → G.Adj a b → b ∈ K := by
    intro a b h adj
    exact step h (Finset.notMem_empty _) adj
  have allK (U : Finset V) (hU : admissible U) : U ⊆ K := by
    have meet : ¬ Disjoint K U := by
      intro dis
      have xK : x ∈ K := root_mem (Finset.notMem_empty _)
      have xU : x ∉ U := fun h => Finset.disjoint_left.mp dis xK h
      have sub : K ⊆ component G U x := by
        apply component_subset_of_closed (root_mem xU)
        -- Restricted closure inside K suffices; use an intersection to propagate in K.
        intro a b ha hab
        have haK : a ∈ K := by
          apply component_subset_of_closed (G := G) (D := U) (E := K) (x := x)
            xK KClosed ha
        have hbK : b ∈ K := KClosed haK hab
        exact step ha (fun h => Finset.disjoint_left.mp dis hbK h) hab
      exact (not_le_of_gt hK) ((Finset.card_le_card sub).trans (delete_small hU x xU))
    obtain ⟨y,hyK,hyU⟩ := Finset.not_disjoint_iff.mp meet
    intro z hz
    by_cases h : y = z
    · exact h ▸ hyK
    · exact KClosed hyK ((clique hU).2 hyU hz h)
  have KFull (y : V) : y ∈ K := by
    obtain ⟨U,hU,hy⟩ := cover y
    exact allK U hU hy
  obtain ⟨U,hU,hxU⟩ := cover x
  obtain ⟨hu,huC⟩ := clique hU
  have noDisjoint (B : Finset V) (hB : admissible B) : ¬ Disjoint U B := by
    intro dis
    have bn : B.Nonempty := Finset.card_pos.mp (by rw [(clique hB).1]; omega)
    obtain ⟨b,hb⟩ := bn
    have uOut : ∀ y ∈ U, y ∉ B := fun y hy h => Finset.disjoint_left.mp dis hy h
    have bOut : ∀ y ∈ B, y ∉ U := fun y hy h => Finset.disjoint_left.mp dis h hy
    let P := component G U b
    let R := component G B x
    have bP : B ⊆ P := clique_subset_component (clique hB).2 hb bOut
    have uR : U ⊆ R := clique_subset_component huC hxU uOut
    have hP : P.card ≤ s := delete_small hU b (bOut b hb)
    have hR : R.card ≤ s := delete_small hB x (uOut x hxU)
    have cl : ∀ ⦃a b⦄, a ∈ P ∪ R → G.Adj a b → b ∈ P ∪ R := by
      intro a z ha haz
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp ha with h | h
      · by_cases hz : z ∈ U
        · exact Or.inr (uR hz)
        · exact Or.inl (step h hz haz)
      · by_cases hz : z ∈ B
        · exact Or.inl (bP hz)
        · exact Or.inr (step h hz haz)
    have sub : K ⊆ P ∪ R :=
      component_subset_of_closed (Finset.mem_union.mpr (Or.inr (uR hxU))) cl
    have full : (P ∪ R).card = Fintype.card V := by
      rw [Finset.eq_univ_of_forall (fun y => sub (KFull y)),Finset.card_univ]
    have cnt := Finset.card_union_le P R
    omega
  let Pred (a : ℕ) := ∃ B, admissible B ∧ B ≠ U ∧ (U ∩ B).card = a
  have ex : ∃ a : ℕ, Pred a := by
    have nFull : U ≠ Finset.univ := by
      intro he
      rw [he,Finset.card_univ] at hu
      omega
    obtain ⟨w, hw⟩ : ∃ w, w ∉ U := by
      by_contra! h
      exact nFull (Finset.eq_univ_of_forall h)
    obtain ⟨B,hB,hwB⟩ := cover w
    exact ⟨_,B,hB,fun he => hw (he ▸ hwB),rfl⟩
  obtain ⟨B,hB,hBU,hm⟩ := Nat.find_spec ex
  have hb := (clique hB).1
  let T := U \ B
  let J := U ∩ B
  have hmin (E : Finset V) (hE : admissible E) (he : E ≠ U) :
      J.card ≤ (U ∩ E).card := by
    show (U ∩ B).card ≤ (U ∩ E).card
    rw [hm]
    exact Nat.find_min' ex (show Pred (U ∩ E).card from ⟨E,hE,he,rfl⟩)
  obtain ⟨u,huU,huB⟩ := Finset.not_disjoint_iff.mp (noDisjoint B hB)
  have huJ : u ∈ J := Finset.mem_inter.mpr ⟨huU,huB⟩
  have hT : T.Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro sub
    apply hBU
    exact (Finset.eq_of_subset_of_card_le sub (by rw [hu,hb])).symm
  obtain ⟨z,hzT⟩ := hT
  let D := component G B z
  have dsmall : D.card ≤ s := delete_small hB z (Finset.mem_sdiff.mp hzT).2
  have tsub : T ⊆ D :=
    clique_subset_component
      (fun a b ha hbb e => huC (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hbb).1 e)
      hzT (fun _ hy => (Finset.mem_sdiff.mp hy).2)
  let N := Finset.univ.filter (fun v => v ∉ U ∧ ∃ a ∈ T, G.Adj a v)
  have nD (v : V) (hv : v ∈ N) (hvB : v ∉ B) : v ∈ D \ T := by
    obtain ⟨hvU,a,ha,hav⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_sdiff.mpr ⟨step (tsub ha) hvB hav,
      fun hvT => hvU (Finset.mem_sdiff.mp hvT).1⟩
  have hnS : N.card ≤ s := by
    have sub : N ⊆ (D \ T) ∪ (B \ U) := by
      intro v hv
      have hvU := (Finset.mem_filter.mp hv).2.1
      apply Finset.mem_union.mpr
      by_cases hvB : v ∈ B
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hvB,hvU⟩)
      · exact Or.inl (nD v hv hvB)
    have eq1 : T.card + J.card = t := (Finset.card_sdiff_add_card_inter U B).trans hu
    have eq2 : (B \ U).card + J.card = t := by
      simpa only [Finset.inter_comm B U] using (Finset.card_sdiff_add_card_inter B U).trans hb
    have hTD : T.card ≤ D.card := Finset.card_le_card tsub
    have cnt := (Finset.card_le_card sub).trans (Finset.card_union_le (D \ T) (B \ U))
    rw [Finset.card_sdiff_of_subset tsub] at cnt
    omega
  let X := Uᶜ \ N
  have hNU : N ⊆ Uᶜ := fun a ha => Finset.mem_compl.mpr (Finset.mem_filter.mp ha).2.1
  have xlarge : s ≤ X.card := by
    change s ≤ (Uᶜ \ N).card
    rw [Finset.card_sdiff_of_subset hNU,Finset.card_compl,hu]
    omega
  let Nu := insert u (G.neighborFinset u)
  have subU : U ⊆ Nu := by
    intro v hv
    by_cases e : v = u
    · subst v
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        ((G.mem_neighborFinset u v).mpr (huC huU hv (fun he => e he.symm)))
  have subX : X ⊆ Nu \ U := by
    intro v hv
    obtain ⟨hvout,hvN⟩ := Finset.mem_sdiff.mp hv
    have hvU := Finset.mem_compl.mp hvout
    obtain ⟨W,hW,hvW⟩ := cover v
    have wNeu : W ≠ U := fun he => hvU (he ▸ hvW)
    have sub : U ∩ W ⊆ J := by
      intro a ha
      obtain ⟨haU,haW⟩ := Finset.mem_inter.mp ha
      apply Finset.mem_inter.mpr
      refine ⟨haU,?_⟩
      by_contra haB
      exact hvN (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hvU,a,Finset.mem_sdiff.mpr ⟨haU,haB⟩,(clique hW).2 haW hvW
          (fun e => hvU (e ▸ haU))⟩)
    have eq := Finset.eq_of_subset_of_card_le sub (hmin W hW wNeu)
    have huW := (Finset.mem_inter.mp (eq.symm ▸ huJ)).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem
      ((G.mem_neighborFinset u v).mpr ((clique hW).2 huW hvW (fun e => hvU (e ▸ huU)))),hvU⟩
  have degNu : Nu.card ≤ s+t := by
    change (insert u (G.neighborFinset u)).card ≤ s+t
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      G.card_neighborFinset_eq_degree]
    have hd := deg u
    omega
  have cap : (Nu \ U).card ≤ s := by
    rw [Finset.card_sdiff_of_subset subU,hu]
    omega
  have eqX : X = Nu \ U :=
    Finset.eq_of_subset_of_card_le subX (cap.trans xlarge)
  have noB (v : V) (hv : v ∈ N) : v ∉ B := by
    intro hvB
    have hvU := (Finset.mem_filter.mp hv).2.1
    have adj : G.Adj u v := (clique hB).2 huB hvB (fun e => hvU (e ▸ huU))
    have mem : v ∈ Nu \ U := Finset.mem_sdiff.mpr
      ⟨Finset.mem_insert_of_mem ((G.mem_neighborFinset u v).mpr adj),hvU⟩
    rw [← eqX] at mem
    exact (Finset.mem_sdiff.mp mem).2 hv
  have strict : N.card < s := by
    have cnt := Finset.card_le_card (show N ⊆ D \ T from fun v hv => nD v hv (noB v hv))
    rw [Finset.card_sdiff_of_subset tsub] at cnt
    have tc := Finset.card_pos.mpr (show T.Nonempty from ⟨z,hzT⟩)
    have td := Finset.card_le_card tsub
    omega
  have xCount : X.card = Fintype.card V - t - N.card := by
    change (Uᶜ \ N).card = _
    rw [Finset.card_sdiff_of_subset hNU,Finset.card_compl,hu]
  rw [← eqX] at cap
  omega

/-- The numerical form arising from an equal blow-up of q tournament vertices. -/
theorem components_small_of_blowup_cover (G : SimpleGraph V)
    [DecidableRel G.Adj] {q s t : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (size : Fintype.card V = q*s+t)
    (deg : ∀ x, G.degree x ≤ s+t-1)
    (admissible : Finset V → Prop)
    (clique : ∀ ⦃U⦄, admissible U → U.card = t ∧ IsClique G U)
    (cover : ∀ x, ∃ U, admissible U ∧ x ∈ U)
    (delete_small : ∀ ⦃U⦄, admissible U → ∀ x ∉ U, (component G U x).card ≤ s)
    (x : V) : (component G ∅ x).card ≤ s := by
  have h2 : 2*s ≤ q*s := Nat.mul_le_mul_right _ hq
  have large : 2*s+t ≤ Fintype.card V := by omega
  exact components_small_of_clique_covers G hs ht large deg admissible clique cover delete_small x

/-- Identification with the Mathlib support of the component in the induced graph. -/
theorem card_component_eq_support (G : SimpleGraph V) (U : Finset V) (x : V)
    (hx : x ∉ U) :
    (component G U x).card =
      ((G.induce {z | z ∉ U}).connectedComponentMk ⟨x,hx⟩).supp.ncard := by
  let c := (G.induce {z | z ∉ U}).connectedComponentMk ⟨x,hx⟩
  have he : (↑(component G U x) : Set V) = Subtype.val '' c.supp := by
    ext y
    change y ∈ component G U x ↔ y ∈ Subtype.val '' c.supp
    constructor
    · intro hy
      obtain ⟨_,hyy,r⟩ := mem_component.mp hy
      exact ⟨⟨y,hyy⟩,SimpleGraph.ConnectedComponent.sound r.symm,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact mem_component.mpr ⟨hx,a.property,(SimpleGraph.ConnectedComponent.exact ha).symm⟩
  change (component G U x).card = c.supp.ncard
  rw [← Set.ncard_coe_finset,he,Set.ncard_image_of_injective c.supp Subtype.val_injective]

theorem card_component_empty_eq_support (G : SimpleGraph V) (x : V) :
    (component G ∅ x).card = (G.connectedComponentMk x).supp.ncard := by
  let S : Set V := {z | z ∉ (∅ : Finset V)}
  let f : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
  let g : G →g G.induce S :=
    ⟨fun z => ⟨z,Finset.notMem_empty z⟩, fun h => h⟩
  have he : (↑(component G ∅ x) : Set V) = (G.connectedComponentMk x).supp := by
    ext y
    change y ∈ component G ∅ x ↔ y ∈ (G.connectedComponentMk x).supp
    constructor
    · intro hy
      obtain ⟨_,_,p⟩ := mem_component.mp hy
      exact SimpleGraph.ConnectedComponent.sound (p.map f).symm
    · intro hy
      exact mem_component.mpr ⟨_,_,(SimpleGraph.ConnectedComponent.exact hy).symm.map g⟩
  rw [← Set.ncard_coe_finset,he]

/-- Literal Mathlib statement about the supports of connected components; deletion
of vertices is expressed by the induced graph on their complement. -/
theorem component_supports_small_of_blowup_cover (G : SimpleGraph V)
    [DecidableRel G.Adj] {q s t : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (size : Fintype.card V = q*s+t)
    (deg : ∀ x, G.degree x ≤ s+t-1)
    (admissible : Finset V → Prop)
    (clique : ∀ ⦃U⦄, admissible U → U.card = t ∧ G.IsClique (U : Set V))
    (cover : ∀ x, ∃ U, admissible U ∧ x ∈ U)
    (delete_small : ∀ ⦃U⦄, admissible U →
      ∀ C : (G.induce {z | z ∉ U}).ConnectedComponent, C.supp.ncard ≤ s)
    (C : G.ConnectedComponent) : C.supp.ncard ≤ s := by
  refine C.ind (fun x => ?_)
  rw [← card_component_empty_eq_support G x]
  refine components_small_of_blowup_cover G hq hs ht size deg admissible ?_ cover ?_ x
  · intro U hU
    obtain ⟨hcard,hC⟩ := clique hU
    refine ⟨hcard,?_⟩
    intro a b ha hb hne
    exact hC ha hb hne
  · intro U hU y hy
    rw [card_component_eq_support G U y hy]
    exact delete_small hU _

/-- A clique through x is contained in the component of x. -/
theorem clique_card_le_component_support (G : SimpleGraph V) {U : Finset V}
    (hC : G.IsClique (U : Set V)) {x : V} (hx : x ∈ U) :
    U.card ≤ (G.connectedComponentMk x).supp.ncard := by
  rw [← card_component_empty_eq_support G x]
  apply Finset.card_le_card
  refine clique_subset_component ?_ hx (fun y _ => Finset.notMem_empty y)
  intro a b ha hb hne
  exact hC ha hb hne

/-- Uniformly sized admissible covering cliques give the same lower bound on
every component, even without any assumptions on their deletion. -/
theorem component_supports_at_least_clique_size (G : SimpleGraph V) {t : ℕ}
    (admissible : Finset V → Prop)
    (clique : ∀ ⦃U⦄, admissible U → U.card = t ∧ G.IsClique (U : Set V))
    (cover : ∀ x, ∃ U, admissible U ∧ x ∈ U)
    (C : G.ConnectedComponent) : t ≤ C.supp.ncard := by
  refine C.ind (fun x => ?_)
  obtain ⟨U,hU,hxU⟩ := cover x
  obtain ⟨hu,hcl⟩ := clique hU
  rw [← hu]
  exact clique_card_le_component_support G hcl hxU

/-- In particular, the number t of vertices outside a surviving copy cannot exceed s. -/
theorem admissible_clique_size_le_of_blowup_cover (G : SimpleGraph V)
    [DecidableRel G.Adj] {q s t : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (size : Fintype.card V = q*s+t)
    (deg : ∀ x, G.degree x ≤ s+t-1)
    (admissible : Finset V → Prop)
    (clique : ∀ ⦃U⦄, admissible U → U.card = t ∧ G.IsClique (U : Set V))
    (cover : ∀ x, ∃ U, admissible U ∧ x ∈ U)
    (delete_small : ∀ ⦃U⦄, admissible U →
      ∀ C : (G.induce {z | z ∉ U}).ConnectedComponent, C.supp.ncard ≤ s) : t ≤ s := by
  have pos : 0 < Fintype.card V := by rw [size]; omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  let C := G.connectedComponentMk x
  exact (component_supports_at_least_clique_size G admissible clique cover C).trans
    (component_supports_small_of_blowup_cover G hq hs ht size deg admissible clique cover delete_small C)

end AdmissibleCliqueCore

