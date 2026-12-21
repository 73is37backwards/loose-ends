module

public import problems.oriented_tournament_blowup_saturation.lean.transitive_ordered_cuts
public import problems.oriented_tournament_blowup_saturation.lean.semicomplete_deletion

@[expose] public section

namespace OrientedBlowup

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {A : V → V → Prop} {q s t : ℕ}

noncomputable def componentSupport (f : V → J) (S : Finset J) : Finset V :=
  Finset.univ.filter (fun x => f x ∈ S)

omit [Fintype J] [DecidableEq V] in
theorem componentSupport_mem (f : V → J) {S : Finset J} {x : V} :
    x ∈ componentSupport f S ↔ f x ∈ S := by
  classical
  simp [componentSupport]

def componentArc (A : V → V → Prop) (f : V → J) (i j : J) : Prop :=
  i ≠ j ∧ ∃ x y, f x = i ∧ f y = j ∧ A x y

structure TransitiveComponentRules (A : V → V → Prop) (f : V → J)
    (q s : ℕ) : Prop where
  onto : Function.Surjective f
  apart : ∀ x y, f x ≠ f y → Adj A x y
  small : ∀ i, (componentSupport f {i}).card ≤ s
  omitted : ∀ C : Copy A (TransArc q) s, ∃ i : J, ∀ x, x ∉ C.carrier → f x = i
  intact : ∀ (C : Copy A (TransArc q) s) (i : J),
    (∀ x, f x = i → x ∈ C.carrier) → ∃ j : Fin q, ∀ x, f x = i → x ∈ C.part j

omit [Fintype V] [Fintype J] [DecidableEq J] in
private theorem walkOn_rank {D : J → J → Prop} {S : Finset J} (g : J → Fin q)
    (step : ∀ i j, arcOn D S i j → g i ≤ g j) {i j : J}
    (p : Relation.ReflTransGen (arcOn D S) i j) : g i ≤ g j := by
  induction p with
  | refl => exact le_rfl
  | tail p h ih => exact ih.trans (step _ _ h)

omit [Fintype J] in
private theorem component_weight_in_card {f : V → J}
    (hA : Oriented A) (hr : TransitiveComponentRules A f q s)
    (hq : 0 < q) (C : Copy A (TransArc q) s) {d : J}
    (ho : ∀ x, x ∉ C.carrier → f x = d) {S : Finset J} (hd : d ∉ S)
    (hS : StrongOn (componentArc A f) S) : (componentSupport f S).card ≤ s := by
  classical
  have lab (i : J) : ∃ j : Fin q, i ≠ d → ∀ x, f x = i → x ∈ C.part j := by
    by_cases e : i = d
    · exact ⟨⟨0,hq⟩,fun hn => (hn e).elim⟩
    · obtain ⟨j,hj⟩ := hr.intact C i
          (fun x hx => by by_contra hn; exact e (hx.symm.trans (ho x hn)))
      exact ⟨j,fun _ => hj⟩
  let g : J → Fin q := fun i => Classical.choose (lab i)
  have hg (i : J) (hi : i ≠ d) : ∀ x, f x = i → x ∈ C.part (g i) :=
    Classical.choose_spec (lab i) hi
  have step (i j : J) (hh : arcOn (componentArc A f) S i j) : g i ≤ g j := by
    obtain ⟨hi,hj,_,x,y,hxi,hyj,hxy⟩ := hh
    by_contra hn
    have lt : g j < g i := lt_of_not_ge hn
    have hy := hg j (fun e => hd (e ▸ hj)) y hyj
    have hx := hg i (fun e => hd (e ▸ hi)) x hxi
    exact hA.2 x y hxy ((C.cross _ _ (ne_of_lt lt) y hy x hx).mpr lt)
  by_cases hn : S.Nonempty
  · obtain ⟨i,hi⟩ := hn
    have sub : componentSupport f S ⊆ C.part (g i) := by
      intro x hx
      have hh := (componentSupport_mem f).mp hx
      have e : g (f x) = g i := (walkOn_rank g step (hS _ hh _ hi)).antisymm
          (walkOn_rank g step (hS _ hi _ hh))
      exact e ▸ hg _ (fun h => hd (h ▸ hh)) x rfl
    exact (Finset.card_le_card sub).trans (C.size _).le
  · have eq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [eq]
    simp [componentSupport]

private theorem component_heavy_global {f : V → J}
    (hA : Oriented A) (h : CoreRules A (TransArc q) s)
    (hr : TransitiveComponentRules A f q s) (hq : 0 < q)
    {S : Finset J} (hS : StrongOn (componentArc A f) S)
    (heavy : s < (componentSupport f S).card) : S = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro i
  by_contra hn
  obtain ⟨x,hx⟩ := hr.onto i
  obtain ⟨C,hxC⟩ := h.avoid x
  obtain ⟨j,hj⟩ := hr.omitted C
  have eq : j = i := (hj x hxC).symm.trans hx
  have hc := component_weight_in_card hA hr hq C hj (show j ∉ S by rwa [eq]) hS
  omega

omit [Fintype V] [Fintype J] [DecidableEq V] [DecidableEq J] in
private theorem component_complete {f : V → J}
    (apart : ∀ x y, f x ≠ f y → Adj A x y) (onto : Function.Surjective f) :
    Complete (componentArc A f) := by
  intro i j ne
  obtain ⟨x,hx⟩ := onto i
  obtain ⟨y,hy⟩ := onto j
  have nn : f x ≠ f y := by simpa [hx,hy] using ne
  rcases apart x y nn with h | h
  · exact Or.inl ⟨ne,x,y,hx,hy,h⟩
  · exact Or.inr ⟨ne.symm,y,x,hy,hx,h⟩

private theorem component_support_erase (f : V → J) (i : J) :
    componentSupport f (Finset.univ.erase i) = (componentSupport f {i})ᶜ := by
  classical
  ext x
  simp [componentSupport_mem]

private theorem component_at_least_three {f : V → J}
    (small : ∀ i, (componentSupport f {i}).card ≤ s)
    (hsize : 2*s < Fintype.card V) : 3 ≤ Fintype.card J := by
  classical
  let R (i : J) := componentSupport f {i}
  have eq : Finset.univ.biUnion R = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    exact Finset.mem_biUnion.mpr ⟨f x,Finset.mem_univ _,(componentSupport_mem f).mpr
      (Finset.mem_singleton_self _)⟩
  have dis : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint R := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ne ((Finset.mem_singleton.mp ((componentSupport_mem f).mp hx)).symm.trans
      (Finset.mem_singleton.mp ((componentSupport_mem f).mp hy)))
  have ub : Fintype.card V ≤ Fintype.card J*s := by
    rw [← Finset.card_univ,← eq,Finset.card_biUnion dis]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset J))
      (f := fun i => (R i).card) (g := fun _ => s) (fun i _ => small i)
    simpa using h
  by_contra h'
  have hb : Fintype.card J*s ≤ 2*s := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem component_strong_delete_impossible {f : V → J}
    (hA : Oriented A) (h : CoreRules A (TransArc q) s)
    (hr : TransitiveComponentRules A f q s) (hq : 0 < q)
    (hsz : 2*s < Fintype.card V) {i : J}
    (hstr : StrongOn (componentArc A f) (Finset.univ.erase i)) : False := by
  classical
  have hn : i ∉ (Finset.univ.erase i : Finset J) := Finset.notMem_erase i _
  obtain ⟨x,hx⟩ := hr.onto i
  obtain ⟨C,hxC⟩ := h.avoid x
  obtain ⟨j,hj⟩ := hr.omitted C
  have eq : j = i := (hj x hxC).symm.trans hx
  have hcard := component_weight_in_card hA hr hq C hj (show j ∉ Finset.univ.erase i by rwa [eq]) hstr
  rw [component_support_erase,Finset.card_compl] at hcard
  have small := hr.small i
  omega

omit [Fintype J] [DecidableEq J] in
private theorem semicomplete_walk_total {D : J → J → Prop} (hc : Complete D) (x y : J) :
    Relation.ReflTransGen D x y ∨ Relation.ReflTransGen D y x := by
  classical
  by_cases eq : x = y
  · exact Or.inl (eq ▸ Relation.ReflTransGen.refl)
  · rcases hc x y eq with h | h
    · exact Or.inl (.single h)
    · exact Or.inr (.single h)

omit [DecidableEq J] in
private theorem semicomplete_poles {D : J → J → Prop} (hc : Complete D) (hn : Nonempty J) :
    (∃ o : J, ∀ x, Relation.ReflTransGen D o x) ∧
    (∃ p : J, ∀ x, Relation.ReflTransGen D x p) := by
  classical
  have hne : (Finset.univ : Finset J).Nonempty := Finset.univ_nonempty
  constructor
  · let S (o : J) := Finset.univ.filter (fun x => Relation.ReflTransGen D o x)
    have mem (o x : J) : x ∈ S o ↔ Relation.ReflTransGen D o x := by simp [S]
    obtain ⟨o,_,hmax⟩ := Finset.exists_max_image _ (fun j => (S j).card) hne
    refine ⟨o,?_⟩
    intro x
    by_contra hx
    have rev := (semicomplete_walk_total hc o x).resolve_left hx
    have sub : S o ⊆ S x := fun z hz => (mem x z).mpr (rev.trans ((mem o z).mp hz))
    have eq := Finset.eq_of_subset_of_card_le sub (hmax x (Finset.mem_univ _))
    exact hx ((mem o x).mp (eq.symm ▸ ((mem x x).mpr .refl)))
  · let S (p : J) := Finset.univ.filter (fun x => Relation.ReflTransGen D x p)
    have mem (p x : J) : x ∈ S p ↔ Relation.ReflTransGen D x p := by simp [S]
    obtain ⟨p,_,hmax⟩ := Finset.exists_max_image _ (fun j => (S j).card) hne
    refine ⟨p,?_⟩
    intro x
    by_contra hx
    have rev := (semicomplete_walk_total hc x p).resolve_left hx
    have sub : S p ⊆ S x := fun z hz => (mem x z).mpr (((mem p z).mp hz).trans rev)
    have eq := Finset.eq_of_subset_of_card_le sub (hmax x (Finset.mem_univ _))
    exact hx ((mem p x).mp (eq.symm ▸ ((mem x x).mpr .refl)))

private noncomputable def reachesTo (D : J → J → Prop) (o : J) : Finset J := by
  classical
  exact Finset.univ.filter (fun x => Relation.ReflTransGen D x o)

private noncomputable def reachesFrom (D : J → J → Prop) (p : J) : Finset J := by
  classical
  exact Finset.univ.filter (fun x => Relation.ReflTransGen D p x)

omit [DecidableEq J] in
private theorem reachesTo_mem {D : J → J → Prop} {o x : J} :
    x ∈ reachesTo D o ↔ Relation.ReflTransGen D x o := by
  classical
  simp [reachesTo]

omit [DecidableEq J] in
private theorem reachesFrom_mem {D : J → J → Prop} {p x : J} :
    x ∈ reachesFrom D p ↔ Relation.ReflTransGen D p x := by
  classical
  simp [reachesFrom]

omit [DecidableEq J] in
private theorem walk_restrict_to {D : J → J → Prop} {o x y : J}
    (p : Relation.ReflTransGen D x y) (hy : Relation.ReflTransGen D y o) :
    Relation.ReflTransGen (arcOn D (reachesTo D o)) x y := by
  induction p with
  | refl => exact .refl
  | @tail z v p hv ih =>
    have hz : Relation.ReflTransGen D z o := .head hv hy
    exact (ih hz).tail ⟨reachesTo_mem.mpr hz,reachesTo_mem.mpr hy,hv⟩

omit [DecidableEq J] in
private theorem walk_restrict_from {D : J → J → Prop} {o x y : J}
    (p : Relation.ReflTransGen D x y) (hx : Relation.ReflTransGen D o x) :
    Relation.ReflTransGen (arcOn D (reachesFrom D o)) x y := by
  induction p with
  | refl => exact .refl
  | @tail z v p hv ih =>
    have hz := hx.trans p
    exact ih.tail ⟨reachesFrom_mem.mpr hz,reachesFrom_mem.mpr (hz.tail hv),hv⟩

omit [DecidableEq J] in
private theorem strong_reachesTo {D : J → J → Prop} {o : J}
    (ho : ∀ x, Relation.ReflTransGen D o x) : StrongOn D (reachesTo D o) := by
  intro x hx y hy
  exact walk_restrict_to ((reachesTo_mem.mp hx).trans (ho y)) (reachesTo_mem.mp hy)

omit [DecidableEq J] in
private theorem strong_reachesFrom {D : J → J → Prop} {p : J}
    (hp : ∀ x, Relation.ReflTransGen D x p) : StrongOn D (reachesFrom D p) := by
  intro x hx y hy
  exact walk_restrict_from ((hp x).trans (reachesFrom_mem.mp hy)) (reachesFrom_mem.mp hx)

/-- Glue the semicomplete quotient to the ordered-separator argument. -/
theorem transitive_core_component_bridge {f : V → J}
    (hA : Oriented A) (h : CoreRules A (TransArc q) s)
    (hr : TransitiveComponentRules A f q s) (hq : 2 ≤ q) (hs : 2 ≤ s)
    (ht : 0 < t) (hsize : Fintype.card V = q*s+t) :
    t ≤ 1 ∨ (q = 2 ∧ t = s ∧ ∃ g : V → Fin 3,
      (∀ i : Fin 3, (Finset.univ.filter (fun x => g x = i)).card = s) ∧
      (∀ x y, A x y ↔ Cycle3Arc (g x) (g y)) ∧ (arcs A).card = 3*(s*s)) := by
  classical
  let D := componentArc A f
  have hD : Complete D := component_complete hr.apart hr.onto
  have hloop (i : J) : ¬ D i i := fun h => h.1 rfl
  have hb : 2*s ≤ q*s := Nat.mul_le_mul_right _ hq
  have big : 2*s < Fintype.card V := by omega
  have jc : 3 ≤ Fintype.card J := component_at_least_three hr.small big
  have emptyDeletion : ¬ ∃ i : J, StrongOn D (Finset.univ.erase i) := by
    rintro ⟨i,hi⟩
    exact component_strong_delete_impossible hA h hr (by omega) big hi
  by_cases hStrong : StrongOn D Finset.univ
  · right
    have j3 : Fintype.card J = 3 := by
      by_contra hn
      exact emptyDeletion (semicomplete_strong_delete hD hloop hStrong (by omega))
    obtain ⟨e,he⟩ := (semicomplete_three_or_delete hD hloop hStrong j3).resolve_left emptyDeletion
    let g : V → Fin 3 := fun x => e.symm (f x)
    have hc : ∀ i j, D i j ↔ Cycle3Arc (e.symm i) (e.symm j) := by
      intro i j
      simpa only [e.apply_symm_apply,Cycle3Arc] using he (e.symm i) (e.symm j)
    have cross (x y : V) (hxy : Cycle3Arc (g x) (g y)) : A x y := by
      have dd : D (f x) (f y) := (hc _ _).mpr hxy
      rcases hr.apart x y dd.1 with h | h
      · exact h
      · have rev : D (f y) (f x) := ⟨dd.1.symm,y,x,rfl,rfl,h⟩
        exact (cycle3_tournament.1.2 _ _ hxy ((hc _ _).mp rev)).elim
    have ub : Fintype.card V ≤ 3*s := by
      have all : Finset.univ.biUnion (fun i => componentSupport f {i}) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro x
        exact Finset.mem_biUnion.mpr ⟨f x,Finset.mem_univ _,
          (componentSupport_mem f).mpr (Finset.mem_singleton_self _)⟩
      rw [← Finset.card_univ,← all]
      exact (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (g := fun _ => s) (fun i _ => hr.small i))).trans
          (by simp [j3])
    have q2 : q = 2 := by
      by_contra ne
      have q3 : 3*s ≤ q*s := Nat.mul_le_mul_right _ (by omega)
      omega
    subst q
    have gonto : Function.Surjective g := e.symm.surjective.comp hr.onto
    have om (C : Copy A (TransArc 2) s) : ∃ i : Fin 3, ∀ x, x ∉ C.carrier → g x = i := by
      obtain ⟨j,hj⟩ := hr.omitted C
      exact ⟨e.symm j,fun x hx => congrArg e.symm (hj x hx)⟩
    obtain ⟨eq,sizes,rel,budget⟩ :=
      transitive_two_cyclic_exception hA h (by omega) hsize g gonto cross om
    exact ⟨rfl,eq,g,sizes,rel,budget⟩
  · left
    have small (S : Finset J) (hs' : StrongOn D S) :
        (componentSupport f S).card ≤ s := by
      by_contra hn
      exact hStrong ((component_heavy_global hA h hr (by omega) hs' (by omega)) ▸ hs')
    have jn : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨⟨o,ho⟩,⟨p,hp⟩⟩ := semicomplete_poles hD jn
    let S := reachesTo D o
    let T := reachesFrom D p
    have Bcut : ForwardCut A (componentSupport f S) := by
      intro x hx y hy
      have hy' : f y ∉ S := fun h => hy ((componentSupport_mem f).mpr h)
      have hx' : f x ∈ S := (componentSupport_mem f).mp hx
      have ne : f x ≠ f y := fun e => hy' (e ▸ hx')
      rcases hr.apart x y ne with h | h
      · exact h
      · have rev : D (f y) (f x) := ⟨ne.symm,y,x,rfl,rfl,h⟩
        exact (hy' (reachesTo_mem.mpr (.head rev (reachesTo_mem.mp hx')))).elim
    have Tcut : ForwardCut A (componentSupport f T)ᶜ := by
      intro x hx y hy
      have hx' : f x ∉ T := fun h => Finset.mem_compl.mp hx ((componentSupport_mem f).mpr h)
      have hy' : f y ∈ T := (componentSupport_mem f).mp (not_not.mp (Finset.mem_compl.not.mp hy))
      have ne : f x ≠ f y := fun e => hx' (e.symm ▸ hy')
      rcases hr.apart x y ne with h | h
      · exact h
      · have rev : D (f y) (f x) := ⟨ne.symm,y,x,rfl,rfl,h⟩
        exact (hx' (reachesFrom_mem.mpr ((reachesFrom_mem.mp hy').tail rev))).elim
    obtain ⟨x,hx⟩ := hr.onto o
    obtain ⟨y,hy⟩ := hr.onto p
    obtain ⟨C,hxC⟩ := h.avoid x
    obtain ⟨E,hyE⟩ := h.avoid y
    obtain ⟨i,hi⟩ := hr.omitted C
    obtain ⟨j,hj⟩ := hr.omitted E
    have eqo : i = o := (hi x hxC).symm.trans hx
    have eqp : j = p := (hj y hyE).symm.trans hy
    have omitC : C.carrierᶜ ⊆ componentSupport f S := by
      intro z hz
      apply (componentSupport_mem f).mpr
      rw [hi z (Finset.mem_compl.mp hz),eqo]
      exact reachesTo_mem.mpr .refl
    have omitE : E.carrierᶜ ⊆ componentSupport f T := by
      intro z hz
      apply (componentSupport_mem f).mpr
      rw [hj z (Finset.mem_compl.mp hz),eqp]
      exact reachesFrom_mem.mpr .refl
    exact transitive_two_end_pieces hA h hq (by omega) hsize Bcut Tcut
      (small _ (strong_reachesTo ho)) (small _ (strong_reachesFrom hp)) C E omitC omitE

end OrientedBlowup

