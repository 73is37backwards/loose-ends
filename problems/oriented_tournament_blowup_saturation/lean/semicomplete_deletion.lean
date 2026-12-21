module

public import problems.prime_tournament_blowup_saturation.lean.core

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop}

def arcOn (A : V → V → Prop) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ A x y

def StrongOn (A : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (arcOn A S) x y

omit [Fintype V] [DecidableEq V] in
private theorem walkOf_subset {S T : Finset V} (h : S ⊆ T) {x y : V}
    (p : Relation.ReflTransGen (arcOn A S) x y) :
    Relation.ReflTransGen (arcOn A T) x y :=
  Relation.ReflTransGen.mono (fun _ _ hp => ⟨h hp.1,h hp.2.1,hp.2.2⟩) _ _ p

omit [Fintype V] in
private theorem strongOf_mixed {S : Finset V} {v a b : V}
    (hS : StrongOn A S) (ha : a ∈ S) (hb : b ∈ S)
    (hav : A a v) (hvb : A v b) : StrongOn A (insert v S) := by
  let T := insert v S
  have haT : a ∈ T := Finset.mem_insert_of_mem ha
  have hbT : b ∈ T := Finset.mem_insert_of_mem hb
  have hvT : v ∈ T := Finset.mem_insert_self _ _
  have sub : S ⊆ T := fun _ h => Finset.mem_insert_of_mem h
  have pin : Relation.ReflTransGen (arcOn A T) a v := .single ⟨haT,hvT,hav⟩
  have pout : Relation.ReflTransGen (arcOn A T) v b := .single ⟨hvT,hbT,hvb⟩
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with hx | hx <;>
    rcases Finset.mem_insert.mp hy with hy | hy
  · subst x
    subst y
    exact .refl
  · subst x
    exact pout.trans (walkOf_subset sub (hS b hb y hy))
  · subst y
    exact (walkOf_subset sub (hS x hx a ha)).trans pin
  · exact walkOf_subset sub (hS x hx y hy)

omit [Fintype V] in
private theorem strongOf_bridge {S : Finset V} {a b : V}
    (hn : S.Nonempty) (ha : ∀ x ∈ S, A x a) (hb : ∀ x ∈ S, A b x) (hab : A a b) :
    StrongOn A (insert a (insert b S)) := by
  obtain ⟨u,hu⟩ := hn
  let T := insert a (insert b S)
  have haT : a ∈ T := Finset.mem_insert_self _ _
  have hbT : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have sub : S ⊆ T := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have toA (x : V) (hx : x ∈ T) : Relation.ReflTransGen (arcOn A T) x a := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact .refl
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (Relation.ReflTransGen.single ⟨hbT,sub hu,hb u hu⟩).tail ⟨sub hu,haT,ha u hu⟩
    · exact .single ⟨sub hx,haT,ha x hx⟩
  have fromB (y : V) (hy : y ∈ T) : Relation.ReflTransGen (arcOn A T) b y := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (Relation.ReflTransGen.single ⟨hbT,sub hu,hb u hu⟩).tail ⟨sub hu,haT,ha u hu⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact .refl
    · exact .single ⟨hbT,sub hy,hb y hy⟩
  intro x hx y hy
  exact ((toA x hx).tail ⟨haT,hbT,hab⟩).trans (fromB y hy)

omit [Fintype V] [DecidableEq V] in
private theorem walk_cross_cut {P : V → Prop} {x y : V}
    (p : Relation.ReflTransGen A x y) (hx : P x) (hy : ¬ P y) :
    ∃ a b, P a ∧ ¬ P b ∧ A a b := by
  classical
  induction p with
  | refl => exact (hy hx).elim
  | @tail z v p hv ih =>
    by_cases hz : P z
    · exact ⟨z,v,hz,hy,hv⟩
    · exact ih hz

omit [DecidableEq V] in
private theorem walk_univ {x y : V} (hs : StrongOn A Finset.univ) :
    Relation.ReflTransGen A x y :=
  Relation.ReflTransGen.mono (fun _ _ h => h.2.2) _ _
    (hs x (Finset.mem_univ _) y (Finset.mem_univ _))

omit [Fintype V] [DecidableEq V] in
private theorem trans_walk {x y : V}
    (h : ∀ a b c, A a b → A b c → A a c) (p : Relation.ReflTransGen A x y) :
    x = y ∨ A x y := by
  induction p with
  | refl => exact Or.inl rfl
  | @tail z v p hv ih =>
    rcases ih with rfl | h'
    · exact Or.inr hv
    · exact Or.inr (h _ _ _ h' hv)


omit [DecidableEq V] in
private theorem strong_triangle_of_nodigon (hcomp : Complete A)
    (hs : StrongOn A Finset.univ) (hn : 2 ≤ Fintype.card V)
    (hd : ¬ ∃ a b, A a b ∧ A b a) :
    ∃ a b c, A a b ∧ A b c ∧ A c a := by
  classical
  by_contra ht
  have tr (a b c : V) (hab : A a b) (hbc : A b c) : A a c := by
    have ne : a ≠ c := fun he => hd ⟨a,b,hab,he.symm ▸ hbc⟩
    rcases hcomp a c ne with h | h
    · exact h
    · exact (ht ⟨a,b,c,hab,hbc,h⟩).elim
  have hmany : 1 < (Finset.univ : Finset V).card :=
    by simpa using (show 1 < Fintype.card V by omega)
  obtain ⟨a,_,b,_,hne⟩ := Finset.one_lt_card.mp hmany
  have hab := (trans_walk tr (walk_univ (x := a) (y := b) hs)).resolve_left hne
  have hba := (trans_walk tr (walk_univ (x := b) (y := a) hs)).resolve_left hne.symm
  exact hd ⟨a,b,hab,hba⟩

private theorem strong_seed_exists (hcomp : Complete A) (hnl : ∀ x, ¬ A x x)
    (hs : StrongOn A Finset.univ) (hn : 3 ≤ Fintype.card V) :
    ∃ S : Finset V, 2 ≤ S.card ∧ S.card ≤ 3 ∧ StrongOn A S := by
  classical
  by_cases hd : ∃ a b, A a b ∧ A b a
  · obtain ⟨a,b,hab,hba⟩ := hd
    have ne : a ≠ b := fun he => hnl a (he.symm ▸ hab)
    let S : Finset V := {a,b}
    have ha : a ∈ S := by simp [S]
    have hb : b ∈ S := by simp [S]
    have hc : S.card = 2 := Finset.card_eq_two.mpr ⟨a,b,ne,rfl⟩
    refine ⟨S,by omega,by omega,?_⟩
    intro x hx y hy
    have alt {x : V} (hx : x ∈ S) : x = a ∨ x = b := by simpa [S] using hx
    rcases alt hx with rfl | rfl <;> rcases alt hy with rfl | rfl
    · exact .refl
    · exact .single ⟨ha,hb,hab⟩
    · exact .single ⟨hb,ha,hba⟩
    · exact .refl
  · obtain ⟨a,b,c,hab,hbc,hca⟩ := strong_triangle_of_nodigon hcomp hs (by omega) hd
    have hne (x y : V) (e : A x y) : x ≠ y := fun h => hnl x (h.symm ▸ e)
    have hab' := hne a b hab
    have hbc' := hne b c hbc
    have hca' := hne c a hca
    let S : Finset V := {a,b,c}
    have hc : S.card = 3 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem (by simp [hab',hca'.symm]),
        Finset.card_eq_two.mpr ⟨b,c,hbc',rfl⟩]
    refine ⟨S,by omega,by omega,?_⟩
    have eq : insert b (insert c ({a} : Finset V)) = S := by
      ext z
      simp [S,or_left_comm,or_comm]
    rw [eq.symm]
    apply strongOf_bridge (S := ({a} : Finset V))
    · exact ⟨a,Finset.mem_singleton_self _⟩
    · intro w hw
      rwa [Finset.mem_singleton.mp hw]
    · intro w hw
      rwa [Finset.mem_singleton.mp hw]
    · exact hbc

/-- A strongly connected semicomplete digraph of order at least four has a
    one-vertex deletion which is still strongly connected. -/
theorem semicomplete_strong_delete (hcomp : Complete A) (hnl : ∀ x, ¬ A x x)
    (hs : StrongOn A Finset.univ) (hn : 4 ≤ Fintype.card V) :
    ∃ v : V, StrongOn A (Finset.univ.erase v) := by
  classical
  let Pool : Finset (Finset V) := Finset.univ.filter
    (fun S : Finset V => 2 ≤ S.card ∧ S.card < Fintype.card V ∧ StrongOn A S)
  have inPool (S : Finset V) :
      S ∈ Pool ↔ 2 ≤ S.card ∧ S.card < Fintype.card V ∧ StrongOn A S := by simp [Pool]
  have np : Pool.Nonempty := by
    obtain ⟨S,h1,h2,h3⟩ := strong_seed_exists hcomp hnl hs (by omega)
    exact ⟨S,(inPool S).mpr ⟨h1,by omega,h3⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image Pool Finset.card np
  obtain ⟨hS2,hSlt,hSStrong⟩ := (inPool S).mp hS
  have outside : ∃ v : V, v ∉ S := by
    have lim : S.card < (Finset.univ : Finset V).card := by simpa using hSlt
    obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card lim
    exact ⟨v,hv⟩
  by_cases hnear : S.card+1 = Fintype.card V
  · obtain ⟨v,hv⟩ := outside
    have eq : S = Finset.univ.erase v := Finset.eq_of_subset_of_card_le
      (fun z hz => Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hz), Finset.mem_univ _⟩)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; omega)
    exact ⟨v,eq ▸ hSStrong⟩
  have noMix {v a b : V} (hv : v ∉ S) (ha : a ∈ S) (hb : b ∈ S)
      (hav : A a v) (hvb : A v b) : False := by
    have card : (insert v S).card = S.card+1 := Finset.card_insert_of_notMem hv
    have prop := (inPool (insert v S)).mpr
      ⟨by omega,by omega,strongOf_mixed hSStrong ha hb hav hvb⟩
    have hc := hmax _ prop
    omega
  let F (v : V) : Prop := v ∉ S ∧ ∀ z ∈ S, A z v
  let B (v : V) : Prop := v ∉ S ∧ ∀ z ∈ S, A v z
  have classify {v : V} (hv : v ∉ S) : F v ∨ B v := by
    by_cases hn' : ∃ a ∈ S, A a v
    · obtain ⟨a,ha,hav⟩ := hn'
      left
      refine ⟨hv,?_⟩
      intro b hb
      rcases hcomp b v (fun e => hv (e ▸ hb)) with h | h
      · exact h
      · exact (noMix hv ha hb hav h).elim
    · right
      refine ⟨hv,?_⟩
      intro b hb
      rcases hcomp b v (fun e => hv (e ▸ hb)) with h | h
      · exact (hn' ⟨b,hb,h⟩).elim
      · exact h
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨v,hv⟩ := outside
  obtain ⟨b,z,hbN,hzS,hbz⟩ := walk_cross_cut (P := fun w => w ∉ S)
    (walk_univ (x := v) (y := u) hs) hv (not_not.mpr hu)
  have hbB : B b := by
    rcases classify hbN with h | h
    · exact (noMix hbN hu (not_not.mp hzS) (h.2 u hu) hbz).elim
    · exact h
  have hbNot : ¬ (b ∈ S ∨ F b) := by
    rintro (hb | hb)
    · exact hbN hb
    · exact noMix hbN hu hu (hb.2 u hu) (hbB.2 u hu)
  obtain ⟨a,d,ha,hd,had⟩ := walk_cross_cut (P := fun w => w ∈ S ∨ F w)
    (walk_univ (x := u) (y := b) hs) (Or.inl hu) hbNot
  have hdN : d ∉ S := fun h => hd (Or.inl h)
  have hdB : B d := (classify hdN).resolve_left (fun h => hd (Or.inr h))
  have haF : F a := ha.resolve_left
    (fun haS => noMix hdN haS hu had (hdB.2 u hu))
  have ne : a ≠ d := fun he => hd (Or.inr (he ▸ haF))
  have card : (insert a (insert d S)).card = S.card+2 := by
    rw [Finset.card_insert_of_notMem (by simp [ne,haF.1]),
      Finset.card_insert_of_notMem hdN]
  have hgrow := strongOf_bridge (A := A) (S := S) ⟨u,hu⟩ haF.2 hdB.2 had
  have hall : S.card+2 = Fintype.card V := by
    have up := Finset.card_le_univ (insert a (insert d S))
    rw [card] at up
    by_contra hn'
    have hm := (inPool (insert a (insert d S))).mpr ⟨by omega,by omega,hgrow⟩
    have hbad := hmax _ hm
    omega
  let T := S.erase u
  have hTc : T.card+1 = S.card := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hu]
    omega
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : T ⊆ S := Finset.erase_subset _ _
  have grow := strongOf_bridge (A := A) (S := T) hT
    (fun x hx => haF.2 x (hsub hx)) (fun x hx => hdB.2 x (hsub hx)) had
  have eq : insert a (insert d T) = Finset.univ.erase u := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact fun he => haF.1 (he.symm ▸ hu)
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact fun he => hdN (he.symm ▸ hu)
      · exact (Finset.mem_erase.mp hx).1
    · have haN : a ∉ insert d T := fun ha => (Finset.mem_insert.mp ha).elim ne
        (fun ha => haF.1 (hsub ha))
      have hdT : d ∉ T := fun h => hdN (hsub h)
      rw [Finset.card_insert_of_notMem haN,Finset.card_insert_of_notMem hdT,
        Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
      omega
  exact ⟨u,eq ▸ grow⟩


/-- In order three the only strongly connected semicomplete exception
    to one-vertex deletion is the directed 3-cycle. -/
theorem semicomplete_three_or_delete (hcomp : Complete A) (hnl : ∀ x, ¬ A x x)
    (hs : StrongOn A Finset.univ) (hn : Fintype.card V = 3) :
    (∃ v : V, StrongOn A (Finset.univ.erase v)) ∨
    ∃ e : Fin 3 ≃ V, ∀ i j,
      A (e i) (e j) ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  classical
  by_cases hd : ∃ a b, A a b ∧ A b a
  · left
    obtain ⟨a,b,hab,hba⟩ := hd
    have hn' : a ≠ b := fun he => hnl a (he.symm ▸ hab)
    let S : Finset V := {a,b}
    have hc : S.card = 2 := Finset.card_pair hn'
    have hlt : S.card < (Finset.univ : Finset V).card := by simp [hc,hn]
    obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have eq : S = Finset.univ.erase v := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        exact Finset.mem_erase.mpr ⟨fun e => hv (e ▸ hw),Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hn,hc]
    refine ⟨v,?_⟩
    rw [← eq]
    intro x hx y hy
    have alt {x : V} (hx : x ∈ S) : x = a ∨ x = b := by simpa [S] using hx
    rcases alt hx with rfl | rfl <;> rcases alt hy with rfl | rfl
    · exact .refl
    · exact .single ⟨hx,hy,hab⟩
    · exact .single ⟨hx,hy,hba⟩
    · exact .refl
  · right
    obtain ⟨a,b,c,hab,hbc,hca⟩ := strong_triangle_of_nodigon hcomp hs (by omega) hd
    have hab' : a ≠ b := fun he => hnl a (he.symm ▸ hab)
    have hbc' : b ≠ c := fun he => hnl b (he.symm ▸ hbc)
    have hca' : c ≠ a := fun he => hnl c (he.symm ▸ hca)
    let f : Fin 3 → V := fun i => if i = 0 then a else if i = 1 then b else c
    have hf : Function.Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f,hab',hab'.symm,hbc',hbc'.symm,hca',hca'.symm]
    have bf : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simpa using hn.symm⟩
    refine ⟨Equiv.ofBijective f bf,?_⟩
    intro i j
    change A (f i) (f j) ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
    have hba : ¬ A b a := fun h => hd ⟨a,b,hab,h⟩
    have hcb : ¬ A c b := fun h => hd ⟨b,c,hbc,h⟩
    have hac : ¬ A a c := fun h => hd ⟨c,a,hca,h⟩
    fin_cases i <;> fin_cases j <;>
      simp [f,hab,hbc,hca,hba,hcb,hac,hnl]

end OrientedBlowup


