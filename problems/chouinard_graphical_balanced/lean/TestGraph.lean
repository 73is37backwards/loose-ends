module
public import problems.chouinard_graphical_balanced.lean.MixedBound
public import problems.chouinard_graphical_balanced.lean.MatchingIso
public import Mathlib.Data.Fintype.Sigma
@[expose] public section
namespace Chouinard.TestGraph
open Finset
open scoped Classical

abbrev Key (m : Fin 3 → ℕ) := Σ k : Fin 3, Fin (m k)
abbrev Vertex (m s : Fin 3 → ℕ) := Σ k : Fin 3, Fin (m k) × Fin (s k)
def key {m s : Fin 3 → ℕ} (a : Vertex m s) : Key m := ⟨a.1,a.2.1⟩

noncomputable def fiber {n : ℕ} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n)
    (k : Key m) : Finset (Fin n) :=
  univ.map ⟨fun j : Fin (s k.1) => E ⟨k.1,k.2,j⟩,fun i j he => by
    have hh := E.injective he
    cases hh
    rfl⟩

theorem mem_fiber {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n) (k : Key m) (x : Fin n) :
    x ∈ fiber E k ↔ key (E.symm x)=k := by
  constructor
  · intro hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    change key (E.symm (E ⟨k.1,k.2,j⟩))=k
    rw [Equiv.symm_apply_apply]
    cases k
    rfl
  · intro hx
    rcases hz : E.symm x with ⟨i,a,b⟩
    rw [hz] at hx
    have he : x=E ⟨i,a,b⟩ := by rw [←hz,Equiv.apply_symm_apply]
    rw [he]
    change (⟨i,a⟩ : Key m)=k at hx
    subst k
    exact mem_map.mpr ⟨b,mem_univ _,rfl⟩

theorem card_fiber {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n) (k : Key m) :
    (fiber E k).card=s k.1 := by simp [fiber]

noncomputable def test {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n) : Graph n :=
  univ.biUnion (fun k : Key m => cliqueEdges (fiber E k))

theorem mem_test {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n) (e : Edge n) :
    e∈test E ↔ ∃ k : Key m,∀ x∈e.val,key (E.symm x)=k := by
  simp [test,Finset.mem_biUnion,mem_cliqueEdges,Finset.subset_iff,mem_fiber]

theorem card_test {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n) :
    (test E).card = ∑ k : Fin 3, m k * (s k).choose 2 := by
  unfold test
  rw [card_biUnion]
  · simp [card_cliqueEdges,card_fiber,Fintype.sum_sigma]
  · intro k hk l hl hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<e.val.card by rw [e.property]; decide)
    exact hne (((mem_fiber E k x).mp (mem_cliqueEdges.mp he hx)).symm.trans
      ((mem_fiber E l x).mp (mem_cliqueEdges.mp hf hx)))

def vperm {m s : Fin 3 → ℕ} (p : ∀ i, Equiv.Perm (Fin (m i))) :
    Equiv.Perm (Vertex m s) :=
  Equiv.sigmaCongrRight (fun i => Equiv.prodCongr (p i) (Equiv.refl _))

def kperm {m : Fin 3 → ℕ} (p : ∀ i, Equiv.Perm (Fin (m i))) :
    Equiv.Perm (Key m) := Equiv.sigmaCongrRight p

def perm {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n)
    (p : ∀ i, Equiv.Perm (Fin (m i))) : Equiv.Perm (Fin n) :=
  E.permCongr (vperm p)

theorem perm_key {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n)
    (p : ∀ i, Equiv.Perm (Fin (m i))) (x : Fin n) :
    key (E.symm (perm E p x))=kperm p (key (E.symm x)) := by
  change key (E.symm (E (vperm p (E.symm x))))=kperm p (key (E.symm x))
  rw [Equiv.symm_apply_apply]
  rfl

theorem perm_test {n} {m s : Fin 3 → ℕ} (E : Vertex m s ≃ Fin n)
    (p : ∀ i, Equiv.Perm (Fin (m i))) : relabel (perm E p) (test E) = test E := by
  rw [relabel_eq_map]
  apply eq_of_subset_of_card_le
  · intro f hf
    obtain ⟨e,he,rfl⟩ := mem_map.mp hf
    obtain ⟨k,hk⟩ := (mem_test E e).mp he
    apply (mem_test E _).mpr
    refine ⟨kperm p k,?_⟩
    intro y hy
    change y∈e.val.map (perm E p).toEmbedding at hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    rw [show (perm E p).toEmbedding x=perm E p x from rfl,perm_key,hk x hx]
  · simp

theorem two_perm {m : ℕ} {i j a b : Fin m}
    (hij : i≠j) (hab : a≠b) :
    ∃ p : Equiv.Perm (Fin m), p i=a ∧ p j=b := by
  let f : Fin 2 → Fin m := fun x => if x=0 then i else j
  let g : Fin 2 → Fin m := fun x => if x=0 then a else b
  have hf : Function.Injective f := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [f]
  have hg : Function.Injective g := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [g]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨p,by simpa [f,g] using hp 0,by simpa [f,g] using hp 1⟩

/-- Component permutations with two prescribed images. -/
theorem key_pair_perm {m : Fin 3 → ℕ} {i j : Fin 3} {a a' : Fin (m i)}
    {b b' : Fin (m j)} (hd : (⟨i,a⟩ : Key m)≠⟨j,b⟩)
    (hd' : (⟨i,a'⟩ : Key m)≠⟨j,b'⟩) :
    ∃ p : ∀ i, Equiv.Perm (Fin (m i)), p i a=a' ∧ p j b=b' := by
  by_cases h : i=j
  · subst j
    have hab : a≠b := fun he => hd (by rw [he])
    have hab' : a'≠b' := fun he => hd' (by rw [he])
    obtain ⟨q,hq₁,hq₂⟩ := two_perm hab hab'
    let p : ∀ k, Equiv.Perm (Fin (m k)) := fun k =>
      if he : i=k then he ▸ q else Equiv.refl _
    exact ⟨p,by simp [p,hq₁],by simp [p,hq₂]⟩
  · let p : ∀ k, Equiv.Perm (Fin (m k)) := fun k =>
      if he : i=k then he ▸ Equiv.swap a a'
      else if he : j=k then he ▸ Equiv.swap b b' else Equiv.refl _
    exact ⟨p,by simp [p],by simp [p,h]⟩

end Chouinard.TestGraph
