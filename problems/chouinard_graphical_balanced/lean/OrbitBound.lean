module
public import problems.chouinard_graphical_balanced.lean.OrbitLocal
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

noncomputable def incident {n} (U : Finset (Fin n)) : Graph n :=
  U.biUnion (fun v => univ.filter (fun e => v ∈ e.val))

theorem star_card_le {n} (v : Fin n) :
    ((univ : Graph n).filter (fun e => v ∈ e.val)).card ≤ n := by
  let f : Edge n ↪ Finset (Fin n) := ⟨Subtype.val,Subtype.val_injective⟩
  let V : Finset (Fin n) := univ
  have he : ((univ : Graph n).filter (fun e => v ∈ e.val)).map f =
      (V.powersetCard 2).filter ({v} ⊆ ·) := by
    ext x
    simp only [mem_map,mem_filter,mem_univ,true_and,mem_powersetCard,
      singleton_subset_iff]
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨⟨subset_univ _,e.property⟩,he⟩
    · rintro ⟨⟨_,hc⟩,he⟩
      exact ⟨⟨x,hc⟩,he,rfl⟩
  rw [← card_map f,he,card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simp)]
  simp [Nat.choose_one_right]

theorem incident_card_le {n} (U : Finset (Fin n)) : (incident U).card ≤ U.card*n := by
  unfold incident
  calc
    _ ≤ ∑ v ∈ U, ((univ : Graph n).filter (fun e => v∈e.val)).card := card_biUnion_le
    _ ≤ ∑ _v ∈ U, n := Finset.sum_le_sum (fun v _ => star_card_le v)
    _ = _ := by simp

theorem map_fixed_avoiding {n} (U : Finset (Fin n)) (T : Graph n)
    (hT : ∀ e∈T, e ∉ incident U)
    (p : Equiv.Perm (Fin n)) (hp : ∀ x∉U,p x=x) : T.map (edgePerm p).toEmbedding=T := by
  have fixed (e : Edge n) (he : e ∈ T) : edgePerm p e = e := by
    apply Subtype.ext
    change e.val.map p.toEmbedding = e.val
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      change p y ∈ e.val
      rw [hp y]
      · exact hy
      · intro hU
        apply hT e he
        exact mem_biUnion.mpr ⟨y,hU,by simpa using hy⟩
    · intro hx
      refine mem_map.mpr ⟨x,hx,hp x ?_⟩
      intro hU
      apply hT e he
      exact mem_biUnion.mpr ⟨x,hU,by simpa using hx⟩
  ext e
  constructor
  · intro hm
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hm
    simpa [fixed f hf] using hf
  · intro hm
    exact mem_map.mpr ⟨e,hm,fixed e hm⟩

theorem local_orbit_count {n t lam : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) {B T : Graph n}
    (hB : B ∈ D) (hT : T ⊆ B) (ht : T.card=t)
    {U : Finset (Fin n)} {v u w : Fin n} (hv : v∉U) (hu : u∈U) (hw : w∈U)
    (hAdj : Adj B v u) (hNon : ¬ Adj B v w)
    (avoids : ∀ e∈T,e∉incident U) : U.card ≤ lam := by
  let p (x : Fin n) := localPerm (Adj B v) u w x
  let f (x : Fin n) := relabel (p x) B
  have fix (x : Fin n) (hx : x∈U) (z : Fin n) (hz : z∉U) : p x z=z :=
    localPerm_fixed _ _ _ _ _ (fun h => hz (h.symm ▸ hu)) (fun h => hz (h.symm ▸ hw))
      (fun h => hz (h.symm ▸ hx))
  have maps : Set.MapsTo f (↑U) (↑(D.filter (T⊆·))) := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨(des.invariant _ B).mpr hB,?_⟩
    rw [show f x=relabel (p x) B by rfl,relabel_eq_map]
    have he := map_fixed_avoiding U T avoids (p x) (fix x hx)
    rw [← he]
    exact map_subset_map.mpr hT
  have inj : (↑U : Set (Fin n)).InjOn f := by
    intro x hx y hy he
    apply localPerm_distinct (Adj B v) hAdj hNon
    intro z
    have h₁ := adj_relabel (p x) B v (p x z)
    have h₂ := adj_relabel (p y) B v (p y z)
    rw [fix x hx v hv, localPerm_cancel] at h₁
    rw [fix y hy v hv, localPerm_cancel] at h₂
    change Adj (f x) v z ↔ Adj B v (p x z) at h₁
    change Adj (f y) v z ↔ Adj B v (p y z) at h₂
    rw [he] at h₁
    exact h₁.symm.trans h₂
  exact (card_le_card_of_injOn f maps inj).trans_eq (des.strength T ht)

/-- Every block has excess at most linear in the number of vertices. -/
theorem local_excess_bound {n t lam : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) {B : Graph n}
    (hB : B∈D) : B.card ≤ t+(lam+2)*n := by
  by_contra! h
  have hcard := card_le_univ B
  rw [card_edge] at hcard
  have hn2 : n.choose 2 ≤ n*n := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hn : lam+2 < n := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right n hn
    omega
  have hb := des.blockSize B hB
  have hproper : B ≠ univ := by
    intro he
    rw [he,card_univ,card_edge] at hb
    omega
  have hlam : 1 ≤ lam := by
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show t ≤ B.card by omega)
    have hh : B∈ D.filter (T⊆·) := mem_filter.mpr ⟨hB,hT⟩
    have hp := card_pos.mpr ⟨B,hh⟩
    rw [des.strength T ht] at hp
    omega
  obtain ⟨v,u,w,hAdj,hvw,hNon⟩ := pivot (card_pos.mp (by omega)) hproper
  have hvu := adj_ne hAdj
  have huw : u≠w := fun he => hNon (he ▸ hAdj)
  have he : ({u,w}:Finset (Fin n)) ⊆ univ.erase v := by
    intro x hx
    rcases (show x=u ∨ x=w by simpa using hx) with rfl|rfl
    · exact mem_erase.mpr ⟨Ne.symm hvu,mem_univ _⟩
    · exact mem_erase.mpr ⟨Ne.symm hvw,mem_univ _⟩
  obtain ⟨U,hUW,hU,hUcard⟩ := exists_subsuperset_card_eq he
    (show ({u,w}:Finset (Fin n)).card ≤ lam+1 by simp [huw]; omega)
    (show lam+1 ≤ (univ.erase v).card by rw [card_erase_of_mem (mem_univ _)]; simp; omega)
  have hInc := incident_card_le U
  rw [hUcard] at hInc
  have hTcard : t ≤ (B \ incident U).card := by
    have hi := card_le_card (inter_subset_left : incident U ∩ B ⊆ incident U)
    rw [card_sdiff]
    have hnn := Nat.mul_le_mul_right n (show lam+1 ≤ lam+2 by omega)
    omega
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hTcard
  have hu : u∈U := hUW (by simp)
  have hw : w∈U := hUW (by simp)
  have hv : v∉U := fun hh => (mem_erase.mp (hU hh)).1 rfl
  have ho := local_orbit_count des hB (fun e he => (mem_sdiff.mp (hT he)).1) ht hv hu hw hAdj hNon
      (fun e he => (mem_sdiff.mp (hT he)).2)
  omega

end Chouinard
