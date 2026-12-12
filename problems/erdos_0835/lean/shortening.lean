module

public import problems.erdos_0835.lean.transversal

/-!
# Shortening a coloring in Erdős 835

For even k, colorability of J(2k-2,k-1) with k+1 colors suffices.
We add a point by assigning the missing color at each star. On the link
of a smaller set, every color is a matching on an odd number of points.
Complement within the enlarged ground set and repeat.
-/

@[expose] public section

namespace Erdos835.Shortening
open Finset

variable {α : Type*} [LinearOrder α] {k r : ℕ} {V : Finset α}
variable {c : Finset α → Fin (k+1)}

/-- Only values on r-subsets of V matter. The palette has k+1 colors. -/
def Proper (V : Finset α) (r : ℕ) (c : Finset α → Fin (k+1)) : Prop :=
  ∀ U ⊆ V, U.card + 1 = r →
    Set.InjOn (fun x => c (insert x U)) (↑(V \ U) : Set α)

private lemma odd_unmatched (S : Finset α) (hs : S.card % 2 = 1)
    (p : α → α → Prop) (sym : ∀ a b, p a b → p b a)
    (uniq : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, p a b → p a d → b = d)
    (loop : ∀ a, ¬p a a) :
    ∃ a ∈ S, ∀ b ∈ S, ¬p a b := by
  by_contra! h
  have hex : ∀ a, ∃ b, (a ∈ S → b ∈ S ∧ p a b) ∧ (a ∉ S → b = a) := by
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨b,hb,hp⟩ := h a ha
      exact ⟨b, fun _ => ⟨hb,hp⟩, fun hn => False.elim (hn ha)⟩
    · exact ⟨a, fun hy => False.elim (ha hy), fun _ => rfl⟩
  choose f hf using hex
  have inv (a : α) : f (f a) = a := by
    by_cases ha : a ∈ S
    · obtain ⟨hb,hp⟩ := (hf a).1 ha
      exact uniq _ hb _ ((hf _).1 hb).1 _ ha ((hf _).1 hb).2 (sym _ _ hp)
    · rw [(hf a).2 ha, (hf a).2 ha]
  let g : Equiv.Perm α := ⟨f,f,inv,inv⟩
  have hne (a : α) (ha : a ∈ S) : g a ≠ a := by
    intro he
    have hp := ((hf a).1 ha).2
    change f a = a at he
    rw [he] at hp
    exact loop _ hp
  have hh := (half_props (σ := g) inv (β := S) (fun a ha => ((hf a).1 ha).1) hne).2
  omega

private lemma missing (hv : V.card + 1 = r + k) (hc : Proper V r c) :
    ∃ m : Finset α → Fin (k+1), ∀ U ⊆ V, U.card + 1 = r →
      ∀ i, m U = i ↔ ∀ x ∈ V \ U, c (insert x U) ≠ i := by
  have hex : ∀ U : Finset α, ∃ j : Fin (k+1), U ⊆ V → U.card + 1 = r →
      ∀ i, j = i ↔ ∀ x ∈ V \ U, c (insert x U) ≠ i := by
    intro U
    by_cases h : U ⊆ V ∧ U.card + 1 = r
    · let W := (V \ U).image (fun x => c (insert x U))
      have hw : W.card = k := by
        unfold W
        rw [card_image_of_injOn (hc _ h.1 h.2), card_sdiff_of_subset h.1]
        omega
      have hw' : (univ \ W).card = 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hw]
        omega
      obtain ⟨j,hj⟩ := card_eq_one.mp hw'
      refine ⟨j, fun _ _ i => ?_⟩
      have hiff : i ∈ univ \ W ↔ i ∈ ({j} : Finset _) := by rw [hj]
      simpa [W, eq_comm] using hiff.symm
    · exact ⟨0, fun hs hu => False.elim (h ⟨hs,hu⟩)⟩
  choose m hm using hex
  exact ⟨m,hm⟩

private lemma link (hv : V.card + 1 = r + k) (hev : k % 2 = 0)
    (hc : Proper V r c) {m : Finset α → Fin (k+1)}
    (hm : ∀ U ⊆ V, U.card + 1 = r →
      ∀ i, m U = i ↔ ∀ x ∈ V \ U, c (insert x U) ≠ i)
    {D : Finset α} (hd : D ⊆ V) (hr : D.card + 2 = r) :
    Set.InjOn (fun a => m (insert a D)) (↑(V \ D) : Set α) := by
  have hs : (V \ D).card = k+1 := by rw [card_sdiff_of_subset hd]; omega
  have hall : (V \ D).image (fun a => m (insert a D)) = univ := by
    apply eq_univ_of_forall
    intro i
    let p : α → α → Prop := fun a b => b ≠ a ∧ c (insert b (insert a D)) = i
    have hsym (a b : α) (h : p a b) : p b a :=
      ⟨Ne.symm h.1, by rw [insert_comm]; exact h.2⟩
    have hu : ∀ a ∈ V \ D, ∀ b ∈ V \ D, ∀ d ∈ V \ D, p a b → p a d → b = d := by
      intro a ha b hb d hd' h1 h2
      have hsub := insert_subset (mem_sdiff.mp ha).1 hd
      have hcard : (insert a D).card + 1 = r := by
        rw [card_insert_of_notMem (mem_sdiff.mp ha).2]; omega
      apply hc _ hsub hcard (x₁ := b) (x₂ := d)
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, by simp [h1.1,(mem_sdiff.mp hb).2]⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hd').1, by simp [h2.1,(mem_sdiff.mp hd').2]⟩
      · exact h1.2.trans h2.2.symm
    obtain ⟨a,ha,hne⟩ := odd_unmatched (V \ D) (by omega) p hsym hu (fun _ h => h.1 rfl)
    refine mem_image.mpr ⟨a,ha,?_⟩
    apply (hm _ (insert_subset (mem_sdiff.mp ha).1 hd)
      (by rw [card_insert_of_notMem (mem_sdiff.mp ha).2]; omega) i).mpr
    intro b hb e
    rw [sdiff_insert] at hb
    exact hne _ (mem_erase.mp hb).2 ⟨(mem_erase.mp hb).1,e⟩
  rw [← card_image_iff, hall, card_univ, Fintype.card_fin, hs]


/-- Add a point when each star misses one color and the palette size is odd. -/
theorem extend (hv : V.card + 1 = r + k) (hev : k % 2 = 0)
    (hc : Proper V r c) (a : α) (ha : a ∉ V) :
    ∃ d : Finset α → Fin (k+1), Proper (insert a V) r d ∧ ∀ B ⊆ V, d B = c B := by
  obtain ⟨m,hm⟩ := missing hv hc
  let d := fun B : Finset α => if a ∈ B then m (B.erase a) else c B
  refine ⟨d, ?_, fun B hb => ite_eq_right (fun h => ha (hb h))⟩
  intro U hu hr x hx y hy he
  change d (insert x U) = d (insert y U) at he
  have hx' := mem_sdiff.mp hx
  have hy' := mem_sdiff.mp hy
  by_cases hau : a ∈ U
  · have hs : U.erase a ⊆ V := by
      intro b hb
      exact (mem_insert.mp (hu (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
    have hc' : (U.erase a).card + 2 = r := by
      have := card_pos.mpr (show U.Nonempty from ⟨a,hau⟩)
      rw [card_erase_of_mem hau]; omega
    have hxne : x ≠ a := fun e => hx'.2 (e.symm ▸ hau)
    have hyne : y ≠ a := fun e => hy'.2 (e.symm ▸ hau)
    have hxx : x ∈ V \ U.erase a := mem_sdiff.mpr
      ⟨(mem_insert.mp hx'.1).resolve_left hxne, fun h => hx'.2 (mem_erase.mp h).2⟩
    have hyy : y ∈ V \ U.erase a := mem_sdiff.mpr
      ⟨(mem_insert.mp hy'.1).resolve_left hyne, fun h => hy'.2 (mem_erase.mp h).2⟩
    simp only [d, mem_insert, hau, or_true, ite_true, erase_insert_of_ne hxne,
      erase_insert_of_ne hyne] at he
    exact link hv hev hc hm hs hc' hxx hyy he
  · have hs : U ⊆ V := by
      intro b hb
      exact (mem_insert.mp (hu hb)).resolve_left (fun e => hau (e ▸ hb))
    have hmiss := (hm _ hs hr (m U)).mp rfl
    have hor (z : α) (hz : z ∈ insert a V ∧ z ∉ U) :
        (z = a ∧ d (insert z U) = m U) ∨ (z ∈ V \ U ∧ d (insert z U) = c (insert z U)) := by
      rcases mem_insert.mp hz.1 with h | h
      · subst z; exact .inl ⟨rfl, by simp [d, erase_insert hau]⟩
      · have hn : a ≠ z := fun e => ha (e.symm ▸ h)
        exact .inr ⟨mem_sdiff.mpr ⟨h,hz.2⟩, by simp [d, hn, hau]⟩
    rcases hor x hx' with ⟨rfl,ex⟩ | ⟨h1,ex⟩ <;>
      rcases hor y hy' with ⟨rfl,ey⟩ | ⟨h2,ey⟩ <;> simp only [ex,ey] at he
    · rfl
    · exact False.elim (hmiss _ h2 he.symm)
    · exact False.elim (hmiss _ h1 he)
    · exact hc U hs hr h1 h2 he

private lemma tops (hc : Proper V r c) {U : Finset α} (hu : U ⊆ V)
    (hr : U.card = r+1) : Set.InjOn (fun a => c (U.erase a)) (↑U : Set α) := by
  intro x hx y hy e
  change x ∈ U at hx
  change y ∈ U at hy
  by_contra hn
  let W := (U.erase x).erase y
  have hy' : y ∈ U.erase x := mem_erase.mpr ⟨Ne.symm hn,hy⟩
  have hx' : x ∈ U.erase y := mem_erase.mpr ⟨hn,hx⟩
  have hs : W ⊆ V := (erase_subset _ _).trans ((erase_subset _ _).trans hu)
  have hw : W.card + 1 = r := by
    have hp := card_pos.mpr (show (U.erase x).Nonempty from ⟨y,hy'⟩)
    unfold W
    rw [card_erase_of_mem hy',card_erase_of_mem hx,hr]
    rw [card_erase_of_mem hx] at hp
    omega
  have hxw : x ∈ V \ W := mem_sdiff.mpr ⟨hu hx, by simp [W]⟩
  have hyw : y ∈ V \ W := mem_sdiff.mpr ⟨hu hy, by simp [W]⟩
  apply hn
  apply hc W hs hw hxw hyw
  change c (insert x W) = c (insert y W)
  have ex : insert x W = U.erase y := by unfold W; rw [erase_right_comm, insert_erase hx']
  rw [ex, show insert y W = U.erase x from insert_erase hy']
  exact e.symm

private lemma dual (hc : Proper V r c) {s : ℕ} (h : V.card = r+s) :
    Proper V s (fun U => c (V \ U)) := by
  intro U hu hr x hx y hy he
  have hs : (V \ U).card = r+1 := by rw [card_sdiff_of_subset hu]; omega
  apply tops hc sdiff_subset hs hx hy
  simpa only [sdiff_insert] using he


private lemma to_property {d : Finset (Fin (2*k)) → Fin (k+1)} (hd : Proper univ k d) :
    Property k := by
  let f := fun B : {s : Finset (Fin (2*k)) // s.card = k} => d B.val
  refine ⟨f, fun A ha => ?_⟩
  have hall : A.image (fun a => d (A.erase a)) = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_image_of_injOn (tops hd (subset_univ _) ha), card_univ, Fintype.card_fin, ha]
  apply eq_univ_of_forall
  intro i
  obtain ⟨a,ha',hi⟩ := mem_image.mp (show i ∈ A.image (fun a => d (A.erase a)) by
    rw [hall]; exact mem_univ _)
  have he : (A.erase a).card = k := by rw [card_erase_of_mem ha',ha]; omega
  exact mem_image.mpr ⟨⟨A.erase a, he⟩, mem_filter.mpr
    ⟨mem_univ _,erase_ssubset ha'⟩,hi⟩

/-- With two specified points a,b removed, no extra compatibility conditions
are needed on the coloring of the remaining (k-1)-sets. -/
theorem property_iff_short (hk : 2 ≤ k) (hev : k % 2 = 0)
    {a b : Fin (2*k)} (hab : a ≠ b) :
    Property k ↔ ∃ c : Finset (Fin (2*k)) → Fin (k+1),
      Proper ((univ.erase a).erase b) (k-1) c := by
  let W := (univ : Finset (Fin (2*k))).erase a
  let V := W.erase b
  have hb : b ∈ W := mem_erase.mpr ⟨Ne.symm hab, mem_univ _⟩
  have hna : a ∉ W := notMem_erase _ _
  have hn : a ∉ V := fun h => hna (mem_erase.mp h).2
  have hw : W.card + 1 = 2*k := by
    unfold W
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  have hv : V.card + 1 = W.card := by
    unfold V
    rw [card_erase_of_mem hb]; omega
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun B => colExt c (insert a B), ?_⟩
    change Proper V (k-1) _
    intro U hu hr x hx y hy he
    have hx' := mem_sdiff.mp hx
    have hy' := mem_sdiff.mp hy
    have ha : a ∉ U := fun h => hn (hu h)
    have hax : a ≠ x := fun e => hn (e.symm ▸ hx'.1)
    have hay : a ≠ y := fun e => hn (e.symm ▸ hy'.1)
    have hcx : (insert a (insert x U)).card = k := by
      rw [card_insert_of_notMem (by simp [hax, ha]), card_insert_of_notMem hx'.2]; omega
    have hcy : (insert a (insert y U)).card = k := by
      rw [card_insert_of_notMem (by simp [hay, ha]), card_insert_of_notMem hy'.2]; omega
    by_contra hne
    refine colExt_ne hc hcx hcy ?_ ?_ he
    · intro e
      have h : x ∈ insert a (insert y U) := e ▸ mem_insert_of_mem (mem_insert_self _ _)
      simp [Ne.symm hax,hne,hx'.2] at h
    · have h : insert a (insert x U) ∪ insert a (insert y U) =
          insert y (insert a (insert x U)) := by ext; simp
      rw [h,card_insert_of_notMem (by simp [Ne.symm hay,Ne.symm hne,hy'.2]),hcx]
  · rintro ⟨c,hc⟩
    change Proper V (k-1) c at hc
    obtain ⟨d,hd,_⟩ := extend (by omega) hev hc b (notMem_erase _ _)
    change Proper (insert b (W.erase b)) (k-1) d at hd
    rw [insert_erase hb] at hd
    have hdual := dual hd (s := k) (by omega)
    obtain ⟨e,he,_⟩ := extend (by omega) hev hdual a hna
    change Proper (insert a (univ.erase a)) k e at he
    rw [insert_erase (mem_univ _)] at he
    exact to_property he

end Erdos835.Shortening

#print axioms Erdos835.Shortening.extend
#print axioms Erdos835.Shortening.property_iff_short
