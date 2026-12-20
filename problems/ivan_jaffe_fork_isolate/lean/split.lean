module

public import problems.ivan_jaffe_fork_isolate.lean.basic
public import Mathlib.Data.Finset.Interval

/-! The decomposition across a separator and induction on the interval. -/

@[expose] public section


namespace VHat
open Finset
variable {α : Type*} [DecidableEq α]

theorem Sat.left_mem {L H : Finset α} {F : Finset (Finset α)} (h : Sat L H F) (lh : L ≤ H) :
    L ∈ F := by
  by_contra hn
  rcases h.new_roles (le_refl L) lh hn with ⟨p,hp,q,hq,z,hz,hf⟩ |
    ⟨b,hb,q,hq,z,hz,hf⟩ | ⟨b,hb,p,hp,q,hq,hf⟩
  · exact hf.2.2.2.1.2 (h.bounds z hz).1
  · exact hf.1.not_ge (h.bounds b hb).1
  · exact hf.2.2.2.1.1 (h.bounds b hb).1

theorem Sat.right_mem {L H : Finset α} {F : Finset (Finset α)} (h : Sat L H F) (lh : L ≤ H) :
    H ∈ F := by
  by_contra hn
  rcases h.new_roles lh (le_refl H) hn with ⟨p,hp,q,hq,z,hz,hf⟩ |
    ⟨b,hb,q,hq,z,hz,hf⟩ | ⟨b,hb,p,hp,q,hq,hf⟩
  · exact hf.1.not_ge (h.bounds p hp).2
  · exact hf.2.2.1.2 (h.bounds q hq).2
  · exact hf.2.2.2.1.2 (h.bounds b hb).2

omit [DecidableEq α] in
private theorem free_subset {F G : Finset (Finset α)} (R : F ⊆ G) (h : Free G) :
    Free F :=
  fun b hb p hp q hq z hz => h b (R hb) p (R hp) q (R hq) z (R hz)

theorem separator_mem {L S H : Finset α} {F : Finset (Finset α)} (h : Sat L H F)
    (ls : L ≤ S) (sh : S ≤ H) (comp : ∀ X ∈ F, X ≤ S ∨ S ≤ X) : S ∈ F := by
  by_contra hn
  rcases h.new_roles ls sh hn with ⟨p,hp,q,hq,z,hz,hf⟩ |
    ⟨b,hb,q,hq,z,hz,hf⟩ | ⟨b,hb,p,hp,q,hq,hf⟩
  · exact (comp z hz).elim hf.2.2.2.1.1 hf.2.2.2.1.2
  · exact (comp z hz).elim hf.2.2.2.2.1.1 hf.2.2.2.2.1.2
  · exact (comp b hb).elim hf.2.2.2.1.2 hf.2.2.2.1.1

def Below (F : Finset (Finset α)) (S : Finset α) := F.filter (fun X => X ≤ S)
def Above (F : Finset (Finset α)) (S : Finset α) := F.filter (fun X => S ≤ X)

omit [DecidableEq α] in
private theorem side_lo {a z S : Finset α} (ha : Inc a z) (hz : z ≤ S)
    (comp : a ≤ S ∨ S ≤ a) : a ≤ S :=
  comp.resolve_right (fun hs => ha.2 (hz.trans hs))

omit [DecidableEq α] in
private theorem side_hi {a z S : Finset α} (ha : Inc a z) (hz : S ≤ z)
    (comp : a ≤ S ∨ S ≤ a) : S ≤ a :=
  comp.resolve_left (fun hs => ha.1 (hs.trans hz))

theorem split_below {L S H : Finset α} {F : Finset (Finset α)} (h : Sat L H F)
    (sh : S ≤ H) (comp : ∀ X ∈ F, X ≤ S ∨ S ≤ X) : Sat L S (Below F S) := by
  refine ⟨?_, free_subset (filter_subset _ _) h.free, ?_⟩
  · intro X hX
    obtain ⟨hm,hs⟩ := mem_filter.mp hX
    exact ⟨(h.bounds X hm).1,hs⟩
  · intro X hl hs hn
    have nf : X ∉ F := fun hf => hn (mem_filter.mpr ⟨hf,hs⟩)
    obtain ⟨b,hb,p,hp,q,hq,z,hz,hf⟩ := notFree (h.maximal X hl (hs.trans sh) nf)
    have fullside : ∀ Y ∈ insert X F, Y ≤ S ∨ S ≤ Y := by
      intro Y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact Or.inl hs
      · exact comp Y hy
    have lz : z ≤ S := by
      rcases fullside z hz with hh | hh
      · exact hh
      rcases mem_insert.mp hb with rfl | x
      · exact False.elim (hf.2.2.2.1.2 (hs.trans hh))
      rcases mem_insert.mp hp with rfl | y
      · exact False.elim (hf.2.2.2.2.1.2 (hs.trans hh))
      rcases mem_insert.mp hq with rfl | w
      · exact False.elim (hf.2.2.2.2.2.2 (hs.trans hh))
      rcases mem_insert.mp hz with rfl | t
      · exact hs
      exact False.elim (h.free b x p y q w z t hf)
    have lift (Y : Finset α) (hY : Y ∈ insert X F) (hy : Y ≤ S) :
        Y ∈ insert X (Below F S) := by
      rcases mem_insert.mp hY with rfl | hm
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hm,hy⟩)
    exact fun ff => ff b (lift b hb (side_lo hf.2.2.2.1.symm lz (fullside b hb)))
      p (lift p hp (side_lo hf.2.2.2.2.1.symm lz (fullside p hp)))
      q (lift q hq (side_lo hf.2.2.2.2.2.symm lz (fullside q hq))) z (lift z hz lz) hf

theorem split_above {L S H : Finset α} {F : Finset (Finset α)} (h : Sat L H F)
    (ls : L ≤ S) (comp : ∀ X ∈ F, X ≤ S ∨ S ≤ X) : Sat S H (Above F S) := by
  refine ⟨?_, free_subset (filter_subset _ _) h.free, ?_⟩
  · intro X hX
    obtain ⟨hm,hs⟩ := mem_filter.mp hX
    exact ⟨hs,(h.bounds X hm).2⟩
  · intro X hs hu hn
    have nf : X ∉ F := fun hf => hn (mem_filter.mpr ⟨hf,hs⟩)
    obtain ⟨b,hb,p,hp,q,hq,z,hz,hf⟩ := notFree (h.maximal X (ls.trans hs) hu nf)
    have fullside : ∀ Y ∈ insert X F, Y ≤ S ∨ S ≤ Y := by
      intro Y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact Or.inr hs
      · exact comp Y hy
    have lz : S ≤ z := by
      rcases fullside z hz with hh | hh
      · rcases mem_insert.mp hb with rfl | x
        · exact False.elim (hf.2.2.2.1.1 (hh.trans hs))
        rcases mem_insert.mp hp with rfl | y
        · exact False.elim (hf.2.2.2.2.1.1 (hh.trans hs))
        rcases mem_insert.mp hq with rfl | w
        · exact False.elim (hf.2.2.2.2.2.1 (hh.trans hs))
        rcases mem_insert.mp hz with rfl | t
        · exact hs
        exact False.elim (h.free b x p y q w z t hf)
      · exact hh
    have lift (Y : Finset α) (hY : Y ∈ insert X F) (hy : S ≤ Y) :
        Y ∈ insert X (Above F S) := by
      rcases mem_insert.mp hY with rfl | hm
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hm,hy⟩)
    exact fun ff => ff b (lift b hb (side_hi hf.2.2.2.1.symm lz (fullside b hb)))
      p (lift p hp (side_hi hf.2.2.2.2.1.symm lz (fullside p hp)))
      q (lift q hq (side_hi hf.2.2.2.2.2.symm lz (fullside q hq))) z (lift z hz lz) hf

theorem split_card {L S H : Finset α} {F : Finset (Finset α)} (h : Sat L H F)
    (ls : L ≤ S) (sh : S ≤ H) (comp : ∀ X ∈ F, X ≤ S ∨ S ≤ X) :
    (Below F S).card + (Above F S).card = F.card + 1 := by
  rw [← card_union_add_card_inter]
  have hu : Below F S ∪ Above F S = F := by
    ext x; simp only [Below, Above, mem_union, mem_filter]
    constructor
    · tauto
    · intro hx; exact (comp x hx).imp (And.intro hx) (And.intro hx)
  have hi : Below F S ∩ Above F S = {S} := by
    ext x; simp only [Below, Above, mem_inter, mem_filter, mem_singleton]
    constructor
    · exact fun ⟨⟨_,h1⟩,_,h2⟩ => le_antisymm h1 h2
    · intro he
      subst x
      have hh := separator_mem h ls sh comp
      exact ⟨⟨hh,le_refl S⟩,hh,le_refl S⟩
  simp [hu,hi]

theorem endpoint_lower {L H : Finset α} {F : Finset (Finset α)} (h : Sat L H F)
    (lh : L < H) : 2 ≤ F.card := by
  calc
    2 = ({L,H} : Finset (Finset α)).card := by simp [lh.ne]
    _ ≤ F.card := card_le_card (by
      intro X hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h.left_mem lh.le
      · exact h.right_mem lh.le)

theorem dimension_two {L H : Finset α} {F : Finset (Finset α)} (h : Sat L H F)
    (lh : L ≤ H) (hd : H.card - L.card = 2) : F.card = 4 := by
  have full : Free (Icc L H) := by
    intro b hb p hp q hq z hz hf
    simp only [mem_Icc] at hb hp hq hz
    have lb : L < b := lt_of_le_of_ne hb.1 (fun e => hf.2.2.2.1.2 (e ▸ hz.1))
    have ph : p < H := lt_of_le_of_ne hp.2 (fun e => hf.2.2.1.2 (e ▸ hq.2))
    have h1 := card_lt_card lb
    have h2 := card_lt_card hf.1
    have h3 := card_lt_card ph
    omega
  have eq : F = Icc L H := by
    ext x; rw [mem_Icc]
    constructor
    · exact h.bounds x
    · intro ⟨hl,hu⟩
      by_contra hn
      apply h.maximal x hl hu hn
      exact free_subset (by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_Icc.mpr ⟨hl,hu⟩
        · exact mem_Icc.mpr (h.bounds y hy)) full
  rw [eq,card_Icc_finset lh,hd]; decide

/-- Ordinal splitting combines a sharp lower bound for inseparable families.
Intervals of dimension one contribute exactly the two endpoints as needed. -/
theorem lower_from_inseparable
    (core : ∀ L H : Finset α, ∀ F, Sat L H F → L ≤ H → ¬ Sep L H F →
      2 ≤ H.card - L.card → H.card - L.card + 2 ≤ F.card)
    (L H : Finset α) (F : Finset (Finset α)) (h : Sat L H F) (lh : L ≤ H)
    (hn : 2 ≤ H.card - L.card) : H.card - L.card + 2 ≤ F.card := by
  classical
  have P (n : ℕ) : ∀ L H : Finset α, ∀ F, Sat L H F → L ≤ H →
      H.card - L.card = n → 2 ≤ n → n+2 ≤ F.card := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L H F h lh hd hn
      by_cases hs : Sep L H F
      · obtain ⟨S,ls,sh,comp⟩ := hs
        have lcard := card_lt_card ls
        have hcard := card_lt_card sh
        have hlo := split_below h sh.le comp
        have hhi := split_above h ls.le comp
        have count := split_card h ls.le sh.le comp
        by_cases smallL : 2 ≤ S.card-L.card
        · have lo := ih (S.card-L.card) (by omega) L S (Below F S) hlo ls.le rfl smallL
          by_cases smallH : 2 ≤ H.card-S.card
          · have hi := ih (H.card-S.card) (by omega) S H (Above F S) hhi sh.le rfl smallH
            omega
          · have hi := endpoint_lower hhi sh
            omega
        · have lo := endpoint_lower hlo ls
          by_cases smallH : 2 ≤ H.card-S.card
          · have hi := ih (H.card-S.card) (by omega) S H (Above F S) hhi sh.le rfl smallH
            omega
          · have ht : n = 2 := by omega
            have hz := dimension_two h (ls.le.trans sh.le) (hd.trans ht)
            omega
      · simpa only [hd] using core L H F h lh hs (by omega)
  exact P _ L H F h lh rfl hn

end VHat
