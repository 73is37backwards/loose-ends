module

public import problems.oneill_spiro_diagonal.lean.local
public import problems.oneill_spiro_diagonal.lean.counts

/-! Common crossing neighbours and a bound on short chords in the cyclic host. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V]

def ChordCross (e f : Finset V) : Prop :=
  ∃ a b c d : V, e = {a,c} ∧ f = {b,d} ∧ CCW a b c ∧ CCW c d a

def Chords (U : Finset V) : Finset (Finset V) := U.powersetCard 2

noncomputable def OpenSide (U : Finset V) (a c : V) : Finset V := U.filter (fun x => CCW a x c)

theorem ccw_neq_swap {a b c : V} (h : CCW a b c) : ¬ CCW c b a := by
  unfold CCW at *; grind

theorem pair_family_lower (U L R : Finset V) (hL : L ⊆ U) (hR : R ⊆ U)
    (hd : Disjoint L R) (e f : Finset V)
    (hcross : ∀ x ∈ L, ∀ y ∈ R, ChordCross e {x,y} ∧ ChordCross f {x,y}) :
    L.card * R.card ≤ ((Chords U).filter fun z => ChordCross e z ∧ ChordCross f z).card := by
  classical
  let g : V × V → Finset V := fun p => {p.1,p.2}
  have neq (x y : V) (hx : x ∈ L) (hy : y ∈ R) : x ≠ y :=
    fun h => Finset.disjoint_left.mp hd hx (h ▸ hy)
  have HI : Set.InjOn g ↑(L ×ˢ R) := by
    rintro ⟨x,y⟩ hx ⟨x',y'⟩ hy eq
    simp only [Finset.mem_coe, Finset.mem_product] at hx hy
    change ({x,y} : Finset V) = {x',y'} at eq
    have hxx : x ∈ ({x',y'} : Finset V) := by rw [← eq]; simp
    have hyy : y ∈ ({x',y'} : Finset V) := by rw [← eq]; simp
    simp only [mem_insert, mem_singleton] at hxx hyy
    have px : x = x' := hxx.resolve_right (neq x y' hx.1 hy.2)
    have py : y = y' := hyy.resolve_left (neq x' y hy.1 hx.2).symm
    exact Prod.ext px py
  have HS : (L ×ˢ R).image g ⊆ (Chords U).filter (fun z => ChordCross e z ∧ ChordCross f z) := by
    intro z hz
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    apply mem_filter.mpr
    refine ⟨?_, hcross x hx y hy⟩
    rw [Chords,mem_powersetCard]
    change ({x,y} : Finset V) ⊆ U ∧ ({x,y} : Finset V).card = 2
    exact ⟨by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact hL hx; exact hR hy, by simp [neq x y hx hy]⟩
  rw [← card_product, ← card_image_of_injOn HI]
  exact card_le_card HS

/-- Quantitative mixing for two cuts with large sides. Each pair of vertices in
opposite cells gives a distinct undirected chord. -/
theorem crossing_cut_count (U W : Finset V) (hWU : W ⊆ U)
    (e f : Finset V) (s t : V → Bool) (k : ℕ)
    (hs : ∀ b : Bool, 2*k ≤ (W.filter (fun x => s x = b)).card)
    (ht : ∀ b : Bool, 2*k ≤ (W.filter (fun x => t x = b)).card)
    (he : ∀ x ∈ W, ∀ y ∈ W, s x ≠ s y → ChordCross e {x,y})
    (hf : ∀ x ∈ W, ∀ y ∈ W, t x ≠ t y → ChordCross f {x,y}) :
    k*k ≤ ((Chords U).filter fun z => ChordCross e z ∧ ChordCross f z).card := by
  classical
  let C := fun a b : Bool => W.filter (fun x => s x = a ∧ t x = b)
  have part (u v : V → Bool) (b : Bool) :
      (W.filter (fun x => u x = b)).card =
        (W.filter (fun x => u x = b ∧ v x = false)).card +
          (W.filter (fun x => u x = b ∧ v x = true)).card := by
    have H := card_filter_add_card_filter_not (s := W.filter (fun x => u x = b))
      (p := fun x => v x = false)
    simpa [filter_filter, Bool.not_eq_false, and_comm] using H.symm
  have Hs (b : Bool) : 2*k ≤ (C b false).card + (C b true).card := by
    simpa only [C, ← part s t] using hs b
  have Ht (b : Bool) : 2*k ≤ (C false b).card + (C true b).card := by
    have eq (a : Bool) : (W.filter (fun x => t x = b ∧ s x = a)) = C a b :=
      by ext x; simp [C, and_comm]
    have H := ht b
    rwa [part t s b, eq false, eq true] at H
  have count (a b a' b' : Bool) (ha : a ≠ a') (hb : b ≠ b')
      (h1 : k ≤ (C a b).card) (h2 : k ≤ (C a' b').card) :
      k*k ≤ ((Chords U).filter fun z => ChordCross e z ∧ ChordCross f z).card := by
    refine (Nat.mul_le_mul h1 h2).trans (pair_family_lower U (C a b) (C a' b') ?_ ?_ ?_ e f ?_)
    · exact (filter_subset _ _).trans hWU
    · exact (filter_subset _ _).trans hWU
    · rw [Finset.disjoint_left]
      intro x hx hy
      exact ha ((mem_filter.mp hx).2.1.symm.trans (mem_filter.mp hy).2.1)
    · intro x hx y hy
      obtain ⟨hxW,hxs,hxt⟩ := mem_filter.mp hx
      obtain ⟨hyW,hys,hyt⟩ := mem_filter.mp hy
      exact ⟨he x hxW y hyW (by simpa [hxs,hys] using ha),
        hf x hxW y hyW (by simpa [hxt,hyt] using hb)⟩
  rcases four_cells _ _ _ _ k (Hs false) (Hs true) (Ht false) (Ht true) with h | h
  · exact count false false true true (by decide) (by decide) h.1 h.2
  · exact count false true true false (by decide) (by decide) h.1 h.2

theorem ccw_sides {a c x : V} (hac : a ≠ c) (hxa : x ≠ a) (hxc : x ≠ c) :
    (¬ CCW a x c) ↔ CCW c x a := by
  unfold CCW
  grind

/-- Deleting all four endpoints loses at most four vertices from either open side. -/
theorem balanced_chords_cross (U : Finset V) (a c b d : V) (k : ℕ)
    (hac : a ≠ c) (hbd : b ≠ d)
    (h1 : 2*k+4 ≤ (OpenSide U a c).card)
    (h2 : 2*k+4 ≤ (OpenSide U c a).card)
    (h3 : 2*k+4 ≤ (OpenSide U b d).card)
    (h4 : 2*k+4 ≤ (OpenSide U d b).card) :
    k*k ≤ ((Chords U).filter fun z =>
      ChordCross {a,c} z ∧ ChordCross {b,d} z).card := by
  classical
  let E : Finset V := {a,c,b,d}
  let W := U \ E
  let s := fun x => decide (CCW a x c)
  let t := fun x => decide (CCW b x d)
  have sizeE : E.card ≤ 4 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
  have trim (v w : V) (h : 2*k+4 ≤ (OpenSide U v w).card) :
      2*k ≤ (W.filter (fun x => CCW v x w)).card := by
    have eq : W.filter (fun x => CCW v x w) = OpenSide U v w \ E := by
      ext x; simp [W,OpenSide, and_assoc, and_comm]
    rw [eq]
    have := card_sdiff_add_card_inter (OpenSide U v w) E
    have := card_le_card (inter_subset_right (s₁ := OpenSide U v w) (s₂ := E))
    omega
  have xne (x : V) (hx : x ∈ W) : x ≠ a ∧ x ≠ c ∧ x ≠ b ∧ x ≠ d := by
    have hn := (mem_sdiff.mp hx).2
    simpa [E] using hn
  have s_true (x : V) : s x = true ↔ CCW a x c := by simp [s]
  have t_true (x : V) : t x = true ↔ CCW b x d := by simp [t]
  have s_false (x : V) (hx : x ∈ W) : s x = false ↔ CCW c x a := by
    simpa [s] using ccw_sides hac (xne x hx).1 (xne x hx).2.1
  have t_false (x : V) (hx : x ∈ W) : t x = false ↔ CCW d x b := by
    simpa [t] using ccw_sides hbd (xne x hx).2.2.1 (xne x hx).2.2.2
  have hs : ∀ z : Bool, 2*k ≤ (W.filter (fun x => s x = z)).card := by
    intro z; cases z
    · convert trim c a h2 using 2; ext x; by_cases hx : x ∈ W
      · simp [hx,s_false x hx]
      · simp [hx]
    · simpa only [s,decide_eq_true_eq] using trim a c h1
  have ht : ∀ z : Bool, 2*k ≤ (W.filter (fun x => t x = z)).card := by
    intro z; cases z
    · convert trim d b h4 using 2; ext x; by_cases hx : x ∈ W
      · simp [hx,t_false x hx]
      · simp [hx]
    · simpa only [t,decide_eq_true_eq] using trim b d h3
  apply crossing_cut_count U W sdiff_subset {a,c} {b,d} s t k hs ht
  · intro x hx y hy hxy
    cases ex : s x <;> cases ey : s y <;> try (exfalso; exact hxy (ex.trans ey.symm))
    · exact ⟨a,y,c,x,rfl,by rw [pair_comm],(s_true y).mp ey,(s_false x hx).mp ex⟩
    · exact ⟨a,x,c,y,rfl,rfl,(s_true x).mp ex,(s_false y hy).mp ey⟩
  · intro x hx y hy hxy
    cases ex : t x <;> cases ey : t y <;> try (exfalso; exact hxy (ex.trans ey.symm))
    · exact ⟨b,y,d,x,rfl,by rw [pair_comm],(t_true y).mp ey,(t_false x hx).mp ex⟩
    · exact ⟨b,x,d,y,rfl,rfl,(t_true x).mp ex,(t_false y hy).mp ey⟩

/-- A chord is long if it is a two-element set with at least m vertices on
each open side. -/
def LongChord {n : ℕ} (m : ℕ) (e : Finset (Fin n)) : Prop :=
  ∃ a c : Fin n, a ≠ c ∧ e = {a,c} ∧
    m ≤ (OpenSide univ a c).card ∧ m ≤ (OpenSide univ c a).card

theorem concrete_long_common {n : ℕ} (hn : 10^12 ≤ n)
    {e f : Finset (Fin n)} (he : LongChord (n/100) e) (hf : LongChord (n/100) f) :
    (n/300)*(n/300) ≤ ((Chords univ).filter fun z =>
      ChordCross e z ∧ ChordCross f z).card := by
  obtain ⟨a,c,hac,rfl,h1,h2⟩ := he
  obtain ⟨b,d,hbd,rfl,h3,h4⟩ := hf
  have H : 2*(n/300)+4 ≤ n/100 := by omega
  exact balanced_chords_cross univ a c b d (n/300) hac hbd
    (H.trans h1) (H.trans h2) (H.trans h3) (H.trans h4)

theorem arcs_card_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    (OpenSide univ a b).card = b.val - a.val - 1 := by
  have heq : OpenSide univ a b = Ioo a b := by
    ext x; simp only [OpenSide,mem_Ioo,CCW]; grind
  rw [heq,Fin.card_Ioo]

theorem arcs_card_gt {n : ℕ} {a b : Fin n} (hba : b < a) :
    (OpenSide univ a b).card = n+b.val-a.val-1 := by
  have heq : OpenSide univ a b = Ioi a ∪ Iio b := by
    ext x; simp only [OpenSide,mem_union,mem_Ioi,mem_Iio,CCW]
    grind
  have hd : Disjoint (Ioi a) (Iio b) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (not_lt_of_ge hba.le) ((mem_Ioi.mp h1).trans (mem_Iio.mp h2))
  rw [heq,card_union_of_disjoint hd,Fin.card_Ioi,Fin.card_Iio]
  have H := a.isLt
  omega

theorem short_chord_count {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((Chords (univ : Finset (Fin n))).filter fun z => ¬ LongChord m z).card ≤ n*(m+1) := by
  classical
  let g := fun p : Fin n × ℕ => ({p.1, ⟨(p.1.val+p.2)%n,Nat.mod_lt _ hn⟩} : Finset (Fin n))
  have pack (a b : Fin n) (h : a ≠ b) (hs : (OpenSide univ a b).card < m) :
      ({a,b} : Finset (Fin n)) ∈ (univ ×ˢ range (m+1)).image g := by
    apply mem_image.mpr
    rcases lt_or_gt_of_ne h with hab | hba
    · let j := b.val - a.val
      refine ⟨(a,j),?_,?_⟩
      · simp only [mem_product,mem_univ,true_and,mem_range]
        rw [arcs_card_lt hab] at hs
        have h0 : a.val < b.val := hab
        dsimp [j]; omega
      · have hv : a.val+j=b.val := by dsimp [j]; have h0 : a.val < b.val := hab; omega
        have e : (⟨(a.val+j)%n,Nat.mod_lt _ hn⟩ : Fin n) = b :=
          Fin.ext (by change (a.val+j)%n = b.val; rw [hv,Nat.mod_eq_of_lt b.isLt])
        change ({a, ⟨(a.val+j)%n,Nat.mod_lt _ hn⟩} : Finset (Fin n)) = {a,b}
        rw [e]
    · let j := n+b.val-a.val
      refine ⟨(a,j),?_,?_⟩
      · simp only [mem_product,mem_univ,true_and,mem_range]
        rw [arcs_card_gt hba] at hs
        have ha := a.isLt
        dsimp [j]; omega
      · have hv : a.val+j=b.val+n := by dsimp [j]; have ha := a.isLt; omega
        have e : (⟨(a.val+j)%n,Nat.mod_lt _ hn⟩ : Fin n) = b :=
          Fin.ext (by change (a.val+j)%n = b.val; rw [hv,Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt])
        change ({a, ⟨(a.val+j)%n,Nat.mod_lt _ hn⟩} : Finset (Fin n)) = {a,b}
        rw [e]
  have sub : ((Chords (univ : Finset (Fin n))).filter fun z => ¬ LongChord m z) ⊆
      (univ ×ˢ range (m+1)).image g := by
    intro z hz
    obtain ⟨hz,hs⟩ := mem_filter.mp hz
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hz).2
    if h : (OpenSide univ a b).card < m then
      exact pack a b hab h
    else
      have h' : (OpenSide univ b a).card < m := by
        by_contra! h'
        exact hs ⟨a,b,hab,rfl,by omega,h'⟩
      simpa only [pair_comm a b] using pack b a hab.symm h'
  exact (card_le_card sub).trans ((card_image_le).trans (by simp))


end ConvexDiagonal
