module

public import problems.bras_amoros_even_gap_growth.lean.Marks
public import Mathlib.Data.Finset.Powerset

@[expose] public section


namespace EvenGapGrowth

def translate (b : ℕ) : ℕ ↪ ℕ := ⟨fun x => b+x, by intro x y h; change b+x=b+y at h; omega⟩
def parityMap (b : ℕ) : ℕ ↪ ℕ := ⟨fun x => b+2*x, by intro x y h; change b+2*x=b+2*y at h; omega⟩

def tgaps (w : Word) : Finset ℕ :=
  Finset.Icc 1 w.length ∪ (high w).map (translate (w.length+1))

def cut (g : ℕ) (w : Word) : ℕ := 2*g-(low w).card
def o (g : ℕ) (w : Word) : ℕ := 2*(cut g w)+1

def evenGaps (w : Word) : Finset ℕ := (tgaps w).map (parityMap 0)
def oddGaps (g : ℕ) (w : Word) : Finset ℕ :=
  (Finset.range (cut g w)).map (parityMap 1) ∪ (low w).map (parityMap (o g w))
def constructed (g : ℕ) (w : Word) : Finset ℕ := evenGaps w ∪ oddGaps g w

theorem mem_tgaps {w : Word} {x : ℕ} :
    x ∈ tgaps w ↔ (1 ≤ x ∧ x ≤ w.length) ∨ ∃ h ∈ high w, x=w.length+1+h := by
  simp only [tgaps,Finset.mem_union,Finset.mem_Icc,Finset.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨h,hh,he⟩
    exact ⟨h,hh,he.symm⟩
  · rintro ⟨h,hh,he⟩
    exact ⟨h,hh,he.symm⟩

theorem tgaps_bound {w : Word} {x : ℕ} (h : x ∈ tgaps w) :
    1 ≤ x ∧ x ≤ 2*w.length+1 := by
  rcases mem_tgaps.mp h with h | ⟨a,ha,he⟩
  · omega
  · have := marks_mem_bound ha
    omega

theorem tgaps_small {w : Word} {x : ℕ} (hx : 1 ≤ x) (h : x ≤ w.length) :
    x ∈ tgaps w := mem_tgaps.mpr (Or.inl ⟨hx,h⟩)

theorem tgaps_closed {w : Word} {x y : ℕ} (hx : x ∉ tgaps w) (hy : y ∉ tgaps w) :
    x+y ∉ tgaps w := by
  intro h
  have hb := tgaps_bound h
  by_cases hx0 : x=0
  · subst x; exact hy (by simpa using h)
  by_cases hy0 : y=0
  · subst y; exact hx (by simpa using h)
  have h1 : w.length < x := by
    by_contra hn
    exact hx (tgaps_small (by omega) (by omega))
  have h2 : w.length < y := by
    by_contra hn
    exact hy (tgaps_small (by omega) (by omega))
  omega

theorem card_tgaps (w : Word) : (tgaps w).card = weight w := by
  have hd : Disjoint (Finset.Icc 1 w.length) ((high w).map (translate (w.length+1))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hy
    change w.length+1+j=x at he
    have := Finset.mem_Icc.mp hx
    omega
  rw [tgaps,Finset.card_union_of_disjoint hd,Finset.card_map,weight_length]
  simp

theorem mem_evenGaps {w : Word} {x : ℕ} :
    x ∈ evenGaps w ↔ ∃ h ∈ tgaps w, x=2*h := by
  rw [evenGaps,Finset.mem_map]
  constructor
  · rintro ⟨h,hh,he⟩
    exact ⟨h,hh,by change 0+2*h=x at he; omega⟩
  · rintro ⟨h,hh,he⟩
    exact ⟨h,hh,by change 0+2*h=x; omega⟩

theorem mem_oddGaps {g : ℕ} {w : Word} {x : ℕ} :
    x ∈ oddGaps g w ↔ (∃ h < cut g w, x=2*h+1) ∨ ∃ h ∈ low w, x=o g w+2*h := by
  rw [oddGaps,Finset.mem_union,Finset.mem_map,Finset.mem_map]
  constructor
  · rintro (⟨h,hh,he⟩ | ⟨h,hh,he⟩)
    · exact Or.inl ⟨h,Finset.mem_range.mp hh,by change 1+2*h=x at he; omega⟩
    · exact Or.inr ⟨h,hh,he.symm⟩
  · rintro (⟨h,hh,he⟩ | ⟨h,hh,he⟩)
    · exact Or.inl ⟨h,Finset.mem_range.mpr hh,by change 1+2*h=x; omega⟩
    · exact Or.inr ⟨h,hh,he.symm⟩

theorem evenGaps_even {w : Word} {x : ℕ} (h : x∈evenGaps w) : x%2=0 := by
  obtain ⟨j,_,rfl⟩ := mem_evenGaps.mp h
  omega

theorem oddGaps_odd {w : Word} {g x : ℕ} (h : x∈oddGaps g w) : x%2=1 := by
  rcases mem_oddGaps.mp h with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩
  · omega
  · simp [o]

theorem even_iff {w : Word} {g x : ℕ} : 2*x ∈ constructed g w ↔ x ∈ tgaps w := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨j,hj,he⟩ := mem_evenGaps.mp h
      have : x=j := by omega
      simpa [this] using hj
    · have := oddGaps_odd h
      omega
  · intro h
    exact Finset.mem_union_left _ (mem_evenGaps.mpr ⟨x,h,rfl⟩)

theorem odd_iff {w : Word} {g x : ℕ} :
    2*x+1 ∈ constructed g w ↔ x<cut g w ∨ ∃ h∈low w, x=cut g w+h := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · have := evenGaps_even h; omega
    · rcases mem_oddGaps.mp h with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨j,hj,by simp [o] at he; omega⟩
  · rintro (h | ⟨j,hj,he⟩)
    · exact Finset.mem_union_right _ (mem_oddGaps.mpr (Or.inl ⟨x,h,rfl⟩))
    · exact Finset.mem_union_right _ (mem_oddGaps.mpr (Or.inr ⟨j,hj,by simp [o]; omega⟩))

theorem len_le {g : ℕ} {w : Word} (h : weight w=g) : w.length ≤ g := by
  rw [← h,weight_length]; omega

theorem cut_ge {g : ℕ} {w : Word} (h : weight w=g) : g ≤ cut g w := by
  have h1 := len_le h
  have h2 := marks_card_le Prod.snd w
  unfold cut low
  omega

theorem oddCard {g : ℕ} {w : Word} (h : weight w=g) :
    (oddGaps g w).card=2*g := by
  have hd : Disjoint ((Finset.range (cut g w)).map (parityMap 1))
      ((low w).map (parityMap (o g w))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,hf⟩ := Finset.mem_map.mp hy
    change 1+2*i=x at he
    change o g w+2*j=x at hf
    have := Finset.mem_range.mp hi
    simp [o] at hf
    omega
  rw [oddGaps,Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map,Finset.card_range]
  have := cut_ge h
  have h1 := marks_card_le Prod.snd w
  have h2 := len_le h
  unfold cut low
  omega

theorem constructed_card {g : ℕ} {w : Word} (h : weight w=g) :
    (constructed g w).card=3*g := by
  have hd : Disjoint (evenGaps w) (oddGaps g w) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have := evenGaps_even hx
    have := oddGaps_odd hy
    omega
  rw [constructed,Finset.card_union_of_disjoint hd,evenGaps,Finset.card_map,card_tgaps,oddCard h,h]
  omega

theorem even_count {g : ℕ} {w : Word} (h : weight w=g) :
    ((constructed g w).filter fun x => x%2=0).card=g := by
  have he : (constructed g w).filter (fun x => x%2=0)=evenGaps w := by
    ext x
    simp only [Finset.mem_filter,constructed,Finset.mem_union]
    constructor
    · rintro ⟨hx | hx,he⟩
      · exact hx
      · have := oddGaps_odd hx; omega
    · intro hx
      exact ⟨Or.inl hx,evenGaps_even hx⟩
  rw [he,evenGaps,Finset.card_map,card_tgaps,h]

theorem constructed_zero {g : ℕ} {w : Word} : 0 ∉ constructed g w := by
  intro h
  have hh := even_iff.mp (by simpa using h : 2*0 ∈ constructed g w)
  have := tgaps_bound hh
  omega

theorem odds_nonmember {g : ℕ} {w : Word} {x : ℕ} (h : 2*x+1 ∉ constructed g w) :
    cut g w ≤ x ∧ x-cut g w ∉ low w := by
  constructor
  · by_contra hn
    exact h (odd_iff.mpr (Or.inl (by omega)))
  · intro hh
    have hc : cut g w ≤ x := by
      by_contra hn
      exact h (odd_iff.mpr (Or.inl (by omega)))
    exact h (odd_iff.mpr (Or.inr ⟨_,hh,by omega⟩))

theorem constructed_closed {g : ℕ} {w : Word} (hw : weight w=g) {x y : ℕ}
    (hx : x ∉ constructed g w) (hy : y ∉ constructed g w) :
    x+y ∉ constructed g w := by
  have hlen := len_le hw
  have hcut := cut_ge hw
  have mixed (i j : ℕ) (hi : 2*i ∉ constructed g w) (hj : 2*j+1 ∉ constructed g w) :
      2*i+(2*j+1) ∉ constructed g w := by
    by_cases hz : i=0
    · subst i; simpa using hj
    have hi' : i ∉ tgaps w := fun h => hi (even_iff.mpr h)
    have hl : w.length < i := by
      by_contra hn
      exact hi' (tgaps_small (by omega) (by omega))
    have hj' := odds_nonmember hj
    intro h
    have he : 2*(i+j)+1 ∈ constructed g w := by
      convert h using 1; omega
    rcases odd_iff.mp he with h | ⟨a,ha,he⟩
    · omega
    · have hb := marks_mem_bound ha
      omega
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · rcases Nat.mod_two_eq_zero_or_one y with hye | hyo
    · obtain ⟨i,rfl⟩ : ∃ i, x=2*i := ⟨x/2,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ j, y=2*j := ⟨y/2,by omega⟩
      have hn := tgaps_closed (w:=w) (x:=i) (y:=j) (fun h => hx (even_iff.mpr h)) (fun h => hy (even_iff.mpr h))
      intro h
      exact hn (even_iff.mp (by convert h using 1; omega))
    · obtain ⟨i,rfl⟩ : ∃ i, x=2*i := ⟨x/2,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ j, y=2*j+1 := ⟨y/2,by omega⟩
      exact mixed i j hx hy
  · rcases Nat.mod_two_eq_zero_or_one y with hye | hyo
    · obtain ⟨i,rfl⟩ : ∃ i, x=2*i+1 := ⟨x/2,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ j, y=2*j := ⟨y/2,by omega⟩
      simpa [Nat.add_comm] using mixed j i hy hx
    · obtain ⟨i,rfl⟩ : ∃ i, x=2*i+1 := ⟨x/2,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ j, y=2*j+1 := ⟨y/2,by omega⟩
      have hi := odds_nonmember hx
      have hj := odds_nonmember hy
      intro h
      have hh := (even_iff (w:=w) (g:=g) (x:=i+j+1)).mp (by convert h using 1; omega)
      have hb := tgaps_bound hh
      -- Equality at the boundary can only occur when every bound is tight;
      -- then 2r+1 is absent unless the last high mark is present.
      have htg : w.length+1 ∉ tgaps w := by
        intro hk
        rcases mem_tgaps.mp hk with hk | ⟨a,ha,he⟩
        · omega
        · have := (marks_mem_bound ha).1; omega
      by_cases hg0 : g=0
      · have hl0 : w.length=0 := by omega
        have hwl : w=[] := List.eq_nil_of_length_eq_zero hl0
        subst w
        simp [tgaps,high,marks] at hh
      · by_cases hr : w.length=g
        · have hh0 : (high w).card=0 := by rw [weight_length] at hw; omega
          have hhEmpty := Finset.card_eq_zero.mp hh0
          unfold tgaps at hh
          simp [hhEmpty] at hh
          omega
        · omega

end EvenGapGrowth
