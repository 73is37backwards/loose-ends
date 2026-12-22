module

public import problems.bras_amoros_even_gap_growth.lean.Construction
public import Mathlib.Data.Finset.Powerset

@[expose] public section


namespace EvenGapGrowth

theorem tgaps_onset (w : Word) : w.length+1 ∉ tgaps w := by
  intro hk
  rcases mem_tgaps.mp hk with hk | ⟨a,ha,he⟩
  · omega
  · have := (marks_mem_bound ha).1; omega

theorem odd_onset (g : ℕ) (w : Word) : 2*(cut g w)+1 ∉ constructed g w := by
  intro h
  rcases odd_iff.mp h with h | ⟨a,ha,he⟩
  · omega
  · have := (marks_mem_bound ha).1; omega

theorem constructed_injective (g : ℕ) : Function.Injective (constructed g) := by
  intro w v eq
  have ht : tgaps w=tgaps v := by
    ext x
    rw [← even_iff (g:=g),eq,even_iff]
  have hl : w.length=v.length := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h1 := tgaps_small (w:=v) (x:=w.length+1) (by omega) (by omega)
      exact tgaps_onset w (ht.symm ▸ h1)
    · have h1 := tgaps_small (w:=w) (x:=v.length+1) (by omega) (by omega)
      exact tgaps_onset v (ht ▸ h1)
  have hc : cut g w=cut g v := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h1 : 2*(cut g w)+1 ∈ constructed g v := odd_iff.mpr (Or.inl h)
      exact odd_onset g w (eq.symm ▸ h1)
    · have h1 : 2*(cut g v)+1 ∈ constructed g w := odd_iff.mpr (Or.inl h)
      exact odd_onset g v (eq ▸ h1)
  have hh : high w=high v := by
    ext a
    constructor
    · intro ha
      have hb := marks_mem_bound ha
      have hx : w.length+1+a ∈ tgaps w := mem_tgaps.mpr (Or.inr ⟨a,ha,rfl⟩)
      rw [ht,mem_tgaps] at hx
      rcases hx with hx | ⟨b,hb,he⟩
      · omega
      · have : a=b := by omega
        simpa [this] using hb
    · intro ha
      have hb := marks_mem_bound ha
      have hx : v.length+1+a ∈ tgaps v := mem_tgaps.mpr (Or.inr ⟨a,ha,rfl⟩)
      rw [← ht,mem_tgaps] at hx
      rcases hx with hx | ⟨b,hb,he⟩
      · omega
      · have : a=b := by omega
        simpa [this] using hb
  have hj : low w=low v := by
    ext a
    constructor
    · intro ha
      have hx : 2*(cut g w+a)+1 ∈ constructed g w := odd_iff.mpr (Or.inr ⟨a,ha,rfl⟩)
      rw [eq,odd_iff] at hx
      rcases hx with hx | ⟨b,hb,he⟩
      · omega
      · have : a=b := by omega
        simpa [this] using hb
    · intro ha
      have hx : 2*(cut g v+a)+1 ∈ constructed g v := odd_iff.mpr (Or.inr ⟨a,ha,rfl⟩)
      rw [← eq,odd_iff] at hx
      rcases hx with hx | ⟨b,hb,he⟩
      · omega
      · have : a=b := by omega
        simpa [this] using hb
  exact marks_injective hl hh hj

def ValidGaps (G : Finset ℕ) : Prop :=
  0 ∉ G ∧ ∀ x y, x+y ∈ G → x ∈ G ∨ y ∈ G

noncomputable def population (g : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.range (6*g+2)).powerset).filter
    (fun G => ValidGaps G ∧ G.card=3*g ∧ (G.filter (fun x => x%2=0)).card=g)

noncomputable def count (g : ℕ) : ℕ := (population g).card

theorem constructed_bounded {g : ℕ} {w : Word} (h : weight w=g) :
    constructed g w ⊆ Finset.range (6*g+2) := by
  intro x hx
  have hl := len_le h
  rw [Finset.mem_range]
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨j,hj,rfl⟩ := mem_evenGaps.mp hx
    have := tgaps_bound hj
    by_cases hz : g=0
    · have hwl : w=[] := List.eq_nil_of_length_eq_zero (by omega)
      subst w
      simp [tgaps,high,marks] at hj
    · omega
  · rcases mem_oddGaps.mp hx with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · unfold cut at hj; omega
    · have hb := marks_mem_bound hj
      unfold o cut; omega

theorem constructed_mem {g : ℕ} {w : Word} (h : weight w=g) :
    constructed g w ∈ population g := by
  classical
  simp only [population,Finset.mem_filter,Finset.mem_powerset]
  refine ⟨constructed_bounded h,⟨constructed_zero,?_⟩,constructed_card h,even_count h⟩
  intro x y he
  by_contra hn
  push Not at hn
  exact constructed_closed h hn.1 hn.2 he

theorem lower_bound (g : ℕ) : lower g ≤ count g := by
  classical
  let e : Word ↪ Finset ℕ := ⟨constructed g,constructed_injective g⟩
  have hs : (words g).map e ⊆ population g := by
    intro G h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    exact constructed_mem (weight_eq hw)
  have := Finset.card_le_card hs
  simpa [lower,count] using this

end EvenGapGrowth
