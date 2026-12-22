module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

@[expose] public section
open scoped BigOperators
namespace SerradillaMerinero

/-- Finite gap encoding of a numerical semigroup with Frobenius F. -/
def GapSet (G : Finset ℕ) (g F : ℕ) : Prop :=
  G.card=g ∧ F∈G ∧ (∀ x∈G, 0<x ∧ x≤F) ∧
  ∀ a b : ℕ, a∉G → b∉G → a+b∉G

/-- The kth largest gap has twice its value among the larger gaps. -/
def TypeA (G : Finset ℕ) (k : ℕ) : Prop :=
  ∃ x∈G, (G.filter (fun y=>x<y)).card=k-1 ∧ 2*x∈G

def highGaps (G : Finset ℕ) (F : ℕ) : Finset ℕ :=
  G.filter (fun x=>F/2<x)

def lowMembers (G : Finset ℕ) (F : ℕ) : Finset ℕ :=
  Finset.Icc 1 (F/2) \ G

/-- Every small positive member reflects to a non-Frobenius high gap. -/
theorem reflection_subset {G : Finset ℕ} {g F : ℕ} (hG : GapSet G g F) :
    lowMembers G F ⊆ ((highGaps G F).erase F).image (fun x=>F-x) := by
  intro s hs
  obtain ⟨hsI,hsG⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨hs1,hsh⟩ := Finset.mem_Icc.mp hsI
  have hF := (hG.2.2.1 F hG.2.1).1
  have hlt : F/2 < F-s := by
    by_contra! h
    have hh : s+s=F := by omega
    exact hG.2.2.2 s s hsG hsG (hh.symm ▸ hG.2.1)
  have hc : F-s∈G := by
    by_contra h
    apply hG.2.2.2 s (F-s) hsG h
    have hh : s+(F-s)=F := by omega
    exact hh.symm ▸ hG.2.1
  exact Finset.mem_image.mpr ⟨F-s,
    Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hc,hlt⟩⟩,by omega⟩

theorem frob_high {G : Finset ℕ} {g F : ℕ} (hG : GapSet G g F) :
    F∈highGaps G F := by
  have hf := (hG.2.2.1 F hG.2.1).1
  exact Finset.mem_filter.mpr ⟨hG.2.1,by omega⟩

theorem high_card_le {G : Finset ℕ} {g F k : ℕ} (hG : GapSet G g F)
    (hA : TypeA G k) : (highGaps G F).card≤k-1 := by
  obtain ⟨x,hx,hxc,h2⟩ := hA
  have h2F := (hG.2.2.1 _ h2).2
  have hxF : x≤F/2 := by omega
  rw [← hxc]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hyG,hyh⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyG,by omega⟩

theorem gap_partition {G : Finset ℕ} {g F : ℕ} (hG : GapSet G g F) :
    G = ((Finset.Icc 1 (F/2)) \ lowMembers G F) ∪ highGaps G F := by
  ext x
  simp [lowMembers,highGaps]
  constructor
  · intro hx
    have hp := (hG.2.2.1 x hx).1
    by_cases h : x≤F/2
    · exact Or.inl ⟨⟨by omega,h⟩,hx⟩
    · exact Or.inr ⟨hx,by omega⟩
  · intro h
    rcases h with ⟨hi,hn⟩|⟨hx,_⟩
    · exact hn
    · exact hx

theorem genus_eq {G : Finset ℕ} {g F : ℕ} (hG : GapSet G g F) :
    g = F/2-(lowMembers G F).card+(highGaps G F).card := by
  have hsub : lowMembers G F ⊆ Finset.Icc 1 (F/2) := Finset.sdiff_subset
  have hd : Disjoint ((Finset.Icc 1 (F/2)) \ lowMembers G F) (highGaps G F) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hl := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h1).1).2
    have hh := (Finset.mem_filter.mp h2).2
    omega
  have h := congrArg Finset.card (gap_partition hG)
  rw [hG.1,Finset.card_union_of_disjoint hd,Finset.card_sdiff_of_subset hsub,Nat.card_Icc] at h
  omega

theorem structural_upper {G : Finset ℕ} {g F k : ℕ}
    (hG : GapSet G g F) (hA : TypeA G k) :
    g-k+1 ≤ F/2 ∧ F/2 ≤ g-1 ∧
    (highGaps G F).card ≤ k-1 ∧
    ((highGaps G F).erase F).card ≤ k-2 := by
  have hH := high_card_le hG hA
  have hHF := frob_high hG
  have hHp := Finset.card_pos.mpr (show (highGaps G F).Nonempty from ⟨F,hHF⟩)
  have hHe := Finset.card_erase_of_mem hHF
  have hL := (Finset.card_le_card (reflection_subset hG)).trans Finset.card_image_le
  have hLI : (lowMembers G F).card ≤ F/2 := by
    have hh := Finset.card_le_card (show lowMembers G F ⊆ Finset.Icc 1 (F/2) from Finset.sdiff_subset)
    rw [Nat.card_Icc] at hh
    omega
  have hgen := genus_eq hG
  have hk : 1<k := by omega
  have hFp : 1≤F/2 := by
    obtain ⟨x,hx,_,h2⟩ := hA
    have hp := (hG.2.2.1 x hx).1
    have hf := (hG.2.2.1 _ h2).2
    omega
  refine ⟨?_,?_,hH,?_⟩ <;> omega

/-- All subsets of U of size at most d, as a finite family. -/
def smallSubsets (U : Finset ℕ) (d : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (d+1)).biUnion (fun j=>U.powersetCard j)

theorem mem_smallSubsets {U X : Finset ℕ} {d : ℕ} :
    X∈smallSubsets U d ↔ X⊆U ∧ X.card≤d := by
  constructor
  · intro h
    obtain ⟨j,hj,hX⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hX
    exact ⟨hs,by rw [hc]; have := Finset.mem_range.mp hj; omega⟩
  · intro h
    exact Finset.mem_biUnion.mpr ⟨X.card,Finset.mem_range.mpr (by omega),Finset.mem_powersetCard.mpr ⟨h.1,rfl⟩⟩

theorem smallSubsets_card {U : Finset ℕ} {d g : ℕ} (hg : 1≤g)
    (hU : U.card≤g) :
    (smallSubsets U d).card ≤ (d+1)*g^d := by
  calc
    _ ≤ ∑ j∈Finset.range (d+1),(U.powersetCard j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j∈Finset.range (d+1),g^d := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hU j).trans
        (Nat.pow_le_pow_right (by omega : 0<g) (by have := Finset.mem_range.mp hj; omega)))
    _ = _ := by simp

/-- At fixed Frobenius, candidate gap sets from high gaps excluding F and reflected low members. -/
def fixedFMenu (F d : ℕ) : Finset (Finset ℕ) :=
  (smallSubsets (Finset.Icc (F/2+1) (F-1)) d).biUnion (fun H =>
    (H.image (fun x=>F-x)).powerset.image
      (fun L=>((Finset.Icc 1 (F/2))\L) ∪ insert F H))

theorem fixedFMenu_card (F d g : ℕ) (hg : 1≤g) (hF : F/2≤g-1) :
    (fixedFMenu F d).card ≤ ((d+1)*g^d)*2^d := by
  let U := Finset.Icc (F/2+1) (F-1)
  have hU : U.card≤g := by
    simp only [U,Nat.card_Icc]
    omega
  have hm := smallSubsets_card (d:=d) hg hU
  calc
    _ ≤ ∑ H∈smallSubsets U d,
      ((H.image (fun x=>F-x)).powerset.image
      (fun L=>((Finset.Icc 1 (F/2))\L) ∪ insert F H)).card := Finset.card_biUnion_le
    _ ≤ ∑ _H∈smallSubsets U d,2^d := by
      apply Finset.sum_le_sum
      intro H hh
      have hH := (mem_smallSubsets.mp hh).2
      apply Finset.card_image_le.trans
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide : 0<2) (Finset.card_image_le.trans hH)
    _ = (smallSubsets U d).card * 2^d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm

def frobMenu (g k : ℕ) : Finset ℕ := Finset.Icc (2*(g-k+1)) (2*g-1)
def upperMenu (g k : ℕ) : Finset (Finset ℕ) :=
  (frobMenu g k).biUnion (fun F=>fixedFMenu F (k-2))

theorem upperMenu_mem {G : Finset ℕ} {g F k : ℕ}
    (hG : GapSet G g F) (hA : TypeA G k) :
    G∈upperMenu g k := by
  obtain ⟨hlo,hhi,hH,hH'⟩ := structural_upper hG hA
  have hGp : 0<g := by rw [←hG.1]; exact Finset.card_pos.mpr ⟨F,hG.2.1⟩
  have hf : F∈frobMenu g k := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  refine Finset.mem_biUnion.mpr ⟨F,hf,?_⟩
  let H := (highGaps G F).erase F
  have hHsub : H⊆Finset.Icc (F/2+1) (F-1) := by
    intro x hx
    obtain ⟨hne,hxH⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxG,hxh⟩ := Finset.mem_filter.mp hxH
    have hxF := (hG.2.2.1 x hxG).2
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  refine Finset.mem_biUnion.mpr ⟨H,mem_smallSubsets.mpr ⟨hHsub,hH'⟩,?_⟩
  refine Finset.mem_image.mpr ⟨lowMembers G F,Finset.mem_powerset.mpr (reflection_subset hG),?_⟩
  rw [show insert F H = highGaps G F from Finset.insert_erase (frob_high hG)]
  exact (gap_partition hG).symm

theorem upperMenu_card (g k : ℕ) (hgk : k≤g) (hk : 3≤k) :
    (upperMenu g k).card ≤ 2^(k-1)*(k-1)^2*g^(k-2) := by
  have hg : 1≤g := by omega
  have hN : (frobMenu g k).card≤2*(k-1) := by
    simp only [frobMenu,Nat.card_Icc]
    omega
  have hc (F : ℕ) (hF : F∈frobMenu g k) :
      (fixedFMenu F (k-2)).card ≤ ((k-2+1)*g^(k-2))*2^(k-2) := by
    have hF' := (Finset.mem_Icc.mp hF).2
    exact fixedFMenu_card _ _ _ hg (by omega)
  calc
    _ ≤ ∑ F∈frobMenu g k,(fixedFMenu F (k-2)).card := Finset.card_biUnion_le
    _ ≤ ∑ _F∈frobMenu g k,((k-2+1)*g^(k-2))*2^(k-2) :=
      Finset.sum_le_sum hc
    _ = (frobMenu g k).card * (((k-2+1)*g^(k-2))*2^(k-2)) := by simp
    _ ≤ (2*(k-1))*(((k-2+1)*g^(k-2))*2^(k-2)) := Nat.mul_le_mul_right _ hN
    _ = _ := by
      rw [show k-2+1=k-1 by omega,show k-1=(k-2)+1 by omega,pow_succ]
      ring

/-- Every finite family of genus-g type-A numerical-semigroup gap sets
    has at most the claimed number of members. -/
theorem typeA_upper_count (g k : ℕ) (hgk : k≤g) (hk : 3≤k)
    (family : Finset (Finset ℕ))
    (hfam : ∀ G∈family, ∃ F, GapSet G g F ∧ TypeA G k) :
    family.card≤2^(k-1)*(k-1)^2*g^(k-2) := by
  apply le_trans _ (upperMenu_card g k hgk hk)
  apply Finset.card_le_card
  intro G hG
  obtain ⟨F,hF,hA⟩ := hfam G hG
  exact upperMenu_mem hF hA

end SerradillaMerinero
