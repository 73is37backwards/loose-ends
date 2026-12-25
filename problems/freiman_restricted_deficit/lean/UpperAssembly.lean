module

public import problems.freiman_restricted_deficit.lean.UpperArithmetic
-- The two parity-based inputs below are discharged in the final theorem.
public import Mathlib.Data.Fintype.Option

@[expose] public section


namespace FreimanRestricted
open Finset
open scoped BigOperators

lemma upper_from_parity {r d : ℕ} (A : Finset ℤ) (s : Option (Fin r) → ℤ)
    (hs : Function.Injective s) (hn : 0<A.card) (hr : 0<r)
    (hd : 0<d)
    (P : ∀ (L : ℕ), ∃ q : Type, ∃ f : Option (Fin r) → q,
      (L=0 → Function.Injective f) ∧
      (∀ i j, f i=f j → ∃ c : Fin r → ℤ,
        2*(∑ l,c l*(s (some l)-s none))=s j-s i ∧
          (∑ l,(c l).natAbs)≤2+r*r*L) ∧
      (Function.Injective f → ∃ idx : Fin d→Fin r,
        Function.Injective idx ∧
        Function.Injective (fun t : Fin d→Fin (L+1) =>
          ∑ j,(t j : ℤ)*(s (some (idx j))-s none)))) :
    let S := (univ : Finset (Option (Fin r))).image s
    A.card^(d-1)<2*(16*S.card*S.card*totalDefect A S)^d := by
  classical
  dsimp only
  let S := (univ : Finset (Option (Fin r))).image s
  let n:=A.card
  let m:=r+1
  let D:=totalDefect A S
  let L:=n/(16*m*m*D)
  have hc : S.card=m := by simp [S,m,card_image_of_injective _ hs]
  have hm : 2≤S.card := by rw [hc]; dsimp [m]; omega
  have hD : 0<D := totalDefect_pos hn hm
  have hLe : 16*(r+1)*(r+1)*(L*D)≤n := floor_mul_bound n m D L rfl
  have hmem (i : Option (Fin r)) : s i∈S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let g : Fin r → ℤ := fun l => s (some l)-s none
  have hg (i : Fin r) : shiftDef A (g i)≤D := by
    have H := epsilon_center A (s none) (s (some i))
    have hh := fiber_defect_pair_le (hmem (some i)) (hmem none)
      (hs.ne (by simp : (some i : Option (Fin r))≠none)) (A:=A)
    exact H.trans hh
  obtain ⟨q,f,hzero,hcoll,hbox⟩ := P L
  have hf : Function.Injective f := by
    by_cases hz : L=0
    · exact hzero hz
    · have hLp : 0<L := Nat.pos_of_ne_zero hz
      intro i j hij
      by_contra hne
      obtain ⟨c,hc2,hcA⟩:=hcoll i j hij
      let h : ℤ := ∑ l,c l*g l
      have hh : s j-s i=2*h := hc2.symm
      have he := shiftDef_sum A g c D hg
      have hesh : shiftDef A h≤(2+r*r*L)*D :=
        he.trans (Nat.mul_le_mul_right _ hcA)
      have hdPair := fiber_defect_pair_le (hmem i) (hmem j) (hs.ne hne) (A:=A)
      have ho := overlap_lower A (s i) (s j) h hh
      have hO := fiber_overlap_le_deficit (hmem i) (hmem j) (hs.ne hne) (A:=A)
      have hX : n≤D+D+(2+r*r*L)*D := by
        change A.card≤D+D+(2+r*r*L)*D
        omega
      have hY : (4+r*r*L)*D<n := collision_arithmetic n r D L hn hr hD hLp hLe
      have heq : D+D+(2+r*r*L)*D=(4+r*r*L)*D := by ring
      rw [heq] at hX
      exact (not_lt_of_ge hX) hY
  obtain ⟨idx,hidx,ht⟩:=hbox hf
  have hdr : d≤r := by simpa using Fintype.card_le_of_injective idx hidx
  have hSmall := small_shift_arithmetic n r d D L hdr hLe
  have hBox := box_overlap_bound A g hn hg idx ht hSmall
  have hFinal := final_power_bound n m D L d hn (by dsimp [m]; omega) hD hd rfl hBox
  change n^(d-1)<2*(16*S.card*S.card*D)^d
  rwa [hc]


/-- Every m-element finite subset of integers can be indexed by Option (Fin (m−1)). -/
theorem center_enumeration (S : Finset ℤ) (hm : 2≤S.card) :
    ∃ (s : Option (Fin (S.card-1)) → ℤ),
      Function.Injective s ∧ (univ.image s)=S := by
  classical
  have hc : Fintype.card (Option (Fin (S.card-1))) = Fintype.card ↥S := by
    simp
    omega
  let e := Fintype.equivOfCardEq hc
  let s : Option (Fin (S.card-1)) → ℤ := fun i => (e i).val
  refine ⟨s,fun a b h => e.injective (Subtype.ext h),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact (e i).property
  · intro hx
    refine mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,?_⟩
    simp [s]

theorem original_defect_ge {A : Finset ℤ} {G : Finset (ℤ×ℤ)} (hG:G⊆A×ˢA) :
    totalDefect A (sumSet G)≤A.card*(sumSet G).card-(diffSet G).card := by
  unfold totalDefect
  exact Nat.sub_le_sub_left (card_le_card (diffSet_subset_fullDiff hG)) _

end FreimanRestricted
