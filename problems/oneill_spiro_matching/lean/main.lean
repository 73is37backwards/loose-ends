module

public import problems.oneill_spiro_matching.lean.integration
public import problems.oneill_spiro_matching.lean.residual
public import problems.oneill_spiro_matching.lean.short_core_adapter

/-! O’Neill–Spiro Conjecture 1: the sharp value and unique minimizer. -/

@[expose] public section

namespace ConvexMatching
open Finset GeometricMatchingOptimizer GeometricMatchingResidual

def canonicalSmall {j n : Nat} (h : 2*j+1 ≤ n) : Finset (Fin n) :=
  Finset.univ.map (consecutiveCore h).toEmbedding

@[simp] theorem mem_canonicalSmall {j n : Nat} (h : 2*j+1 ≤ n) (x : Fin n) :
    x ∈ canonicalSmall h ↔ x.val < 2*j+1 := by
  constructor
  · intro hx
    obtain ⟨a,_,he⟩ := Finset.mem_map.mp hx
    have := a.isLt
    have he' : a.val = x.val := congrArg Fin.val he
    omega
  · intro hx
    exact Finset.mem_map.mpr ⟨⟨x.val,hx⟩,Finset.mem_univ _,Fin.ext rfl⟩

noncomputable def decodeCanonicalPair {j n : Nat} (h : 2*j+1 ≤ n) (U : Finset (Fin (j+1))) :
    Finset (Fin n) := by
  classical
  by_cases hc : U.card = 2
  · have hn := Finset.card_pos.mp (by omega : 0 < U.card)
    exact {⟨(U.max' hn).val-1,by have := (U.max' hn).isLt; omega⟩,
      ⟨j+1+(U.min' hn).val,by
        have hmin := (U.min' hn).isLt
        have hmax := (U.max' hn).isLt
        have hlt : U.min' hn < U.max' hn := by
          have hle := Finset.min'_le U _ (Finset.max'_mem U hn)
          by_contra ht
          have he : U.min' hn = U.max' hn := le_antisymm hle (le_of_not_gt ht)
          have hsub : U ⊆ {U.min' hn} := by
            intro a ha
            rw [Finset.mem_singleton]
            exact le_antisymm (he ▸ Finset.le_max' U _ ha) (Finset.min'_le U _ ha)
          have hca := Finset.card_le_card hsub
          rw [Finset.card_singleton,hc] at hca
          omega
        change (U.min' hn).val < (U.max' hn).val at hlt
        omega⟩}
  · exact ∅

theorem canonical_centered_upper {j n : Nat} (_hj : 0 < j) (h : 2*j+1 ≤ n) (hr : 3 ≤ j+1) :
    (centeredCanonical h).card ≤ (n-1).choose j +
      (j+1).choose 2 * (n-(2*j+1)).choose (j-1) +
      (2*j).choose 3 * n.choose (j-2) := by
  classical
  let S := canonicalSmall h
  let p : Fin n := ⟨j,by omega⟩
  let T := (Finset.univ : Finset (Fin (j+1))).powersetCard 2
  let P := T.image (decodeCanonicalPair h)
  let H := centeredCanonical h
  have hp : p ∈ S := (mem_canonicalSmall h p).mpr (by change j < 2*j+1; omega)
  have hcS : S.card = 2*j+1 := by simp [S,canonicalSmall]
  have hcP : P.card ≤ (j+1).choose 2 := by
    have hh := Finset.card_image_le (s := T) (f := decodeCanonicalPair h)
    simpa [P,T,Finset.card_powersetCard] using hh
  have hP : ∀ V ∈ P, V ⊆ S.erase p := by
    intro V hV
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hV
    have hc := (Finset.mem_powersetCard.mp hU).2
    have hn := Finset.card_pos.mp (by omega : 0 < U.card)
    have hmin := (U.min' hn).isLt
    have hmax := (U.max' hn).isLt
    have hlt : U.min' hn < U.max' hn := by
      have hle := Finset.min'_le U _ (Finset.max'_mem U hn)
      by_contra ht
      have he : U.min' hn = U.max' hn := le_antisymm hle (le_of_not_gt ht)
      have hsub : U ⊆ {U.min' hn} := by
        intro a ha
        rw [Finset.mem_singleton]
        exact le_antisymm (he ▸ Finset.le_max' U _ ha) (Finset.min'_le U _ ha)
      have hca := Finset.card_le_card hsub
      rw [Finset.card_singleton,hc] at hca
      omega
    change (U.min' hn).val < (U.max' hn).val at hlt
    intro x hx
    unfold decodeCanonicalPair at hx
    simp only [dite_eq_left hc,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨fun he => by have hh := congrArg Fin.val he; change (U.max' hn).val-1 = j at hh; omega,
        (mem_canonicalSmall h _).mpr (by change (U.max' hn).val-1 < 2*j+1; omega)⟩
    · exact Finset.mem_erase.mpr ⟨fun he => by have hh := congrArg Fin.val he; change j+1+(U.min' hn).val = j at hh; omega,
        (mem_canonicalSmall h _).mpr (by change j+1+(U.min' hn).val < 2*j+1; omega)⟩
  have hpair : ∀ A ∈ H, p ∉ A →
      ∃ V ∈ P, V ⊆ A ∩ S ∧ V.card = 2 := by
    intro A hA hnA
    have hh : A.card = j+1 ∧ (p ∈ A ∨
      ∃ x ∈ A, ∃ y ∈ A, x.val < j ∧ j < y.val ∧ y.val ≤ 2*j ∧ y.val ≤ x.val+j+1) := by
      simpa [H,centeredCanonical,p] using hA
    rcases hh.2 with hbad | ⟨x,hx,y,hy,hxj,hyj,hy2,hgap⟩
    · exact False.elim (hnA hbad)
    · let u : Fin (j+1) := ⟨y.val-j-1,by omega⟩
      let v : Fin (j+1) := ⟨x.val+1,by omega⟩
      have huvl : u < v := by change y.val-j-1 < x.val+1; omega
      have huv : u ≠ v := ne_of_lt huvl
      let U : Finset (Fin (j+1)) := {u,v}
      have cU : U.card = 2 := by simp [U,Finset.card_insert_of_notMem,huv]
      have hU : U ∈ T := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,cU⟩
      have hn := Finset.card_pos.mp (by omega : 0 < U.card)
      have hmin : U.min' hn = u := by
        apply le_antisymm (Finset.min'_le U _ (by simp [U]))
        apply Finset.le_min'
        intro a ha
        simp only [U,Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact le_rfl
        · exact huvl.le
      have hmax : U.max' hn = v := by
        apply le_antisymm _ (Finset.le_max' U _ (by simp [U]))
        apply Finset.max'_le
        intro a ha
        simp only [U,Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact huvl.le
        · exact le_rfl
      have he : decodeCanonicalPair h U = {x,y} := by
        unfold decodeCanonicalPair
        simp only [dite_eq_left cU]
        have hx' : (⟨(U.max' hn).val-1,by have := (U.max' hn).isLt; omega⟩ : Fin n) = x := by
          apply Fin.ext
          simp [hmax,v]
        have hy' : (⟨j+1+(U.min' hn).val,by
            have hh := congrArg Fin.val hmin
            change (U.min' hn).val = y.val-j-1 at hh
            omega⟩ : Fin n) = y := by
          apply Fin.ext
          simp only [hmin,u]
          omega
        rw [hx',hy']
      refine ⟨{x,y},he ▸ Finset.mem_image_of_mem _ hU,?_,?_⟩
      · intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hx,(mem_canonicalSmall h _).mpr (by omega)⟩
        · exact Finset.mem_inter.mpr ⟨hy,(mem_canonicalSmall h _).mpr (by omega)⟩
      · have hxyn : x ≠ y := by intro he; rw [he] at hxj; omega
        simp [Finset.card_insert_of_notMem,hxyn]
  have hh := star_layer_upper hr hp hP
    (H := H) (fun A hA => by simpa [H,centeredCanonical] using
      (show A.card = j+1 ∧ _ from by simpa [H,centeredCanonical] using hA).1)
    (fun A hA hpa => by
      obtain ⟨V,_,hsub,cV⟩ := hpair A hA hpa
      have hh := Finset.card_le_card hsub
      omega)
    (fun A hA hpa hc => by
      obtain ⟨V,hV,hsub,cV⟩ := hpair A hA hpa
      have he : V = A∩S := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact he ▸ hV)
  rw [hcS] at hh
  simp only [Fintype.card_fin] at hh
  have hx : j+1-1=j := by omega
  have hy : j+1-2=j-1 := by omega
  have hz : j+1-3=j-2 := by omega
  have hs : 2*j+1-1=2*j := by omega
  rw [hx,hy,hz,hs] at hh
  exact hh.trans (by gcongr)

theorem canonical_numeric_upper {n r : Nat} (hr : 3 ≤ r) (hn : 2*r ≤ n) :
    windowEnergy n r (r-1) (movingSum (r-1) (consecutiveWidth n (r-1))) ≤
      (choose (n-1) (r-1) : Int) + (choose r 2*choose (n-(2*r-1)) (r-2):Nat) +
      (choose (2*r-2) 3*choose n (r-3):Nat) := by
  let j := r-1
  have hj : 1 < j := by unfold j; omega
  have h : 2*j+1 ≤ n := by unfold j; omega
  have he : j+1 = r := by unfold j; omega
  have hu := canonical_centered_upper (j := j) (n := n) (by omega) h (by omega)
  rw [← paper_canonical_rotated h,rotateFamily_card] at hu
  have hc := numerical_consecutive_card hj h
  rw [he] at hc hu
  rw [← hc]
  simp only [choose_eq_mathlib]
  have h1 : 2*j+1 = 2*r-1 := by omega
  have h2 : 2*j = 2*r-2 := by omega
  have h3 : j-1 = r-2 := by omega
  have h4 : j-2 = r-3 := by omega
  rw [h1,h2,h3,h4] at hu
  exact_mod_cast hu

theorem finalGeometricBounds_proved {n r : Nat} (hr : 3 ≤ r) (hnr : 2*r ≤ n) :
    FinalGeometricBounds n r := by
  have hn : 0 < n := by omega
  refine ⟨?_,canonical_numeric_upper hr hnr⟩
  intro ell hel δ hvalid hsmall
  dsimp only
  intro hb hp
  obtain ⟨D,hD⟩ := WidthCode.realize_legal (numericCode ell hel δ)
    (numeric_legal_profile hel hvalid) hn
  have hj : D.j = (ell : Int) := congrArg WidthCode.j hD
  have hm : D.m = 2*ell+1 := congrArg WidthCode.m hD
  have he := numeric_profile_energy_from_code hn (by omega : 0 < r) hel D hD
  have hδ : ∀ i < D.m, widthAt D.hm D.core (i : Int) = δ i := by
    intro i hi
    have hh : D.profile.toNumeric i = widthAt D.hm D.core (i : Int) :=
      widthAt_mod D.hm D.core (i : Int)
    rw [hD] at hh
    change δ (zvertex (numericCode ell hel δ).hm (i : Int)).val =
      widthAt D.hm D.core (i : Int) at hh
    rw [(numericCode ell hel δ).mod_nat i (by change i < 2*ell+1; omega)] at hh
    exact hh.symm
  have lower := GeometricMatchingResidual.short_lower_for_widthData hr D.hm hn hm
    (by omega : 0 < ell) D.core hδ hp
  have hcard : ((windowFamily D.hm D.core (ell : Int) r).card : Int) =
      windowEnergy n r ell (movingSum ell δ) := by
    unfold WindowData.family at he
    rwa [hj] at he
  rwa [hcard] at lower

/-- O'Neill–Spiro Conjecture 1. The source canonical family is saturated,
its exact cardinality is minimal, and every equal-size saturated family
is its rotation. The explicit sufficient threshold is n ≥ 2r^5. -/
theorem oneill_spiro_conjecture1 {n r : Nat} (hr : 3 ≤ r) (hsize : 2*r^5 ≤ n) :
    let hn : 0 < n := by have := Nat.le_self_pow (by decide : (5:Nat) ≠ 0) r; omega
    let C := paperCanonical hn r
    Saturated (r := r) C ∧
    (C.card : Int) = (n.choose r : Int)-((n-r).choose r : Nat)-
      ((r-1:Nat):Int)*((n-r-1).choose (r-1) : Nat) ∧
    (∀ H : Finset (Finset (Fin n)), Saturated (r := r) H → C.card ≤ H.card) ∧
    (∀ H : Finset (Finset (Fin n)), Saturated (r := r) H → H.card = C.card →
      ∃ t, H = rotateFamily hn t C) :=
  oneill_spiro_conjecture1_from_geometric_bounds hr hsize
    (finalGeometricBounds_proved hr (by have := Nat.le_self_pow (by decide : (5:Nat) ≠ 0) r; omega))

end ConvexMatching


