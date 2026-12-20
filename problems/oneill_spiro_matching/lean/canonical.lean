module

public import problems.oneill_spiro_matching.lean.widths

/-! Identification of the canonical consecutive-window family. -/

@[expose] public section

namespace ConvexMatching
open Finset

abbrev consecutiveCore {m n : Nat} (h : m ≤ n) : Fin m ↪o Fin n := Fin.castLEOrderEmb h

theorem arcCC_val_characterization {n : Nat} (a b x : Fin n) :
    x ∈ arcCC a b ↔
      (if a.val ≤ b.val then a.val ≤ x.val ∧ x.val ≤ b.val
       else a.val ≤ x.val ∨ x.val ≤ b.val) := by
  rw [mem_arcCC]
  unfold cw
  have ha := a.isLt
  have hb := b.isLt
  have hx := x.isLt
  repeat' first | omega | split

theorem consecutive_window_formula {j n : Nat} (h : 2*j+1 ≤ n) (i : Nat) (hi : i < 2*j+1)
    (x : Fin n) :
    x ∈ coreWindow (by omega : 0 < 2*j+1) (consecutiveCore h) (j : Int) (i : Int) ↔
      (if i ≤ j then i ≤ x.val ∧ x.val ≤ i+j
       else i ≤ x.val ∨ x.val ≤ i-j-1) := by
  have hleft : (coreVertex (by omega : 0 < 2*j+1) (consecutiveCore h) (i : Int)).val = i := by
    change ((i : Int) % (2*j+1 : Nat)).toNat = i
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ (i : Int)) (by omega : (i : Int) < (2*j+1 : Nat))]
    simp
  by_cases hij : i ≤ j
  · have hright : (coreVertex (by omega : 0 < 2*j+1) (consecutiveCore h)
        ((i : Int)+j)).val = i+j := by
      change (((i : Int)+j) % (2*j+1 : Nat)).toNat = i+j
      rw [Int.emod_eq_of_lt (by omega : 0 ≤ (i : Int)+j)
        (by omega : (i : Int)+j < (2*j+1 : Nat))]
      omega
    rw [coreWindow,arcCC_val_characterization,hleft,hright,ite_eq_left hij,
      ite_eq_left (by omega : i ≤ i+j)]
  · have hright : (coreVertex (by omega : 0 < 2*j+1) (consecutiveCore h)
        ((i : Int)+j)).val = i-j-1 := by
      change (((i : Int)+j) % (2*j+1 : Nat)).toNat = i-j-1
      have hh : ((i : Int)+j) / (2*j+1 : Nat) = 1 ∧
        ((i : Int)+j) % (2*j+1 : Nat) = i-(j : Int)-1 :=
        (Int.ediv_emod_unique (by omega : (0 : Int) < (2*j+1 : Nat))).mpr
          ⟨by push_cast; omega, by omega, by omega⟩
      rw [hh.2]
      omega
    rw [coreWindow,arcCC_val_characterization,hleft,hright,ite_eq_right hij,
      ite_eq_right (by omega : ¬ i ≤ i-j-1)]

theorem consecutive_window_normalize {j n : Nat} (h : 2*j+1 ≤ n) (i : Int) :
    coreWindow (by omega : 0 < 2*j+1) (consecutiveCore h) (j : Int) i =
      coreWindow (by omega : 0 < 2*j+1) (consecutiveCore h) (j : Int)
        (Int.toNat (i % (2*j+1 : Nat)) : Int) := by
  let m := (2*j+1 : Nat)
  have he : (Int.toNat (i % (m : Int)) : Int) = i % (m : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg i (by unfold m; omega))
  unfold coreWindow
  have hleft : i % (m : Int) = (Int.toNat (i % (m : Int)) : Int) % (m : Int) := by
    rw [he,Int.emod_emod]
  have hright : (i+(j : Int)) % (m : Int) =
      ((Int.toNat (i % (m : Int)) : Int)+(j : Int)) % (m : Int) := by
    rw [he]
    calc
      (i+(j : Int)) % (m : Int) = (i % (m : Int) + (j : Int) % (m : Int)) % (m : Int) := Int.add_emod ..
      _ = (i % (m : Int)+(j : Int)) % (m : Int) := by
        have hh := Int.add_emod (i % (m : Int)) (j : Int) (m : Int)
        rw [Int.emod_emod] at hh
        exact hh.symm
  rw [coreVertex_modEq _ _ hleft,coreVertex_modEq _ _ hright]

theorem consecutive_window_hits {j n : Nat} (hj : 0 < j) (h : 2*j+1 ≤ n)
    (A : Finset (Fin n)) (cA : A.card = j+1) :
    HitsWindows (by omega : 0 < 2*j+1) (consecutiveCore h) (j : Int) A ↔
      ∀ i : Nat, i ≤ j → ∃ x ∈ A, i ≤ x.val ∧ x.val ≤ i+j := by
  classical
  constructor
  · intro hit i hi
    have hh := hit (i : Int)
    obtain ⟨x,hx,hxW⟩ := Finset.not_disjoint_iff.mp hh
    refine ⟨x,hx,?_⟩
    rw [consecutive_window_formula h i (by omega),ite_eq_left hi] at hxW
    exact hxW
  · intro small i
    rw [consecutive_window_normalize h i]
    let k := (i % (2*j+1 : Nat)).toNat
    change ¬ Disjoint A (coreWindow (by omega : 0 < 2*j+1) (consecutiveCore h) (j : Int) (k : Int))
    have hk : k < 2*j+1 := by
      unfold k
      have := Int.emod_lt_of_pos i (by omega : (0 : Int) < (2*j+1 : Nat))
      omega
    by_cases hkj : k ≤ j
    · obtain ⟨x,hx,hl,hr⟩ := small k hkj
      refine Finset.not_disjoint_iff.mpr ⟨x,hx,?_⟩
      rw [consecutive_window_formula h k hk,ite_eq_left hkj]
      exact ⟨hl,hr⟩
    · intro hd
      let p : Fin n := ⟨k-j,by omega⟩
      let q : Fin n := ⟨k-1,by omega⟩
      have sub : A ⊆ arcCC p q := by
        intro x hx
        have hh : x ∉ coreWindow (by omega : 0 < 2*j+1) (consecutiveCore h) (j : Int) (k : Int) :=
          fun he => Finset.disjoint_left.mp hd hx he
        rw [consecutive_window_formula h k hk,ite_eq_right hkj,not_or] at hh
        rw [arcCC_val_characterization,ite_eq_left (by change k-j ≤ k-1; omega)]
        change k-j ≤ x.val ∧ x.val ≤ k-1
        omega
      have hs := Finset.card_le_card sub
      rw [cA,arcCC_card] at hs
      have he : cw p q = j-1 := by
        unfold cw p q
        simp only
        rw [ite_eq_left (by omega : k-j ≤ k-1)]
        omega
      omega

noncomputable def centeredCanonical {j n : Nat} (h : 2*j+1 ≤ n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun A => A.card = j+1 ∧
    ((⟨j,by omega⟩ : Fin n) ∈ A ∨
      ∃ x ∈ A, ∃ y ∈ A, x.val < j ∧ j < y.val ∧ y.val ≤ 2*j ∧ y.val ≤ x.val+j+1)

theorem consecutive_family_is_centered {j n : Nat} (hj : 0 < j) (h : 2*j+1 ≤ n) :
    windowFamily (by omega : 0 < 2*j+1) (consecutiveCore h) (j : Int) (j+1) = centeredCanonical h := by
  classical
  let c : Fin n := ⟨j,by omega⟩
  ext A
  rw [windowFamily_mem]
  simp only [centeredCanonical,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨cA,hits⟩
    refine ⟨cA,?_⟩
    by_cases hc : c ∈ A
    · exact Or.inl hc
    · right
      have hh := (consecutive_window_hits hj h A cA).mp hits
      obtain ⟨x₀,hx₀,_,hxi⟩ := hh 0 (by omega)
      obtain ⟨y₀,hy₀,hyi,hyj⟩ := hh j (by omega)
      have hne : ∀ a ∈ A, a.val ≠ j := by
        intro a ha he
        have hvc : a = c := Fin.ext he
        exact hc (hvc ▸ ha)
      let L := (A.filter fun x => x.val < j).image Fin.val
      let R := (A.filter fun x => j < x.val ∧ x.val ≤ 2*j).image Fin.val
      have lnon : L.Nonempty :=
        ⟨x₀.val,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx₀,by
          have := hne x₀ hx₀
          omega⟩)⟩
      have rnon : R.Nonempty :=
        ⟨y₀.val,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy₀,by
          have := hne y₀ hy₀
          omega⟩)⟩
      obtain ⟨x,hx,hxl⟩ := Finset.mem_image.mp (Finset.max'_mem L lnon)
      obtain ⟨y,hy,hyr⟩ := Finset.mem_image.mp (Finset.min'_mem R rnon)
      obtain ⟨hxA,hxj⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA,hyj₁,hyj₂⟩ := Finset.mem_filter.mp hy
      refine ⟨x,hxA,y,hyA,hxj,hyj₁,hyj₂,?_⟩
      by_contra ht
      obtain ⟨z,hzA,hzl,hzr⟩ := hh (x.val+1) (by omega)
      by_cases hz : z.val < j
      · have hv : z.val ∈ L := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzA,hz⟩)
        have hmax := Finset.le_max' L z.val hv
        rw [← hxl] at hmax
        omega
      · have hz' : j < z.val := by have := hne z hzA; omega
        have hv : z.val ∈ R := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzA,hz',by omega⟩)
        have hmin := Finset.min'_le R z.val hv
        rw [← hyr] at hmin
        omega
  · rintro ⟨cA,hcanon⟩
    refine ⟨cA,(consecutive_window_hits hj h A cA).mpr ?_⟩
    intro i hi
    rcases hcanon with hc | ⟨x,hx,y,hy,hxj,hyj₁,hyj₂,hgap⟩
    · exact ⟨c,hc,by change i ≤ j ∧ j ≤ i+j; omega⟩
    · by_cases hi' : i ≤ x.val
      · exact ⟨x,hx,by omega⟩
      · exact ⟨y,hy,by omega⟩

theorem paper_canonical_rotated {j n : Nat} (h : 2*j+1 ≤ n) :
    rotateFamily (by omega : 0 < n) (⟨j,by omega⟩ : Fin n)
      (paperCanonical (by omega : 0 < n) (j+1)) = centeredCanonical h := by
  classical
  have hn : 0 < n := by omega
  let c : Fin n := ⟨j,by omega⟩
  let f := rotateVertex hn c
  have hpos : ∀ u : Nat, u ≤ j → (f (zvertex hn (u : Int))).val = j+u := by
    intro u hu
    change (zvertex hn (((zvertex hn (u : Int)).val : Int)+(c.val : Int))).val = j+u
    rw [zvertex_add_residue]
    change (((u : Int)+(j : Int)) % (n : Int)).toNat = j+u
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ (u : Int)+j) (by omega : (u : Int)+j < (n : Int))]
    omega
  have hneg : ∀ v : Nat, v ≤ j → (f (zvertex hn (-(v : Int)))).val = j-v := by
    intro v hv
    change (zvertex hn (((zvertex hn (-(v : Int))).val : Int)+(c.val : Int))).val = j-v
    rw [zvertex_add_residue]
    change ((-(v : Int)+(j : Int)) % (n : Int)).toNat = j-v
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ -(v : Int)+j) (by omega : -(v : Int)+j < (n : Int))]
    omega
  have hcen : f (zvertex hn 0) = c := Fin.ext (by
    have hh := hpos 0 (by omega)
    simp only [Nat.cast_zero,Nat.add_zero] at hh
    exact hh)
  have hequiv : ∀ A : Finset (Fin n),
      A ∈ paperCanonical hn (j+1) ↔ A.map f ∈ centeredCanonical h := by
    intro A
    simp only [paperCanonical,centeredCanonical,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.card_map]
    constructor
    · rintro ⟨cA,hA⟩
      refine ⟨cA,?_⟩
      rcases hA with hA | ⟨u,v,hu,hv,huv,huA,hvA⟩
      · left
        change c ∈ A.map f
        rw [← hcen]
        exact Finset.mem_map_of_mem f hA
      · have hu' := hpos u (by omega)
        have hv' := hneg v (by omega)
        refine Or.inr ⟨f (zvertex hn (-(v : Int))),Finset.mem_map_of_mem f hvA,
          f (zvertex hn (u : Int)),Finset.mem_map_of_mem f huA,by omega,by omega,by omega,by omega⟩
    · rintro ⟨cA,hA⟩
      refine ⟨cA,?_⟩
      rcases hA with hA | ⟨x,hx,y,hy,hxj,hyj,hy₂,hxy⟩
      · left
        obtain ⟨a,ha,ha'⟩ := Finset.mem_map.mp hA
        change f a = c at ha'
        rw [← hcen] at ha'
        exact f.injective ha' ▸ ha
      · right
        let u := y.val-j
        let v := j-x.val
        have hx' : f (zvertex hn (-(v : Int))) = x := Fin.ext (by
          rw [hneg v (by unfold v; omega)]
          unfold v
          omega)
        have hy' : f (zvertex hn (u : Int)) = y := Fin.ext (by
          rw [hpos u (by unfold u; omega)]
          unfold u
          omega)
        have ux : zvertex hn (u : Int) ∈ A := by
          obtain ⟨b,hb,hb'⟩ := Finset.mem_map.mp hy
          rw [← hy'] at hb'
          exact f.injective hb' ▸ hb
        have vx : zvertex hn (-(v : Int)) ∈ A := by
          obtain ⟨b,hb,hb'⟩ := Finset.mem_map.mp hx
          rw [← hx'] at hb'
          exact f.injective hb' ▸ hb
        exact ⟨u,v,by unfold u; omega,by unfold v; omega,by unfold u v; omega,ux,vx⟩
  ext B
  constructor
  · intro hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    exact (hequiv A).mp hA
  · intro hB
    have surj := Finite.surjective_of_injective f.injective
    let inv := (Equiv.ofBijective f ⟨f.injective,surj⟩).symm.toEmbedding
    let A := B.map inv
    have he : A.map f = B := by
      unfold A
      rw [Finset.map_map]
      have h : inv.trans f = Function.Embedding.refl (Fin n) := by
        apply Function.Embedding.ext
        intro x
        exact (Equiv.ofBijective f ⟨f.injective,surj⟩).apply_symm_apply x
      rw [h,Finset.map_refl]
    refine Finset.mem_image.mpr ⟨A,(hequiv A).mpr ?_,he⟩
    rwa [he]

theorem consecutive_window_card {j n : Nat} (h : 2*j+1 ≤ n) (i : Nat) (hi : i < 2*j+1) :
    (coreWindow (by omega : 0 < 2*j+1) (consecutiveCore h) (j : Int) (i : Int)).card =
      if i ≤ j then j+1 else n-j := by
  have hleft : (coreVertex (by omega : 0 < 2*j+1) (consecutiveCore h) (i : Int)).val = i := by
    change ((i : Int) % (2*j+1 : Nat)).toNat = i
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ (i : Int)) (by omega : (i : Int) < (2*j+1 : Nat))]
    simp
  by_cases hij : i ≤ j
  · have hright : (coreVertex (by omega : 0 < 2*j+1) (consecutiveCore h)
        ((i : Int)+j)).val = i+j := by
      change (((i : Int)+j) % (2*j+1 : Nat)).toNat = i+j
      rw [Int.emod_eq_of_lt (by omega : 0 ≤ (i : Int)+j)
        (by omega : (i : Int)+j < (2*j+1 : Nat))]
      omega
    rw [coreWindow,arcCC_card,ite_eq_left hij,cw,hleft,hright,
      ite_eq_left (by omega : i ≤ i+j)]
    omega
  · have hright : (coreVertex (by omega : 0 < 2*j+1) (consecutiveCore h)
        ((i : Int)+j)).val = i-j-1 := by
      change (((i : Int)+j) % (2*j+1 : Nat)).toNat = i-j-1
      have hh : ((i : Int)+j) / (2*j+1 : Nat) = 1 ∧
        ((i : Int)+j) % (2*j+1 : Nat) = i-(j : Int)-1 :=
        (Int.ediv_emod_unique (by omega : (0 : Int) < (2*j+1 : Nat))).mpr
          ⟨by push_cast; omega, by omega, by omega⟩
      rw [hh.2]
      omega
    rw [coreWindow,arcCC_card,ite_eq_right hij,cw,hleft,hright,
      ite_eq_right (by omega : ¬ i ≤ i-j-1)]
    omega

def consecutiveData {j n : Nat} (hj : 0 < j) (h : 2*j+1 ≤ n) : WindowData n (j+1) :=
  ⟨2*j+1,by omega,consecutiveCore h,(j : Int),by omega,by push_cast; omega,by
    intro i
    rw [consecutive_window_normalize h i]
    have hk : (i % (2*j+1 : Nat)).toNat < 2*j+1 := by
      have := Int.emod_lt_of_pos i (by omega : (0 : Int) < (2*j+1 : Nat))
      omega
    rw [consecutive_window_card h _ hk]
    split <;> omega⟩

theorem consecutiveData_profile {j n : Nat} (hj : 0 < j) (h : 2*j+1 ≤ n) (a : Fin (2*j+1)) :
    (consecutiveData hj h).profile.d a = if a.val = 2*j then n-2*j else 1 := by
  show widthAt (by omega : 0 < 2*j+1) (consecutiveCore h) (a.val : Int) = _
  unfold widthAt coreVertex
  rw [zvertex_of_val]
  have hleft : ((consecutiveCore h) a).val = a.val := rfl
  by_cases hl : a.val = 2*j
  · have he : (a.val : Int)+1 = (2*j+1 : Nat) := by push_cast; omega
    rw [he]
    have hmod : zvertex (by omega : 0 < 2*j+1) ((2*j+1 : Nat) : Int) =
        zvertex (by omega : 0 < 2*j+1) 0 := by
      simpa using zvertex_period (by omega : 0 < 2*j+1) 0
    rw [hmod,cw,hleft]
    have hz : ((consecutiveCore h) (zvertex (by omega : 0 < 2*j+1) 0)).val = 0 := by
      change ((0 : Int) % (2*j+1 : Nat)).toNat = 0
      simp
    rw [hz,ite_eq_left hl,ite_eq_right (by omega : ¬ a.val ≤ 0)]
    omega
  · have hz : ((consecutiveCore h) (zvertex (by omega : 0 < 2*j+1) ((a.val : Int)+1))).val =
        a.val+1 := by
      change (((a.val : Int)+1) % (2*j+1 : Nat)).toNat = a.val+1
      rw [Int.emod_eq_of_lt (by omega : 0 ≤ (a.val : Int)+1)
        (by have := a.isLt; omega : (a.val : Int)+1 < (2*j+1 : Nat))]
      omega
    rw [cw,hleft,hz,ite_eq_right hl,ite_eq_left (by omega : a.val ≤ a.val+1)]
    omega

theorem consecutiveData_family {j n : Nat} (hj : 0 < j) (h : 2*j+1 ≤ n) :
    (consecutiveData hj h).family =
      rotateFamily (by omega : 0 < n) (⟨j,by omega⟩ : Fin n)
        (paperCanonical (by omega : 0 < n) (j+1)) := by
  rw [paper_canonical_rotated h]
  exact consecutive_family_is_centered hj h

def WidthCode.cyclicEq (C D : WidthCode) : Prop :=
  C.m = D.m ∧ C.j = D.j ∧
    ∃ s : Int, ∀ i : Int, C.d (zvertex C.hm i) = D.d (zvertex D.hm (i+s))

theorem WindowData.rotated_profile {n r : Nat} (hn : 0 < n) (D E : WindowData n r)
    (h : D.profile.cyclicEq E.profile) :
    ∃ t, D.family = rotateFamily hn t E.family := by
  obtain ⟨hm,hj,s,h⟩ := h
  cases D with
  | mk m hm₀ e j hj₀ ho hw =>
    cases E with
    | mk m' hm₀' e' j' hj₀' ho' hw' =>
      dsimp [WindowData.profile] at hm hj h
      subst m'
      subst j'
      have hm' : 1 < m := by omega
      have hh : ∀ i : Int, widthAt hm₀ e i = widthAt hm₀ e' (i+s) := by
        intro i
        simpa only [widthAt_mod] using h i
      exact rotated_widths_family hm₀ hn hm' e e' j s hh

theorem rotateFamily_card {n : Nat} (hn : 0 < n) (t : Fin n) (H : Finset (Finset (Fin n))) :
    (rotateFamily hn t H).card = H.card := by
  unfold rotateFamily
  apply Finset.card_image_of_injective
  exact Finset.map_injective _

/-- Assembly for the exact optimization, in the centered version of the
authors' canonical construction. Remaining assumptions explicitly state
the counting identity and the two conclusions of the numeric optimizer. -/
theorem integrate_centered_optimization {j n : Nat} (hj : 0 < j) (h : 2*j+1 ≤ n) (hn' : 2*(j+1) ≤ n)
    (score : WidthCode → Nat)
    (count : ∀ D : WindowData n (j+1), D.family.card = score D.profile)
    (minimize : ∀ C, C.legal n (j+1) → score (consecutiveData hj h).profile ≤ score C)
    (rigid : ∀ C, C.legal n (j+1) → score C = score (consecutiveData hj h).profile →
      C.cyclicEq (consecutiveData hj h).profile) :
    Saturated (r := j+1) (centeredCanonical h) ∧
    (centeredCanonical h).card = score (consecutiveData hj h).profile ∧
    (paperCanonical (by omega : 0 < n) (j+1)).card = score (consecutiveData hj h).profile ∧
    (∀ H : Finset (Finset (Fin n)), Saturated (r := j+1) H →
      score (consecutiveData hj h).profile ≤ H.card) ∧
    (∀ H : Finset (Finset (Fin n)), Saturated (r := j+1) H →
      H.card = score (consecutiveData hj h).profile →
      ∃ t, H = rotateFamily (by omega : 0 < n) t (centeredCanonical h)) := by
  have hn : 0 < n := by omega
  have hc : (consecutiveData hj h).family = centeredCanonical h := consecutive_family_is_centered hj h
  have hc' : (centeredCanonical h).card = score (consecutiveData hj h).profile := by rw [← hc,count]
  have hp : (paperCanonical hn (j+1)).card = (centeredCanonical h).card := by
    rw [← paper_canonical_rotated h,rotateFamily_card]
  refine ⟨?_,hc',hp.trans hc',?_,?_⟩
  · rw [← hc]
    exact WindowData.saturated _ hn (by omega)
  · intro H hh
    obtain ⟨D,hD⟩ := classify_as_data hn' (by omega) hh
    rw [hD,count]
    exact minimize D.profile (D.profile_legal hn)
  · intro H hh he
    obtain ⟨D,hD⟩ := classify_as_data hn' (by omega) hh
    rw [hD,count] at he
    obtain ⟨t,ht⟩ := D.rotated_profile hn (consecutiveData hj h)
      (rigid D.profile (D.profile_legal hn) he)
    exact ⟨t,by rw [hD,ht,hc]⟩

theorem rotateVertex_comp {n : Nat} (hn : 0 < n) (s t x : Fin n) :
    rotateVertex hn t (rotateVertex hn s x) = rotateVertex hn (rotateVertex hn t s) x := by
  change zvertex hn (((zvertex hn ((x.val : Int)+s.val)).val : Int)+t.val) =
    zvertex hn ((x.val : Int)+((zvertex hn ((s.val : Int)+t.val)).val : Int))
  rw [zvertex_add_residue]
  have he : (x.val : Int) + ((zvertex hn ((s.val : Int)+t.val)).val : Int) =
      ((zvertex hn ((s.val : Int)+t.val)).val : Int) + (x.val : Int) := Int.add_comm ..
  rw [he,zvertex_add_residue]
  congr 1
  omega

theorem rotateFamily_comp {n : Nat} (hn : 0 < n) (s t : Fin n) (H : Finset (Finset (Fin n))) :
    rotateFamily hn t (rotateFamily hn s H) = rotateFamily hn (rotateVertex hn t s) H := by
  unfold rotateFamily
  rw [Finset.image_image]
  congr 1
  funext A
  rw [Function.comp_apply,Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro x
  exact rotateVertex_comp hn s t x

theorem rotate_separated {n : Nat} (hn : 0 < n) (t : Fin n) (A B : Finset (Fin n)) :
    Separated (A.map (rotateVertex hn t)) (B.map (rotateVertex hn t)) ↔ Separated A B := by
  let f := rotateVertex hn t
  have surj := Finite.surjective_of_injective f.injective
  have memCC : ∀ a b x, f x ∈ arcCC (f a) (f b) ↔ x ∈ arcCC a b := by
    intro a b x
    rw [mem_arcCC,mem_arcCC,rotateVertex_cw,rotateVertex_cw]
  have memOO : ∀ a b x, f x ∈ arcOO (f a) (f b) ↔ x ∈ arcOO a b := by
    intro a b x
    rw [mem_arcOO,mem_arcOO,rotateVertex_cw,rotateVertex_cw]
  have dir : ∀ A B, DirSeparated (A.map f) (B.map f) ↔ DirSeparated A B := by
    intro A B
    constructor
    · rintro ⟨p,q,hpq,hA,hB⟩
      obtain ⟨a,rfl⟩ := surj p
      obtain ⟨b,rfl⟩ := surj q
      refine ⟨a,b,fun he => hpq (congrArg f he),?_,?_⟩
      · intro x hx
        exact (memCC a b x).mp (hA (Finset.mem_map_of_mem f hx))
      · intro x hx
        exact (memOO b a x).mp (hB (Finset.mem_map_of_mem f hx))
    · rintro ⟨a,b,hab,hA,hB⟩
      refine ⟨f a,f b,f.injective.ne hab,?_,?_⟩
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact (memCC a b y).mpr (hA hy)
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact (memOO b a y).mpr (hB hy)
  exact or_congr (dir A B) (dir B A)

theorem saturated_of_rotate_saturated {n r : Nat} (hn : 0 < n) (t : Fin n)
    {H : Finset (Finset (Fin n))} (sat : Saturated (r := r) (rotateFamily hn t H)) :
    Saturated (r := r) H := by
  let f := rotateVertex hn t
  have memF : ∀ A : Finset (Fin n), A.map f ∈ rotateFamily hn t H ↔ A ∈ H := by
    intro A
    constructor
    · intro h
      obtain ⟨B,hB,h⟩ := Finset.mem_image.mp h
      have hh : B = A := Finset.map_injective f h
      simpa only [hh] using hB
    · intro h
      exact Finset.mem_image_of_mem _ h
  refine ⟨?_,?_,?_⟩
  · intro A hA
    have hh := sat.1 (A.map f) ((memF A).mpr hA)
    rwa [Finset.card_map] at hh
  · intro A hA B hB hs
    exact sat.2.1 (A.map f) ((memF A).mpr hA) (B.map f) ((memF B).mpr hB)
      ((rotate_separated hn t A B).mpr hs)
  · intro A hA hnA
    have hn' : A.map f ∉ rotateFamily hn t H := fun h => hnA ((memF A).mp h)
    obtain ⟨B,hB,sep⟩ := sat.2.2 (A.map f) (by rwa [Finset.card_map]) hn'
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hB
    exact ⟨C,hC,(rotate_separated hn t A C).mp sep⟩

theorem integrate_source_optimization {j n : Nat} (hj : 0 < j) (h : 2*j+1 ≤ n) (hn' : 2*(j+1) ≤ n)
    (score : WidthCode → Nat)
    (count : ∀ D : WindowData n (j+1), D.family.card = score D.profile)
    (minimize : ∀ C, C.legal n (j+1) → score (consecutiveData hj h).profile ≤ score C)
    (rigid : ∀ C, C.legal n (j+1) → score C = score (consecutiveData hj h).profile →
      C.cyclicEq (consecutiveData hj h).profile) :
    Saturated (r := j+1) (paperCanonical (by omega : 0 < n) (j+1)) ∧
    (paperCanonical (by omega : 0 < n) (j+1)).card = score (consecutiveData hj h).profile ∧
    (∀ H : Finset (Finset (Fin n)), Saturated (r := j+1) H →
      score (consecutiveData hj h).profile ≤ H.card) ∧
    (∀ H : Finset (Finset (Fin n)), Saturated (r := j+1) H →
      H.card = score (consecutiveData hj h).profile →
      ∃ t, H = rotateFamily (by omega : 0 < n) t (paperCanonical (by omega : 0 < n) (j+1))) := by
  have hn : 0 < n := by omega
  obtain ⟨sat,_,c,lower,uniq⟩ :=
    integrate_centered_optimization hj h hn' score count minimize rigid
  have eq := paper_canonical_rotated h
  let p : Fin n := ⟨j,by omega⟩
  refine ⟨saturated_of_rotate_saturated hn p (eq.symm ▸ sat),c,lower,?_⟩
  intro H hh he
  obtain ⟨t,ht⟩ := uniq H hh he
  exact ⟨rotateVertex hn t p,by rw [ht,← eq,rotateFamily_comp]⟩

end ConvexMatching

