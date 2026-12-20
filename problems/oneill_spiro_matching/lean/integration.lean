module

public import problems.oneill_spiro_matching.lean.canonical
public import problems.oneill_spiro_matching.lean.count
public import problems.oneill_spiro_matching.lean.optimizer

/-! Connect the classified family to the numeric optimizer. -/

@[expose] public section


namespace ConvexMatching
open Finset
open scoped BigOperators
open GeometricMatchingOptimizer

def WidthCode.toNumeric (C : WidthCode) (i : Nat) : Nat := C.d (zvertex C.hm (i : Int))

def numericCode (ell : Nat) (hel : 1 ≤ ell) (δ : Nat → Nat) : WidthCode :=
  ⟨2*ell+1,by omega,(ell : Int),by omega,by push_cast; omega,fun i => δ i.val⟩

theorem WidthCode.mod_nat (C : WidthCode) (i : Nat) (hi : i < C.m) :
    (zvertex C.hm (i : Int)).val = i := by
  let a : Fin C.m := ⟨i,hi⟩
  have hh := zvertex_of_val C.hm a
  exact congrArg Fin.val hh

theorem numeric_moving_eq_mass (C : WidthCode) {ell i : Nat} (he : C.j = (ell : Int))
    (hi : i < 2*ell+1) :
    movingSum ell C.toNumeric i = C.mass (i : Int) := by
  have hm : C.m = 2*ell+1 := by have := C.odd_size; omega
  have hs : windowSites ell 0 = range ell := by
    ext x
    simp only [windowSites,mem_filter,mem_range,Window]
    omega
  have hw := movingSum_rotation C.toNumeric (a := i) (i := 0)
    (by omega : i ≤ 2*ell+1) (by omega : 0 < 2*ell+1)
  rw [spin_zero hi,movingSum_sites,hs] at hw
  rw [← hw]
  unfold WidthCode.mass
  rw [he, Int.toNat_natCast]
  apply Finset.sum_congr rfl
  intro k hk
  have hkr := mem_range.mp hk
  have hk2 : i+k < 2*C.m := by omega
  have hs' : ((spin (2*ell+1) i k : Nat) : Int) =
      ((i : Int)+k) % (C.m : Int) := by
    by_cases hlt : i+k < 2*ell+1
    · rw [spin,ite_eq_left (by omega : k+i < 2*ell+1)]
      have ha := Int.emod_eq_of_lt (by omega : 0 ≤ (i : Int)+k)
        (by omega : (i : Int)+k < (C.m : Int))
      rw [ha]
      omega
    · rw [spin,ite_eq_right (by omega : ¬ k+i < 2*ell+1)]
      have h := (Int.ediv_emod_unique (a := (i : Int)+k)
        (r := (i : Int)+k-(C.m : Int)) (q := 1)
        (by have := C.hm; omega : 0 < (C.m : Int))).mpr ⟨by ring,by omega,by omega⟩
      rw [h.2]
      rw [Nat.cast_sub (by omega : 2*ell+1 ≤ k+i)]
      push_cast
      omega
  unfold rotatedWidth WidthCode.toNumeric
  rw [hs']
  congr 1
  apply Fin.ext
  change ((((i : Int)+k) % (C.m : Int)) % (C.m : Int)).toNat =
    (((i : Int)+k) % (C.m : Int)).toNat
  rw [Int.emod_emod]

theorem numeric_congr_moving {ell i : Nat} {δ ε : Nat → Nat}
    (h : ∀ a < 2*ell+1, δ a = ε a) : movingSum ell δ i = movingSum ell ε i := by
  unfold movingSum
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x (mem_range.mp hx)]

theorem profile_valid_numeric {n r : Nat} (C : WidthCode) (h : C.legal n r)
    {ell : Nat} (he : C.j = (ell : Int)) :
    ValidWidth n r ell C.toNumeric := by
  have hm : C.m = 2*ell+1 := by have := C.odd_size; omega
  refine ⟨?_,?_,?_⟩
  · rw [← hm,← Fin.sum_univ_eq_sum_range]
    simpa [WidthCode.toNumeric,zvertex_of_val] using h.2.1
  · intro i hi
    exact h.1 _
  · intro i hi
    rw [numeric_moving_eq_mass C he hi]
    have := h.2.2 i
    omega

theorem numeric_legal_profile {n r ell : Nat} {δ : Nat→Nat}
    (hel : 1 ≤ ell) (hv : ValidWidth n r ell δ) :
    (numericCode ell hel δ).legal n r := by
  let C := numericCode ell hel δ
  have him : ∀ i < 2*ell+1, C.toNumeric i = δ i := by
    intro i hi
    change δ (zvertex C.hm (i : Int)).val = δ i
    rw [C.mod_nat i hi]
  refine ⟨?_,?_,?_⟩
  · intro a
    exact hv.2.1 a.val a.isLt
  · change (∑ a : Fin (2*ell+1), δ a.val) = n
    rw [Fin.sum_univ_eq_sum_range δ]
    exact hv.1
  · intro i
    let a := (zvertex C.hm i).val
    have ha : a < 2*ell+1 := (zvertex C.hm i).isLt
    have hi0 : (a : Int) = i % (C.m : Int) := zvertex_val_cast C.hm i
    have period : C.mass (a : Int) = C.mass i := by
      unfold WidthCode.mass
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
      apply Fin.ext
      change (((a : Int)+(k : Int)) % (C.m : Int)).toNat =
        ((i+(k : Int)) % (C.m : Int)).toNat
      rw [hi0]
      congr 1
      have hh := Int.add_emod (i % (C.m : Int)) (k : Int) (C.m : Int)
      rw [Int.emod_emod] at hh
      rw [hh, ← Int.add_emod]
    have hm := numeric_moving_eq_mass C (ell := ell) rfl ha
    rw [numeric_congr_moving him,period] at hm
    have h := hv.2.2 a ha
    change r ≤ 1+C.mass i
    omega

theorem WindowData.numeric_energy {n r : Nat} (hn : 0 < n) (hr : 0 < r)
    (D : WindowData n r) {ell : Nat} (he : D.j = (ell : Int)) :
    (D.family.card : Int) = windowEnergy n r ell (movingSum ell D.profile.toNumeric) := by
  rw [GeometricMatchingCount.card_windowData_profile hn hr D,
    windowEnergy_eq_mathlib]
  have hm : D.m = 2*ell+1 := by have := D.odd_size; omega
  rw [hm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [numeric_moving_eq_mass D.profile he (mem_range.mp hi)]

theorem spin_eq_mod {m a i : Nat} (ha : a < m) (hi : i < m) :
    (spin m a i : Int) = ((i : Int)+a) % (m : Int) := by
  by_cases hh : i+a < m
  · rw [spin,ite_eq_left hh,Int.emod_eq_of_lt (by omega : 0 ≤ (i : Int)+a)
      (by omega : (i : Int)+a < (m : Int))]
    omega
  · rw [spin,ite_eq_right hh]
    have h := (Int.ediv_emod_unique (a := (i : Int)+a) (r := (i : Int)+a-(m : Int))
      (q := 1) (by omega : (0 : Int) < (m : Int))).mpr ⟨by ring,by omega,by omega⟩
    rw [h.2,Nat.cast_sub (by omega : m ≤ i+a)]
    omega

theorem WidthCode.spin_numeric {C : WidthCode} {a i : Nat} (ha : a < C.m) (hi : i < C.m) :
    C.toNumeric (spin C.m a i) = C.d (zvertex C.hm ((i : Int)+a)) := by
  unfold WidthCode.toNumeric
  rw [spin_eq_mod ha hi]
  congr 1
  apply Fin.ext
  change ((((i : Int)+a) % (C.m : Int)) % (C.m : Int)).toNat =
    (((i : Int)+a) % (C.m : Int)).toNat
  rw [Int.emod_emod]

theorem consecutive_rotates_numeric {n j : Nat} (hj : 0 < j) (hn : 2*j+1 ≤ n) :
    ∀ i < 2*j+1,
      rotatedWidth j (2*j) (consecutiveData hj hn).profile.toNumeric i = consecutiveWidth n j i := by
  intro i hi
  let C := (consecutiveData hj hn).profile
  change C.toNumeric (spin (2*j+1) (2*j) i) = consecutiveWidth n j i
  have hh := spin_lt (a := 2*j) (by omega : 2*j ≤ 2*j+1) hi
  let a : Fin (2*j+1) := zvertex (by omega : 0 < 2*j+1) (spin (2*j+1) (2*j) i : Int)
  change C.d a = consecutiveWidth n j i
  have haem : a.val = spin (2*j+1) (2*j) i := C.mod_nat _ hh
  change (consecutiveData hj hn).profile.d a = _
  rw [consecutiveData_profile,haem]
  unfold consecutiveWidth spin
  by_cases he : i=0
  · simp [he]
  · have hnot : ¬ i+2*j < 2*j+1 := by omega
    rw [ite_eq_right he,ite_eq_right hnot]
    have h : i+2*j-(2*j+1) ≠ 2*j := by omega
    rw [ite_eq_right h]

theorem numerical_consecutive_card {n j : Nat} (hj : 1 < j) (h : 2*j+1 ≤ n) :
    (paperCanonical (by omega : 0 < n) (j+1)).card =
      windowEnergy n (j+1) j (movingSum j (consecutiveWidth n j)) := by
  let D := consecutiveData (by omega : 0 < j) h
  have hc := D.numeric_energy (by omega : 0 < n) (by omega : 0 < j+1) (ell := j) rfl
  have he := consecutiveData_family (by omega : 0 < j) h
  rw [he,rotateFamily_card] at hc
  change (↑((paperCanonical (by omega : 0 < n) (j+1)).card) : Int) =
    windowEnergy n (j+1) j (movingSum j D.profile.toNumeric) at hc
  rw [hc,← energy_rotation D.profile.toNumeric (by omega : 2*j ≤ 2*j+1)]
  unfold windowEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [numeric_congr_moving (consecutive_rotates_numeric (by omega : 0 < j) h)]

theorem numeric_rotate_matches_core {n r ell : Nat} (hn : 0 < n) (D : WindowData n r)
    (hj : D.j = (ell : Int)) (hr : ell+1 = r) (hell : 0 < ell) (hw : 2*ell+1 ≤ n)
    (hrot : ∃ a < 2*ell+1, ∀ i < 2*ell+1, rotatedWidth ell a D.profile.toNumeric i =
      consecutiveWidth n ell i) :
    ∃ t, D.family = rotateFamily hn t (paperCanonical hn r) := by
  subst r
  let E := consecutiveData hell hw
  obtain ⟨a,ha,hmatch⟩ := hrot
  have hm : D.m = 2*ell+1 := by have := D.odd_size; omega
  have codeEq : D.profile.cyclicEq E.profile := by
    refine ⟨hm,hj,⟨(2*ell : Nat)-(a : Int),?_⟩⟩
    intro i
    let u := (zvertex D.hm (i - (a : Int))).val
    have hu : u < 2*ell+1 := by have := (zvertex D.hm (i-(a : Int))).isLt; omega
    have hleft := hmatch u hu
    have hright := consecutive_rotates_numeric hell hw u hu
    have hsame : rotatedWidth ell a D.profile.toNumeric u =
        rotatedWidth ell (2*ell) E.profile.toNumeric u := hleft.trans hright.symm
    unfold rotatedWidth at hsame
    have hd := WidthCode.spin_numeric (C := D.profile) (a := a) (i := u)
      (by change a < D.m; omega) (by change u < D.m; omega)
    have he := WidthCode.spin_numeric (C := E.profile) (a := 2*ell) (i := u) (by change 2*ell < 2*ell+1; omega) hu
    change D.profile.toNumeric (spin D.m a u) =
      D.profile.d (zvertex D.hm ((u : Int)+a)) at hd
    rw [hm] at hd
    change E.profile.toNumeric (spin (2*ell+1) (2*ell) u) =
      E.profile.d (zvertex E.hm ((u : Int)+(2*ell : Nat))) at he
    rw [hd,he] at hsame
    have hda : zvertex D.hm ((u : Int)+a) = zvertex D.hm i := by
      unfold u
      rw [zvertex_add_residue]
      have h : i-(a : Int)+(a : Int) = i := by omega
      rw [h]
    have heb : zvertex E.hm ((u : Int)+(2*ell : Nat)) =
        zvertex E.hm (i+((2*ell : Nat)-(a : Int))) := by
      unfold u
      apply Fin.ext
      change ((((zvertex D.hm (i-(a : Int))).val : Int)+(2*ell : Nat)) %
        (E.m : Int)).toNat = ((i+((2*ell : Nat)-(a : Int))) % (E.m : Int)).toNat
      rw [zvertex_val_cast]
      have hme : E.m = D.m := hm.symm
      rw [hme]
      congr 1
      calc
        (((i-(a : Int)) % (D.m : Int))+(2*ell : Nat)) % (D.m : Int) =
            ((i-(a : Int))+(2*ell : Nat)) % (D.m : Int) := by
            have hh := Int.add_emod ((i-(a : Int)) % (D.m : Int)) (2*ell : Nat) (D.m : Int)
            rw [Int.emod_emod] at hh
            rw [hh, ← Int.add_emod]
        _ = (i+((2*ell : Nat)-(a : Int))) % (D.m : Int) := by congr 1; omega
    change widthAt D.hm D.core ((zvertex D.hm ((u : Int)+a)).val : Int) =
      widthAt E.hm E.core ((zvertex E.hm ((u : Int)+(2*ell : Nat))).val : Int) at hsame
    rw [hda,heb] at hsame
    exact hsame
  obtain ⟨t,ht⟩ := D.rotated_profile hn E codeEq
  let cent : Fin n := ⟨ell,by omega⟩
  refine ⟨rotateVertex hn t cent,?_⟩
  rw [ht]
  unfold E
  rw [consecutiveData_family,rotateFamily_comp]

theorem numeric_profile_energy_from_code {n r ell : Nat} {δ : Nat → Nat} (hn : 0 < n)
    (hr : 0 < r) (hel : 1 ≤ ell) (D : WindowData n r)
    (hD : D.profile = numericCode ell hel δ) :
    (D.family.card : Int) = windowEnergy n r ell (movingSum ell δ) := by
  have hj : D.j = (ell : Int) := congrArg WidthCode.j hD
  rw [D.numeric_energy hn hr hj,hD]
  unfold windowEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [numeric_congr_moving (i := i) (fun x hx => by
    change δ (zvertex (numericCode ell hel δ).hm (x : Int)).val = δ x
    rw [(numericCode ell hel δ).mod_nat x hx])]

theorem global_numeric_from_minimum {n r : Nat} (hn : 0 < n) (hr : 2 ≤ r)
    (D : WindowData n r) (hmin : ∀ H : Finset (Finset (Fin n)), Saturated (r := r) H → D.family.card ≤ H.card) :
    GlobalMinWidth n r D.j.toNat D.profile.toNumeric := by
  have hp := D.j_pos
  have hj : D.j = (D.j.toNat : Int) := (Int.toNat_of_nonneg (by omega)).symm
  refine ⟨profile_valid_numeric D.profile (D.profile_legal hn) hj,?_⟩
  intro ell hel δ hvalid
  obtain ⟨Q,hQ⟩ := WidthCode.realize_legal (numericCode ell hel δ) (numeric_legal_profile hel hvalid) hn
  have heQ := numeric_profile_energy_from_code hn (by omega : 0 < r) hel Q hQ
  have heD := D.numeric_energy hn (by omega : 0 < r) hj
  rw [← heD,← heQ]
  exact_mod_cast hmin Q.family (Q.saturated hn hr)

/-- Exact geometric bounds required by the numeric optimizer.  The first
bound is for a short profile with the distinguished large gap last. -/
structure FinalGeometricBounds (n r : Nat) : Prop where
  shortLower : ∀ ell : Nat, 1 ≤ ell → ∀ ε : Nat→Nat, ValidWidth n r ell ε → ell < r-1 →
    let b := 1+∑ i ∈ Finset.range (2*ell), ε i
    b ≤ r^2 → choose r 2 < staircasePairCount ell ε →
    (choose (n-1) (r-1) : Int)+((choose r 2+1)*choose (n-b) (r-2):Nat) ≤
      windowEnergy n r ell (movingSum ell ε)+(choose (b-1) 2*choose n (r-3):Nat)
  canonicalUpper : windowEnergy n r (r-1) (movingSum (r-1) (consecutiveWidth n (r-1))) ≤
    (choose (n-1) (r-1) : Int) + (choose r 2*choose (n-(2*r-1)) (r-2):Nat) +
    (choose (2*r-2) 3*choose n (r-3):Nat)

theorem minimum_has_canonical_shape {n r : Nat} (hr : 3 ≤ r) (hsize : 2*r^5 ≤ n)
    (bounds : FinalGeometricBounds n r) (H : Finset (Finset (Fin n))) (hH : Saturated (r := r) H)
    (hmin : ∀ F : Finset (Finset (Fin n)), Saturated (r := r) F → H.card ≤ F.card) :
    ∃ t, H = rotateFamily (by have := Nat.le_self_pow (by decide : (5:Nat) ≠ 0) r; omega : 0 < n)
      t (paperCanonical (by have := Nat.le_self_pow (by decide : (5:Nat) ≠ 0) r; omega : 0 < n) r) := by
  have hpow := Nat.le_self_pow (by decide : (5:Nat) ≠ 0) r
  have hn : 0 < n := by omega
  obtain ⟨D,hD⟩ := classify_as_data (by omega : 2*r ≤ n) (by omega : 2 ≤ r) hH
  let ell := D.j.toNat
  have hj : D.j = (ell : Int) := (Int.toNat_of_nonneg (by have := D.j_pos; omega)).symm
  have hel : 1 ≤ ell := by have := D.j_pos; omega
  have hm := global_numeric_from_minimum hn (by omega : 2 ≤ r) D
    (by intro F hf; rw [← hD]; exact hmin F hf)
  obtain ⟨he,hrot,_⟩ := global_min_width_with_geometric_bounds hr hsize hel hm
    (bounds.shortLower ell hel) bounds.canonicalUpper
  have hw : 2*ell+1 ≤ n := by omega
  obtain ⟨t,ht⟩ := numeric_rotate_matches_core hn D hj (by omega) (by omega) hw hrot
  exact ⟨t,hD.trans ht⟩

/-- All conclusions of Conjecture 1, conditional only on the two explicit
geometric cardinal estimates proved in the residual module. -/
theorem oneill_spiro_conjecture1_from_geometric_bounds {n r : Nat} (hr : 3 ≤ r) (hsize : 2*r^5 ≤ n)
    (bounds : FinalGeometricBounds n r) :
    let hn : 0 < n := by have := Nat.le_self_pow (by decide : (5:Nat) ≠ 0) r; omega
    let C := paperCanonical hn r
    Saturated (r := r) C ∧
    (C.card : Int) = (n.choose r : Int)-((n-r).choose r : Nat)-
      ((r-1:Nat):Int)*((n-r-1).choose (r-1) : Nat) ∧
    (∀ H : Finset (Finset (Fin n)), Saturated (r := r) H → C.card ≤ H.card) ∧
    (∀ H : Finset (Finset (Fin n)), Saturated (r := r) H → H.card = C.card →
      ∃ t, H = rotateFamily hn t C) := by
  classical
  have hpow := Nat.le_self_pow (by decide : (5:Nat) ≠ 0) r
  have hn : 0 < n := by omega
  let C := paperCanonical hn r
  change Saturated (r := r) C ∧ _ ∧ _ ∧ _
  let j := r-1
  have hj : 1 < j := by unfold j; omega
  have hnon : 2*j+1 ≤ n := by unfold j; omega
  have hjr : j+1 = r := by unfold j; omega
  let D := consecutiveData (by omega : 0 < j) hnon
  have hd : D.family = rotateFamily hn (⟨j,by omega⟩ : Fin n) (paperCanonical hn (j+1)) :=
    consecutiveData_family (by omega : 0 < j) hnon
  have hsat' : Saturated (r := j+1) (paperCanonical hn (j+1)) :=
    saturated_of_rotate_saturated hn (⟨j,by omega⟩ : Fin n) (hd ▸ D.saturated hn (by omega))
  have hsat : Saturated (r := r) C := by simpa only [hjr] using hsat'
  have hcard := numerical_consecutive_card hj hnon
  rw [consecutive_window_energy (by omega) (by omega) hnon] at hcard
  rw [hjr] at hcard
  change (C.card : Int) = consecutiveCost n r (r-1) at hcard
  rw [consecutive_canonical_eq_mathlib hr (by omega)] at hcard
  let S := (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (Saturated (r := r))
  have smem : ∀ F, F ∈ S ↔ Saturated (r := r) F := by intro F; simp [S]
  let V := S.image Finset.card
  have hnV : V.Nonempty := (show S.Nonempty from ⟨C,(smem C).mpr hsat⟩).image _
  obtain ⟨H,hH,hHv⟩ := Finset.mem_image.mp (Finset.min'_mem V hnV)
  have satH := (smem H).mp hH
  have hMin : ∀ F : Finset (Finset (Fin n)), Saturated (r := r) F → H.card ≤ F.card := by
    intro F hF
    rw [hHv]
    exact Finset.min'_le V _ (Finset.mem_image_of_mem _ ((smem F).mpr hF))
  obtain ⟨t,ht⟩ := minimum_has_canonical_shape hr hsize bounds H satH hMin
  have hCH : H.card = C.card := by rw [ht,rotateFamily_card]
  refine ⟨hsat,hcard,?_ ,?_⟩
  · intro F hF
    rw [← hCH]
    exact hMin F hF
  · intro F hF hFc
    exact minimum_has_canonical_shape hr hsize bounds F hF
      (by intro G hG; rw [hFc,← hCH]; exact hMin G hG)

end ConvexMatching

