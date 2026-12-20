module

public import problems.oneill_spiro_matching.lean.classification
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-! Positive-width codes, realization and rotation. -/

@[expose] public section

namespace ConvexMatching
open Finset

/-- A classified cyclic core. The parameter j is a signed integer to agree
with the arbitrary integer indexing of the windows. -/
structure WindowData (n r : Nat) where
  m : Nat
  hm : 0 < m
  core : Fin m ↪o Fin n
  j : Int
  j_pos : 0 < j
  odd_size : (m : Int) = 2*j+1
  width_ge : ∀ i, r ≤ (coreWindow hm core j i).card

noncomputable def WindowData.family {n r : Nat} (D : WindowData n r) : Finset (Finset (Fin n)) :=
  windowFamily D.hm D.core D.j r

theorem WindowData.saturated {n r : Nat} (D : WindowData n r) (hn : 0 < n) (hr : 2 ≤ r) :
    Saturated (r := r) D.family :=
  window_family_saturated D.hm hn D.core D.j hr D.j_pos D.odd_size D.width_ge

theorem classify_as_data {n r : Nat} (hnr : 2*r ≤ n) (hr : 2 ≤ r)
    {H : Finset (Finset (Fin n))} (h : Saturated (r := r) H) :
    ∃ D : WindowData n r, H = D.family := by
  obtain ⟨m,hm,e,j,hj,hmj,wide,he⟩ := (saturated_iff_odd_windows hnr hr H).mp h
  exact ⟨⟨m,hm,e,j,hj,hmj,wide⟩,he⟩

/-- The O'Neill–Spiro canonical set family, equation (1), with center 0.
The two off-center indices are positive distances on each side. -/
noncomputable def paperCanonical {n : Nat} (hn : 0 < n) (r : Nat) :
    Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun A => A.card = r ∧
    (zvertex hn 0 ∈ A ∨ ∃ u v : Nat, 0 < u ∧ 0 < v ∧ u+v ≤ r ∧
      zvertex hn (u : Int) ∈ A ∧ zvertex hn (-(v : Int)) ∈ A)

def rotateVertex {n : Nat} (hn : 0 < n) (t : Fin n) : Fin n ↪ Fin n where
  toFun x := zvertex hn ((x.val : Int)+t.val)
  inj' := by
    intro x y he
    have hh := zvertex_inject_mod hn he
    exact Fin.ext (by
      have h := lift_eq_of_bounds ((t.val : Int)-1) (n : Int)
        ((x.val : Int)+t.val) ((y.val : Int)+t.val) (by omega) (by omega)
        (by omega) (by omega) hh
      omega)

def rotateFamily {n : Nat} (hn : 0 < n) (t : Fin n) (H : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := H.image fun A => A.map (rotateVertex hn t)

/-- Integration interface. Every field is an ordinary proof parameter.
The B-fields are geometric translations/counting; the C-fields are
numeric optimization facts. No classification axiom is needed. -/
structure OptimizationBridge (n r : Nat) (hn : 0 < n) (Code : Type) where
  admissible : Code → Prop
  profile : WindowData n r → Code
  target : Code
  score : Code → Nat
  cyclicEq : Code → Code → Prop
  -- B: reading positive widths and reconstructing a core from them.
  profile_admissible : ∀ D, admissible (profile D)
  admissible_realized : ∀ q, admissible q → ∃ D, profile D = q
  -- B: omitted-gap count and the canonical construction (source Eq. (1)).
  profile_count : ∀ D, D.family.card = score (profile D)
  target_realized : ∃ D, profile D = target ∧ D.family = paperCanonical hn r
  -- B: cumulative-width coordinates up to an ambient rotation.
  target_rigid : ∀ D, cyclicEq (profile D) target →
    ∃ t, D.family = rotateFamily hn t (paperCanonical hn r)
  -- C: numeric optimality and rigidity among optimum admissible width profiles.
  target_min : ∀ q, admissible q → score target ≤ score q
  profile_min_unique : ∀ q, admissible q →
    (∀ p, admissible p → score q ≤ score p) → cyclicEq q target

/-- Integrates the fully proved classification with the measured width-code
interface. The bridge is discharged by the count and optimizer modules. -/
theorem exact_and_unique_from_bridge {n r : Nat} (hnr : 2*r ≤ n) (hr : 2 ≤ r)
    (hn : 0 < n) {Code : Type} (B : OptimizationBridge n r hn Code) :
    Saturated (r := r) (paperCanonical hn r) ∧
    (paperCanonical hn r).card = B.score B.target ∧
    (∀ H : Finset (Finset (Fin n)), Saturated (r := r) H → B.score B.target ≤ H.card) ∧
    (∀ H : Finset (Finset (Fin n)), Saturated (r := r) H → H.card = B.score B.target →
      ∃ t, H = rotateFamily hn t (paperCanonical hn r)) := by
  obtain ⟨D,hD,hDfam⟩ := B.target_realized
  have hc : (paperCanonical hn r).card = B.score B.target := by
    rw [← hDfam, B.profile_count, hD]
  refine ⟨?_,hc,?_,?_⟩
  · rw [← hDfam]
    exact D.saturated hn hr
  · intro H hH
    obtain ⟨E,hE⟩ := classify_as_data hnr hr hH
    rw [hE,B.profile_count]
    exact B.target_min _ (B.profile_admissible E)
  · intro H hH heq
    obtain ⟨E,hE⟩ := classify_as_data hnr hr hH
    rw [hE,B.profile_count] at heq
    have hmin : ∀ q, B.admissible q → B.score (B.profile E) ≤ B.score q := by
      intro q hq
      rw [heq]
      exact B.target_min q hq
    obtain ⟨t,ht⟩ := B.target_rigid E
      (B.profile_min_unique _ (B.profile_admissible E) hmin)
    exact ⟨t,hE.trans ht⟩
open scoped BigOperators

def widthAt {m n : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n) (i : Int) : Nat :=
  cw (coreVertex hm e i) (coreVertex hm e (i+1))

theorem widthAt_sum {m n : Nat} (hm : 0 < m) (hn : 0 < n) (large : 1 < m)
    (e : Fin m ↪o Fin n) (i : Int) (s : Nat) :
    ((∑ k ∈ range s, widthAt hm e (i+(k : Int)) : Nat) : Int) =
      liftOrderedCore hm e (i+(s : Int)) - liftOrderedCore hm e i := by
  let L := liftOrderedCore hm e
  have mono : ∀ a b, a < b → L a < L b := liftOrderedCore_mono hm hn e e.strictMono
  have coord : ∀ z, zvertex hn (L z) = coreVertex hm e z := liftOrderedCore_mod hm hn e
  have term : ∀ z, (widthAt hm e z : Int) = L (z+1)-L z := by
    intro z
    have hlo := mono z (z+1) (by omega)
    have hhi := mono (z+1) (z+(m : Int)) (by omega)
    have hperiod : L (z+(m : Int)) = L z+n := liftOrderedCore_period hm e z
    have h := zvertex_clockwise_coord hn (L z) (L (z+1)) (by omega) (by omega)
    rw [coord,coord] at h
    unfold widthAt
    omega
  change _ = L (i+(s : Int))-L i
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, ih, term]
    push_cast
    rw [← Int.add_assoc]
    omega

theorem widthAt_sum_window {m n : Nat} (hm : 0 < m) (hn : 0 < n) (large : 1 < m)
    (e : Fin m ↪o Fin n) (i j : Int) (jpos : 0 ≤ j) (jlt : j < (m : Int)) :
    (coreWindow hm e j i).card = 1 + ∑ k ∈ range j.toNat, widthAt hm e (i+(k : Int)) := by
  let L := liftOrderedCore hm e
  have mono : ∀ a b, a < b → L a < L b := liftOrderedCore_mono hm hn e e.strictMono
  have coord : ∀ z, zvertex hn (L z) = coreVertex hm e z := liftOrderedCore_mod hm hn e
  have period : L (i+(m : Int)) = L i+n := liftOrderedCore_period hm e i
  have low : L i ≤ L (i+j) := by
    by_cases h : j=0
    · simp [h]
    · have h' := mono i (i+j) (by omega)
      omega
  have high := mono (i+j) (i+(m : Int)) (by omega)
  have hc := zvertex_clockwise_coord hn (L i) (L (i+j)) low (by omega)
  rw [coord,coord] at hc
  have hw := widthAt_sum hm hn large e i j.toNat
  rw [Int.toNat_of_nonneg jpos] at hw
  change _ = L (i+j) - L i at hw
  rw [coreWindow,arcCC_card]
  omega

structure WidthCode where
  m : Nat
  hm : 0 < m
  j : Int
  j_pos : 0 < j
  odd_size : (m : Int) = 2*j+1
  d : Fin m → Nat

def WidthCode.mass (C : WidthCode) (i : Int) : Nat :=
  ∑ k ∈ range C.j.toNat, C.d (zvertex C.hm (i+(k : Int)))

def WidthCode.legal (C : WidthCode) (n r : Nat) : Prop :=
  (∀ a, 0 < C.d a) ∧ (∑ a, C.d a) = n ∧ ∀ i, r ≤ 1 + C.mass i

def WindowData.profile {n r : Nat} (D : WindowData n r) : WidthCode :=
  ⟨D.m,D.hm,D.j,D.j_pos,D.odd_size,fun a => widthAt D.hm D.core (a.val : Int)⟩

theorem coreVertex_of_mod {m n : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n) (i : Int) :
    coreVertex hm e ((zvertex hm i).val : Int) = coreVertex hm e i := by
  unfold coreVertex
  rw [zvertex_of_val]

theorem widthAt_mod {m n : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n) (i : Int) :
    widthAt hm e ((zvertex hm i).val : Int) = widthAt hm e i := by
  unfold widthAt
  rw [coreVertex_of_mod]
  congr 1
  apply coreVertex_modEq hm e
  rw [zvertex_val_cast,Int.add_emod (i % (m : Int)), Int.emod_emod, ← Int.add_emod]

theorem WindowData.profile_legal {n r : Nat} (D : WindowData n r) (hn : 0 < n) :
    D.profile.legal n r := by
  have hm : 1 < D.m := by have := D.odd_size; have := D.j_pos; omega
  refine ⟨?_,?_,?_⟩
  · intro a
    change 0 < widthAt D.hm D.core (a.val : Int)
    have hh := widthAt_sum D.hm hn hm D.core (a.val : Int) 1
    have hmono := liftOrderedCore_mono D.hm hn D.core D.core.strictMono
    have hp := hmono (a.val : Int) ((a.val : Int)+1) (by omega)
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Int.add_zero,
      Nat.cast_one] at hh
    omega
  · change (∑ a : Fin D.m, widthAt D.hm D.core (a.val : Int)) = n
    rw [Fin.sum_univ_eq_sum_range (fun a : Nat => widthAt D.hm D.core (a : Int))]
    have h := widthAt_sum D.hm hn hm D.core 0 D.m
    have hp := liftOrderedCore_period D.hm D.core 0
    simp only [Int.zero_add] at h hp
    omega
  · intro i
    have h := widthAt_sum_window D.hm hn hm D.core i D.j (by have := D.j_pos; omega)
      (by have := D.j_pos; have := D.odd_size; omega)
    have hw := D.width_ge i
    rw [h] at hw
    unfold WidthCode.mass
    simpa only [WindowData.profile,widthAt_mod] using hw

def WidthCode.prefix (C : WidthCode) (s : Nat) : Nat :=
  ∑ k ∈ range s, C.d (zvertex C.hm (k : Int))

theorem WidthCode.prefix_zero (C : WidthCode) : C.prefix 0 = 0 := by simp [WidthCode.prefix]

theorem WidthCode.prefix_succ (C : WidthCode) (s : Nat) :
    C.prefix (s+1) = C.prefix s + C.d (zvertex C.hm (s : Int)) := by
  simp [WidthCode.prefix,Finset.sum_range_succ]

theorem WidthCode.prefix_strict (C : WidthCode) (hpos : ∀ a, 0 < C.d a) :
    StrictMono C.prefix := by
  apply strictMono_nat_of_lt_succ
  intro s
  rw [WidthCode.prefix_succ]
  have := hpos (zvertex C.hm (s : Int))
  omega

theorem WidthCode.prefix_total (C : WidthCode) :
    C.prefix C.m = ∑ a, C.d a := by
  rw [WidthCode.prefix,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a ha
  rw [zvertex_of_val]

def WidthCode.realizeEmbedding (C : WidthCode) {n : Nat}
    (hpos : ∀ a, 0 < C.d a) (htotal : (∑ a, C.d a) = n) : Fin C.m ↪o Fin n where
  toFun := fun a => ⟨C.prefix a.val, by
    have := C.prefix_strict hpos a.isLt
    rwa [C.prefix_total,htotal] at this⟩
  inj' := by
    intro a b h
    apply Fin.ext
    have he := congrArg Fin.val h
    exact (C.prefix_strict hpos).injective he
  map_rel_iff' := by
    intro a b
    change C.prefix a.val ≤ C.prefix b.val ↔ a.val ≤ b.val
    exact (C.prefix_strict hpos).le_iff_le

theorem WidthCode.realize_at (C : WidthCode) {n : Nat} (hpos : ∀ a, 0 < C.d a)
    (htotal : (∑ a, C.d a) = n) (a : Fin C.m) :
    widthAt C.hm (C.realizeEmbedding hpos htotal) (a.val : Int) = C.d a := by
  let e := C.realizeEmbedding hpos htotal
  have ha : coreVertex C.hm e (a.val : Int) = e a := by
    unfold coreVertex
    rw [zvertex_of_val]
  have hp := C.prefix_succ a.val
  rw [zvertex_of_val] at hp
  unfold widthAt
  change cw (coreVertex C.hm e (a.val : Int)) (coreVertex C.hm e ((a.val : Int)+1)) = C.d a
  rw [ha]
  by_cases hh : a.val+1 < C.m
  · let b : Fin C.m := ⟨a.val+1,hh⟩
    have he : coreVertex C.hm e ((a.val : Int)+1) = e b := by
      unfold coreVertex
      change e (zvertex C.hm (b.val : Int)) = e b
      rw [zvertex_of_val]
    rw [he]
    change (if C.prefix a.val ≤ C.prefix (a.val+1) then C.prefix (a.val+1)-C.prefix a.val
      else n+C.prefix (a.val+1)-C.prefix a.val) = C.d a
    rw [ite_eq_left (by omega : C.prefix a.val ≤ C.prefix (a.val+1))]
    omega
  · have hlast : a.val+1 = C.m := by omega
    let b : Fin C.m := ⟨0,C.hm⟩
    have he : coreVertex C.hm e ((a.val : Int)+1) = e b := by
      unfold coreVertex
      have hh' : (a.val : Int)+1 = C.m := by omega
      rw [hh']
      have hp0 : zvertex C.hm (C.m : Int) = zvertex C.hm 0 := by
        simpa using zvertex_period C.hm 0
      rw [hp0]
      rfl
    rw [he]
    rw [hlast,C.prefix_total,htotal] at hp
    change (if C.prefix a.val ≤ C.prefix 0 then C.prefix 0-C.prefix a.val
      else n+C.prefix 0-C.prefix a.val) = C.d a
    rw [C.prefix_zero]
    have hm : 1 < C.m := by have := C.odd_size; have := C.j_pos; omega
    have hpos' := C.prefix_strict hpos (by omega : 0 < a.val)
    rw [C.prefix_zero] at hpos'
    rw [ite_eq_right (by omega : ¬ C.prefix a.val ≤ 0)]
    omega

theorem WidthCode.realize_legal {n r : Nat} (C : WidthCode) (h : C.legal n r) (hn : 0 < n) :
    ∃ D : WindowData n r, D.profile = C := by
  let e := C.realizeEmbedding h.1 h.2.1
  have hm : 1 < C.m := by have := C.odd_size; have := C.j_pos; omega
  have wide : ∀ i, r ≤ (coreWindow C.hm e C.j i).card := by
    intro i
    rw [widthAt_sum_window C.hm hn hm e i C.j (by have := C.j_pos; omega)
      (by have := C.j_pos; have := C.odd_size; omega)]
    have hh := h.2.2 i
    unfold WidthCode.mass at hh
    convert hh using 1
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [← widthAt_mod C.hm e (i+(k : Int))]
    exact C.realize_at h.1 h.2.1 _
  let D : WindowData n r := ⟨C.m,C.hm,e,C.j,C.j_pos,C.odd_size,wide⟩
  refine ⟨D,?_⟩
  have he : (fun a : Fin C.m => widthAt C.hm e (a.val : Int)) = C.d := by
    funext a
    exact C.realize_at h.1 h.2.1 a
  change WidthCode.mk C.m C.hm C.j C.j_pos C.odd_size
    (fun a : Fin C.m => widthAt C.hm e (a.val : Int)) = C
  rw [he]

theorem zvertex_add_residue {n : Nat} (hn : 0 < n) (x y : Int) :
    zvertex hn (((zvertex hn x).val : Int)+y) = zvertex hn (x+y) := by
  apply Fin.ext
  change ((((zvertex hn x).val : Int)+y) % (n : Int)).toNat =
    ((x+y) % (n : Int)).toNat
  rw [zvertex_val_cast,Int.add_emod (x % (n : Int)),Int.emod_emod,← Int.add_emod]

theorem rotateVertex_cw {n : Nat} (hn : 0 < n) (t a b : Fin n) :
    cw (rotateVertex hn t a) (rotateVertex hn t b) = cw a b := by
  let i := (a.val : Int)+t.val
  have ha : rotateVertex hn t a = zvertex hn i := rfl
  have hb : rotateVertex hn t b = zvertex hn (i+cw a b) := by
    have hh := zvertex_advance hn (a.val : Int) b
    rw [zvertex_of_val] at hh
    change zvertex hn ((b.val : Int)+t.val) = zvertex hn (i+cw a b)
    calc
      zvertex hn ((b.val : Int)+t.val) =
          zvertex hn (((zvertex hn ((a.val : Int)+cw a b)).val : Int)+t.val) :=
        congrArg (fun x : Fin n => zvertex hn ((x.val : Int)+t.val)) hh.symm
      _ = zvertex hn (i+cw a b) := by
        rw [zvertex_add_residue]
        congr 1
        unfold i
        omega
  have hh := zvertex_clockwise_coord hn i (i+cw a b) (by omega)
    (by have := cw_lt a b; omega)
  rw [← ha,← hb] at hh
  omega

theorem rotate_arcCC {n : Nat} (hn : 0 < n) (t a b : Fin n) :
    (arcCC a b).map (rotateVertex hn t) = arcCC (rotateVertex hn t a) (rotateVertex hn t b) := by
  ext x
  obtain ⟨y,rfl⟩ := Finite.surjective_of_injective (rotateVertex hn t).injective x
  simp [rotateVertex_cw]

theorem widthAt_eq_diff {m n : Nat} (hm : 0 < m) (hn : 0 < n) (large : 1 < m)
    (e : Fin m ↪o Fin n) (i : Int) :
    (widthAt hm e i : Int) = liftOrderedCore hm e (i+1)-liftOrderedCore hm e i := by
  have h := widthAt_sum hm hn large e i 1
  simpa only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,Int.add_zero,Nat.cast_one] using h

theorem int_constant_of_step (f : Int → Int) (step : ∀ i, f (i+1) = f i) (i : Int) :
    f i = f 0 := by
  cases i with
  | ofNat a =>
    induction a with
    | zero => rfl
    | succ a ih =>
      change f ((a : Int)+1) = f 0
      rw [step]
      exact ih
  | negSucc a =>
    induction a with
    | zero =>
      have h := step (-1)
      change f 0 = f (-1) at h
      exact h.symm
    | succ a ih =>
      have h := step (Int.negSucc (a+1))
      have he : Int.negSucc (a+1)+1 = Int.negSucc a := by omega
      rw [he] at h
      exact h.symm.trans ih

theorem rotated_widths_vertices {m n : Nat} (hm : 0 < m) (hn : 0 < n) (large : 1 < m)
    (e E : Fin m ↪o Fin n) (s : Int) (same : ∀ i, widthAt hm e i = widthAt hm E (i+s)) :
    ∃ t : Fin n, ∀ i, coreVertex hm e i = rotateVertex hn t (coreVertex hm E (i+s)) := by
  let Le := liftOrderedCore hm e
  let LE := liftOrderedCore hm E
  let F (i : Int) := Le i-LE (i+s)
  let t := zvertex hn (F 0)
  have heLift : ∀ z, coreVertex hm e z = zvertex hn (Le z) :=
    fun z => (liftOrderedCore_mod hm hn e z).symm
  have hELift : ∀ z, coreVertex hm E z = zvertex hn (LE z) :=
    fun z => (liftOrderedCore_mod hm hn E z).symm
  have step : ∀ i, F (i+1) = F i := by
    intro i
    have he : (widthAt hm e i : Int) = Le (i+1)-Le i := widthAt_eq_diff hm hn large e i
    have hE : (widthAt hm E (i+s) : Int) = LE ((i+s)+1)-LE (i+s) := widthAt_eq_diff hm hn large E (i+s)
    have h := same i
    rw [h] at he
    have hh : i+1+s = i+s+1 := by omega
    unfold F
    rw [hh]
    omega
  refine ⟨t,?_⟩
  intro i
  have con := int_constant_of_step F step i
  rw [heLift,hELift]
  change zvertex hn (Le i) = zvertex hn (((zvertex hn (LE (i+s))).val : Int)+(t.val : Int))
  rw [zvertex_add_residue]
  unfold t
  rw [Int.add_comm (LE (i+s)),zvertex_add_residue]
  congr 1
  unfold F at con ⊢
  simp only [Int.zero_add] at con ⊢
  omega

theorem rotate_hits_windows {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (e E : Fin m ↪o Fin n) (j s : Int) (t : Fin n)
    (point : ∀ i, coreVertex hm e i = rotateVertex hn t (coreVertex hm E (i+s)))
    (A : Finset (Fin n)) :
    HitsWindows hm e j (A.map (rotateVertex hn t)) ↔ HitsWindows hm E j A := by
  have hwin : ∀ i, coreWindow hm e j i = (coreWindow hm E j (i+s)).map (rotateVertex hn t) := by
    intro i
    unfold coreWindow
    rw [point,point,rotate_arcCC]
    have he : i+j+s = i+s+j := by omega
    rw [he]
  have hdis : ∀ i, Disjoint (A.map (rotateVertex hn t)) (coreWindow hm e j i) ↔
      Disjoint A (coreWindow hm E j (i+s)) := by
    intro i
    rw [hwin]
    exact Finset.disjoint_map _
  constructor
  · intro h i
    have hh := h (i-s)
    rw [hdis] at hh
    have he : i-s+s=i := by omega
    simpa [he] using hh
  · intro h i
    rw [hdis]
    exact h (i+s)

theorem rotated_widths_family {m n r : Nat} (hm : 0 < m) (hn : 0 < n) (large : 1 < m)
    (e E : Fin m ↪o Fin n) (j s : Int) (same : ∀ i, widthAt hm e i = widthAt hm E (i+s)) :
    ∃ t : Fin n, windowFamily hm e j r = rotateFamily hn t (windowFamily hm E j r) := by
  obtain ⟨t,ht⟩ := rotated_widths_vertices hm hn large e E s same
  refine ⟨t,?_⟩
  ext A
  let f := rotateVertex hn t
  have hsurj := Finite.surjective_of_injective f.injective
  let inv := (Equiv.ofBijective f ⟨f.injective,hsurj⟩).symm.toEmbedding
  have hA : (A.map inv).map f = A := by
    rw [Finset.map_map]
    have h : inv.trans f = Function.Embedding.refl (Fin n) := by
      apply Function.Embedding.ext
      intro x
      change f ((Equiv.ofBijective f ⟨f.injective,hsurj⟩).symm x) = x
      exact (Equiv.ofBijective f ⟨f.injective,hsurj⟩).apply_symm_apply x
    rw [h,Finset.map_refl]
  constructor
  · intro h
    let B := A.map inv
    have hb : B.map f = A := hA
    obtain ⟨hc,hh⟩ := (windowFamily_mem _ _ _ _ _).mp h
    refine Finset.mem_image.mpr ⟨B,?_,hb⟩
    apply (windowFamily_mem _ _ _ _ _).mpr
    refine ⟨by unfold B; rw [Finset.card_map,hc],?_⟩
    apply (rotate_hits_windows hm hn e E j s t ht B).mp
    rwa [hb]
  · intro h
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hc,hh⟩ := (windowFamily_mem _ _ _ _ _).mp hB
    exact (windowFamily_mem _ _ _ _ _).mpr
      ⟨by rwa [Finset.card_map],(rotate_hits_windows hm hn e E j s t ht B).mpr hh⟩

end ConvexMatching

