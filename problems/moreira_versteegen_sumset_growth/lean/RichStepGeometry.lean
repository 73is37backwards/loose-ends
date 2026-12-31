module
public import problems.moreira_versteegen_sumset_growth.lean.PhaseGeneric
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Tactic

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset MeasureTheory Filter Topology

/-- A vertex is indexed by the set of its zero coordinates. -/
abbrev Cube (X : Type*) (m : ℕ) := Finset (Fin m) → X
abbrev CubeFace (X : Type*) (m : ℕ) (i : Fin m) := {Z : Finset (Fin m) // i ∉ Z} → X

def cubeUpper {X : Type*} {m : ℕ} (i : Fin m) (w : Cube X m) : CubeFace X m i :=
  fun Z => w Z.1

def cubeLower {X : Type*} {m : ℕ} (i : Fin m) (w : Cube X m) : CubeFace X m i :=
  fun Z => w (insert i Z.1)

def cubeAction {X : Type*} {m : ℕ} (T : ℤ → X → X) (t : ℤ) (w : Cube X m) : Cube X m :=
  fun Z => T t (w Z)

def pairAction {X : Type*} (T : ℤ → X → X) (t : ℤ) (p : X × X) : X × X :=
  (T t p.1, T t p.2)

def dropZero {m : ℕ} (Z : Finset (Fin (m+1))) : Finset (Fin m) :=
  univ.filter fun j => j.succ ∈ Z

@[simp] theorem mem_dropZero {m : ℕ} {Z : Finset (Fin (m+1))} {j : Fin m} :
    j ∈ dropZero Z ↔ j.succ ∈ Z := by simp [dropZero]

@[simp] theorem dropZero_univ (m : ℕ) : dropZero (univ : Finset (Fin (m+1))) = univ := by ext; simp
@[simp] theorem dropZero_empty (m : ℕ) : dropZero (∅ : Finset (Fin (m+1))) = ∅ := by ext; simp

@[simp] theorem dropZero_insert_zero {m : ℕ} (Z : Finset (Fin (m+1))) :
    dropZero (insert 0 Z) = dropZero Z := by ext j; simp

@[simp] theorem dropZero_insert_succ {m : ℕ} (Z : Finset (Fin (m+1))) (i : Fin m) :
    dropZero (insert i.succ Z) = insert i (dropZero Z) := by ext j; simp

def cubeExtend {X : Type*} {m : ℕ} (p : Cube X m × Cube X m) : Cube X (m+1) :=
  fun Z => if 0 ∈ Z then p.1 (dropZero Z) else p.2 (dropZero Z)

def facePairMap {X Y : Type*} (f : X → Y) (p : X × X) : Y × Y := (f p.1, f p.2)

def newFace {X : Type*} {m : ℕ} (w : Cube X m) : CubeFace X (m+1) 0 :=
  fun Z => w (dropZero Z.1)

def oldFaceExtend {X : Type*} {m : ℕ} (i : Fin m)
    (p : CubeFace X m i × CubeFace X m i) : CubeFace X (m+1) i.succ :=
  fun Z => if 0 ∈ Z.1 then p.1 ⟨dropZero Z.1, by simpa using Z.2⟩
    else p.2 ⟨dropZero Z.1, by simpa using Z.2⟩

theorem cubeLower_new {X : Type*} {m : ℕ} (p : Cube X m × Cube X m) :
    cubeLower 0 (cubeExtend p) = newFace p.1 := by
  funext Z
  simp [cubeLower, cubeExtend, newFace]

theorem cubeUpper_new {X : Type*} {m : ℕ} (p : Cube X m × Cube X m) :
    cubeUpper 0 (cubeExtend p) = newFace p.2 := by
  funext Z
  simp [cubeUpper, cubeExtend, newFace, Z.2]

theorem cubeLower_old {X : Type*} {m : ℕ} (i : Fin m) (p : Cube X m × Cube X m) :
    cubeLower i.succ (cubeExtend p) = oldFaceExtend i (facePairMap (cubeLower i) p) := by
  funext Z
  simp [cubeLower, cubeExtend, oldFaceExtend, facePairMap, Ne.symm (Fin.succ_ne_zero i)]

theorem cubeUpper_old {X : Type*} {m : ℕ} (i : Fin m) (p : Cube X m × Cube X m) :
    cubeUpper i.succ (cubeExtend p) = oldFaceExtend i (facePairMap (cubeUpper i) p) := by
  funext Z
  simp [cubeUpper, cubeExtend, oldFaceExtend, facePairMap]

theorem cubeExtend_equivariant {X : Type*} {m : ℕ} (T : ℤ → X → X) (t : ℤ)
    (p : Cube X m × Cube X m) :
    cubeExtend (pairAction (cubeAction T) t p) = cubeAction T t (cubeExtend p) := by
  funext Z
  by_cases h : 0 ∈ Z <;> simp [cubeExtend, cubeAction, pairAction, h]

section Continuous
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}

theorem continuous_cubeUpper (i : Fin m) : Continuous (cubeUpper (X:=X) i) :=
  continuous_pi fun Z => continuous_apply Z.1

theorem continuous_cubeLower (i : Fin m) : Continuous (cubeLower (X:=X) i) :=
  continuous_pi fun Z => continuous_apply (insert i Z.1)

theorem continuous_cubeAction (T : ℤ → X → X) (t : ℤ) (hT : Continuous (T t)) :
    Continuous (cubeAction (m:=m) T t) := continuous_pi fun Z => hT.comp (continuous_apply Z)

theorem continuous_pairAction (T : ℤ → X → X) (t : ℤ) (hT : Continuous (T t)) :
    Continuous (pairAction T t) := (hT.comp continuous_fst).prodMk (hT.comp continuous_snd)

theorem continuous_cubeExtend : Continuous (cubeExtend (X:=X) (m:=m)) := by
  refine continuous_pi fun Z => ?_
  by_cases h : 0 ∈ Z
  · simpa [cubeExtend,h,Function.comp_def] using (continuous_apply (dropZero Z)).comp continuous_fst
  · simpa [cubeExtend,h,Function.comp_def] using (continuous_apply (dropZero Z)).comp continuous_snd

theorem continuous_newFace : Continuous (newFace (X:=X) (m:=m)) :=
  continuous_pi fun Z => continuous_apply (dropZero Z.1)

theorem continuous_facePairMap (f : X → Y) (hf : Continuous f) : Continuous (facePairMap f) :=
  (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)

theorem continuous_oldFaceExtend (i : Fin m) : Continuous (oldFaceExtend (X:=X) i) := by
  refine continuous_pi fun Z => ?_
  by_cases h : 0 ∈ Z.1
  · simpa [oldFaceExtend,h,Function.comp_def] using (continuous_apply (⟨dropZero Z.1, by simpa using Z.2⟩ : {Z : Finset (Fin m) // i ∉ Z})).comp continuous_fst
  · simpa [oldFaceExtend,h,Function.comp_def] using (continuous_apply (⟨dropZero Z.1, by simpa using Z.2⟩ : {Z : Finset (Fin m) // i ∉ Z})).comp continuous_snd

end Continuous

/-- The support relation is preserved by every continuous map. -/
theorem support_map_of_continuous {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {x : X} (hx : x ∈ μ.support) (f : X → Y) (hf : Continuous f) :
    f x ∈ (μ.map f).support := by
  rw [Measure.support_eq_forall_isOpen] at hx ⊢
  intro V hV hv
  rw [Measure.map_apply hf.measurable hv.measurableSet]
  exact hx _ hV (hv.preimage hf)

end MoreiraVersteegenGrowth
