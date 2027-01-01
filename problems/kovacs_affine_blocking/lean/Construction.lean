module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Push
@[expose] public section
open Finset
namespace AffineBlocking.General
abbrev Point (F : Type*) := F × F × F
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable (H A : F → Prop) [DecidablePred H] [DecidablePred A]

structure Conditions : Prop where
  hn : ∀ {x}, H x → x ≠ 0
  an : ∀ {x}, A x → x ≠ 0
  hdiv : ∀ {x y}, H x → H y → H (x/y)
  hmul : ∀ {x y}, H x → H y → H (x*y)
  amul : ∀ {x y}, A x → H y → A (x*y)
  adiv : ∀ {x y}, A x → H y → A (x/y)
  aneg : ∀ {x}, x ≠ 0 → ¬ A x → A (-x)

def layer (x y z : F) : Prop :=
  if x = 0 then ¬(A y ∧ A z ∧ H (z/y))
  else if H x then z = x*y ∨ (y = 0 ∧ A z) ∨ (z = 0 ∧ A y)
  else y = 0 ∨ z = 0

instance (x y z : F) : Decidable (layer H A x y z) := by unfold layer; infer_instance

def blocker : Finset (Point F) := univ.filter (fun v => layer H A v.1 v.2.1 v.2.2)

variable {H A} (C : Conditions H A)
include C

omit [Fintype F] [DecidablePred A] in
theorem axis_y {x z : F} (hz : A z) : layer H A x 0 z := by
  have ha : ¬ A 0 := fun h => C.an h rfl
  by_cases hx : x = 0
  · simp [layer, hx, ha]
  · by_cases hg : H x <;> simp [layer, hx, hg, hz]

omit [Fintype F] [DecidablePred A] in
theorem axis_z {x y : F} (hy : A y) : layer H A x y 0 := by
  have ha : ¬ A 0 := fun h => C.an h rfl
  by_cases hx : x = 0
  · simp [layer, hx, ha]
  · by_cases hg : H x <;> simp [layer, hx, hg, hy]

omit [Fintype F] [DecidablePred A] in
theorem diag {x y : F} (hx : H x) : layer H A x y (x*y) := by
  simp [layer, C.hn hx, hx]

omit [Fintype F] [DecidablePred A] in
theorem origin (x : F) : layer H A x 0 0 := by
  have ha : ¬ A 0 := fun h => C.an h rfl
  by_cases hx : x = 0
  · simp [layer, hx, ha]
  · by_cases hg : H x <;> simp [layer, hx, hg]
omit [Fintype F] in
theorem planar (x y z a b : F)
    (hv : a ≠ 0 ∨ b ≠ 0) : ∃ t : F, layer H A x (y+t*a) (z+t*b) := by
  by_cases hx : H x
  · by_cases hb : b - x*a = 0
    · have ha : a ≠ 0 := by
        intro h
        have : b = 0 := by simpa [h] using hb
        exact hv.elim (fun h' => h' h) (fun h' => h' this)
      have hbe : b = x*a := sub_eq_zero.mp hb
      let c := z-x*y
      by_cases hcz : c = 0
      · exact ⟨0, by simpa [c] using diag C (y := y) hx |> fun h => (sub_eq_zero.mp hcz ▸ h)⟩
      · by_cases hgc : A c
        · refine ⟨-y/a, ?_⟩
          have hy : y+(-y/a)*a = 0 := by field_simp; ring
          have hz : z+(-y/a)*b = c := by rw [hbe]; dsimp [c]; field_simp; ring
          rw [hy,hz]
          exact axis_y C hgc
        · have hb' : b ≠ 0 := hbe ▸ mul_ne_zero (C.hn hx) ha
          refine ⟨-z/b, ?_⟩
          have hz : z+(-z/b)*b = 0 := by field_simp; ring
          have hy : y+(-z/b)*a = -c/x := by rw [hbe]; dsimp [c]; field_simp [C.hn hx]; ring
          rw [hy,hz]
          exact axis_z C (C.adiv (C.aneg hcz hgc) hx)
    · refine ⟨(x*y-z)/(b-x*a), ?_⟩
      have hh : z+(x*y-z)/(b-x*a)*b = x*(y+(x*y-z)/(b-x*a)*a) := by
        field_simp; ring
      rw [hh]
      exact diag C hx
  · rcases hv with ha | hb
    · refine ⟨-y/a, ?_⟩
      have hy : y+(-y/a)*a=0 := by field_simp; ring
      rw [hy]
      by_cases hz : x=0
      · simp [layer, hz, show ¬ A 0 from fun h => C.an h rfl]
      · simp [layer, hz, hx]
    · refine ⟨-z/b, ?_⟩
      have hz : z+(-z/b)*b=0 := by field_simp; ring
      rw [hz]
      by_cases h : x=0
      · simp [layer, h, show ¬ A 0 from fun h => C.an h rfl]
      · simp [layer, h, hx]

omit [Fintype F] in
theorem transverse (y z a b : F) :
    ∃ x : F, layer H A x (y+x*a) (z+x*b) := by
  by_cases h : A y ∧ A z ∧ H (z/y)
  · obtain ⟨hy,hz,hzy⟩ := h
    by_cases ha : a=0
    · by_cases hb : b=0
      · refine ⟨z/y, ?_⟩
        simp only [ha,hb,mul_zero,add_zero]
        simpa only [div_mul_cancel₀ _ (C.an hy)] using (diag C (y := y) hzy)
      · refine ⟨-z/b, ?_⟩
        have hh : z+(-z/b)*b=0 := by field_simp; ring
        rw [hh]; simpa [ha] using axis_z C (x := -z/b) hy
    · by_cases hb : b=0
      · refine ⟨-y/a, ?_⟩
        have hh : y+(-y/a)*a=0 := by field_simp; ring
        rw [hh]; simpa [hb] using axis_y C (x := -y/a) hz
      · let u := -y/a
        let v := -z/b
        have hu : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr (C.an hy)) ha
        have hv : v ≠ 0 := div_ne_zero (neg_ne_zero.mpr (C.an hz)) hb
        have huy : y+u*a=0 := by dsimp [u]; field_simp; ring
        have hvz : z+v*b=0 := by dsimp [v]; field_simp; ring
        by_cases hgu : H u
        · by_cases hgv : H v
          · by_cases huv : u=v
            · exact ⟨u, by rw [huy, huv, hvz]; exact origin C v⟩
            · let s := z+u*b
              let t := y+v*a
              have hs : s=z*(v-u)/v := by dsimp [s,v,u]; field_simp [C.an hz]; ring
              have ht : t=y*(u-v)/u := by dsimp [t,u,v]; field_simp [C.an hy]; ring
              have hsn : s ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero (C.an hz) (sub_ne_zero.mpr (Ne.symm huv))) hv
              by_cases hgs : A s
              · exact ⟨u, by rw [huy]; exact axis_y C hgs⟩
              · have hd : A t := by
                  have htan : A (-s) := C.aneg hsn hgs
                  have hone : H (1:F) := by simpa [hu] using C.hdiv hgu hgu
                  have hyz : H (y/z) := by
                    have hh := C.hdiv hone hzy
                    convert hh using 1
                    field_simp [C.an hy, C.an hz]
                  have he : t = (-s)*(y/z)*(v/u) := by rw [hs,ht]; field_simp [C.an hz]; ring
                  rw [he]
                  exact C.amul (C.amul htan hyz) (C.hdiv hgv hgu)
                exact ⟨v, by rw [hvz]; exact axis_z C hd⟩
          · exact ⟨v, by simp [hvz, layer, hv, hgv]⟩
        · exact ⟨u, by simp [huy, layer, hu, hgu]⟩
  · exact ⟨0, by simpa [layer] using h⟩

/-- Every affine line (coordinatewise) with nonzero direction meets the blocker. -/
theorem hits_line (a b : Point F) (hb : b ≠ (0,0,0)) :
    ∃ t : F, (a.1 + t*b.1, a.2.1 + t*b.2.1, a.2.2 + t*b.2.2) ∈ (blocker H A : Finset (Point F)) := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨u,v,w⟩
  simp only [blocker, mem_filter, mem_univ, true_and]
  by_cases hu : u=0
  · have hh : v≠0 ∨ w≠0 := by
      by_contra hn
      push Not at hn
      exact hb (by simp [hu, hn.1, hn.2])
    obtain ⟨t, ht⟩ := planar C x y z v w hh
    exact ⟨t, by simpa [hu] using ht⟩
  · obtain ⟨r, hr⟩ := transverse C (y-x*v/u) (z-x*w/u) (v/u) (w/u)
    refine ⟨(r-x)/u, ?_⟩
    have h1 : x+(r-x)/u*u=r := by field_simp; ring
    have h2 : y+(r-x)/u*v=y-x*v/u+r*(v/u) := by ring
    have h3 : z+(r-x)/u*w=z-x*w/u+r*(w/u) := by ring
    simpa only [h1,h2,h3] using hr


end AffineBlocking.General
