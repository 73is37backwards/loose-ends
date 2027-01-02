module
public import problems.rainbow_ap_supersaturation.lean.AFSmall
public import problems.rainbow_ap_supersaturation.lean.Extraction
@[expose] public section

namespace RainbowAmplification
open Finset

/-- The strict threshold required by Theorem 3 of Axenovich--Fon-Der-Flaass
(2004), on the exact zero-based interval and increasing progression
convention used throughout this development. -/
theorem finiteRainbowTheorem_proved : finiteRainbowTheorem := by
  intro n c h
  by_cases hn : n=0
  · subst n
    have H := h 0
    simp at H
  · by_contra hnone
    let C : ℤ→Fin 3 := fun i=>c (i-1).toNat
    have witness (x y z : ℤ) (hx : x∈Icc (1:ℤ) n) (hy : y∈Icc (1:ℤ) n)
        (hz : z∈Icc (1:ℤ) n) (hord : x<z) (he : x+z=2*y)
        (hxy : C x≠C y) (hxz : C x≠C z) (hyz : C y≠C z) : False := by
      obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
      obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
      obtain ⟨hz1,hz2⟩ := mem_Icc.mp hz
      let a := (x-1).toNat
      let d := (y-x).toNat
      have ha1 : a+d=(y-1).toNat := by dsimp [a,d]; omega
      have ha2 : a+2*d=(z-1).toNat := by dsimp [a,d]; omega
      apply hnone
      refine ⟨a,d,by dsimp [d]; omega,by rw [ha2]; omega,?_⟩
      change c a≠c (a+d) ∧ c a≠c (a+2*d) ∧ c (a+d)≠c (a+2*d)
      rw [ha1,ha2]
      exact ⟨hxy,hxz,hyz⟩
    have hRF : AF.RF C 1 n := by
      intro x y z hx hy hz he
      by_contra hnR
      push Not at hnR
      rcases lt_trichotomy x z with hh|hh|hh
      · exact witness x y z hx hy hz hh he hnR.1 hnR.2.1 hnR.2.2
      · exact hnR.2.1 (congrArg C hh)
      · exact witness z y x hz hy hx hh (by omega) hnR.2.2.symm hnR.2.1.symm hnR.1.symm
    obtain ⟨col,hsmall⟩ := AF.rainbow_free_small_color hRF (by omega)
    have hcard : (AF.colPts C 1 n col).card=((range n).filter (fun i=>c i=col)).card := by
      apply card_bij (fun i _ => (i-1).toNat)
      · intro i hi
        obtain ⟨h1,h2,h3⟩ := AF.mem_colPts.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),h3⟩
      · intro i hi j hj he
        have h1 := (AF.mem_colPts.mp hi).1
        have h2 := (AF.mem_colPts.mp hj).1
        omega
      · intro i hi
        obtain ⟨h1,h2⟩ := mem_filter.mp hi
        refine ⟨(i:ℤ)+1,AF.mem_colPts.mpr ⟨by omega,by have H:=mem_range.mp h1; omega,?_⟩,by omega⟩
        simpa [C] using h2
    rw [hcard] at hsmall
    have H := h col
    omega

end RainbowAmplification
