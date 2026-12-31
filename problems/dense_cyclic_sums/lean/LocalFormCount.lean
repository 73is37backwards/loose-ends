module
public import problems.dense_cyclic_sums.lean.PartnerMaps
public import Mathlib.Data.Fintype.Option

@[expose] public section

noncomputable section

namespace DenseCyclicSums

/-- A redundant finite key for a local edge-replacement form: a type flag,
possible actual external identity (with class tag), three formal labels,
and up to three ordered replacement pairs specified by their two labels.
The overcount deliberately permits all inconsistent keys; usable forms are
an injectively encoded subset. This avoids identifying equal-label clones. -/
abbrev LocalFormKey (G C : Type*) :=
  Fin 4 × Option (C ⊕ G ⊕ G) × (G × G × G) × (Fin 3 → Option (G × G))

variable {G C : Type*} [Fintype G] [Fintype C]

/-- A coarse polynomial upper bound, sufficient for the marking union bound. -/
theorem localFormKey_card_le (hn : 1 ≤ Fintype.card G) (hc : Fintype.card C ≤ Fintype.card G) :
    Fintype.card (LocalFormKey G C) ≤ 128*(Fintype.card G)^10 := by
  let n := Fintype.card G
  let m := Fintype.card C
  have h1 : 1+m+n+n≤4*n := by dsimp [n,m] at *; omega
  have h2 : 1+n*n≤2*n*n := by nlinarith
  have he : Fintype.card (LocalFormKey G C) = 4*(1+m+n+n)*(n*n*n)*(1+n*n)^3 := by
    simp [LocalFormKey,Fintype.card_prod,Fintype.card_sum,Fintype.card_option,Fintype.card_pi,n,m]
    ring
  rw [he]
  calc
    _ ≤ 4*(4*n)*(n*n*n)*(2*n*n)^3 := by gcongr
    _ = _ := by dsimp only [n]; ring

/-- In particular, any faithful finite catalogue of forms has uniformly polynomial size. -/
theorem localForm_catalogue_card_le {F : Type*} [Fintype F] (key : F→LocalFormKey G C)
    (hkey : Function.Injective key) (hn : 1≤Fintype.card G) (hc : Fintype.card C≤Fintype.card G) :
    Fintype.card F ≤ 128*(Fintype.card G)^10 :=
  (Fintype.card_le_of_injective key hkey).trans (localFormKey_card_le hn hc)

end DenseCyclicSums
