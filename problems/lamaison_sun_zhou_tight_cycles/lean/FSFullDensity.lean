module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTransfer
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSMainClosure
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFinalUpper
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle

/-- Palette upper bound in the non-coprime minimum-length range, with
the complete combinatorial tape construction supplied as a value. -/
theorem fs_palette_bound_fromFamily {b k r : ℕ} (hs : fsSlab b k)
    (hk : 3≤k) (hr : 2≤r) (hrk : r≤k-2)
    (F : FullTapeFamily b (k+r) k) :
    PaletteBound (k+r) k hk (by omega) (tcDelta k) := by
  intro C _ _ _ T w hw hnot
  exact fs_upper_fromFamily hs hk (by omega) (by omega) F T hnot w hw
    (fun v S hv => fsClosureOK_actual hs F hk (by omega) v S hv)
    (fun v S hv hn => fsFinishOK_actual hs hk hr hrk F v S hv hn)

/-- The only remaining construction interfaces before the minimum-length
palette result is unconditional. These are functions into actual realized
tape-family certificates, not axioms or analytical assumptions. -/
def FSSmallFamilyBuilder : Type :=
  ∀ (b k r : ℕ), fsSlab b k → 2≤r → r≤k-2 → ¬Nat.Coprime k r →
    Nat.gcd k r < fsM b → FullTapeFamily b (k+r) k

def FSLargeFamilyBuilder : Type :=
  ∀ (b k r : ℕ), fsSlab b k → 2≤r → r≤k-2 → ¬Nat.Coprime k r →
    fsM b ≤ Nat.gcd k r → FullTapeFamily b (k+r) k

theorem fs_minimal_palette_bound_fromBuilders (small : FSSmallFamilyBuilder)
    (large : FSLargeFamilyBuilder) (k r : ℕ)
    (hkbig : 2^(120*512)≤k) (hr : 2≤r) (hcase : r<k ∨ r=k+1) :
    PaletteBound (k+r) k (by
      obtain ⟨b,hs⟩ := fsSlab_exists k hkbig
      have _H := fs_k_large hs
      omega) (by omega) (tcDelta k) := by
  obtain ⟨b,hs⟩ := fsSlab_exists k hkbig
  have hkLarge := fs_k_large hs
  have hk : 3≤k := by omega
  by_cases hc : Nat.Coprime k r
  · exact fs_coprime_minimal_palette_bound k r (by omega) hr hcase hc
  have hrk : r≤k-2 := by
    rcases hcase with hlt | he
    · by_contra! h
      have he : k=r+1 := by omega
      exact hc (by rw [he,Nat.add_comm r 1,Nat.coprime_add_self_left];simp)
    · exact False.elim (hc (by rw [he,Nat.add_comm k 1,Nat.coprime_add_self_right];simp))
  by_cases hd : Nat.gcd k r < fsM b
  · exact fs_palette_bound_fromFamily hs hk hr hrk (small b k r hs hr hrk hc hd)
  · exact fs_palette_bound_fromFamily hs hk hr hrk (large b k r hs hr hrk hc (by omega))

theorem fs_uniform_density_fromBuilders (small : FSSmallFamilyBuilder)
    (large : FSLargeFamilyBuilder) (k l : ℕ) (hkbig : 2^(120*512)≤k) (d : ℕ→ℝ)
    (publishedPaletteCharacterization : ∀ n : ℕ, ∀ hk : 3≤k, ∀ hn : k+2≤n,
      PaletteBound n k hk hn (tcDelta k) → d n ≤ tcDelta k)
    (publishedLowerBound : ∀ n : ℕ, k+2≤n → ¬k∣n → tcDelta k ≤ d n)
    (publishedTransfer : CCClosure k (fun n=>d n=tcDelta k))
    (hl : k+2≤l) (hnd : ¬k∣l) : d l=tcDelta k := by
  obtain ⟨b,hs⟩ := fsSlab_exists k hkbig
  have hkLarge := fs_k_large hs
  have hk : 3≤k := by omega
  apply fs_transfer_all hk publishedTransfer _ hl hnd
  exact fs_density_minima_from_palette k hk d
    (fun r hr hc=>fs_minimal_palette_bound_fromBuilders small large k r hkbig hr hc)
    (fun n hn=>publishedPaletteCharacterization n hk hn) publishedLowerBound

end LSZTightCycles.GeneralCycle
