module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSGcdDecomp
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallFamilyFinal
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeFamily
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle

noncomputable def fsActualSmallBuilder : FSSmallFamilyBuilder := by
  intro b k r hs hr hrk hc hdM
  apply Classical.choice
  obtain ⟨d,K,N,hd,hd2,hk,hn,hK,hKN,hNK,hcKN⟩ := fs_gcd_decomposition hr hrk hc
  have hs' : fsSlab b (d*K) := by simpa only [←hk] using hs
  have hdM' : d<fsM b := by simpa only [hd] using hdM
  have F := fsSmallFamily b d K N hs' hd2 hdM' hK hKN hNK hcKN
  exact ⟨by simpa only [←hk,←hn] using F⟩

noncomputable def fsActualLargeBuilder : FSLargeFamilyBuilder := by
  intro b k r hs hr hrk hc hdM
  apply Classical.choice
  obtain ⟨d,K,N,hd,_hd2,hk,hn,hK,hKN,hNK,hcKN⟩ := fs_gcd_decomposition hr hrk hc
  have hs' : fsSlab b (d*K) := by simpa only [←hk] using hs
  have hdM' : fsM b≤d := by simpa only [hd] using hdM
  have F := fsLargeFamily b d K N hs' hdM' hK hKN hNK hcKN
  exact ⟨by simpa only [←hk,←hn] using F⟩

/-- All minimum-length upper bounds, including non-coprime residues below 2k,
for the single explicit uniform threshold. No tape-family or other
combinatorial hypothesis is required. -/
theorem fs_all_minimal_palette_bound (k r : ℕ)
    (hkbig : 2^(120*512)≤k) (hr : 2≤r) (hcase : r<k ∨ r=k+1) :
    PaletteBound (k+r) k (by
      obtain ⟨b,hs⟩ := fsSlab_exists k hkbig
      have _H := fs_k_large hs
      omega) (by omega) (tcDelta k) :=
  fs_minimal_palette_bound_fromBuilders fsActualSmallBuilder fsActualLargeBuilder k r hkbig hr hcase

/-- Lamaison–Sun–Zhou Problem 7.1 for every sufficiently large uniformity.
Only the three explicitly stated published analytic/transfer implications
are used outside the formalized finite palette argument. -/
theorem fs_full_uniform_turan_density (k l : ℕ) (hkbig : 2^(120*512)≤k) (d : ℕ→ℝ)
    (publishedPaletteCharacterization : ∀ n : ℕ, ∀ hk : 3≤k, ∀ hn : k+2≤n,
      PaletteBound n k hk hn (tcDelta k) → d n ≤ tcDelta k)
    (publishedLowerBound : ∀ n : ℕ, k+2≤n → ¬k∣n → tcDelta k ≤ d n)
    (publishedTransfer : CCClosure k (fun n=>d n=tcDelta k))
    (hl : k+2≤l) (hnd : ¬k∣l) : d l=tcDelta k :=
  fs_uniform_density_fromBuilders fsActualSmallBuilder fsActualLargeBuilder k l hkbig d
    publishedPaletteCharacterization publishedLowerBound publishedTransfer hl hnd


end LSZTightCycles.GeneralCycle
