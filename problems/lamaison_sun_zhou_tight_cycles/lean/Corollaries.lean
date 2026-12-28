module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTransfer
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle

/-- Coprime lengths: the much smaller threshold on uniformity suffices. -/
theorem fs_coprime_uniform_turan_density (k l : ℕ) (hkbig : 1321 ≤ k) (d : ℕ → ℝ)
    (publishedPaletteCharacterization : ∀ n : ℕ, ∀ hk : 3 ≤ k, ∀ hn : k+2 ≤ n,
      PaletteBound n k hk hn (tcDelta k) → d n ≤ tcDelta k)
    (publishedLowerBound : ∀ n : ℕ, k+2 ≤ n → ¬ k ∣ n → tcDelta k ≤ d n)
    (publishedTransfer : CCClosure k (fun n => d n = tcDelta k))
    (hl : k+2 ≤ l) (hc : Nat.Coprime k l) : d l = tcDelta k := by
  have hk : 3 ≤ k := by omega
  have hm := density_minima_from_palette k hk d
    (fun r hr hcase hc => fs_coprime_minimal_palette_bound k r hkbig hr hcase hc)
    (fun n hn => publishedPaletteCharacterization n hk hn) publishedLowerBound
  exact density_coprime_from_minima hk d hm publishedTransfer hl hc

/-- Every admissible length at each prime uniformity at least 1321. -/
theorem fs_prime_uniform_turan_density (k l : ℕ) (hkbig : 1321 ≤ k) (hp : k.Prime)
    (d : ℕ → ℝ)
    (publishedPaletteCharacterization : ∀ n : ℕ, ∀ hk : 3 ≤ k, ∀ hn : k+2 ≤ n,
      PaletteBound n k hk hn (tcDelta k) → d n ≤ tcDelta k)
    (publishedLowerBound : ∀ n : ℕ, k+2 ≤ n → ¬ k ∣ n → tcDelta k ≤ d n)
    (publishedTransfer : CCClosure k (fun n => d n = tcDelta k))
    (hl : k+2 ≤ l) (hn : ¬ k ∣ l) : d l = tcDelta k := by
  have hk : 3 ≤ k := by omega
  have hm := density_minima_from_palette k hk d
    (fun r hr hcase hc => fs_coprime_minimal_palette_bound k r hkbig hr hcase hc)
    (fun n hn => publishedPaletteCharacterization n hk hn) publishedLowerBound
  exact density_prime_from_minima hk hp d hm publishedTransfer hl hn

/-- Quadratic length threshold, without a coprimality assumption. -/
theorem fs_quadratic_uniform_turan_density (k l : ℕ) (hkbig : 1321 ≤ k) (d : ℕ → ℝ)
    (publishedPaletteCharacterization : ∀ n : ℕ, ∀ hk : 3 ≤ k, ∀ hn : k+2 ≤ n,
      PaletteBound n k hk hn (tcDelta k) → d n ≤ tcDelta k)
    (publishedLowerBound : ∀ n : ℕ, k+2 ≤ n → ¬ k ∣ n → tcDelta k ≤ d n)
    (publishedTransfer : CCClosure k (fun n => d n = tcDelta k))
    (hl : k*k ≤ l) (hn : ¬ k ∣ l) : d l = tcDelta k := by
  have hk : 3 ≤ k := by omega
  have hm := density_minima_from_palette k hk d
    (fun r hr hcase hc => fs_coprime_minimal_palette_bound k r hkbig hr hcase hc)
    (fun n hn => publishedPaletteCharacterization n hk hn) publishedLowerBound
  exact density_quadratic_from_minima hk d hm publishedTransfer hl hn

end LSZTightCycles.GeneralCycle
