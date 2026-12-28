module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCMainCore
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCTransfer
@[expose] public section

namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle

/-- Weighted finite-palette upper bound for the actual cyclic windows. -/
def PaletteBound (n k : ℕ) (hk : 3≤k) (hn : k+2≤n) (q : ℝ) : Prop :=
  ∀ (C : Type) [Fintype C] [DecidableEq C] [Nonempty C]
    (T : Finset (Tuple k C)) (w : C→ℝ),
    weightOK w → ¬Admits n k hk hn T → mass w T ≤ q

theorem cc_palette_bound_fromData {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    (hkbig : 1321≤k) (data : CoprimeTapeData n k (ccH k)) :
    PaletteBound n k hk hn (tcDelta k) := by
  intro C _ _ _ T w hw hnot
  exact cc_palette_upper_fromData hk hn hkbig data T hnot w hw

/-- The weighted-palette characterization (LSZ Theorem 2.2 and Lemma 2.6)
and lower bound (LSZ Lemma 3.1)
are explicit published hypotheses. -/
theorem density_from_palette {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    (d : ℝ) (hpalette : PaletteBound n k hk hn (tcDelta k))
    (publishedPaletteCharacterization : PaletteBound n k hk hn (tcDelta k) → d≤tcDelta k)
    (publishedLowerBound : tcDelta k≤d) : d=tcDelta k :=
  le_antisymm (publishedPaletteCharacterization hpalette) publishedLowerBound

/-- Apply the exact minimal-length palette bounds and the published analytic
density characterization and lower bound, then use published Corollary 2.5
(with the lower bound) to transfer to nondivisible lengths. -/
theorem density_minima_from_palette (k : ℕ) (hk : 3≤k) (d : ℕ→ℝ)
    (hmin : ∀ (r : ℕ) (hr : 2≤r), (r<k ∨ r=k+1) → Nat.Coprime k r →
      PaletteBound (k+r) k hk (by omega) (tcDelta k))
    (publishedPaletteCharacterization : ∀ n : ℕ, ∀ hn : k+2≤n,
      PaletteBound n k hk hn (tcDelta k) → d n ≤ tcDelta k)
    (publishedLowerBound : ∀ n : ℕ, k+2≤n → ¬ k∣n → tcDelta k ≤ d n) :
    CCMinima k (fun n => d n=tcDelta k) := by
  have H (r : ℕ) (hr : 2≤r) (hcase : r<k ∨ r=k+1) (hc : Nat.Coprime k r) :
      d (k+r)=tcDelta k := by
    have hc' : Nat.Coprime k (k+r) := by
      rw [Nat.add_comm]; exact Nat.coprime_add_self_right.mpr hc
    exact density_from_palette hk (by omega) _ (hmin r hr hcase hc)
      (publishedPaletteCharacterization _ _) (publishedLowerBound _ (by omega)
        (cc_coprime_not_dvd (by omega) hc'))
  refine ⟨fun r hr hlt hc=>H r hr (Or.inl hlt) hc,?_⟩
  have hc : Nat.Coprime k (k+1) := by
    rw [Nat.add_comm,Nat.coprime_add_self_right]
    simp
  have h := H (k+1) (by omega) (Or.inr rfl) hc
  rw [show k+(k+1)=2*k+1 by omega] at h
  exact h

theorem density_coprime_from_minima {k l : ℕ} (hk : 3≤k) (d : ℕ→ℝ)
    (hmin : CCMinima k (fun n=>d n=tcDelta k))
    (publishedTransfer : CCClosure k (fun n=>d n=tcDelta k))
    (hl : k+2≤l) (hc : Nat.Coprime k l) : d l=tcDelta k :=
  cc_transfer_coprime hk publishedTransfer hmin hl hc

theorem density_prime_from_minima {k l : ℕ} (hk : 3≤k) (hp : k.Prime) (d : ℕ→ℝ)
    (hmin : CCMinima k (fun n=>d n=tcDelta k))
    (publishedTransfer : CCClosure k (fun n=>d n=tcDelta k))
    (hl : k+2≤l) (hn : ¬k∣l) : d l=tcDelta k :=
  cc_transfer_prime hk hp publishedTransfer hmin hl hn

theorem density_quadratic_from_minima {k l : ℕ} (hk : 3≤k) (d : ℕ→ℝ)
    (hmin : CCMinima k (fun n=>d n=tcDelta k))
    (publishedTransfer : CCClosure k (fun n=>d n=tcDelta k))
    (hl : k*k≤l) (hn : ¬k∣l) : d l=tcDelta k :=
  cc_transfer_quadratic hk publishedTransfer hmin (by simpa [pow_two] using hl) hn

end LSZTightCycles.GeneralCycle
