module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCDensityBridge
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCTapeData
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSlab
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle

/-- All minimum admissible nonzero residues, with no restriction on gcd. -/
def FSMinima (k : ℕ) (P : ℕ→Prop) : Prop :=
  (∀ r,2≤r → r<k → P (k+r)) ∧ P (2*k+1)

/-- The published homomorphism closure transfers all minimum residues to
every admissible length. This arithmetic step is fully checked. -/
theorem fs_transfer_all {k l : ℕ} {P : ℕ→Prop} (hk : 3≤k)
    (hc : CCClosure k P) (hm : FSMinima k P) (hl : k+2≤l)
    (hn : ¬k∣l) : P l := by
  let r := l%k
  let q := l/k
  have hrlt : r<k := Nat.mod_lt _ (by omega)
  have hrpos : 0<r := by
    by_contra! h
    exact hn (Nat.dvd_of_mod_eq_zero (by change r=0; omega))
  have he : l=r+k*q := Nat.mod_add_div l k |>.symm
  have hq : 1≤q := by
    unfold q
    exact (Nat.le_div_iff_mul_le (by omega : 0<k)).mpr (by omega)
  by_cases hr : r=1
  · have hq2 : 2≤q := by
      by_contra h
      have hh : q<2 := Nat.lt_of_not_ge h
      have H : q=1 := by omega
      rw [H,hr] at he
      simp only [Nat.mul_one] at he
      omega
    have hbl : 2*k+1≤l := by
      have H := Nat.mul_le_mul_left k hq2
      omega
    have hmod : (2*k+1)%k=l%k := by
      change (2*k+1)%k=r
      rw [hr,show 2*k+1=k+(k+1) by omega,Nat.add_mod_left,Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    exact cc_transfer_sameResidue hc (by omega) hm.2 hbl hmod hn
  · have hr2 : 2≤r := by omega
    have hbl : k+r≤l := by
      have H := Nat.mul_le_mul_left k hq
      omega
    have hmod : (k+r)%k=l%k := by
      change (k+r)%k=r
      rw [Nat.add_mod_left]
      exact Nat.mod_eq_of_lt hrlt
    exact cc_transfer_sameResidue hc (by omega) (hm.1 r hr2 hrlt) hbl hmod hn

/-- Exact previously verified coprime rank certificate; only this part of
the earlier result is needed in the full eventual argument. -/
theorem fs_coprime_minimal_palette_bound (k r : ℕ) (hkbig : 1321≤k) (hr : 2≤r)
    (hcase : r<k ∨ r=k+1) (hc : Nat.Coprime k r) :
    PaletteBound (k+r) k (by omega) (by omega) (tcDelta k) :=
  cc_palette_bound_fromData (by omega) (by omega) hkbig (cc_tapeData k r hkbig hr hcase hc)

/-- Deduce the exact minimum-length densities from the unconditional
weighted palette upper bounds and explicit published lower bound and
characterization. -/
theorem fs_density_minima_from_palette (k : ℕ) (hk : 3≤k) (d : ℕ→ℝ)
    (hmin : ∀ (r : ℕ) (hr : 2≤r), (r<k ∨ r=k+1) →
      PaletteBound (k+r) k hk (by omega) (tcDelta k))
    (publishedPaletteCharacterization : ∀ n : ℕ, ∀ hn : k+2≤n,
      PaletteBound n k hk hn (tcDelta k) → d n ≤ tcDelta k)
    (publishedLowerBound : ∀ n : ℕ, k+2≤n → ¬ k∣n → tcDelta k ≤ d n) :
    FSMinima k (fun n=>d n=tcDelta k) := by
  have H (r : ℕ) (hr : 2≤r) (hcase : r<k ∨ r=k+1) (hnd : ¬k∣k+r) :
      d (k+r)=tcDelta k :=
    density_from_palette hk (by omega) _ (hmin r hr hcase)
      (publishedPaletteCharacterization _ _) (publishedLowerBound _ (by omega) hnd)
  refine ⟨?_,?_⟩
  · intro r hr hrk
    apply H r hr (Or.inl hrk)
    intro hd
    have H' := Nat.dvd_sub hd (dvd_refl k)
    have hkr : k∣r := by simpa using H'
    exact (not_le_of_gt hrk) (Nat.le_of_dvd (by omega) hkr)
  · have hnd : ¬k∣k+(k+1) := by
      have hc : Nat.Coprime k (k+1) := by
        rw [Nat.add_comm,Nat.coprime_add_self_right]
        simp
      have hc' : Nat.Coprime k (k+(k+1)) := by
        rw [Nat.add_comm]; exact Nat.coprime_add_self_right.mpr hc
      exact cc_coprime_not_dvd (by omega) hc'
    have h := H (k+1) (by omega) (Or.inr rfl) hnd
    rwa [show k+(k+1)=2*k+1 by omega] at h

end LSZTightCycles.GeneralCycle
