module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallAssembly
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallIsolate
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset LSZTightCycles.ShortCycle

theorem fsSmallSlab_spacing {b d N K : ℕ} (h : fsSlab b (d*K))
    (hd : 2≤d) (hdM : d<fsM b) (hKN : K<N) (hNK : N<2*K) : 2*fsL b<d*N := by
  have H := (fsSmall_margins h hd hdM rfl hKN hNK).2.1
  have H' : fsL b≤d*fsL b := by nlinarith
  have H'' : N≤d*N := by nlinarith
  have H2 := Nat.mul_le_mul_left d (show fsL b≤fsL b+2^b+1 from (Nat.le_add_right _ _).trans (Nat.le_succ _))
  omega

theorem fsSmallCertSpaced_actual {b d N K : ℕ} (h : fsSlab b (d*K))
    (hd : 2≤d) (hdM : d<fsM b) (hKN : K<N) (hNK : N<2*K)
    {p : FSSmallParams} (hLayout : FSSmallLayout d N K (fsL b) p)
    (hspace : fsSmallCertSpaced d N K (fsL b) p) :
    fsSpaced (d*N) (fsL b) (fsSmallAllEvents d N K (fsL b) p) :=
  fsSmallAllEvents_spaced hLayout (fsSmallSlab_spacing h hd hdM hKN hNK)
    hspace.1 hspace.2.1 hspace.2.2.1 hspace.2.2.2

noncomputable def fsSmallFamily_fromSpaced {b d K N : ℕ} (h : fsSlab b (d*K))
    (hd : 2≤d) (hdM : d<fsM b) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (good : ∀ (S G tiny : Finset ℕ) (j u : ℕ) (p : FSSmallParams),
      FSSmallRankCert d N K (fsL b) j u p S →
      fsSpaced (d*N) (fsL b) (fsSmallAllEvents d N K (fsL b) p) →
      fsGoodTape (d*K) (fsL b) S G tiny j u
        (tape (d*N) (d*K) (fsRank (fsSmallOrder d N K (fsL b) p)))) :
    FullTapeFamily b (d*N) (d*K) :=
  fsSmallFamily_fromCert h hd hdM hKN hNK hc fun S G tiny j u p hcert hspace =>
    good S G tiny j u p hcert (fsSmallCertSpaced_actual h hd hdM hKN hNK hcert.layout hspace)

end LSZTightCycles.GeneralCycle
