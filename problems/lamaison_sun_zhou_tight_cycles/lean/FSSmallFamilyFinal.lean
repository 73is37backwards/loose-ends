module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallFactory
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallGood
@[expose] public section
namespace LSZTightCycles.GeneralCycle

/-- Unconditional finite actual tape family in the small-gcd regime. -/
noncomputable def fsSmallFamily (b d K N : ℕ) (hs : fsSlab b (d*K))
    (hd2 : 2≤d) (hd : d<fsM b) (_hK : 2≤K)
    (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N) :
    FullTapeFamily b (d*N) (d*K) :=
  fsSmallFamily_fromSpaced hs hd2 hd hKN hNK hc fun _ _ _ _ _ _ hcert hspace =>
    fsSmallGood_ofCert hcert (fsSmallSlab_spacing hs hd2 hd hKN hNK) hspace


end LSZTightCycles.GeneralCycle
