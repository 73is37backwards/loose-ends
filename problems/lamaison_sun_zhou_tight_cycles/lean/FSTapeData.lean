module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRankTape
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRotation
@[expose] public section
namespace LSZTightCycles.GeneralCycle

/-- Dyadic parameter slab for a deliberately conservative effective eventual bound. -/
def fsSlab (b k : ℕ) : Prop := 512≤b ∧ 2^(120*b)≤k ∧ k<2^(120*(b+1))
def fsR (b : ℕ) := 2^(2*b)
def fsH (b : ℕ) := fsR b+2
def fsL (b : ℕ) := 2*fsH b
def fsM (b : ℕ) := 2^(40*b)
def fsW (b : ℕ) := 2^(90*b)

/-- Rank-pair in the cyclic list, totalized only outside a nonempty actual tape. -/
def fsPair (W : List (ℕ×ℕ)) (i : ℕ) : ℕ×ℕ :=
  (W[i%W.length]?).getD (0,0)

def fsDiagonal (W : List (ℕ×ℕ)) (i : ℕ) : Prop :=
  (fsPair W i).1=(fsPair W i).2

def fsIsolated (W : List (ℕ×ℕ)) (L i : ℕ) : Prop :=
  ∀ t, 1≤t → t≤L → fsDiagonal W (i+t) ∧ fsDiagonal W (i+W.length-t)

/-- Good rank word for two specified overlap witnesses. An unequal internal
transition is safe if both ranks avoid S; any other transition is specially
allowed only when a long diagonal run isolates it on both sides. -/
def fsGoodTape (k L : ℕ) (S G tiny : Finset ℕ) (j u : ℕ)
    (W : List (ℕ×ℕ)) : Prop :=
  (∃ i<W.length, fsPair W i=(k,j) ∧ fsIsolated W L i) ∧
  ∀ i<W.length, let p:=fsPair W i
    p.1≠p.2 →
      (p.1∉S ∧ p.2∉S) ∨
      (fsIsolated W L i ∧
        (p=(k,j) ∨ p=(1,u) ∨
         (p.1∈G ∧ p.2∉tiny) ∨ (p.2∈G ∧ p.1∉tiny)))

/-- A finite family independent of the palette and its core. The set B of
exceptional target pairs may depend on the three coordinate sets, but the
family of real vertex orders cannot. -/
structure FullTapeFamily (b n k : ℕ) where
  tapes : Finset (List (ℕ×ℕ))
  cardBound : tapes.card≤2^10*k^10
  realized : ∀ W∈tapes, WordRealized n k W
  cover : ∀ (S G tiny : Finset ℕ), S.card≤2^b →
    (Finset.Icc 1 k \ G).card≤2^(12*b) → tiny.card≤12 →
    ∃ B : Finset (ℕ×ℕ), 10^26*B.card≤k*k ∧
      ∀ j u, 1≤j → j≤k → 1≤u → u≤k → (j,u)∉B →
        ∃ W∈tapes, fsGoodTape k (fsL b) S G tiny j u W

end LSZTightCycles.GeneralCycle
