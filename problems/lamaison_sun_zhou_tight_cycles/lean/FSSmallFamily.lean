module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFamilyAssembly
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallLayout
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSArithmetic
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallArithmetic
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset

/-- All ten integer parameters occupy a box of side n. The box is fixed
before the palette or exceptional ranks are known. -/
def fsSmallParamsOf {n : ℕ} (a : Fin 10→Fin n) : FSSmallParams :=
  ⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9⟩

def fsSmallBounded (n : ℕ) (p : FSSmallParams) : Prop :=
  p.a<n ∧ p.b<n ∧ p.α<n ∧ p.β<n ∧ p.γ<n ∧ p.ζ<n ∧
  p.z<n ∧ p.off<n ∧ p.s<n ∧ p.t<n

theorem fsSmallParamsOf_surj {n : ℕ} (p : FSSmallParams) (h : fsSmallBounded n p) :
    ∃ a : Fin 10→Fin n, fsSmallParamsOf a=p := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  let a : Fin 10→Fin n := ![⟨p.a,h0⟩,⟨p.b,h1⟩,⟨p.α,h2⟩,⟨p.β,h3⟩,⟨p.γ,h4⟩,
    ⟨p.ζ,h5⟩,⟨p.z,h6⟩,⟨p.off,h7⟩,⟨p.s,h8⟩,⟨p.t,h9⟩]
  refine ⟨a,?_⟩
  cases p
  rfl

noncomputable def fsSmallFamilyRank (d N K L : ℕ) (a : Fin 10→Fin (d*N)) : ℕ→ℕ :=
  fsRank (fsSmallOrder d N K L (fsSmallParamsOf a))

/-- The selected insertion parameters s,t are both bounded by n because
the filler is a sublist of the n-element actual vertex order. -/
theorem fsSmallLayout_cuts_bound {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) : p.s<d*N ∧ p.t<d*N := by
  have H := h.order_spec.2.1
  unfold fsSmallOrder at H
  simp only [List.length_append] at H
  have Hperm := fsInsertTwo_perm (fsSmallFiller d N K L p) (fsSmallHmid d N K p)
    (fsSmallBmid d N K p) p.s p.t
  have Hlen := Hperm.length_eq
  simp only [List.length_append] at Hlen
  have Hs := h.hs'
  have Ht := h.ht'
  omega

/-- Fixed actual rank-map construction from the small-divisor selector's
certificate. The only required input is its explicit target-cover result. -/
noncomputable def fsSmallFamily_fromCover {b d N K : ℕ}
    (h : fsSlab b (d*K)) (hd : 2≤d) (hdM : d<fsM b) (hKN : K<N) (hNK : N<2*K)
    (cover : ∀ S G tiny : Finset ℕ, S.card≤2^b →
      (Icc 1 (d*K)\G).card≤2^(12*b) → tiny.card≤12 →
      ∃ B : Finset (ℕ×ℕ), B.card≤10000*(d*K)*(fsM b+d*(fsL b+S.card+1)) ∧
        ∀ j u,1≤j → j≤d*K → 1≤u → u≤d*K → (j,u)∉B →
          ∃ p : FSSmallParams, fsSmallBounded (d*N) p ∧ FSSmallLayout d N K (fsL b) p ∧
            fsGoodTape (d*K) (fsL b) S G tiny j u
              (tape (d*N) (d*K) (fsRank (fsSmallOrder d N K (fsL b) p)))) :
    FullTapeFamily b (d*N) (d*K) := by
  classical
  have hn : d*N≤2*(d*K) := by
    have H := Nat.mul_le_mul_left d (Nat.le_of_lt hNK)
    nlinarith
  have hk : 1≤d*K := by have H := fs_k_large h;omega
  apply fsFamily_fromMap b (d*N) (d*K) 10 (fsSmallFamilyRank d N K (fsL b)) (by omega) hn hk
  intro S G tiny hS hG htiny
  obtain ⟨B,hB,hcover⟩ := cover S G tiny hS hG htiny
  have hm := (fsSmall_margins h hd hdM rfl hKN hNK).2.2.1
  refine ⟨B,?_,?_⟩
  · apply le_trans (Nat.mul_le_mul_left _ hB)
    apply le_trans _ hm
    gcongr
  · intro j u hj hj' hu hu' hnot
    obtain ⟨p,hp,hLayout,hGood⟩ := hcover j u hj hj' hu hu' hnot
    obtain ⟨a,ha⟩ := fsSmallParamsOf_surj p hp
    refine ⟨a,?_,?_⟩
    · simpa only [fsSmallFamilyRank,ha] using hLayout.rank_order
    · simpa only [fsSmallFamilyRank,ha] using hGood

end LSZTightCycles.GeneralCycle
