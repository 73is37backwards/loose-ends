module
public import problems.dense_cyclic_sums.lean.ReserveMatching
public import problems.dense_cyclic_sums.lean.ReserveBounds

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- Every step of the deterministic reserve construction keeps a uniform
fraction of candidates for every potential future augmentation. -/
theorem exists_reserve_potential {p t : ℝ} {P S Y : Finset G}
    (hp : 0<p) (hp1 : p≤1) (ht : 0<t) (htp : t≤p^2/96)
    (hP : PoolWitness p P S Y) (j : ℕ) (hj : (j:ℝ)≤t*(Fintype.card G:ℝ)) :
    ∃ R : Finset (G×G), IsReserve P S Y R ∧ R.card=j ∧
      reservePotential (univ : Finset (G×G)) (fun xy => poolGood P S Y xy.1 xy.2) R ≤
        (1-p^2/64)^j * (Fintype.card G:ℝ)^2 := by
  let n : ℝ := Fintype.card G
  let q : ℝ := p^2/32
  have hn : 0<n := by
    change 0<(Fintype.card G:ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hq : 0<q := by dsimp [q]; positivity
  have hq1 : q≤1 := by dsimp [q]; nlinarith
  have hfac : 0≤1-q/2 := by linarith
  induction j with
  | zero =>
    refine ⟨∅,reserve_empty P S Y,by simp,?_⟩
    simp [reservePotential,Fintype.card_prod,pow_two]
  | succ j ih =>
    have hj' : (j:ℝ)≤t*n := by
      change ((j+1:ℕ):ℝ)≤t*n at hj
      push_cast at hj
      linarith
    obtain ⟨R,hR,hr,hpot⟩ := ih hj'
    let V := reserveAvailable P S Y R
    let good (xy : G×G) := poolGood P S Y xy.1 xy.2
    have hgood (xy : G×G) : q*n^2 ≤ ((V∩good xy).card:ℝ) := by
      have hh := poolGood_card_le_available_add_bad P S Y R xy.1 xy.2
      have hh' : ((good xy).card:ℝ) ≤ ((V∩good xy).card:ℝ)+3*(R.card:ℝ)*n := by
        dsimp [good,V,n]
        exact_mod_cast hh
      have hbase := hP.good xy.1 xy.2
      change p^2*n^2/16 ≤ ((good xy).card:ℝ) at hbase
      have hrn : (R.card:ℝ)≤t*n := by simpa [hr] using hj'
      have hcap : 3*(R.card:ℝ)*n≤p^2*n^2/32 := by
        have h1 := mul_le_mul_of_nonneg_right hrn hn.le
        have h2 := mul_le_mul_of_nonneg_right htp (sq_nonneg n)
        nlinarith
      dsimp [q]
      linarith
    have hV : V.Nonempty := by
      have hh := hgood ((0,0):G×G)
      have hh' : 0<((V∩good ((0,0):G×G)).card:ℝ) :=
        lt_of_lt_of_le (by positivity) hh
      have h1 : (V∩good ((0,0):G×G)).Nonempty :=
        Finset.card_pos.mp (by exact_mod_cast hh')
      exact h1.mono Finset.inter_subset_left
    have hVc : (V.card:ℝ)≤n^2 := by
      rw [pow_two]
      dsimp [V,n]
      exact_mod_cast reserveAvailable_card P S Y R
    have hg : ∀ xy ∈ (univ:Finset (G×G)),q*(V.card:ℝ)≤((V∩good xy).card:ℝ) := by
      intro xy _
      exact (mul_le_mul_of_nonneg_left hVc hq.le).trans (hgood xy)
    obtain ⟨a,ha,hs⟩ := exists_potential_step V hV univ good R q
      (reserveAvailable_disjoint P S Y R) hg
    have han : a∉R := fun h => Finset.disjoint_left.mp (reserveAvailable_disjoint P S Y R) ha h
    refine ⟨insert a R,reserve_insert hR ha,by simp [Finset.card_insert_of_notMem han,hr],?_⟩
    have hpote : reservePotential univ good R≤(1-q/2)^j*n^2 := by
      convert hpot using 2; dsimp [q,n]; ring_nf
    calc
      reservePotential univ good (insert a R) ≤ (1-q/2)*reservePotential univ good R := hs
      _ ≤ (1-q/2)*((1-q/2)^j*n^2) := mul_le_mul_of_nonneg_left hpote hfac
      _ = (1-p^2/64)^(j+1)*(Fintype.card G:ℝ)^2 := by
        rw [pow_succ]
        dsimp [n,q]
        ring

/-- A reserve of size floor(t n) with at least c n good pairs for each
future target. The explicit numerical hypotheses only impose a sufficiently
large order. -/
theorem exists_reserve {p t : ℝ} {P S Y : Finset G}
    (hp : 0<p) (hp1 : p≤1) (ht : 0<t) (htp : t≤p^2/96)
    (hP : PoolWitness p P S Y)
    (hnlarge : 2≤t*(Fintype.card G:ℝ))
    (hcube : 6<(p^2*t/256)^3*(Fintype.card G:ℝ)) :
    ∃ R : Finset (G×G), IsReserve P S Y R ∧
      R.card=⌊t*(Fintype.card G:ℝ)⌋₊ ∧
      ∀ x y, (p^2*t/256)*(Fintype.card G:ℝ) <
        ((R∩poolGood P S Y x y).card:ℝ) := by
  let n : ℝ := Fintype.card G
  let c : ℝ := p^2*t/256
  let r : ℕ := ⌊t*n⌋₊
  let a : ℝ := p^2/64
  have hn : 0<n := by
    change 0<(Fintype.card G:ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hc : 0<c := by dsimp [c]; positivity
  have ha : 0<a := by dsimp [a]; positivity
  have ha1 : a≤1 := by dsimp [a]; nlinarith
  have hrup : (r:ℝ)≤t*n := Nat.floor_le (by positivity)
  have hrdn : t*n/2≤(r:ℝ) := by
    have h := Nat.lt_floor_add_one (t*n)
    change t*n<(r:ℝ)+1 at h
    change 2≤t*n at hnlarge
    linarith
  obtain ⟨R,hR,hr,hpot⟩ := exists_reserve_potential hp hp1 ht htp hP r hrup
  refine ⟨R,hR,hr,?_⟩
  intro x y
  let m := (R∩poolGood P S Y x y).card
  let good : G×G → Finset (G×G) := fun xy => poolGood P S Y xy.1 xy.2
  have hm := reservePotential_term_le (univ:Finset (G×G)) good R (t:=(x,y))
    (Finset.mem_univ _)
  have htotal : (1/2:ℝ)^m≤(1-a)^r*n^2 := hm.trans hpot
  have hre : 2*c*n≤(r:ℝ)*a := by
    have h := mul_le_mul_of_nonneg_right hrdn ha.le
    dsimp [c,a] at *
    nlinarith
  exact reserve_quota_bound hn ha ha1 hc r m hre hcube htotal

end DenseCyclicSums
