module
public import problems.pomerance_prime_support.lean.Core
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section

namespace Pomerance
open Finset

/-- Isolated clusters furnished by the proof of Maynard, Compos. Math. 152
(2016), pp. 1525–1527: equations (6.13)–(6.17).
For every large N there is a cluster of at least c log log N primes within
[n,n+H], followed by a prime-free interval up through n+G; the construction
uses n in [N,2N], H=o(G), and H=o(N). -/
def MaynardClusters : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∃ n H G : ℕ, N ≤ n ∧ n ≤ 2*N ∧ H < N ∧ 3*H < G ∧
      ((n+H).primesLE.filter (fun l => n ≤ l)).Nonempty ∧
      c * Real.log (Real.log (N : ℝ)) ≤
        (((n+H).primesLE.filter (fun l => n ≤ l)).card : ℝ) ∧
      (∀ l, n+H < l → l ≤ n+G → ¬ Nat.Prime l)

theorem isolated_cluster_count_bridge (published : MaynardClusters) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ p q : ℕ, N ≤ p ∧ p ≤ 3*N ∧ Nat.Prime p ∧
        Nat.Prime q ∧ p < q ∧ (∀ l, p < l → Nat.Prime l → q ≤ l) ∧
        c * Real.log (Real.log (N : ℝ)) ≤
          (p.primeCounting : ℝ) - ((p*p/q).primeCounting : ℝ) := by
  classical
  obtain ⟨c,hc,N₀,hN₀⟩ := published
  refine ⟨c,hc,N₀,?_⟩
  intro N hN
  obtain ⟨n,H,G,hn,h2n,hH,hG,hC,hm,hgap⟩ := hN₀ N hN
  let C := (n+H).primesLE.filter (fun l => n ≤ l)
  have hCne : C.Nonempty := hC
  let p := C.max' hCne
  have hpC : p ∈ C := Finset.max'_mem _ _
  have hpdata := Finset.mem_filter.mp hpC
  have hpH := (Nat.mem_primesLE.mp hpdata.1).1
  have hpp := (Nat.mem_primesLE.mp hpdata.1).2
  have hpn := hpdata.2
  have ex : ∃ q : ℕ, p < q ∧ Nat.Prime q := by
    obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (p+1)
    exact ⟨q,by omega,hqp⟩
  let q := Nat.find ex
  have hqdata : p < q ∧ Nat.Prime q := Nat.find_spec ex
  have hnext : ∀ l, p < l → Nat.Prime l → q ≤ l :=
    fun l hl hprime => Nat.find_min' ex ⟨hl,hprime⟩
  have hqG : n+G < q := by
    by_contra! h
    by_cases hqH : q ≤ n+H
    · have hqC : q ∈ C := Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hqH,hqdata.2⟩,by omega⟩
      have hqle : q ≤ p := Finset.le_max' C _ hqC
      omega
    · exact hgap q (by omega) h hqdata.2
  have hnpos : 0 < n := by omega
  have hnh : H ≤ n := by omega
  have hmul₁ := Nat.mul_le_mul hpH hpH
  have hmul₂ : (n+H)*(n+H) < n*(n+G) := by
    nlinarith [Nat.mul_lt_mul_of_pos_left hG hnpos, Nat.mul_le_mul_left H hnh]
  have hmul₃ : n*(n+G) < n*q := Nat.mul_lt_mul_of_pos_left hqG hnpos
  have hmul : p*p < n*q := lt_of_le_of_lt hmul₁ (lt_trans hmul₂ hmul₃)
  have hqpos : 0 < q := hqdata.2.pos
  have hd : p*p/q < n := (Nat.div_lt_iff_lt_mul hqpos).mpr hmul
  let R := (p*p/q).primesLE
  have hRs : R ⊆ p.primesLE := by
    intro l hl
    have h := Nat.mem_primesLE.mp hl
    exact Nat.mem_primesLE.mpr ⟨by omega,h.2⟩
  have hCs : C ⊆ p.primesLE := by
    intro l hl
    exact Nat.mem_primesLE.mpr ⟨Finset.le_max' C _ hl,
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hl).1).2⟩
  have hdis : Disjoint R C := by
    rw [Finset.disjoint_left]
    intro l hl hr
    have hl' := (Nat.mem_primesLE.mp hl).1
    have hr' := (Finset.mem_filter.mp hr).2
    omega
  have hcard := Finset.card_le_card (Finset.union_subset hRs hCs)
  rw [Finset.card_union_of_disjoint hdis,Nat.primesLE_card_eq_primeCounting] at hcard
  have hRcard : R.card = (p*p/q).primeCounting := Nat.primesLE_card_eq_primeCounting _
  have hcardNat : (p*p/q).primeCounting + C.card ≤ p.primeCounting := by
    simpa [R,Nat.primesLE_card_eq_primeCounting] using hcard
  have hCardReal : ((p*p/q).primeCounting : ℝ) + (C.card : ℝ) ≤ p.primeCounting := by
    exact_mod_cast hcardNat
  change c * Real.log (Real.log (N : ℝ)) ≤ (C.card : ℝ) at hm
  exact ⟨p,q,by omega,by omega,hpp,hqdata.2,hqdata.1,hnext,by linarith⟩

/-- Quantitative strengthening of the companion conjecture, allowing 1.
For every sufficiently large N there is a prime p between N and 3N with
deficit at least c log log N. -/
theorem quantitative_companion (published : MaynardClusters) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ p : ℕ, N ≤ p ∧ p ≤ 3*N ∧ Nat.Prime p ∧
        c * Real.log (Real.log (N : ℝ)) ≤
          2*(p.primeCounting : ℝ) - (f ((p*p).primeCounting+1) (p*p) : ℝ) := by
  obtain ⟨c,hc,N₀,hN₀⟩ := isolated_cluster_count_bridge published
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.mp eventually_primeCounting_square
  refine ⟨c,hc,max N₀ N₁,?_⟩
  intro N hN
  obtain ⟨p,q,hpN,hp3,hpp,hqp,hpq,hnext,hdef⟩ := hN₀ N (by omega)
  have hf := square_f_bound hpp hqp hpq hnext (hN₁ p (by omega))
  have hfR : (f ((p*p).primeCounting+1) (p*p) : ℝ) ≤
      (p.primeCounting : ℝ) + ((p*p/q).primeCounting : ℝ) := by exact_mod_cast hf
  exact ⟨p,hpN,hp3,hpp,by linarith⟩

/-- Literal 1979 formulation: source sets exclude the integer 1. -/
theorem original_quantitative_companion (published : MaynardClusters) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ p : ℕ, N ≤ p ∧ p ≤ 3*N ∧ Nat.Prime p ∧
        c * Real.log (Real.log (N : ℝ)) ≤
          2*((p*p).sqrt.primeCounting : ℝ) -
            (originalF ((p*p).primeCounting+1) (p*p) : ℝ) := by
  obtain ⟨c,hc,N₀,hN₀⟩ := quantitative_companion published
  refine ⟨c,hc,N₀,?_⟩
  intro N hN
  obtain ⟨p,hpN,hp3,hpp,hdef⟩ := hN₀ N hN
  have H := originalF_le_f (p*p)
  have HR : (originalF ((p*p).primeCounting+1) (p*p) : ℝ) ≤
      (f ((p*p).primeCounting+1) (p*p) : ℝ) := by exact_mod_cast H
  exact ⟨p,hpN,hp3,hpp,by rw [Nat.sqrt_eq]; linarith⟩

end Pomerance
