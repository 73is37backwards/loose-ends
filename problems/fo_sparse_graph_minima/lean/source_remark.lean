module

public import problems.fo_sparse_graph_minima.lean.sparse_slopes
public import Mathlib.Data.Nat.Factorial.Basic

/-! The precise residue-class assertion of Calbet–Freschi, Remark 4. -/

@[expose] public section

noncomputable section

namespace FiniteFO

/-- The classes of slope `1-1/r` after removing all earlier classes. -/
def FreshResidue (S : ℕ → Set ℤ) (r : ℕ) (a : ℤ) : Prop :=
  a ∈ S r ∧ ∀ q < r, 0 < q → a ∉ S q

/-- A nonempty difference of the periodic classes with moduli at most `r` has arbitrarily
large nonnegative members, even when the initial member is a negative integer. -/
theorem fresh_residue_unbounded (S : ℕ → Set ℤ)
    (hperiod : ∀ (r : ℕ), 0 < r → ∀ a b : ℤ, a % (r:ℤ) = b % (r:ℤ) → (a ∈ S r ↔ b ∈ S r))
    {r : ℕ} (hr : 0 < r) {a : ℤ} (ha : FreshResidue S r a) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ FreshResidue S r (n:ℤ) := by
  let k := N+a.natAbs+1
  let m := a+(k:ℤ)*(r.factorial:ℤ)
  have hfact : 1 ≤ (r.factorial:ℤ) := by exact_mod_cast Nat.factorial_pos r
  have hak : -(a.natAbs:ℤ) ≤ a := by
    have h := Int.le_natAbs (a := -a)
    rw [Int.natAbs_neg] at h
    linarith
  have hmul := mul_le_mul_of_nonneg_left hfact (show 0 ≤ (k:ℤ) by positivity)
  have hk : (k:ℤ) = (N:ℤ)+(a.natAbs:ℤ)+1 := by simp [k]
  have hNm : (N:ℤ) ≤ m := by dsimp [m]; linarith
  let n := m.toNat
  have hncast : (n:ℤ) = m := Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hNm)
  have hnN : N ≤ n := by exact_mod_cast (show (N:ℤ) ≤ (n:ℤ) by rwa [hncast])
  have hmod (q : ℕ) (hq : 0 < q) (hqr : q ≤ r) : (n:ℤ) % (q:ℤ) = a % (q:ℤ) := by
    obtain ⟨t,ht⟩ := Nat.dvd_factorial hq hqr
    have ht' : (r.factorial:ℤ) = (q:ℤ)*(t:ℤ) := by exact_mod_cast ht
    have hm : m = a+((k:ℤ)*(t:ℤ))*(q:ℤ) := by dsimp [m]; rw [ht']; ring
    rw [hncast,hm,Int.add_mul_emod_self_right]
  refine ⟨n,hnN,(hperiod r hr _ _ (hmod r hr le_rfl)).mpr ha.1,?_⟩
  intro q hqr hq hmem
  exact ha.2 q hqr hq ((hperiod q hq _ _ (hmod q hq hqr.le)).mp hmem)

/-- For any residue-class description with the sparse affine estimates of the original
Theorem 2(1)(a), only finitely many `S_r` remain nonempty after subtracting the earlier classes.
This covers residue classes over the integers and uses actual graph-saturation minima. -/
theorem calbet_freschi_remark4 (Fs : List ForbiddenGraph) (S : ℕ → Set ℤ)
    (hperiod : ∀ (r : ℕ), 0 < r → ∀ a b : ℤ, a % (r:ℤ) = b % (r:ℤ) → (a ∈ S r ↔ b ∈ S r))
    (hfit : ∀ r > 0, ∃ K N : ℕ, ∀ n ≥ N, FreshResidue S r (n:ℤ) →
      ∃ G : SimpleGraph (Fin n), MinimumGraph (fun _ H => GraphFamilySaturated Fs H) G ∧
        ((r:ℤ)*(edgeCount G:ℤ)-((r:ℤ)-1)*n).natAbs ≤ K) :
    ∃ R : Finset ℕ, ∀ r > 0, (∃ a : ℤ, FreshResidue S r a) → r ∈ R := by
  obtain ⟨R,hR⟩ := finite_family_sparse_slopes Fs
  refine ⟨R,fun r hr ⟨a,ha⟩ => hR r ⟨hr,?_⟩⟩
  obtain ⟨K,N,hK⟩ := hfit r hr
  refine ⟨K,fun N' => ?_⟩
  obtain ⟨n,hn,hfresh⟩ := fresh_residue_unbounded S hperiod hr ha (max N N')
  exact ⟨n,(le_max_right _ _).trans hn,hK n ((le_max_left _ _).trans hn) hfresh⟩

end FiniteFO
