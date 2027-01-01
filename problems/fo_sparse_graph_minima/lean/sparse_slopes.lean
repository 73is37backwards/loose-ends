module

public import problems.fo_sparse_graph_minima.lean.graph_saturation

/-! Finiteness of the possible slopes strictly below one, including Calbet–Freschi Remark 4. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FiniteFO

/-- An affine sparse slope occurs on an unbounded set of orders, with bounded intercept error. -/
def HasSparseSlope (A : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) (r : ℕ) : Prop :=
  0 < r ∧ ∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ G : SimpleGraph (Fin n), MinimumGraph A G ∧
    ((r:ℤ) * (edgeCount G:ℤ) - ((r:ℤ)-1) * n).natAbs ≤ K

private theorem below_of_bounded_weight (r e n B K : ℕ)
    (hlarge : r*B+K < n)
    (hw : ((r:ℤ)*(e:ℤ)-((r:ℤ)-1)*n).natAbs ≤ K) : e+B < n := by
  by_contra hn
  have hsum : (n:ℤ) ≤ (e:ℤ)+B := by exact_mod_cast (show n ≤ e+B by omega)
  have hmul : 0 ≤ (r:ℤ)*((e:ℤ)+B-n) := mul_nonneg (by positivity) (sub_nonneg.mpr hsum)
  have hcast : (((r:ℤ)*(e:ℤ)-((r:ℤ)-1)*n).natAbs:ℤ) ≤ K := by exact_mod_cast hw
  have hw' : (r:ℤ)*(e:ℤ)-((r:ℤ)-1)*n ≤ K := Int.le_natAbs.trans hcast
  have hbound : (n:ℤ) ≤ (r:ℤ)*B+K := by nlinarith
  exact (not_le_of_gt hlarge) (by exact_mod_cast hbound)

/-- Distinct sparse slopes cannot both have bounded error at arbitrarily large common orders. -/
private theorem distinct_slopes_bound (r s e n K : ℕ) (z : ℤ) (hrs : r ≠ s)
    (hw : ((r:ℤ)*(e:ℤ)-((r:ℤ)-1)*n).natAbs ≤ K)
    (hz : (s:ℤ)*(e:ℤ)-((s:ℤ)-1)*n = z) : n ≤ s*K+r*z.natAbs := by
  let w : ℤ := (r:ℤ)*(e:ℤ)-((r:ℤ)-1)*n
  have halg : ((s:ℤ)-(r:ℤ))*(n:ℤ) = (s:ℤ)*w-(r:ℤ)*z := by
    rw [← hz]
    dsimp [w]
    ring
  have ha := congrArg Int.natAbs halg
  rw [Int.natAbs_mul,Int.natAbs_natCast] at ha
  have hne : (s:ℤ)-(r:ℤ) ≠ 0 := by
    intro h
    apply hrs
    exact_mod_cast (sub_eq_zero.mp h).symm
  calc
    n = 1*n := by simp
    _ ≤ ((s:ℤ)-(r:ℤ)).natAbs*n := Nat.mul_le_mul_right _ (Int.natAbs_pos.mpr hne)
    _ = ((s:ℤ)*w-(r:ℤ)*z).natAbs := ha
    _ ≤ ((s:ℤ)*w).natAbs+((r:ℤ)*z).natAbs := Int.natAbs_sub_le _ _
    _ = s*w.natAbs+r*z.natAbs := by simp [Int.natAbs_mul]
    _ ≤ s*K+r*z.natAbs := Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _

/-- A common sparse period allows only finitely many slopes on unbounded sets of orders. -/
theorem finite_sparse_slopes {A : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hA : SparsePeriodicity A) : ∃ R : Finset ℕ, ∀ r, HasSparseSlope A r → r ∈ R := by
  classical
  obtain ⟨M,N,B,hM,hcases⟩ := hA
  have hex (c : Fin M) : ∃ (s : ℕ) (z : ℤ),
      (∀ n ≥ N, n % M = c.1 → ∀ G : SimpleGraph (Fin n), A n G → n ≤ edgeCount G + B) ∨
      (0 < s ∧ ∀ n ≥ N, n % M = c.1 → ∃ G : SimpleGraph (Fin n), MinimumGraph A G ∧
        (s:ℤ)*(edgeCount G:ℤ)-((s:ℤ)-1)*n=z ∧ edgeCount G+B<n) := by
    rcases hcases c with hd | ⟨s,z,hs,hh⟩
    · exact ⟨0,0,Or.inl hd⟩
    · exact ⟨s,z,Or.inr ⟨hs,hh⟩⟩
  choose s z hsz using hex
  refine ⟨Finset.univ.image s,?_⟩
  intro r hr
  obtain ⟨_,K,hslope⟩ := hr
  let bound := ∑ c : Fin M, (s c*K+r*(z c).natAbs)
  obtain ⟨n,hn,G,hmin,hw⟩ := hslope (N+r*B+K+bound+1)
  let c : Fin M := ⟨n%M,Nat.mod_lt _ hM⟩
  have hN : N ≤ n := by omega
  have hlarge : r*B+K < n := by omega
  have hb : edgeCount G+B<n := below_of_bounded_weight _ _ _ _ _ hlarge hw
  rcases hsz c with hd | ⟨_,ha⟩
  · exact (not_le_of_gt hb (hd n hN rfl G hmin.1)).elim
  · obtain ⟨H,hH,hz,_⟩ := ha n hN rfl
    have he : edgeCount H = edgeCount G := le_antisymm (hH.2 G hmin.1) (hmin.2 H hH.1)
    rw [he] at hz
    have hrs : r = s c := by
      by_contra hrne
      have hu := distinct_slopes_bound r (s c) (edgeCount G) n K (z c) hrne hw hz
      have hsum : s c*K+r*(z c).natAbs ≤ bound :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (s i*K+r*(z i).natAbs)) (Finset.mem_univ c)
      omega
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,hrs.symm⟩

/-- Calbet–Freschi's finite-family assertion, and in fact bounded-error slopes on any unbounded
set of orders, not only their eventually affine residue classes. -/
theorem finite_family_sparse_slopes (Fs : List ForbiddenGraph) :
    ∃ R : Finset ℕ, ∀ r, HasSparseSlope (fun _ G => GraphFamilySaturated Fs G) r → r ∈ R :=
  finite_sparse_slopes (simpleGraph_finite_family_saturation_periodicity Fs)

end FiniteFO
