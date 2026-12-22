module

public import problems.nathanson_rminimal_bases.lean.Chain
public import problems.nathanson_rminimal_bases.lean.Sparse

@[expose] public section

open Filter
open scoped BigOperators

namespace NathansonRMinimal
namespace Chain

variable (C : Chain)

theorem level_disjoint (j : ℕ) : Disjoint (C.s j).D (C.e j).level := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h1 := (C.s j).D_bound x hx
  have h2 := (C.e j).level_low x hy
  have h3 := (C.e j).L_gt
  omega

theorem del_disjoint (j : ℕ) : Disjoint (C.s j).F (C.e j).del := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h1 := (C.s j).F_bound x hx
  have h2 := (C.e j).del_low x hy
  have h3 := (C.e j).L_gt
  omega

theorem level_card_sum (j : ℕ) :
    ∑ i ∈ Finset.range (j+1), (C.levels i).card = (C.s j).D.card := by
  induction j with
  | zero => simp [levels]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, C.succ_eq]
    change (C.s j).D.card + (C.e j).level.card =
      ((C.s j).D ∪ (C.e j).level).card
    rw [Finset.card_union_of_disjoint (C.level_disjoint j)]

theorem del_card_sum (h0 : (C.s 0).F=∅) (j : ℕ) :
    ∑ i ∈ Finset.range j, (C.e i).del.card = (C.s j).F.card := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, C.succ_eq]
    change (C.s j).F.card + (C.e j).del.card =
      ((C.s j).F ∪ (C.e j).del).card
    rw [Finset.card_union_of_disjoint (C.del_disjoint j)]

theorem L_strict : StrictMono (fun j => (C.e j).L) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h1 := (C.e j).N_gt
  have h2 := (C.e (j+1)).L_gt
  have hM : (C.s (j+1)).M = (C.e j).N := congrArg Stage.M (C.succ_eq j)
  exact h1.trans (hM ▸ h2)

def Llevel : ℕ → ℕ
  | 0 => 0
  | j+1 => (C.e j).L

theorem Llevel_strict : StrictMono C.Llevel := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero => exact Nat.zero_lt_of_lt (C.e 0).L_gt
  | succ j => exact C.L_strict (by omega)

theorem protection_gap {k r : ℕ}
    (hL : ∀ j, (C.e j).L=protection k r j (C.s j)) :
    ∀ j, (C.e j).N+j < (C.e (j+1)).L := by
  intro j
  rw [hL, protection, C.succ_eq]
  change (C.e j).N+j < (C.e j).N + 1 + (j+1) + _
  omega

theorem D_next_bound {k r : ℕ}
    (hsize : ∀ j, (C.e j).level.card ≤ 2*r*k) (j : ℕ) :
    (C.s (j+1)).D.card ≤ (C.s j).D.card+2*r*k := by
  rw [C.succ_eq]
  change ((C.s j).D∪(C.e j).level).card ≤ _
  rw [Finset.card_union_of_disjoint (C.level_disjoint j)]
  exact Nat.add_le_add_left (hsize j) _

theorem F_next_bound {k r : ℕ}
    (hsize : ∀ j, (C.e j).level.card ≤ 2*r*k)
    (hdel : ∀ j, (C.e j).del.card ≤ ((C.s (j+1)).D.card)^k)
    (j : ℕ) :
    (C.s (j+1)).F.card ≤ (C.s j).F.card+((C.s j).D.card+2*r*k)^k := by
  have hd := hdel j
  rw [C.succ_eq]
  change ((C.s j).F∪(C.e j).del).card ≤ _
  rw [Finset.card_union_of_disjoint (C.del_disjoint j)]
  exact Nat.add_le_add_left (hd.trans (Nat.pow_le_pow_left (C.D_next_bound hsize j) _)) _

theorem level_density_zero {k r : ℕ}
    (hL : ∀ j, (C.e j).L=protection k r j (C.s j))
    (hsize : ∀ j, (C.e j).level.card ≤ 2*r*k) :
    Tendsto (densityAt C.D) atTop (nhds 0) := by
  rw [C.D_eq_levels]
  apply sparse_union_density C.levels C.Llevel C.Llevel_strict
  · intro j x hx
    cases j with
    | zero => exact Nat.zero_le _
    | succ j => exact ((C.e j).level_low x hx).le
  · intro j
    rw [C.level_card_sum j]
    cases j with
    | zero => simp [Llevel]
    | succ j =>
      change (j+1)^2*(C.s (j+1)).D.card ≤ (C.e j).L
      rw [hL, protection]
      have hp := Nat.mul_le_mul_left ((j+1)^2) (C.D_next_bound hsize j)
      have hq : (C.s j).D.card+2*r*k ≤
        (C.s j).F.card+((C.s j).D.card+2*r*k)^k+(C.s j).D.card+2*r*k := by omega
      exact hp.trans ((Nat.mul_le_mul_left _ hq).trans (by omega))

theorem del_density_zero {k r : ℕ}
    (h0 : (C.s 0).F=∅)
    (hL : ∀ j, (C.e j).L=protection k r j (C.s j))
    (hsize : ∀ j, (C.e j).level.card ≤ 2*r*k)
    (hdel : ∀ j, (C.e j).del.card ≤ ((C.s (j+1)).D.card)^k) :
    Tendsto (densityAt C.F) atTop (nhds 0) := by
  rw [C.F_eq_del h0]
  apply sparse_union_density (fun j => (C.e j).del) (fun j => (C.e j).L) C.L_strict
  · intro j x hx
    exact ((C.e j).del_low x hx).le
  · intro j
    rw [C.del_card_sum h0 (j+1), hL, protection]
    have hb := C.F_next_bound hsize hdel j
    have hc : j^2≤(j+1)^2 := Nat.pow_le_pow_left (by omega) _
    have hd := Nat.mul_le_mul hc hb
    have he : (C.s j).F.card+((C.s j).D.card+2*r*k)^k ≤
        (C.s j).F.card+((C.s j).D.card+2*r*k)^k+(C.s j).D.card+2*r*k := by omega
    exact hd.trans ((Nat.mul_le_mul_left _ he).trans (by omega))

end Chain
end NathansonRMinimal

