module

public import problems.freiman_restricted_deficit.lean.ReflectionDefects
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section


namespace FreimanRestricted
open Finset
open scoped BigOperators

lemma floor_mul_bound (n m D L : ℕ) (hL : L=n/(16*m*m*D)) :
    16*m*m*(L*D)≤n := by
  rw [hL]
  calc
    _ = n/(16*m*m*D)*(16*m*m*D) := by ring
    _ ≤ n := Nat.div_mul_le_self _ _

lemma collision_arithmetic (n r D L : ℕ) (_hn : 0<n) (hr : 0<r) (hD : 0<D)
    (hL : 0<L) (hLe : 16*(r+1)*(r+1)*(L*D)≤n) :
    (4+r*r*L)*D<n := by
  have hdle : D≤L*D := by simpa using Nat.mul_le_mul_right D hL
  have H1 : 4*D≤4*(L*D) := Nat.mul_le_mul_left _ hdle
  have H2 : 5+r*r≤16*(r+1)*(r+1) := by nlinarith
  have H3 : (5+r*r)*(L*D)≤n := (Nat.mul_le_mul_right _ H2).trans hLe
  have H4 : (4+r*r*L)*D≤(4+r*r)*(L*D) := by
    calc
      _ = 4*D+r*r*(L*D) := by ring
      _ ≤ 4*(L*D)+r*r*(L*D) := Nat.add_le_add_right H1 _
      _ = _ := by ring
  have hp : 0<L*D := Nat.mul_pos hL hD
  have H5 : (4+r*r)*(L*D)<(5+r*r)*(L*D) := by
    apply (Nat.mul_lt_mul_right hp).2
    omega
  exact H4.trans_lt (H5.trans_le H3)

lemma small_shift_arithmetic (n r d D L : ℕ) (hdr : d≤r)
    (hLe : 16*(r+1)*(r+1)*(L*D)≤n) : 2*(d*L*D)≤n := by
  have hh : 2*d≤16*(r+1)*(r+1) := by nlinarith
  calc
    _ = (2*d)*(L*D) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ hh).trans hLe

lemma box_overlap_bound {r d L D : ℕ} (A : Finset ℤ) (g : Fin r → ℤ)
    (hn : 0<A.card) (hg : ∀ i,shiftDef A (g i)≤D)
    (idx : Fin d → Fin r)
    (hinj : Function.Injective (fun t : Fin d → Fin (L+1) => ∑ j,(t j : ℤ)*g (idx j)))
    (hsmall : 2*(d*L*D)≤A.card) :
    (L+1)^d ≤ 2*A.card := by
  classical
  let x : (Fin d → Fin (L+1)) → ℤ := fun t => ∑ j,(t j : ℤ)*g (idx j)
  have he (t : Fin d → Fin (L+1)) : shiftDef A (x t)≤d*L*D := by
    have H := shiftDef_sum A (fun j => g (idx j)) (fun j => (t j : ℤ)) D
      (fun j => hg (idx j))
    apply H.trans
    apply Nat.mul_le_mul_right
    calc
      _ ≤ ∑ _j : Fin d,L := sum_le_sum (fun j _ => by
        change (t j).val ≤ L
        exact Nat.le_of_lt_succ (t j).isLt)
      _ = _ := by simp
  have ho (t : Fin d → Fin (L+1)) :
      A.card ≤ 2*(A∩shift A (x t)).card := by
    have h1 := overlap_card_add_shiftDef A (x t)
    have h2 := he t
    omega
  have hsum : (L+1)^d*A.card≤2*(∑ t : Fin d→Fin (L+1),(A∩shift A (x t)).card) := by
    calc
      _ = ∑ _t : Fin d→Fin (L+1),A.card := by simp
      _ ≤ ∑ t : Fin d→Fin (L+1),2*(A∩shift A (x t)).card := sum_le_sum (fun t _ => ho t)
      _ = _ := by rw [Finset.mul_sum]
  have hPairs := sum_shift_overlap_bound A (univ : Finset (Fin d→Fin (L+1))) x hinj.injOn
  have hFinal : (L+1)^d*A.card ≤ (2*A.card)*A.card := by
    calc
      _ ≤ _ := hsum
      _ ≤ 2*A.card^2 := Nat.mul_le_mul_left _ hPairs
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hFinal hn

lemma final_power_bound (n m D L d : ℕ) (_hn : 0<n) (hm : 0<m) (hD : 0<D)
    (hd : 0<d) (hL : L=n/(16*m*m*D)) (hb : (L+1)^d≤2*n) :
    n^(d-1)<2*(16*m*m*D)^d := by
  let B:=16*m*m*D
  have hB : 0<B := by positivity
  have hL' : L=n/B := hL
  have hfloor : n<(L+1)*B := by
    have hdiv := Nat.div_add_mod n B
    have hmod := Nat.mod_lt n hB
    rw [← hL'] at hdiv
    rw [Nat.mul_comm B L] at hdiv
    rw [Nat.add_mul,one_mul]
    omega
  have hp := Nat.pow_lt_pow_left hfloor (Nat.ne_of_gt hd)
  rw [mul_pow] at hp
  have H : n^d<2*n*B^d := hp.trans_le (Nat.mul_le_mul_right _ hb)
  have hpow : n^d=n^(d-1)*n := by
    conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ]
  rw [hpow] at H
  have he : 2*n*B^d=(2*B^d)*n := by ring
  rw [he] at H
  exact Nat.lt_of_mul_lt_mul_right H

end FreimanRestricted
