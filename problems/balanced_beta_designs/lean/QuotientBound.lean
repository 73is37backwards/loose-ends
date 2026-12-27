module
public import problems.balanced_beta_designs.lean.QuotientSpectrum

@[expose] public section

namespace BalancedBeta

open Finset Matrix Polynomial
open scoped BigOperators

def qbPrev {R : ℕ} (i : Fin (R+1)) : Fin (R+1) :=
  ⟨i.val-1, by have := i.isLt; omega⟩

def qbNext {R : ℕ} (i : Fin (R+1)) : Fin (R+1) :=
  ⟨min (i.val+1) R, by omega⟩

def qbLast (R : ℕ) : Fin (R+1) := ⟨R, by omega⟩

def qbLower (k R : ℕ) (i : Fin (R+1)) : ℚ :=
  if i.val=0 then 0 else if i.val=R then (k:ℚ)*R else (i:ℚ)^2

def qbDiag (k R : ℕ) (i : Fin (R+1)) : ℚ :=
  if i.val=R then (k:ℚ)^2-(k:ℚ)*R else 2*(i:ℚ)*((k:ℚ)-i)

def qbUpper (k R : ℕ) (i : Fin (R+1)) : ℚ :=
  if i.val=R then 0 else ((k:ℚ)-i)^2

theorem qb_mulVec_row {k R : ℕ} (v : Fin (R+1) → ℚ) (i : Fin (R+1)) :
    (Q k R *ᵥ v) i =
    qbLower k R i * v (qbPrev i) + qbDiag k R i * v i +
      qbUpper k R i * v (qbNext i) := by
  classical
  change (∑ j : Fin (R+1), Q k R i j * v j) = _
  have hterm (j : Fin (R+1)) :
      Q k R i j * v j =
      (if j=qbPrev i then qbLower k R i * v j else 0) +
      (if j=i then qbDiag k R i * v j else 0) +
      (if j=qbNext i then qbUpper k R i * v j else 0) := by
    have hi := i.isLt
    have hj := j.isLt
    unfold Q qbLower qbDiag qbUpper
    split_ifs <;> try simp only [zero_mul,zero_add,add_zero]
    all_goals
      exfalso
      simp only [Fin.ext_iff,qbPrev,qbNext] at *
      omega
  simp_rw [hterm]
  simp [Finset.sum_add_distrib]

-- Standard row sums and signs.  No spectral theorem is assumed here.
theorem qb_row_sum {k R : ℕ} (_hk : R≤k) (hR : 0<R) (i : Fin (R+1)) :
    qbLower k R i + qbDiag k R i + qbUpper k R i = (k:ℚ)^2 := by
  have hi := i.isLt
  by_cases h0 : i.val=0
  · simp [qbLower,qbDiag,qbUpper,h0,show 0≠R by omega]
  · by_cases hl : i.val=R
    · simp [qbLower,qbDiag,qbUpper,hl,show R≠0 by omega]
    · simp [qbLower,qbDiag,qbUpper,h0,hl]
      ring

theorem qb_coeff_nonneg {k R : ℕ} (hk : R≤k) (i : Fin (R+1)) :
    0≤qbLower k R i ∧ 0≤qbDiag k R i ∧ 0≤qbUpper k R i := by
  have hi : i.val≤k := by have := i.isLt; omega
  have hi' : (i:ℚ)≤(k:ℚ) := by exact_mod_cast hi
  have hk' : (R:ℚ)≤(k:ℚ) := by exact_mod_cast hk
  unfold qbLower qbDiag qbUpper
  refine ⟨?_,?_,?_⟩
  · split_ifs <;> positivity
  · split_ifs
    · nlinarith [mul_nonneg (show 0≤(k:ℚ) by positivity) (sub_nonneg.mpr hk')]
    · positivity
  · split_ifs <;> positivity

theorem q_root_principal {k R : ℕ} (hk : R≤k) (hR : 0<R) :
    (Q k R).charpoly.IsRoot ((k:ℚ)^2) := by
  let f : Fin (R+1)→ℚ := fun _ => 1
  apply q_root_of_eigenvector (k:=k) (R:=R) (by omega) (f:=f)
  · intro h
    have he := congrFun h (0:Fin (R+1))
    norm_num [f] at he
  · funext i
    rw [qb_mulVec_row]
    simpa [f] using qb_row_sum hk hR i

def qbWeight (k j : ℕ) : ℚ :=
  (j.factorial:ℚ)*((k-j).factorial:ℚ)

theorem qb_weight_pos (k j : ℕ) : 0<qbWeight k j := by
  unfold qbWeight
  exact mul_pos (by exact_mod_cast Nat.factorial_pos j) (by exact_mod_cast Nat.factorial_pos (k-j))

theorem qb_weight_succ {k j : ℕ} (h : j<k) :
    ((k:ℚ)-j)*qbWeight k (j+1) = ((j:ℚ)+1)*qbWeight k j := by
  have hk : k-j = (k-(j+1))+1 := by omega
  unfold qbWeight
  rw [Nat.factorial_succ j, hk, Nat.factorial_succ (k-(j+1))]
  push_cast
  have hc : ((k-(j+1):ℕ):ℚ)=((k:ℚ)-((j:ℚ)+1)) := by
    push_cast [Nat.cast_sub (show j+1≤k by omega)]
    ring
  rw [hc]
  ring

def qbSignedWeight (k j : ℕ) : ℚ :=
  (-1:ℚ)^j * qbWeight k j

theorem qb_signed_succ {k j : ℕ} (h : j<k) :
    ((k:ℚ)-j)*qbSignedWeight k (j+1) =
      -((j:ℚ)+1)*qbSignedWeight k j := by
  unfold qbSignedWeight
  rw [pow_succ]
  calc
    _ = -((-1:ℚ)^j)*(((k:ℚ)-j)*qbWeight k (j+1)) := by ring
    _ = _ := by rw [qb_weight_succ h]; ring

theorem qb_signed_ne_zero (k j : ℕ) : qbSignedWeight k j≠0 := by
  unfold qbSignedWeight
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (qb_weight_pos k j))

theorem q_root_bottom {k R : ℕ} (hk : R≤k) (hR : 0<R) :
    (Q k R).charpoly.IsRoot (-(k:ℚ)) := by
  let f : Fin (R+1) → ℚ := fun i => qbSignedWeight k i.val
  apply q_root_of_eigenvector (k:=k) (R:=R) (by omega) (f:=f)
  · intro h
    have he := congrFun h (0:Fin (R+1))
    exact qb_signed_ne_zero k 0 he
  · funext i
    rw [qb_mulVec_row]
    simp only [Pi.smul_apply, smul_eq_mul, f]
    have hi := i.isLt
    by_cases h0 : i.val=0
    · have hnot : i.val≠R := by omega
      have hn : (qbNext i).val = 1 := by simp [qbNext,h0,show 1≤R by omega]
      have hcast : (i:ℚ)=0 := by exact_mod_cast h0
      simp [qbLower,qbDiag,qbUpper,h0,show 0≠R by omega,hn]
      have h := qb_signed_succ (k:=k) (j:=0) (by omega)
      push_cast at h
      nlinarith [congrArg (fun z : ℚ => (k:ℚ)*z) h]
    · have hj : i.val-1<k := by omega
      have hsucc : i.val-1+1=i.val := by omega
      have hcast : ((i.val-1:ℕ):ℚ)=(i:ℚ)-1 := by
        exact Nat.cast_sub (by have := i.isLt; omega : (1:ℕ) ≤ i.val)
      have hprev := qb_signed_succ (k:=k) (j:=i.val-1) hj
      rw [hsucc,hcast] at hprev
      have hprev' : (i:ℚ)*qbSignedWeight k (i.val-1) =
          -((k:ℚ)-i+1)*qbSignedWeight k i.val := by linarith
      by_cases hlast : i.val=R
      · simp [qbLower,qbDiag,qbUpper,hlast,show R≠0 by omega,qbPrev]
        rw [hlast] at hprev'
        nlinarith [congrArg (fun z : ℚ => (k:ℚ)*z) hprev']
      · have hj' : i.val<k := by omega
        have hn : (qbNext i).val=i.val+1 := by simp [qbNext,show i.val+1≤R by omega]
        have hnext := qb_signed_succ (k:=k) (j:=i.val) hj'
        simp [qbLower,qbDiag,qbUpper,h0,hlast,qbPrev,hn]
        nlinarith [congrArg (fun z : ℚ => (i:ℚ)*z) hprev',
          congrArg (fun z : ℚ => ((k:ℚ)-i)*z) hnext]

theorem q_principal_const {k R : ℕ} (hk : R<k) (hR : 0<R)
    (v : Fin (R+1) → ℚ) (he : ∀ i, (Q k R *ᵥ v) i = (k:ℚ)^2 *v i) :
    ∀ i, v i=v 0 := by
  have hh (n : ℕ) (hn : n≤R) : v ⟨n,by omega⟩=v 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hz : n=0
      · subst n; rfl
      · let i : Fin (R+1) := ⟨n-1,by omega⟩
        have hi : i.val<R := by simp [i]; omega
        have hnxt : qbNext i = ⟨n,by omega⟩ := Fin.ext (by simp [qbNext,i]; omega)
        have hv : v i = v 0 := ih (n-1) (by omega) (by omega)
        have hp : v (qbPrev i) = v 0 := ih _ (by simp [i]; omega) (by have := (qbPrev i).isLt; omega)
        have h := he i
        rw [qb_mulVec_row,hv,hp,hnxt] at h
        have hr := qb_row_sum (le_of_lt hk) hR i
        have hpos : 0<qbUpper k R i := by
          unfold qbUpper
          rw [ite_eq_right (by omega)]
          have hh : (i:ℚ)<(k:ℚ) := by exact_mod_cast (show i.val<k by omega)
          positivity
        have hprod : qbUpper k R i * (v ⟨n,by omega⟩ - v 0)=0 := by
          nlinarith [congrArg (fun z : ℚ => z * v 0) hr]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpos))
  intro i
  exact hh i.val (by have := i.isLt; omega)

end BalancedBeta
