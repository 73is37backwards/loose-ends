module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

open scoped BigOperators
namespace LevCover

def extendZero {R : Type*} [Zero R] {d : ℕ} (x : Fin d → R) : Option (Fin d) → R
  | none => 0
  | some i => x i

def matVec {d : ℕ} (M : Fin d → Fin d → ℤ) (z : Fin d → ℤ) : Fin d → ℤ :=
  fun i => ∑ j, M i j * z j

def crit {d : ℕ} (z : Fin d → ℤ) : Fin d → ℤ :=
  fun i => z i + ∑ j, z j

lemma crit_sum {d : ℕ} (z : Fin d → ℤ) :
    (∑ i, crit z i) = ((d:ℤ)+1)*(∑ j, z j) := by
  simp [crit, Finset.sum_add_distrib, Finset.sum_const]
  ring

lemma crit_pair {d : ℕ} {z : Fin d → ℤ} (hz : z ≠ 0) :
    ∃ i j : Option (Fin d), 2 ≤ |extendZero (crit z) i - extendZero (crit z) j| := by
  classical
  by_contra! h
  have hsmall (i : Fin d) : |crit z i| < 2 := by
    simpa [extendZero] using h (some i) none
  have same_sign : (∀ i, 0 ≤ crit z i) ∨ (∀ i, crit z i ≤ 0) := by
    by_cases hn : ∀ i, 0 ≤ crit z i
    · exact Or.inl hn
    · right
      push Not at hn
      obtain ⟨i,hi⟩ := hn
      intro j
      have hh := h (some j) (some i)
      change |crit z j-crit z i|<2 at hh
      obtain ⟨_,hup⟩ := abs_lt.mp hh
      omega
  have hd : (0:ℤ) ≤ d := by positivity
  have Tzero : ∑ j, z j = 0 := by
    rcases same_sign with hn | hp
    · have hsum0 : 0 ≤ ∑ i, crit z i := Finset.sum_nonneg fun i _ => hn i
      have hsum1 : ∑ i, crit z i ≤ (d:ℤ) := by
        calc
          _ ≤ ∑ i : Fin d, (1:ℤ) := Finset.sum_le_sum fun i _ => by have := abs_lt.mp (hsmall i); omega
          _ = d := by simp
      rw [crit_sum] at hsum0 hsum1
      by_contra hh
      rcases lt_or_gt_of_ne hh with ht | ht
      · have : ((d:ℤ)+1)*(∑ j, z j)<0 := mul_neg_of_pos_of_neg (by omega) ht
        omega
      · have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ ∑ j, z j by omega) (show (0:ℤ) ≤ d+1 by omega)
        simp only [mul_one] at this
        omega
    · have hsum0 : ∑ i, crit z i ≤ 0 := Finset.sum_nonpos fun i _ => hp i
      have hsum1 : -(d:ℤ) ≤ ∑ i, crit z i := by
        calc
          _ = ∑ i : Fin d, (-1:ℤ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => by have := abs_lt.mp (hsmall i); omega
      rw [crit_sum] at hsum0 hsum1
      by_contra hh
      rcases lt_or_gt_of_ne hh with ht | ht
      · have := mul_le_mul_of_nonneg_left (show (∑ j, z j) ≤ (-1:ℤ) by omega) (show (0:ℤ) ≤ d+1 by omega)
        simp only [mul_neg, mul_one] at this
        omega
      · have : 0<((d:ℤ)+1)*(∑ j, z j) := mul_pos (by omega) ht
        omega
  have hsum : ∑ i, crit z i = 0 := by rw [crit_sum,Tzero,mul_zero]
  apply hz
  funext i
  have hy : crit z i=0 := by
    rcases same_sign with hn | hp
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hsum i (Finset.mem_univ _)
    · have hn : ∀ j, 0 ≤ -crit z j := fun j => neg_nonneg.mpr (hp j)
      have hs : ∑ j, -crit z j = 0 := by rw [Finset.sum_neg_distrib,hsum,neg_zero]
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hs i (Finset.mem_univ _)
      omega
  simpa [crit,Tzero] using hy

def realvec {d : ℕ} (x : Fin d → ℤ) : Fin d → ℝ := fun i => x i

def unitEntry {d : ℕ} (i j : Fin d) : ℝ := if i=j then 2 else 1

def Near {d : ℕ} (M : Fin d → Fin d → ℤ) (s ε : ℝ) : Prop :=
  ∀ i j, |(M i j:ℝ)/s - unitEntry i j| ≤ ε/(8*d)

lemma crit_real_sum {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    (crit z i : ℝ) = ∑ j, unitEntry i j * (z j : ℝ) := by
  classical
  have he (j : Fin d) : unitEntry i j * (z j:ℝ) = (z j:ℝ) + (if i=j then (z j:ℝ) else 0) := by
    by_cases h : i=j
    · simp [unitEntry,h]; ring
    · simp [unitEntry,h]
  simp_rw [he,Finset.sum_add_distrib]
  simp [crit,Finset.sum_ite_eq,add_comm]

theorem stability {d : ℕ} (hd : 0<d) {M : Fin d→Fin d→ℤ} {s ε H : ℝ}
    (_hs : 0<s) (he : 0<ε) (he1 : ε≤1) (hH : 0≤H)
    (hnear : Near M s ε) {z : Fin d→ℤ} (hz : z ≠ 0)
    (hpair : ∀ i j : Option (Fin d),
      |extendZero (realvec (matVec M z)) i / s -
       extendZero (realvec (matVec M z)) j / s| ≤ H) :
    2*(1-ε)≤H := by
  classical
  let B : ℝ := ∑ j : Fin d, |(z j:ℝ)|
  let E : ℝ := ε/(8*d) * B
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hB : 0≤B := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hδ : 0≤ε/(8*(d:ℝ)) := by positivity
  have hE : 0≤E := mul_nonneg hδ hB
  have herr (i : Fin d) : |(matVec M z i:ℝ)/s - (crit z i:ℝ)| ≤ E := by
    rw [crit_real_sum]
    simp only [matVec, Int.cast_sum, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      |∑ j, ((M i j:ℝ)*(z j:ℝ)/s - unitEntry i j*(z j:ℝ))| ≤
        ∑ j, |(M i j:ℝ)*(z j:ℝ)/s - unitEntry i j*(z j:ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (ε/(8*d))*|(z j:ℝ)| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [show (M i j:ℝ)*(z j:ℝ)/s-unitEntry i j*(z j:ℝ) =
          ((M i j:ℝ)/s-unitEntry i j)*(z j:ℝ) by ring,abs_mul]
        exact mul_le_mul_of_nonneg_right (hnear i j) (abs_nonneg _)
      _=E := by simp [E,B,Finset.mul_sum]
  have hcoord (i : Fin d) : |(crit z i:ℝ)|≤H+E := by
    have hx := hpair (some i) none
    change |(matVec M z i:ℝ)/s-0/s|≤H at hx
    simp only [zero_div,sub_zero] at hx
    have he := herr i
    calc
      |(crit z i:ℝ)| = |(matVec M z i:ℝ)/s+((crit z i:ℝ)-(matVec M z i:ℝ)/s)| := by ring_nf
      _ ≤ |(matVec M z i:ℝ)/s|+|(crit z i:ℝ)-(matVec M z i:ℝ)/s| := abs_add_le _ _
      _ ≤ H+E := add_le_add hx (by rwa [abs_sub_comm])
  let T : ℝ := ∑ j : Fin d, (z j:ℝ)
  have hTsum : ∑ j : Fin d, (crit z j:ℝ) = (d+1)*T := by
    have h := congrArg (fun x : ℤ => (x:ℝ)) (crit_sum z)
    push_cast at h
    simpa [T] using h
  have hT : |T|≤H+E := by
    have hsum : |∑ j : Fin d, (crit z j:ℝ)| ≤ (d:ℝ)*(H+E) := calc
      _ ≤ ∑ j : Fin d, |(crit z j:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, (H+E) := Finset.sum_le_sum fun i _ => hcoord i
      _ = _ := by simp [nsmul_eq_mul]
    rw [hTsum,abs_mul,abs_of_nonneg (by positivity : 0≤(d:ℝ)+1)] at hsum
    have hhE : 0≤H+E := add_nonneg hH hE
    by_contra! hh
    have hlt := mul_lt_mul_of_pos_left hh (show 0<(d:ℝ)+1 by positivity)
    nlinarith
  have hzbound (i : Fin d) : |(z i:ℝ)|≤2*(H+E) := by
    have hy : (crit z i:ℝ) = (z i:ℝ)+T := by simp [crit,T]
    have hz' : (z i:ℝ)=(crit z i:ℝ)-T := by linarith
    rw [hz']
    calc
      |(crit z i:ℝ)-T| = |(crit z i:ℝ)+(-T)| := rfl
      _ ≤ |(crit z i:ℝ)|+|-T| := abs_add_le _ _
      _ ≤ 2*(H+E) := by rw [abs_neg]; linarith [hcoord i,hT]
  have hsumB : B≤2*(d:ℝ)*(H+E) := calc
    B ≤ ∑ i : Fin d, (2*(H+E)) := Finset.sum_le_sum fun i _ => hzbound i
    _ = _ := by simp [nsmul_eq_mul]; ring
  have hEeq : 8*(d:ℝ)*E=ε*B := by
    dsimp [E]
    field_simp
  have hB4 : B≤4*(d:ℝ)*H := by
    have hEB : 8*(d:ℝ)*E≤B := by
      rw [hEeq]
      exact mul_le_of_le_one_left hB he1
    nlinarith
  have hEhalf : 2*E≤ε*H := by
    have hh := mul_le_mul_of_nonneg_left hB4 he.le
    rw [← hEeq] at hh
    have : 0 < 4*(d:ℝ) := by positivity
    apply (le_of_mul_le_mul_left ?_ this)
    nlinarith
  have herr' (i : Option (Fin d)) :
      |extendZero (realvec (matVec M z)) i / s - ((extendZero (crit z) i:ℤ):ℝ)|≤E := by
    cases i
    · simp [extendZero,hE]
    · exact herr _
  obtain ⟨i,j,hij⟩ := crit_pair hz
  have hijR : 2 ≤ |((extendZero (crit z) i:ℤ):ℝ)-((extendZero (crit z) j:ℤ):ℝ)| := by exact_mod_cast hij
  let xi : ℝ := extendZero (realvec (matVec M z)) i/s
  let xj : ℝ := extendZero (realvec (matVec M z)) j/s
  let yi : ℝ := (extendZero (crit z) i:ℤ)
  let yj : ℝ := (extendZero (crit z) j:ℤ)
  have hfinal : |yi-yj|≤H+2*E := calc
    |yi-yj| = |(yi-xi)+(xi-xj)+(xj-yj)| := by ring_nf
    _ ≤ |(yi-xi)+(xi-xj)|+|xj-yj| := abs_add_le _ _
    _ ≤ (|yi-xi|+|xi-xj|)+|xj-yj| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ H+2*E := by
      have h1 : |yi-xi|≤E := by rw [abs_sub_comm]; exact herr' i
      have h2 : |xi-xj|≤H := hpair i j
      have h3 : |xj-yj|≤E := herr' j
      linarith
  have hineq : 2≤(1+ε)*H := by
    change 2≤|yi-yj| at hijR
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hineq (show 0≤1-ε by linarith)
  have hεsq : 0≤ε^2*H := by positivity
  nlinarith

end LevCover
