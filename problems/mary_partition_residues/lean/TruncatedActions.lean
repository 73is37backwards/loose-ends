module

public import problems.mary_partition_residues.lean.TruncatedReach
public import problems.mary_partition_residues.lean.TruncatedUnit
public import problems.mary_partition_residues.lean.MaryEffective

@[expose] public section

noncomputable section
namespace EvenAry.Truncated

theorem tri_odd_of_mod4_two (m : ℕ) (hm : m%4=2) : Odd (tri m) := by
  let v := m/2
  have hv : m=2*v := by dsimp [v]; omega
  have hvodd : Odd v := ⟨v/2,by dsimp [v]; omega⟩
  have hmodd : Odd (m+1) := ⟨v,by omega⟩
  rw [tri_eq_half,show m*(m+1)/2=v*(m+1) by
    rw [hv]
    rw [show 2*v*(2*v+1)=(v*(2*v+1))*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]]
  exact hvodd.mul hmodd

namespace MixedSetup
variable {m e a : ℕ} [NeZero m] [NeZero e]

def oddX (D : MixedSetup m e a) (s : D.Pair) : ZMod (m*e) :=
  ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_mul_left e (2^a))) (ZMod (m*e)) s.1

theorem eff_odd_scalar (D : MixedSetup m e a) (hm : 3≤m) (j : ℕ) (hj : 1≤j ∧ j≤m)
    (s : D.Pair) :
    D.oddX (D.eff j s)=(Mary.effective m (by omega) D.N j:ZMod (m*e))*D.oddX s := by
  unfold oddX eff Mary.effective
  exact effectivePair_odd_scalar (by omega) (Mary.block_zero m (by omega))
    (Mary.block_succ m (by omega)) (2^a) e D.n D.N (j-1) D.cop D.H
    (by have := D.hn; omega) (by omega) D.nilOdd s

omit [NeZero m] in
theorem eff_one_zero (D : MixedSetup m e a) (s : D.Pair) : D.eff 1 s=D.zstep s := by
  unfold eff zstep
  simp only [Nat.sub_self]
  rw [effectivePairHom_apply,zero_embed m _ _ D.n D.cop D.H _ D.H0 D.nil2 D.lam D.eigen,
    embed_fixed m _ _ D.n D.N D.cop D.H _ D.H0 D.nil2 D.lam D.eigen D.lamUnit D.projection,
    read_embed m _ _ D.n D.cop D.H _ D.H0]

theorem zstep_odd_same (D : MixedSetup m e a) (hm : 3≤m) (s : D.Pair) :
    D.oddX (D.zstep s)=D.oddX s := by
  rw [← eff_one_zero,eff_odd_scalar D hm 1 (by omega),Mary.effective]
  simp [Mary.block_zero]

omit [NeZero m] in
theorem eff_zero_bijective (D : MixedSetup m e a) :
    Function.Bijective (D.eff 1) := by
  have h := pairZeroMixed_bijective m (2^a) e D.cop D.lam D.lamUnit
  convert h using 1
  funext s
  exact D.eff_one_zero s

theorem eff_unit_bijective (D : MixedSetup m e a) (hm : 3≤m) (ha : 3≤a)
    (hme : m%4=2) (hc : Odd (tri m)) (he : Odd e)
    (j : ℕ) (hj : 1≤j ∧ j≤m) (hjOdd : Odd j)
    (hunit : IsUnit (Mary.effective m (by omega) D.N j:ZMod (m*e))) :
    Function.Bijective (D.eff j) := by
  have h4q : 4∣2^a := by
    rw [show 4=2^2 by decide]
    exact pow_dvd_pow _ (by omega)
  have heven : Even (j-1) := by obtain ⟨k,hk⟩ := hjOdd; exact ⟨k,by omega⟩
  exact effectivePair_unit_bijective (by omega) (Mary.block_zero m (by omega))
    (Mary.block_succ m (by omega)) e a D.n D.N (j-1) he D.cop h4q D.H D.hn D.H0
    hme hc D.hN8 (by omega) heven D.nilOdd hunit

theorem reach_eff_inverse (D : MixedSetup m e a) (hm : 2≤m) (j : ℕ)
    (hj : 1≤j ∧ j≤m) (hb : Function.Bijective (D.eff j)) (s : D.Pair)
    (hs : D.Reach hm (D.eff j s)) : D.Reach hm s := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (by positivity) (NeZero.ne e))⟩
  apply inverse_closed (D.Reach hm) (D.eff j) hb _ s hs
  intro t ht
  exact D.reach_eff hm t ht j hj

theorem reach0_eff_inverse (D : MixedSetup m e a) (hm : 2≤m) (j : ℕ)
    (hj : 1≤j ∧ j≤m) (hb : Function.Bijective (D.eff j)) (s : D.Pair)
    (hs : D.Reach0 hm (D.eff j s)) : D.Reach0 hm s := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (by positivity) (NeZero.ne e))⟩
  apply inverse_closed (D.Reach0 hm) (D.eff j) hb _ s hs
  intro t ht
  exact D.reach0_eff hm t ht j hj

theorem reach_of_reach0 (D : MixedSetup m e a) (hm : 2≤m) (j : ℕ)
    (hj : 1<j ∧ j≤m) (hb : Function.Bijective (D.eff j)) (s : D.Pair)
    (hs : D.Reach0 hm s) : D.Reach hm s := by
  apply D.reach_eff_inverse hm j ⟨by omega,hj.2⟩ hb
  exact D.reach_eff_from0 hm s hs j hj

end MixedSetup

end EvenAry.Truncated
