module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeBands
@[expose] public section

namespace LSZTightCycles.GeneralCycle

/-- The arithmetic content of the exact target formulas (14),(15). -/
def fsLargeTargetEquations (P : FSLargePlan) (K j u z1 z2 : ℕ) : Prop :=
  if P.reversed then u=K*P.t+K*P.g1+z1 ∧ j=P.d*K-K*P.t+1-K*P.g3-z2
  else j=1+3*P.t/2+K*P.g1+z1 ∧ u=P.d*K-P.t/2-K*P.g3-z2

theorem fsLarge_close_lower (P : FSLargePlan) {K W j u z1 z2 x : ℕ} (hK : 2≤K)
    (hz1 : z1<K) (_hz2 : z2<K) (hT : fsLargeTargetEquations P K j u z1 z2)
    (hgap : K*((2*P.t+2)*(2*P.L+1)+4*P.t+10)<W/10)
    (hx1 : K*P.g1+1≤x) (hx2 : x+K*(P.g2+P.g3)≤P.d*K) :
    let target:=if P.reversed then u else j
    x≤target+W ∧ target≤x+W := by
  have hD : P.d*K=K*P.g1+K*P.g2+K*P.g3+K*((2*P.t+2)*(2*P.L+1)) := by
    unfold FSLargePlan.d FSLargePlan.gsum FSLargePlan.stride
    ring
  rw [hD,Nat.mul_add] at hx2
  have H := Nat.mul_le_mul_left (4*P.t+10) (show 1≤K by omega)
  rw [Nat.mul_one,mul_comm (4*P.t+10) K,Nat.mul_add] at H
  rw [Nat.mul_add,Nat.mul_add] at hgap
  have H' := Nat.mul_le_mul_left P.t (show 1≤K by omega)
  rw [Nat.mul_one,mul_comm P.t K] at H'
  have H'' : K*(4*P.t)=4*(K*P.t) := by ring
  rw [H''] at H hgap
  have HK : K*10=10*K := by ring
  rw [HK] at H hgap
  dsimp only
  unfold fsLargeTargetEquations at hT
  cases hR : P.reversed <;> simp only [hR,Bool.false_eq_true,ite_true,ite_false] at hT ⊢ <;> omega

theorem fsLarge_close_upper (P : FSLargePlan) {K W j u z1 z2 x : ℕ} (hK : 2≤K)
    (hz1 : z1<K) (hz2 : z2<K) (hT : fsLargeTargetEquations P K j u z1 z2)
    (hgap : K*((2*P.t+2)*(2*P.L+1)+4*P.t+10)<W/10)
    (hx1 : K*(P.g1+P.g2)+1≤x) (hx2 : x+K*P.g3≤P.d*K) :
    let target:=if P.reversed then j else u
    x≤target+W ∧ target≤x+W := by
  have hD : P.d*K=K*P.g1+K*P.g2+K*P.g3+K*((2*P.t+2)*(2*P.L+1)) := by
    unfold FSLargePlan.d FSLargePlan.gsum FSLargePlan.stride
    ring
  rw [hD] at hx2
  rw [Nat.mul_add] at hx1
  have H := Nat.mul_le_mul_left (4*P.t+10) (show 1≤K by omega)
  rw [Nat.mul_one,mul_comm (4*P.t+10) K,Nat.mul_add] at H
  rw [Nat.mul_add,Nat.mul_add] at hgap
  have H' := Nat.mul_le_mul_left P.t (show 1≤K by omega)
  rw [Nat.mul_one,mul_comm P.t K] at H'
  have H'' : K*(4*P.t)=4*(K*P.t) := by ring
  rw [H''] at H hgap
  have HK : K*10=10*K := by ring
  rw [HK] at H hgap
  dsimp only
  unfold fsLargeTargetEquations at hT
  rw [hD] at hT
  cases hR : P.reversed <;> simp only [hR,Bool.false_eq_true,ite_true,ite_false] at hT ⊢ <;> omega

end LSZTightCycles.GeneralCycle
