module
public import problems.erdos_0983.lean.growth.WideUnionScalar
public import problems.erdos_0983.lean.growth.UnionWeight
@[expose] public section
namespace Erdos983Intermediate.Growth
open Real

theorem wide_union_density_gate {n B P Q d m D T:ℕ} {K:ℝ}
    (hP:0<P) (hQ:0<Q) (hQP:Q≤P) (hm:4*P≤m) (hD:0<D)
    (hK:0<K) (hT:T≤16*D*Q)
    (hmargin:log 4096+log (D:ℝ)<
      log (m:ℝ)-2*(log (n:ℝ)-log (B:ℝ))+2*(log (n:ℝ)-log (B:ℝ))/((d:ℝ)+2)+(d:ℝ)*(log K-log 2)) :
    (T:ℝ)<(((m-2*P:ℕ):ℝ)*unionPairWeight n B P Q d K)^2/
      (8*(2*(P:ℝ)+(m:ℝ)*unionPairWeight n B P Q d K)) := by
  let v := unionPairWeight n B P Q d K
  have hv : 0<v := by dsimp [v,unionPairWeight]; positivity
  apply wide_union_scalar_gate (budget:=2*(log (n:ℝ)-log (B:ℝ))) (K:=K) (v:=v) hP hQ hQP hm hD hv hT
  · dsimp [v,unionPairWeight,unionLoss]
    simp only [hQ.ne',ite_false]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp]
    ring
  · linarith

#print axioms wide_union_density_gate
end Erdos983Intermediate.Growth
