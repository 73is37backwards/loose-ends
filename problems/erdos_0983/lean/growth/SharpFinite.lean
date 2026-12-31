module
public import problems.erdos_0983.lean.growth.SharpPartition
public import problems.erdos_0983.lean.growth.TwoBandGate
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

/-- The complete finite gate, separating only the already verified
labelled multigraph statement as an explicit compositional argument. -/
theorem sharp_finite_gate {n k t y u B T m r D d l : ℕ} {K : ℝ}
    (hy:2≤y) (hB:0<B) (hBn:B≤n) (hT:0<T) (hTB:T≤B) (hm:0<m)
    (hbad:((Icc 1 n).filter (fun a=>u<a.primeFactors.card)).card≤t/4)
    (hsize:n.primeCounting+t≤k)
    (hhigh:(r/2+1)*(n/B)^2≤t/4)
    (hbandCount:m*(Nat.log 2 n+1)^2≤t/16)
    (hlabel:4*B≤m) (hucap:4*u≤y/2)
    (hbudget:r/2+1+2*u≤r) (hcover:y+y/2+(r/2+1)≤r)
    (hsmooth:r<t/4) (hrn:r≤n.primeCounting)
    (hK:1≤K) (hKy:K≤y)
    (hsmall:∑ p∈roughPool n y, K/(p:ℝ)≤((y/2:ℕ):ℝ)/4)
    (hone:2*(T+1)*r^2<m^2)
    (hmedium:∀ P:ℕ,0<P→P≤B→T<2*P→y<2*P→
      8*(P:ℝ)*(r:ℝ)^2<(m:ℝ)^2*pairWeight n P K)
    (hpaths:4*T<(d/2)^l) (hD:2*d+r+(4*l+2)≤D) (hbudgetTwo:2*y≤r)
    (hmargin:∀ P Q:ℕ,0<P→0<Q→Q≤P→P≤T→y<2*Q→
      2*(D:ℝ)*(2*(P:ℝ)+2*(Q:ℝ))<(m:ℝ)*singleWeight n P Q K)
    (hgraph:TwoGraphConclusion d l y r) : Universal k n r := by
  apply sharp_partition_gate hy hB hBn hT hTB hm hbad hsize hhigh hbandCount hlabel hucap
    hbudget hcover hsmooth hrn hK hKy hsmall hone hmedium
  intro A C hA hCA hsize hc
  exact two_class_witness hA hCA hc hy hm (hbandCount.trans hsize) hK hKy
    (by omega) hsmall hpaths hD hbudgetTwo hrn hmargin hgraph

#print axioms sharp_finite_gate
end Erdos983Intermediate.Growth
