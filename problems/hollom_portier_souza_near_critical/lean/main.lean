module
public import problems.hollom_portier_souza_near_critical.lean.PairingBridge
public import problems.hollom_portier_souza_near_critical.lean.UpperBridge
public import Mathlib.Order.LiminfLimsup
@[expose] public section

namespace RLONearCritical
open Filter RLOCount RLOCollision
open scoped BigOperators Classical Topology
noncomputable section

/-- Literal space of indexed planar unit-vector families. -/
def UnitFamily (n:ℕ) :=
  {p:(Fin n→ℝ)×(Fin n→ℝ) // ∀i,p.1 i^2+p.2 i^2=1}

def familyProb {n:ℕ} (p:UnitFamily n) (r:ℝ):ℝ :=
  signProb p.val.1 p.val.2 r

/-- The infimum of signed small-ball probabilities from the source. -/
def F (n:ℕ) (r:ℝ):ℝ := sInf (Set.range (fun p:UnitFamily n=>familyProb p r))

theorem family_nonempty (n:ℕ):Nonempty (UnitFamily n) :=
  ⟨⟨(fun _=>1,fun _=>0),by intro i; norm_num⟩⟩

theorem familyProb_nonneg {n:ℕ} (p:UnitFamily n) (r:ℝ):0≤familyProb p r := by
  unfold familyProb signProb prob
  unfold cnt size
  positivity

theorem family_bddBelow (n:ℕ)(r:ℝ):BddBelow (Set.range (fun p:UnitFamily n=>familyProb p r)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨p,rfl⟩
  exact familyProb_nonneg p r

theorem F_nonneg (n:ℕ)(r:ℝ):0≤F n r := by
  unfold F
  apply le_csInf
  · obtain ⟨p⟩:=family_nonempty n
    exact ⟨familyProb p r,p,rfl⟩
  rintro _ ⟨p,rfl⟩
  exact familyProb_nonneg p r

theorem F_lower (hPair:LiPairingPremise)(hCount:LiCountingPremise)
    (m:ℕ)(δ:ℝ)(hδ:0<δ)(hd:δ≤1/4) :
    (1/10^12:ℝ)*Real.sqrt δ/((2*m+1:ℕ):ℝ)≤F (2*m+1) (1+δ) := by
  unfold F
  apply le_csInf
  · obtain ⟨p⟩:=family_nonempty (2*m+1)
    exact ⟨familyProb p (1+δ),p,rfl⟩
  rintro _ ⟨p,rfl⟩
  exact literal_lower hPair hCount m p.val.1 p.val.2 p.property δ hδ hd

theorem F_upper (n:ℕ)(δ:ℝ)(hn:17≤n)(ho:Odd n)(hδ:0<δ)(hd:δ≤1/4)
    (hsize:5≤(n:ℝ)*δ):
    F n (1+δ)≤13000*Real.sqrt δ/(n:ℝ) := by
  obtain ⟨x,y,hunit,hupper⟩ := RLOUpper.upper_actual_odd n δ hn ho hδ hd hsize
  let p:UnitFamily n := ⟨(x,y),hunit⟩
  have H : F n (1+δ)≤familyProb p (1+δ) :=
    csInf_le (family_bddBelow n _) ⟨p,rfl⟩
  change F n (1+δ)≤_ at H
  exact H.trans (by
    simp only [familyProb,p,signProb,liSum_eq_signedSum]
    convert hupper using 2)

def oddNormalized (δ:ℝ)(m:ℕ):ℝ := ((2*m+1:ℕ):ℝ)*F (2*m+1) (1+δ)

/-- HPS equation (7.1): liminf along exactly the odd positive integers. -/
def coefficient (δ:ℝ):ℝ := Filter.liminf (oddNormalized δ) atTop

theorem normalized_lower (hPair:LiPairingPremise)(hCount:LiCountingPremise)
    (δ:ℝ)(hδ:0<δ)(hd:δ≤1/4) (m:ℕ):
    (1/10^12:ℝ)*Real.sqrt δ≤oddNormalized δ m := by
  have H:=F_lower hPair hCount m δ hδ hd
  have hp:0<((2*m+1:ℕ):ℝ):=by positivity
  unfold oddNormalized
  linarith [(div_le_iff₀ hp).mp H]

theorem normalized_eventual_upper (δ:ℝ)(hδ:0<δ)(hd:δ≤1/4):
    ∀ᶠ m in atTop, oddNormalized δ m≤13000*Real.sqrt δ := by
  obtain ⟨N,hN⟩:=exists_nat_ge (5/δ)
  filter_upwards [eventually_ge_atTop (max 17 N)] with m hm
  have hm17:17≤m := le_trans (le_max_left _ _) hm
  have hmN:N≤m := le_trans (le_max_right _ _) hm
  have hn:17≤2*m+1 := by omega
  have hOdd:Odd (2*m+1) := ⟨m,by ring⟩
  have hN':(N:ℝ)≤((2*m+1:ℕ):ℝ) := by exact_mod_cast (show N≤2*m+1 by omega)
  have hsize:5≤((2*m+1:ℕ):ℝ)*δ := (div_le_iff₀ hδ).mp (hN.trans hN')
  have H:=F_upper _ δ hn hOdd hδ hd hsize
  have hp:0<((2*m+1:ℕ):ℝ):=by positivity
  unfold oddNormalized
  linarith [(le_div_iff₀ hp).mp H]

/-- Sharp order of HPS's near-critical coefficient as the radius tends
to one from above. Li's source pairing and counting results are the only
explicit prior mathematical inputs; the new perturbation, collision,
triangular-array upper, and actual liminf consequences are formalized. -/
theorem sharp_near_critical (hPair:LiPairingPremise)(hCount:LiCountingPremise)
    (δ:ℝ)(hδ:0<δ)(hd:δ≤1/4):
    (1/10^12:ℝ)*Real.sqrt δ≤coefficient δ ∧
      coefficient δ≤13000*Real.sqrt δ := by
  have hl:∀ᶠ m in atTop,(1/10^12:ℝ)*Real.sqrt δ≤oddNormalized δ m :=
    Eventually.of_forall (normalized_lower hPair hCount δ hδ hd)
  have hu:=normalized_eventual_upper δ hδ hd
  have hb: atTop.IsBoundedUnder (·≥·) (oddNormalized δ) := ⟨_,hl⟩
  have ht: atTop.IsBoundedUnder (·≤·) (oddNormalized δ) := ⟨_,hu⟩
  unfold coefficient
  refine ⟨le_liminf_of_le ht.isCoboundedUnder_ge hl,?_⟩
  apply liminf_le_of_le hb
  intro b hb'
  obtain ⟨m,hm1,hm2⟩:=(hb'.and hu).exists
  exact hm1.trans hm2

#print axioms F_lower
#print axioms F_upper
#print axioms sharp_near_critical
end
end RLONearCritical
