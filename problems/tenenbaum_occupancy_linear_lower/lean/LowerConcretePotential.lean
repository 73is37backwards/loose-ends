module
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerIndependence
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerProb
@[expose] public section
open Finset ErdosHall
open scoped BigOperators
namespace Occupancy
noncomputable section

def tiltPotentialConstant (C:ℝ) : ℝ := 13+8*C+1/(1-Real.exp (-(1:ℝ)/200))
theorem tiltPotentialConstant_nonneg {C:ℝ} (hC:0≤C) : 0≤tiltPotentialConstant C := by
  unfold tiltPotentialConstant
  have H := Real.exp_lt_one_iff.mpr (by norm_num:-(1:ℝ)/200<0)
  positivity

theorem tilt_band_potential (C:ℝ) (hC:0≤C)
    (hmean:∀j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C)
    (T:ℕ) (B a:ℝ) (ha:0≤a) (r:ℕ) :
    ∑j∈range (T+1),eventProb (band (tiltY (P:=lowerPrimes T)) B a r j)≤
      tiltPotentialConstant C*(1+a*r) := by
  let R:=a*r
  let D:ℕ:=⌈12*(R+1)+8*C⌉₊
  let ρ:=Real.exp (-(1:ℝ)/200)
  have hρ:0≤ρ:=Real.exp_nonneg _
  have hρ1:ρ<1:=Real.exp_lt_one_iff.mpr (by norm_num)
  have hR:0≤R:=by dsimp [R];positivity
  have HD : (12*(R+1)+8*C)≤(D:ℝ):=Nat.le_ceil _
  have Hd : (D:ℝ)≤12*(R+1)+8*C+1 :=
    (Nat.ceil_lt_add_one (by positivity:0≤12*(R+1)+8*C)).le
  have H:=interval_visit_potential (fun (j:ℕ) (ω:TiltBits (lowerPrimes T))=>tiltY ω j)
    B R T D ρ hρ hρ1 (fun t n _=>tiltFirstVisit_independent _ B R t n) ?_
  · apply H.trans
    unfold tiltPotentialConstant
    have Hpos:0≤1/(1-ρ):=by positivity
    change (D:ℝ)+1/(1-ρ)≤(13+8*C+1/(1-ρ))*(1+R)
    nlinarith [mul_nonneg hC hR,mul_nonneg Hpos hR]
  · intro j n hjn hn
    have htail:=tilted_increment_tail C hC hmean T j n hjn R hR (HD.trans (by exact_mod_cast hn))
    have he: ρ^n=Real.exp (-(n:ℝ)/200) := by
      unfold ρ
      rw [←Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact htail

theorem tilt_crossPiece_bound (C:ℝ) (hC:0≤C)
    (hmean:∀ j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C)
    (T:ℕ) (B a L:ℝ) (j k r:ℕ) :
    eventProb (crossPiece (tiltX (P:=lowerPrimes T)) tiltY B a L T j k r) ≤
      Real.exp ((Real.exp 2-1)*(C+2)*(k+1:ℕ)-L*Real.exp ((k:ℝ)/2)-(r:ℝ)) *
      eventProb (band (tiltY (P:=lowerPrimes T)) B a r j) := by
  by_cases hT:j+1+k≤T
  · have he : crossPiece (tiltX (P:=lowerPrimes T)) tiltY B a L T j k r =
        band (tiltY (P:=lowerPrimes T)) B a r j ∩
        tiltHistoryEvent (lowerPrimes T) j k r (L*Real.exp ((k:ℝ)/2)) := by
      ext ω
      simp [crossPiece,hT,tiltHistoryEvent]
    rw [he,tiltBand_history_independent,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (tilted_future_tail C hC hmean T j k hT (L*Real.exp ((k:ℝ)/2)) r) (eventProb_nonneg _)
  · simp [crossPiece,hT,eventProb]
    positivity

#print axioms tilt_band_potential
#print axioms tilt_crossPiece_bound
end
end Occupancy

