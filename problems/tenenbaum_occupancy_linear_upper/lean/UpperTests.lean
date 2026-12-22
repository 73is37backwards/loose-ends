module

public import problems.tenenbaum_occupancy_linear_upper.lean.UpperCond
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperStop

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators Classical
noncomputable section

def maskAlive {P:Finset ℕ} (B:ℝ) (j:ℕ) (A:Finset P) : Prop :=
  ∀ l≤j,maskLogCount l (tiltPrefix P l∩A)<B
def maskAliveInd {P:Finset ℕ} (B:ℝ) (j:ℕ) (A:Finset P) : ℝ :=
  if maskAlive B j A then 1 else 0
theorem maskAliveInd_nonneg {P:Finset ℕ} (B:ℝ) (j:ℕ) (A:Finset P) :
    0≤maskAliveInd B j A := by unfold maskAliveInd; split <;> norm_num

theorem prime_alive_mask {P:Finset ℕ} (B:ℝ) (j:ℕ) (ω:PrimeBits P) :
    alive B primeY ω j↔maskAlive B j (prefixPrime (tiltPrefix P j) ω) := by
  unfold alive maskAlive primeY
  constructor
  · intro h l hl
    rw [←prefixPrime_inter ω (tiltPrefix_mono P hl)]
    exact h l hl
  · intro h l hl
    rw [prefixPrime_inter ω (tiltPrefix_mono P hl)]
    exact h l hl

theorem tilt_alive_mask {P:Finset ℕ} (B:ℝ) (j:ℕ) (ω:TiltBits P) :
    alive B tiltY ω j↔maskAlive B j (prefixTilt (tiltPrefix P j) ω) := by
  unfold alive maskAlive
  simp_rw [tiltY_mask]
  constructor
  · intro h l hl
    rw [←prefixTilt_inter ω (tiltPrefix_mono P hl)]
    exact h l hl
  · intro h l hl
    rw [prefixTilt_inter ω (tiltPrefix_mono P hl)]
    exact h l hl

theorem prime_aliveInd_mask {P:Finset ℕ} (B:ℝ) (j:ℕ) (ω:PrimeBits P) :
    aliveInd B primeY ω j=maskAliveInd B j (prefixPrime (tiltPrefix P j) ω) := by
  simp [aliveInd,maskAliveInd,prime_alive_mask]
theorem tilt_aliveInd_mask {P:Finset ℕ} (B:ℝ) (j:ℕ) (ω:TiltBits P) :
    aliveInd B tiltY ω j=maskAliveInd B j (prefixTilt (tiltPrefix P j) ω) := by
  simp [aliveInd,maskAliveInd,tilt_alive_mask]

def upperPEnergy {P:Finset ℕ} (E:Finset P→ℝ) (ω:PrimeBits P) (j:ℕ) : ℝ :=
  E (prefixPrime (tiltPrefix P j) ω)
def upperQEnergy {P:Finset ℕ} (E:Finset P→ℝ) (ω:TiltBits P) (j:ℕ) : ℝ :=
  E (prefixTilt (tiltPrefix P j) ω)

theorem upper_P_step (T i:ℕ) (hi:i<T) (B C c:ℝ) (hC:0≤C)
    (hprod:∀j:ℕ,(∏p∈lowerPrimes j,(1+1/(p:ℝ)))≤c*Real.exp (j:ℝ))
    (E:Finset (lowerPrimes T)→ℝ) (hE:∀ A,0≤E A)
    (hlocal:∀ A⊆tiltPrefix (lowerPrimes T) i,
      expect (fun ω:PrimeBits (lowerPrimes T)=>
        (E (A∪prefixPrime (tiltPrefix (lowerPrimes T) (i+1)\tiltPrefix (lowerPrimes T) i) ω))^2-(E A)^2)
      ≤ C*E A*Real.exp (maskLogCount i A)) :
    expect (fun ω:PrimeBits (lowerPrimes T)=>aliveInd B primeY ω i*
        ((upperPEnergy E ω (i+1))^2-(upperPEnergy E ω i)^2))≤
      (C*c)*expect (fun ω:TiltBits (lowerPrimes T)=>aliveInd B tiltY ω i*upperQEnergy E ω i) := by
  let P:=lowerPrimes T
  let S:=tiltPrefix P i
  let U:=tiltPrefix P (i+1)
  let R:=U\S
  have hSU:S⊆U := tiltPrefix_mono P (by omega)
  have hSR:Disjoint S R := by
    rw [disjoint_left]
    intro a ha hb
    exact (mem_sdiff.mp hb).2 ha
  let w (A:Finset P):ℝ := maskAliveInd B i A
  let g (A:Finset P):ℝ := w A*E A
  let H (A:Finset P):ℝ := C*E A*Real.exp (maskLogCount i A)
  let D (A F:Finset P):ℝ := (E (A∪F))^2-(E A)^2
  have Hstep:=prime_prefix_test P (fun z=>(mem_logPrimes.mp z.property).1.pos) S R hSR w H D
    (maskAliveInd_nonneg B i) hlocal
  have hleft : (fun ω:PrimeBits P=>aliveInd B primeY ω i*
      ((upperPEnergy E ω (i+1))^2-(upperPEnergy E ω i)^2)) =
      fun ω=>w (prefixPrime S ω)*D (prefixPrime S ω) (prefixPrime R ω) := by
    funext ω
    rw [prime_aliveInd_mask]
    unfold w D upperPEnergy
    rw [prefixPrime_union S U hSU]
  rw [hleft]
  apply Hstep.trans
  have he : (fun ω:PrimeBits P=>w (prefixPrime S ω)*H (prefixPrime S ω)) =
      fun ω=>C*(g (prefixPrime S ω)*Real.exp (primeY ω i)) := by
    funext ω
    unfold w H g primeY
    ring
  rw [he,ErdosHall.expect_mul]
  have HLR:=upper_prefix_weight T i hi.le c hprod g (fun A=>mul_nonneg (maskAliveInd_nonneg B i A) (hE A))
  apply (mul_le_mul_of_nonneg_left HLR hC).trans_eq
  have hq : (fun ω:TiltBits P=>g (prefixTilt S ω)) =
      fun ω=>aliveInd B tiltY ω i*upperQEnergy E ω i := by
    funext ω
    rw [tilt_aliveInd_mask]
    rfl
  rw [hq]
  ring

theorem upper_Q_step (T i:ℕ) (_hi:i<T) (B C:ℝ) (_hC:0≤C)
    (E:Finset (lowerPrimes T)→ℝ)
    (hlocal:∀ A⊆tiltPrefix (lowerPrimes T) i,
      expect (fun ω:TiltBits (lowerPrimes T)=>
        E (A∪prefixTilt (tiltPrefix (lowerPrimes T) (i+1)\tiltPrefix (lowerPrimes T) i) ω)-E A)
      ≤ C*Real.exp (maskLogCount i A)) :
    expect (fun ω:TiltBits (lowerPrimes T)=>energyIncrement (upperQEnergy E) ω i*
        aliveInd B tiltY ω i*(B-tiltY ω i+2))≤
      C*expect (fun ω:TiltBits (lowerPrimes T)=>aliveInd B tiltY ω i*
        Real.exp (tiltY ω i)*(B-tiltY ω i+2)) := by
  let P:=lowerPrimes T
  let S:=tiltPrefix P i
  let U:=tiltPrefix P (i+1)
  let R:=U\S
  have hSU:S⊆U := tiltPrefix_mono P (by omega)
  have hSR:Disjoint S R := by
    rw [disjoint_left]
    intro a ha hb
    exact (mem_sdiff.mp hb).2 ha
  let w (A:Finset P):ℝ := maskAliveInd B i A*max 0 (B-maskLogCount i A+2)
  let H (A:Finset P):ℝ := C*Real.exp (maskLogCount i A)
  let D (A F:Finset P):ℝ := E (A∪F)-E A
  have Hstep:=tilt_prefix_test P S R hSR w H D
    (fun A=>mul_nonneg (maskAliveInd_nonneg B i A) (le_max_left _ _)) hlocal
  have hw (ω:TiltBits P) : w (prefixTilt S ω)=aliveInd B tiltY ω i*(B-tiltY ω i+2) := by
    unfold w
    rw [←tilt_aliveInd_mask,←tiltY_mask]
    by_cases h:alive B tiltY ω i
    · have hpos : 0≤B-tiltY ω i+2 := by linarith [h i le_rfl]
      rw [max_eq_right hpos]
    · simp [aliveInd,h]
  have hleft : (fun ω:TiltBits P=>energyIncrement (upperQEnergy E) ω i*
      aliveInd B tiltY ω i*(B-tiltY ω i+2)) =
      fun ω=>w (prefixTilt S ω)*D (prefixTilt S ω) (prefixTilt R ω) := by
    funext ω
    rw [hw]
    unfold D energyIncrement upperQEnergy
    rw [prefixTilt_union S U hSU]
    ring
  rw [hleft]
  apply Hstep.trans
  have he : (fun ω:TiltBits P=>w (prefixTilt S ω)*H (prefixTilt S ω)) =
      fun ω=>C*(aliveInd B tiltY ω i*Real.exp (tiltY ω i)*(B-tiltY ω i+2)) := by
    funext ω
    rw [hw]
    unfold H
    rw [←tiltY_mask]
    ring
  rw [he,ErdosHall.expect_mul]

#print axioms upper_P_step
#print axioms upper_Q_step
end
end Occupancy

