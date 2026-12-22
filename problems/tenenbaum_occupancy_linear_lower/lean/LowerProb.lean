module

public import problems.tenenbaum_occupancy_linear_lower.lean.LowerBlocks

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators
noncomputable section

def tiltBit (P:Finset ℕ) (ω:TiltBits P) (i:P) : Bool := decide (tiltChosen ω i)
def tiltQ (P:Finset ℕ) (i:P) : ℝ := 2/((i.val:ℝ)+1)

theorem tiltQ_bounds {T:ℕ} (i:↑(lowerPrimes T)) :
    0≤tiltQ (lowerPrimes T) i ∧ tiltQ (lowerPrimes T) i≤1 := by
  have hp := (mem_logPrimes.mp i.property).1.two_le
  have hp' : (2:ℝ) ≤ (i.val:ℝ) := by exact_mod_cast hp
  unfold tiltQ
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem tiltBit_product (T:ℕ) : ProductLaw (tiltBit (lowerPrimes T)) (tiltQ (lowerPrimes T)) :=
  tilt_productLaw _ (fun i=>(mem_logPrimes.mp i.property).1.pos)

theorem tiltY_increment {P:Finset ℕ} (ω:TiltBits P) (j n:ℕ) :
    tiltY ω (j+n)-tiltY ω j =
      Real.log 2*(selectedCount (tiltBit P) ω (tiltWindow P j (j+n)):ℝ)-(n:ℝ) := by
  unfold tiltBit
  rw [tiltWindow_count ω j (j+n) (by omega),Nat.cast_sub (tiltN_mono ω (by omega))]
  unfold tiltY
  push_cast
  ring

theorem tilted_increment_tail (C:ℝ) (hC:0≤C)
    (hmean:∀ j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C)
    (T j n:ℕ) (hT:j+n≤T) (R:ℝ) (hR:0≤R)
    (hn:12*(R+1)+8*C≤n) :
    eventProb (univ.filter (fun ω:TiltBits (lowerPrimes T)=>
      tiltY ω (j+n)-tiltY ω j≤R)) ≤ Real.exp (-(n:ℝ)/200) := by
  let P:=lowerPrimes T
  let I:=tiltWindow P j (j+n)
  let μ:=∑ i∈I,tiltQ P i
  have hμ : |μ-2*(n:ℝ)|≤C := by
    unfold μ tiltQ I P
    rw [tiltWindow_mean hT]
    have H := hmean j (j+n) (by omega)
    push_cast at H
    simpa using H
  have hμlower : (15/8:ℝ)*n≤μ := by
    have H:2*(n:ℝ)-C≤μ := by linarith [(abs_le.mp hμ).1]
    linarith
  have ha : (2/3:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsub : univ.filter (fun ω:TiltBits P=>tiltY ω (j+n)-tiltY ω j≤R) ⊆
      univ.filter (fun ω:TiltBits P=>(selectedCount (tiltBit P) ω I:ℝ)≤(1-1/10)*μ) := by
    intro ω hw
    have H:tiltY ω (j+n)-tiltY ω j≤R := (mem_filter.mp hw).2
    rw [tiltY_increment] at H
    have hmul := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (selectedCount (tiltBit P) ω I))
    change (2/3:ℝ)*(selectedCount (tiltBit P) ω I)≤Real.log 2*(selectedCount (tiltBit P) ω I) at hmul
    exact mem_filter.mpr ⟨mem_univ _,by linarith⟩
  apply (eventProb_mono hsub).trans
  have H := selected_lower_tail (tiltBit P) (tiltQ P) (tiltBit_product T)
    (fun i=>(tiltQ_bounds i).1) (fun i=>(tiltQ_bounds i).2) I (1/10) (by norm_num) (by norm_num)
  apply H.trans
  apply Real.exp_le_exp.mpr
  change -((1/10:ℝ)^2)*μ/2≤-(n:ℝ)/200
  linarith

theorem tilted_terminal_tail (C:ℝ) (hC:0≤C)
    (hmean:∀ j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C)
    (T:ℕ) (B:ℝ) (hB:0≤B)
    (hT:12*(B+1)+8*C≤T) (hT2:400≤T) :
    eventProb (univ.filter (fun ω:TiltBits (lowerPrimes T)=>tiltY ω T<B))≤1/4 := by
  have hsub : univ.filter (fun ω:TiltBits (lowerPrimes T)=>tiltY ω T<B) ⊆
      univ.filter (fun ω:TiltBits (lowerPrimes T)=>tiltY ω (0+T)-tiltY ω 0≤B) := by
    intro ω hw
    have h0 : 0≤tiltY ω 0 := by unfold tiltY; simp; positivity
    have H := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,by simp only [zero_add]; linarith⟩
  apply (eventProb_mono hsub).trans
  apply (tilted_increment_tail C hC hmean T 0 T (by simp) B hB hT).trans
  have hcast : (400:ℝ)≤T := by exact_mod_cast hT2
  calc
    _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    _ = (1/Real.exp 1)^2 := by rw [Real.exp_neg,show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul,div_pow,one_pow,one_div]
    _ ≤ 1/4 := by
      have hh : (1/Real.exp 1:ℝ)≤1/2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.exp_one_gt_two.le
      nlinarith [sq_nonneg ((1/Real.exp 1:ℝ)-1/2),mul_nonneg (show 0≤(1/Real.exp 1:ℝ) by positivity) (show 0≤1/2-1/Real.exp 1 by linarith)]

theorem tilted_future_tail (C:ℝ) (hC:0≤C)
    (hmean:∀ j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C)
    (T j k:ℕ) (hT:j+1+k≤T) (A:ℝ) (r:ℕ) :
    eventProb (univ.filter (fun ω:TiltBits (lowerPrimes T)=>
      A<(tiltX ω (j+1):ℝ) ∧ historyCount tiltX ω j k=r)) ≤
      Real.exp ((Real.exp 2-1)*(C+2)*(k+1:ℕ)-A-(r:ℝ)) := by
  let P:=lowerPrimes T
  let I:=tiltWindow P j (j+1)
  let J:=tiltWindow P j (j+1+k)
  have hIJ : I⊆J := by
    intro i hi
    simp only [I,J,tiltWindow,mem_filter,mem_univ,true_and,mem_sdiff] at hi ⊢
    exact ⟨lowerPrimes_mono (by omega) hi.1,hi.2⟩
  have he (ω:TiltBits P) : (selectedCount (tiltBit P) ω I)=tiltX ω (j+1) := by
    unfold tiltBit I
    rw [tiltWindow_count ω j (j+1) (by omega)]
    simp [tiltX]
  have he' (ω:TiltBits P) : (selectedCount (tiltBit P) ω J)=historyCount tiltX ω j k := by
    unfold tiltBit J
    rw [tiltWindow_count ω j (j+1+k) (by omega),tilt_history]
  have H := mgf_joint_tail (tiltBit P) (tiltQ P) (tiltBit_product T) (fun i=>(tiltQ_bounds i).1)
    (fun i=>(tiltQ_bounds i).2) I J hIJ A r
  simp only [he,he'] at H
  apply H.trans
  apply Real.exp_le_exp.mpr
  have hmu : (∑i∈J,tiltQ P i)≤(C+2)*(k+1:ℕ) := by
    unfold J P tiltQ
    rw [tiltWindow_mean hT]
    have H := (abs_le.mp (hmean j (j+1+k) (by omega))).2
    push_cast at H ⊢
    nlinarith [mul_nonneg hC (Nat.cast_nonneg k)]
  have he2 : 0≤Real.exp 2-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_left hmu he2]

#print axioms tilted_increment_tail
#print axioms tilted_terminal_tail
#print axioms tilted_future_tail
end
end Occupancy

