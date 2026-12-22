module
public import problems.tenenbaum_occupancy_linear_upper.lean.EnergyDefs

@[expose] public section
open Finset
open scoped BigOperators
namespace OccupancyLinearUpper
noncomputable section

def pairSign (x y:Bool) : Fin 3 := if x=y then 1 else if y then 2 else 0

def bitCenter {ι:Type*} [Fintype ι] (a:ι→ℝ) (x:ι→Bool) : ℝ :=
  ∑i, if x i then a i else 0

theorem pairSign_log (a:ℝ) (x y:Bool) :
    (((pairSign x y).val:ℝ)-1)*a=(if y then a else 0)-(if x then a else 0) := by
  cases x <;> cases y <;> norm_num [pairSign]

def pairPattern {ι:Type*} (x:ι→Bool) (y:ι→Bool) : ι→Fin 3 :=
  fun i=>pairSign (x i) (y i)

theorem signedLog_pair {ι:Type*} [Fintype ι] (a:ι→ℝ) (x y:ι→Bool) :
    signedLog a (pairPattern x y)=bitCenter a y-bitCenter a x := by
  unfold signedLog bitCenter pairPattern
  simp_rw [pairSign_log]
  rw [Finset.sum_sub_distrib]

def localFiber (s:Fin 3) := {z:Bool×Bool // pairSign z.1 z.2=s}

instance (s:Fin 3) : Fintype (localFiber s) := by unfold localFiber; infer_instance

theorem localFiber_card (s:Fin 3) : Fintype.card (localFiber s)=if s=1 then 2 else 1 := by
  fin_cases s <;> decide

def pairFiberEquiv {ι:Type*} (σ:ι→Fin 3) :
    {z:(ι→Bool)×(ι→Bool) // pairPattern z.1 z.2=σ} ≃ (∀ i,localFiber (σ i)) where
  toFun z i := ⟨(z.val.1 i,z.val.2 i),congrFun z.property i⟩
  invFun z := ⟨(fun i=>(z i).val.1,fun i=>(z i).val.2),funext (fun i=>(z i).property)⟩
  left_inv z := by rfl
  right_inv z := by funext i; exact Subtype.ext (Prod.eta _)

theorem pairFiber_card {ι:Type*} [Fintype ι] [DecidableEq ι] (σ:ι→Fin 3) :
    (Fintype.card {z:(ι→Bool)×(ι→Bool) // pairPattern z.1 z.2=σ}:ℝ) =
      (2:ℝ)^(Fintype.card ι)*signWeight σ := by
  rw [Fintype.card_congr (pairFiberEquiv σ),Fintype.card_pi]
  unfold signWeight
  have H : (2:ℝ)^Fintype.card ι = ∏ _i:ι,(2:ℝ) := by simp
  rw [Nat.cast_prod,H,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [localFiber_card]
  split <;> norm_num

theorem signedCorr_eq_corr {ι:Type*} [Fintype ι] [DecidableEq ι] (a:ι→ℝ) (u:ℝ) :
    signedCorr a u=corr (bitCenter a) u := by
  unfold signedCorr corr
  have hn : (0:ℝ)<(2:ℝ)^(Fintype.card ι) := by positivity
  rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  apply (eq_div_iff hn.ne').2
  rw [Finset.sum_mul]
  have H := Fintype.sum_fiberwise (fun z:(ι→Bool)×(ι→Bool)=>pairPattern z.1 z.2)
      (fun z=>tri (u+bitCenter a z.2-bitCenter a z.1))
  rw [Fintype.sum_prod_type] at H
  rw [←H]
  apply Finset.sum_congr rfl
  intro σ _
  -- each fiber constant
  change _ = ∑ z : {z:(ι→Bool)×(ι→Bool) // pairPattern z.1 z.2=σ}, _
  have E : ∀ z : {z:(ι→Bool)×(ι→Bool) // pairPattern z.1 z.2=σ},
      tri (u+bitCenter a z.val.2-bitCenter a z.val.1)=tri (u+signedLog a σ) := by
    intro z
    have h := signedLog_pair a z.val.1 z.val.2
    rw [z.property] at h
    rw [h]
    congr 1;ring
  simp_rw [E]
  rw [Finset.sum_const, nsmul_eq_mul]
  change _ = (Fintype.card {z:(ι→Bool)×(ι→Bool) // pairPattern z.1 z.2=σ}:ℝ)*_
  rw [pairFiber_card]
  ring

end
end OccupancyLinearUpper

