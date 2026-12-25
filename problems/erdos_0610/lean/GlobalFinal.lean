module

public import problems.erdos_0610.lean.Global
public import problems.erdos_0610.lean.Local
public import problems.erdos_0610.lean.Greedy

@[expose] public section


noncomputable section
open Finset
open scoped BigOperators
namespace Clique610
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The exterior-specific local estimate follows from the actual finite encoding lemma. -/
theorem localEstimate_of_degree (G : SimpleGraph V) (t L : ℕ) (ht : 0<t)
    (hdeg : ∀ v,(hood G v).card≤2^L) : LocalEstimate G t L := by
  intro v W hW hsmall
  have hD : 1≤(2*(t:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hf := fun x=>localFactor_pos_le_one G (2*(t:ℝ)+1) hD W x
  have he : (((2*t+1:ℕ):ℝ))=2*(t:ℝ)+1 := by push_cast; ring
  have h := local_weight_bound G (hood G v) (fiberFamily G v W) (exterior_constraint G v hW)
    t L ht (hdeg v) (localFactor G (2*(t:ℝ)+1) W) hf
  rw [he] at h
  exact h hsmall

/-- Unconditional parameter bound for a graph whose degrees are bounded by d. -/
theorem global_parameter (G : SimpleGraph V) (t L d : ℕ) (ht : 0<t)
    (hd : t*paramC t L≤d) (hdpos : 0<d) (hdhi : d≤2^L) (hdeg : ∀ v,(hood G v).card≤d) :
    ∃ X : Finset V, SafeGlobal G X ∧ (Fintype.card V:ℝ)*(t:ℝ)/(4*d)≤X.card := by
  exact global_param_of_local G t L d ht hd hdpos hdeg (localEstimate_of_degree G t L ht (fun v=>(hdeg v).trans hdhi))

/-- Maximum-safe-set form of the exact parameter theorem, with d=max degree. -/
theorem maxSafeCard_parameter (G : SimpleGraph V) (t L : ℕ) (ht : 0<t)
    (hd : t*paramC t L≤maxDeg G) (hdpos : 0<maxDeg G) (hdhi : maxDeg G≤2^L) :
    (Fintype.card V:ℝ)*(t:ℝ)/(4*maxDeg G)≤maxSafeCard G := by
  obtain ⟨X,hX,hb⟩:=global_parameter G t L (maxDeg G) ht hd hdpos hdhi (hood_le_maxDeg G)
  exact hb.trans (by exact_mod_cast card_le_maxSafeCard hX)

/-- Equivalent division-free form for use with integer asymptotic arithmetic. -/
theorem maxSafeCard_parameter_nat (G : SimpleGraph V) (t L : ℕ) (ht : 0<t)
    (hd : t*paramC t L≤maxDeg G) (hdpos : 0<maxDeg G) (hdhi : maxDeg G≤2^L) :
    Fintype.card V*t≤4*maxDeg G*maxSafeCard G := by
  have H := (div_le_iff₀ (show 0<(4:ℝ)*(maxDeg G:ℝ) by positivity)).mp (maxSafeCard_parameter G t L ht hd hdpos hdhi)
  exact_mod_cast (show (Fintype.card V:ℝ)*(t:ℝ)≤4*(maxDeg G:ℝ)*(maxSafeCard G:ℝ) by nlinarith only [H])

end Clique610

#print axioms Clique610.global_parameter
#print axioms Clique610.maxSafeCard_parameter
#print axioms Clique610.maxSafeCard_parameter_nat
