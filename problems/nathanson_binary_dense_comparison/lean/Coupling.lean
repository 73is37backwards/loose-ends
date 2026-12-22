module

public import problems.nathanson_binary_dense_comparison.lean.FringeProbability

@[expose] public section

open scoped BigOperators
open Finset
namespace DenseBinary.Fringe
open NathansonComparison
noncomputable section
set_option maxHeartbeats 600000
local instance couplingPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Independent events on the factors of a uniform finite product. -/
theorem prob_prod {X Y : Type*} [Fintype X] [Fintype Y]
    (P : X→Prop) (Q : Y→Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred (fun z : X×Y=>P z.1 ∧ Q z.2)] :
    prob (fun z : X×Y=>P z.1 ∧ Q z.2)=prob P*prob Q := by
  classical
  rw [prob_eq_card,prob_eq_card,prob_eq_card,Fintype.card_prod]
  have he : (univ : Finset (X×Y)).filter (fun z=>P z.1 ∧ Q z.2) =
      (univ.filter P) ×ˢ (univ.filter Q) := by
    ext z
    simp
  rw [he,card_product]
  push_cast
  ring

def overrideBits {V : Type*} [DecidableEq V] (S : Finset V)
    (b ω : V→Bool) : V→Bool := fun v=>if v∈S then b v else ω v

/-- Prescribing fixed bits has probability exactly 2^{-#S}; conditioned on those bits,
the remaining coordinates retain their independent fair distribution. -/
theorem prob_override_exact {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (b : V→Bool) (P : (V→Bool)→Prop) [DecidablePred P]
    [DecidablePred (fun ω : V→Bool=>(∀ v∈S,ω v=b v) ∧ P ω)]
    [DecidablePred (fun ω : V→Bool=>P (overrideBits S b ω))] :
    prob (fun ω : V→Bool=>(∀ v∈S,ω v=b v) ∧ P ω) =
      (1/2:ℝ)^S.card*prob (fun ω : V→Bool=>P (overrideBits S b ω)) := by
  classical
  let X := ↥S→Bool
  let Y := {v : V//v∉S}→Bool
  let e : (V→Bool) ≃ X×Y := Equiv.piEquivPiSubtypeProd (fun v=>v∈S) (fun _=>Bool)
  let A : X→Prop := fun u=>∀ v,u v=b v.val
  let B : Y→Prop := fun u=>P (fun v=>if hv : v∈S then b v else u ⟨v,hv⟩)
  have he1 : ∀ ω : V→Bool, (∀ v∈S,ω v=b v) ∧ P ω ↔
      A (e ω).1 ∧ B (e ω).2 := by
    intro ω
    have hh : (∀ v∈S,ω v=b v) ↔ A (e ω).1 := by
      change _ ↔ ∀ v : ↥S,ω v.val=b v.val
      simp [Subtype.forall]
    constructor
    · rintro ⟨h,hP⟩
      refine ⟨hh.mp h,?_⟩
      change P (fun v=>if hv : v∈S then b v else ω v)
      have he : (fun v=>if hv : v∈S then b v else ω v)=ω := by
        funext v
        by_cases hv : v∈S
        · simp [hv, h v hv]
        · simp [hv]
      rw [he]
      exact hP
    · rintro ⟨h,hP⟩
      refine ⟨hh.mpr h,?_⟩
      change P (fun v=>if hv : v∈S then b v else ω v) at hP
      have he : (fun v=>if hv : v∈S then b v else ω v)=ω := by
        funext v
        by_cases hv : v∈S
        · simp [hv,hh.mpr h v hv]
        · simp [hv]
      rwa [he] at hP
  have he2 : ∀ ω : V→Bool,P (overrideBits S b ω) ↔ True ∧ B (e ω).2 := by
    intro ω
    simp only [true_and]
    rfl
  have hA : prob A=(1/2:ℝ)^S.card := by
    unfold A
    rw [prob_all_dep (fun v : ↥S=>fun x : Bool=>x=b v.val)]
    simp [fair_bit]
  have h1 : prob (fun ω : V→Bool=>(∀ v∈S,ω v=b v) ∧ P ω)=prob A*prob B := by
    rw [prob_congr _ _ he1]
    rw [prob_equiv e (fun z : X×Y=>A z.1 ∧ B z.2),prob_prod A B]
  have h2 : prob (fun ω : V→Bool=>P (overrideBits S b ω))=prob B := by
    rw [prob_congr _ _ he2]
    rw [prob_equiv e (fun z : X×Y=>True ∧ B z.2),prob_prod (fun _ : X=>True) B,prob_true,one_mul]
  rw [h1,h2,hA]

theorem prob_override_lower {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (b : V→Bool) (P : (V→Bool)→Prop) [DecidablePred P]
    [DecidablePred (fun ω : V→Bool=>P (overrideBits S b ω))]
    (c : ℝ) (hc : c≤prob (fun ω : V→Bool=>P (overrideBits S b ω))) :
    (1/2:ℝ)^S.card*c≤prob P := by
  calc
    _ ≤ (1/2:ℝ)^S.card*prob (fun ω : V→Bool=>P (overrideBits S b ω)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := (prob_override_exact S b P).symm
    _ ≤ _ := by apply prob_mono; intro ω h; exact h.2

/-- Failure to realise any of the disjoint pairs, after prescribing some bits
to be present, is bounded by the same uniform miss probability. -/
theorem prob_forced_pairs_miss {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (S : ι→Finset V)
    (hS : Pairwise (fun i j=>Disjoint (S i) (S j)))
    (hs : ∀ i,(S i).card≤2) (fixed : Finset V) (b : V→Bool)
    (hb : ∀ i v,v∈S i → v∈fixed → b v=true) :
    prob (fun ω : V→Bool=>∀ i,¬∀ v∈S i,overrideBits fixed b ω v=true)
      ≤ (3/4:ℝ)^(Fintype.card ι) := by
  classical
  let S' : ι→Finset V := fun i=>(S i).filter (fun v=>v∉fixed)
  have he : ∀ ω : V→Bool,
      (∀ i,¬∀ v∈S i,overrideBits fixed b ω v=true) ↔
      ∀ i,¬∀ v∈S' i,ω v=true := by
    intro ω
    have hh : ∀ i, (∀ v∈S i,overrideBits fixed b ω v=true) ↔
         ∀ v∈S' i,ω v=true := by
      intro i
      constructor
      · intro h v hv
        obtain ⟨hv',hn⟩:=mem_filter.mp hv
        simpa [overrideBits,hn] using h v hv'
      · intro h v hv
        by_cases hf : v∈fixed
        · simp [overrideBits,hf,hb i v hv hf]
        · simpa [overrideBits,hf] using h v (mem_filter.mpr ⟨hv,hf⟩)
    simp_rw [hh]
  rw [prob_congr _ _ he]
  have hdis : Pairwise (fun i j=>Disjoint (S' i) (S' j)) :=
    fun i j hij=>(hS hij).mono (filter_subset _ _) (filter_subset _ _)
  have hsize : ∀ i,(S' i).card≤2 := fun i=>(card_filter_le _ _).trans (hs i)
  have h := prob_no_patterns_le S' (fun _ _=>true) hdis 2 hsize
  rw [show (1-(1/2:ℝ)^2)=3/4 by norm_num] at h
  exact h

#print axioms prob_forced_pairs_miss

#print axioms prob_override_exact
#print axioms prob_override_lower
end
end DenseBinary.Fringe
