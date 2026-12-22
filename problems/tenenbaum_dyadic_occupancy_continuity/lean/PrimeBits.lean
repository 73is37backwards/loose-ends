module

public import problems.erdos_hall_separable_density.lean.Blocks
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open scoped BigOperators
open ErdosHall
namespace Occupancy
noncomputable section
abbrev PrimeBits (P : Finset ℕ) := ∀ i:P, Fin i.val
def chosen {P : Finset ℕ} (ω:PrimeBits P) (i:P) : Prop := (ω i).val=0
instance chosenDecidable {P:Finset ℕ} (ω:PrimeBits P) (i:P) : Decidable (chosen ω i) :=
  inferInstanceAs (Decidable ((ω i).val=0))
def selectedIndices {P:Finset ℕ} (ω:PrimeBits P) : Finset P :=
  Finset.univ.filter (chosen ω)
def localYes (p:ℕ) : Finset (Fin p) := Finset.univ.filter (fun x => x.val=0)
def localNo (p:ℕ) : Finset (Fin p) := Finset.univ \ localYes p

theorem localYes_eq {p : ℕ} (hp : 0<p) :
    localYes p = {⟨0,hp⟩} := by
  ext x
  simp [localYes,Fin.ext_iff]

theorem localYes_mass {p:ℕ} (hp:0<p) :
    eventProb (localYes p) = (1:ℝ)/p := by
  rw [localYes_eq hp]
  simp [eventProb]

theorem localNo_mass {p:ℕ} (hp:0<p) :
    eventProb (localNo p) = 1-(1:ℝ)/p := by
  let : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  rw [localNo,eventProb_compl,localYes_mass hp]

theorem expect_product {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι→Type*)
    [∀ i,Fintype (X i)] (f : ∀ i,X i→ℝ) :
    expect (fun ω : ∀ i,X i => ∏ i,f i (ω i)) = ∏ i,expect (f i) := by
  classical
  unfold expect
  rw [Fintype.card_pi]
  push_cast
  rw [Finset.prod_div_distrib]
  congr 1
  symm
  simpa using Finset.prod_univ_sum (fun i => (Finset.univ : Finset (X i))) f

theorem local_selection_mean {p:ℕ} (hp:0<p) (a:ℝ) :
    expect (fun x : Fin p => if x.val=0 then a else 1) = 1+(1/(p:ℝ))*(a-1) := by
  let z : Fin p := ⟨0,hp⟩
  let : Nonempty (Fin p) := ⟨z⟩
  have he : (fun x : Fin p => if x.val=0 then a else 1) =
      fun x => 1+(a-1)*ind (localYes p) x := by
    funext x
    by_cases h : x.val=0 <;> simp [h,ind,localYes] 
  rw [he,expect_add,expect_const,expect_mul,expect_ind,localYes_mass hp]
  ring

theorem expect_chosen_product (P:Finset ℕ) (hp:∀ i:P,0 < i.val) (f:P→ℝ) :
    expect (fun ω : PrimeBits P => ∏ i, if chosen ω i then f i else 1) =
      ∏ i, (1+1/(i.val:ℝ)*(f i-1)) := by
  change expect (fun ω : ∀ i:P,Fin i.val => ∏ i, if (ω i).val=0 then f i else 1) = _
  rw [expect_product (fun i:P=>Fin i.val) (fun i x=>if x.val=0 then f i else 1)]
  exact Finset.prod_congr rfl fun i _=>local_selection_mean (hp i) (f i)

theorem selected_subset_probability (P:Finset ℕ) (hp:∀i:P,0 < i.val) (A:Finset P) :
    eventProb (Finset.univ.filter (fun ω:PrimeBits P=>selectedIndices ω=A)) =
      ∏ i:P, if i∈A then (1:ℝ)/i.val else 1-(1:ℝ)/i.val := by
  classical
  have he : (Finset.univ.filter (fun ω:PrimeBits P=>selectedIndices ω=A)) =
      box (fun i:P=>Fin i.val) (fun i=>if i∈A then localYes i.val else localNo i.val) := by
    ext ω
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,box]
    constructor
    · intro he i
      have hh : i∈selectedIndices ω ↔ i∈A := by rw [he]
      simp only [selectedIndices,Finset.mem_filter,Finset.mem_univ,true_and,chosen] at hh
      by_cases hi:i∈A
      · simp [hi,localYes,hh.mpr hi]
      · have hz : ¬(ω i).val = 0 := fun hz => hi (hh.mp hz)
        simp [hi,localNo,localYes,hz]
    · intro hh
      ext i
      specialize hh i
      by_cases hi:i∈A
      · simpa [hi,selectedIndices,chosen,localYes] using hh
      · simpa [hi,selectedIndices,chosen,localNo,localYes] using hh
  rw [he,box_probability]
  exact Finset.prod_congr rfl fun i _=>by
    by_cases hi:i∈A <;> simp [hi,localYes_mass (hp i),localNo_mass (hp i)]

def primeWeight (p:ℕ) (θ:ℝ) : ℝ := (1+2*Real.cos (θ*Real.log p))/3
def ratioChar (P:Finset ℕ) (ω:PrimeBits P) (θ:ℝ) : ℝ :=
  ∏ i:P, if chosen ω i then primeWeight i.val θ else 1
theorem abs_primeWeight_le (p:ℕ) (θ:ℝ) : |primeWeight p θ|≤1 := by
  unfold primeWeight
  exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (θ*Real.log p)],by linarith [Real.cos_le_one (θ*Real.log p)]⟩
theorem abs_ratioChar_le (P:Finset ℕ) (ω:PrimeBits P) (θ:ℝ) : |ratioChar P ω θ|≤1 := by
  unfold ratioChar
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _=>abs_nonneg _) (fun i _=>by
    by_cases hi:chosen ω i <;> simp [hi,abs_primeWeight_le])
end
end Occupancy

