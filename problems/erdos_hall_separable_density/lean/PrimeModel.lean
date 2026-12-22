module

public import problems.erdos_hall_separable_density.lean.CRT
public import problems.erdos_hall_separable_density.lean.Blocks
public import problems.erdos_hall_separable_density.lean.PrimeEstimates

@[expose] public section
namespace ErdosHall
open Finset
open scoped BigOperators
noncomputable section
abbrev PrimeModel (P : Finset ℕ) (cap : ℕ) := ∀ i : ↑P, Fin (i.val^(cap+1))
def valAt {P : Finset ℕ} {cap : ℕ} (ω : PrimeModel P cap) (i : ↑P) :=
  truncVal i.val cap (ω i)
def coordEvent {P : Finset ℕ} {cap : ℕ} (i : ↑P)
    (E : Finset (Fin (i.val^(cap+1)))) : Finset (PrimeModel P cap) :=
  univ.filter (fun ω => ω i ∈ E)
abbrev Small (P : Finset ℕ) (Y : ℕ) := {i : ↑P // i.val ≤ Y}

theorem coordEvent_mass {P : Finset ℕ} {cap : ℕ}
    (hP : ∀ i : ↑P, i.val.Prime) (i : ↑P)
    (E : Finset (Fin (i.val^(cap+1)))) :
    eventProb (coordEvent i E) = eventProb E := by
  classical
  let C : ∀ j : ↑P, Finset (Fin (j.val^(cap+1))) :=
    Function.update (fun _ => univ) i E
  let : ∀ j : ↑P, Nonempty (Fin (j.val^(cap+1))) :=
    fun j => ⟨⟨0,pow_pos (hP j).pos _⟩⟩
  have H : coordEvent i E = box (fun j : ↑P => Fin (j.val^(cap+1))) C := by
    ext ω
    simp only [coordEvent, box, mem_filter,mem_univ,true_and]
    constructor
    · intro h j
      by_cases hj : j=i
      · subst j; simpa [C] using h
      · simp [C,Function.update_of_ne hj]
    · intro h
      simpa [C] using h i
  rw [H,box_probability]
  rw [Finset.prod_eq_single i]
  · simp [C,eventProb]
  · intro j hj hji
    simp [C,Function.update_of_ne hji,eventProb,(hP j).ne_zero]
  · simp

theorem coordEvent_independent {P : Finset ℕ} {cap : ℕ}
    (hP : ∀ i : ↑P, i.val.Prime) (i j : ↑P) (hij : i≠j)
    (E : Finset (Fin (i.val^(cap+1)))) (F : Finset (Fin (j.val^(cap+1)))) :
    eventProb (coordEvent i E ∩ coordEvent j F) =
      eventProb (coordEvent i E) * eventProb (coordEvent j F) := by
  classical
  let : ∀ k : ↑P, Nonempty (Fin (k.val^(cap+1))) :=
    fun k => ⟨⟨0,pow_pos (hP k).pos _⟩⟩
  apply cylinder_independent (fun k : ↑P => Fin (k.val^(cap+1))) {i}
  · intro x y h
    simp only [coordEvent,mem_filter,mem_univ,true_and]
    rw [h i (by simp)]
  · intro x y h
    simp only [coordEvent,mem_filter,mem_univ,true_and]
    rw [h j (by simpa using hij.symm)]

def tailAt {P : Finset ℕ} {cap : ℕ} (i : ↑P) (k : ℕ) :=
  coordEvent (cap:=cap) i (tailEvent i.val cap k)
def oneAt {P : Finset ℕ} {cap : ℕ} (i : ↑P) :=
  coordEvent (cap:=cap) i (exactEvent i.val cap 1)

theorem tailAt_mem {P : Finset ℕ} {cap : ℕ} (i : ↑P)
    (hi : i.val.Prime) (k : ℕ) (hk:k≤cap+1) (ω : PrimeModel P cap) :
    ω ∈ tailAt i k ↔ k≤valAt ω i := by
  simp only [tailAt,coordEvent,mem_filter,mem_univ,true_and,valAt]
  exact (truncVal_tailEvent i.val cap k hi hk (ω i)).symm

theorem oneAt_mem {P : Finset ℕ} {cap : ℕ} (i : ↑P)
    (hi : i.val.Prime) (hc:1≤cap) (ω : PrimeModel P cap) :
    ω ∈ oneAt i ↔ valAt ω i=1 := by
  simp only [oneAt,coordEvent,mem_filter,mem_univ,true_and,valAt]
  exact (truncVal_exactEvent i.val cap 1 hi hc (ω i)).symm

theorem tailAt_mass {P : Finset ℕ} {cap : ℕ} (hP : ∀ i : ↑P, i.val.Prime)
    (i : ↑P) (k : ℕ) (hk:k≤cap+1) :
    eventProb (tailAt (cap:=cap) i k) = 1/(i.val:ℝ)^k := by
  rw [tailAt,coordEvent_mass hP]
  exact tailEvent_mass i.val cap k (hP i).pos hk

theorem oneAt_mass {P : Finset ℕ} {cap : ℕ} (hP : ∀ i : ↑P, i.val.Prime)
    (i : ↑P) (hc:1≤cap) :
    eventProb (oneAt (cap:=cap) i) = (1-1/(i.val:ℝ))/(i.val:ℝ) := by
  rw [oneAt,coordEvent_mass hP]
  simpa [eventProb] using exactEvent_mass i.val cap 1 (hP i).pos hc

theorem valAt_le {P : Finset ℕ} {cap : ℕ} (i : ↑P) (hi:i.val.Prime)
    (ω : PrimeModel P cap) : valAt ω i≤cap+1 := by
  unfold valAt truncVal
  split
  · omega
  · rename_i h
    by_contra hb
    have H := (hi.pow_dvd_iff_le_factorization h).mpr (show cap+1≤(ω i).val.factorization i.val by omega)
    exact h (Nat.eq_zero_of_dvd_of_lt H (ω i).isLt)

def badPast (P : Finset ℕ) (cap Y C : ℕ) : Finset (PrimeModel P cap) :=
  univ.filter (fun ω => Y^C < ∏ i : Small P Y, i.val.val ^ valAt ω i.val ∨
    ¬∃ i j : Small P Y, i≠j ∧ valAt ω i.val=1 ∧ valAt ω j.val=1)

theorem badPast_depends {P : Finset ℕ} {cap Y C : ℕ}
    (x y : PrimeModel P cap) (h : ∀ i : ↑P, i.val≤Y → x i=y i) :
    x ∈ badPast P cap Y C ↔ y ∈ badPast P cap Y C := by
  have hval (i : Small P Y) : valAt x i.val=valAt y i.val := by rw [valAt,valAt,h i.val i.property]
  simp only [badPast,mem_filter,mem_univ,true_and,hval]

theorem sum_small_eq {P : Finset ℕ} {Y : ℕ}
    (hP : ∀ i : ↑P, i.val.Prime) (hcover : primesUpTo Y ⊆ P) (f : ℕ → ℝ) :
    (∑ i : Small P Y, f i.val.val) = ∑ p ∈ primesUpTo Y, f p := by
  classical
  let e : Small P Y ≃ ↑(primesUpTo Y) :=
    { toFun := fun i => ⟨i.val.val, mem_filter.mpr ⟨Finset.mem_range.mpr (by have h:=i.property;omega),hP i.val⟩⟩
      invFun := fun i => ⟨⟨i.val,hcover i.property⟩,by change i.val≤Y;have h:=Finset.mem_range.mp (mem_filter.mp i.property).1;omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [←Finset.sum_attach (s:=primesUpTo Y)]
  exact Fintype.sum_equiv e _ _ (by intro i;rfl)

#print axioms coordEvent_mass
#print axioms coordEvent_independent
#print axioms sum_small_eq
end
end ErdosHall

