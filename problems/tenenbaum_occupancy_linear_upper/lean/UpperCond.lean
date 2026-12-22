module

public import problems.tenenbaum_occupancy_linear_upper.lean.UpperLR

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators Classical
noncomputable section

/-- Finite independent mask fibres allow expectation to be tested against
any nonnegative function of the past. -/
theorem expect_independent_test {Ω α β:Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f:Ω→α) (g:Ω→β) (w H:α→ℝ) (D:α→β→ℝ)
    (hind:∀ a b,eventProb ((univ.filter fun ω=>f ω=a)∩(univ.filter fun ω=>g ω=b))=
      eventProb (univ.filter fun ω=>f ω=a)*eventProb (univ.filter fun ω=>g ω=b))
    (hw:∀ a,0≤w a)
    (hD:∀ a,0<eventProb (univ.filter fun ω=>f ω=a)→expect (fun ω=>D a (g ω))≤H a) :
    expect (fun ω=>w (f ω)*D (f ω) (g ω))≤expect (fun ω=>w (f ω)*H (f ω)) := by
  rw [mask_expect_sum (fun ω=>(f ω,g ω)) (fun p=>w p.1*D p.1 p.2),Fintype.sum_prod_type,
    mask_expect_sum f (fun a=>w a*H a)]
  apply sum_le_sum
  intro a _
  let p:=eventProb (univ.filter fun ω=>f ω=a)
  have he (b:β) : (univ.filter fun ω=>(f ω,g ω)=(a,b))=
      (univ.filter fun ω=>f ω=a)∩(univ.filter fun ω=>g ω=b) := by ext ω; simp
  simp only [he,hind]
  change (∑ b:β,w a*D a b*(p*eventProb (univ.filter fun ω=>g ω=b)))≤w a*H a*p
  have he' : (∑ b:β,w a*D a b*(p*eventProb (univ.filter fun ω=>g ω=b))) =
      w a*p*(∑ b:β,D a b*eventProb (univ.filter fun ω=>g ω=b)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  rw [he',←mask_expect_sum g (D a)]
  by_cases hp : 0<p
  · have H' := mul_le_mul_of_nonneg_left (hD a hp) (mul_nonneg (hw a) hp.le)
    exact H'.trans_eq (by ring)
  · have hz:p=0:=le_antisymm (le_of_not_gt hp) (eventProb_nonneg _)
    simp [hz]

theorem prefixPrime_eq_of_coords {P:Finset ℕ} (S:Finset P) {x y:PrimeBits P}
    (h:∀ i∈S,x i=y i) : prefixPrime S x=prefixPrime S y := by
  ext i
  by_cases hi:i∈S
  · simp [prefixPrime,chosen,h i hi,hi]
  · simp [prefixPrime,hi]

theorem prefixTilt_eq_of_coords {P:Finset ℕ} (S:Finset P) {x y:TiltBits P}
    (h:∀ i∈S,x i=y i) : prefixTilt S x=prefixTilt S y := by
  ext i
  by_cases hi:i∈S
  · simp [prefixTilt,tiltChosen,h i hi,hi]
  · simp [prefixTilt,hi]

theorem prime_prefix_independent (P:Finset ℕ) (hp:∀i:P,0 < i.val) (S T:Finset P) (hST:Disjoint S T)
    (A B:Finset P) :
    eventProb ((univ.filter fun ω:PrimeBits P=>prefixPrime S ω=A)∩
      (univ.filter fun ω:PrimeBits P=>prefixPrime T ω=B)) =
      eventProb (univ.filter fun ω:PrimeBits P=>prefixPrime S ω=A)*
      eventProb (univ.filter fun ω:PrimeBits P=>prefixPrime T ω=B) := by
  let : ∀ i:P, Nonempty (Fin i.val) := fun i=>⟨⟨0,hp i⟩⟩
  apply cylinder_independent (fun i:P=>Fin i.val) S
  · intro x y h
    simp [prefixPrime_eq_of_coords S h]
  · intro x y h
    have H:∀i∈T,x i=y i := fun i hi=>h i (fun hs=>disjoint_left.mp hST hs hi)
    simp [prefixPrime_eq_of_coords T H]

theorem tilt_prefix_independent (P:Finset ℕ) (S T:Finset P) (hST:Disjoint S T)
    (A B:Finset P) :
    eventProb ((univ.filter fun ω:TiltBits P=>prefixTilt S ω=A)∩
      (univ.filter fun ω:TiltBits P=>prefixTilt T ω=B)) =
      eventProb (univ.filter fun ω:TiltBits P=>prefixTilt S ω=A)*
      eventProb (univ.filter fun ω:TiltBits P=>prefixTilt T ω=B) := by
  apply tilt_cylinder_independent P S
  · intro x y h
    simp [prefixTilt_eq_of_coords S h]
  · intro x y h
    have H:∀i∈T,x i=y i := fun i hi=>h i (fun hs=>disjoint_left.mp hST hs hi)
    simp [prefixTilt_eq_of_coords T H]

theorem positive_prime_mask_subset {P:Finset ℕ} {S A:Finset P}
    (h:0<eventProb (univ.filter (fun ω:PrimeBits P=>prefixPrime S ω=A))) :
    A⊆S := by
  by_contra hn
  have he : (univ.filter fun ω:PrimeBits P=>prefixPrime S ω=A)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hw
    apply hn
    rw [←(mem_filter.mp hw).2]
    exact filter_subset _ _
  rw [he] at h
  simp [eventProb] at h

theorem positive_tilt_mask_subset {P:Finset ℕ} {S A:Finset P}
    (h:0<eventProb (univ.filter (fun ω:TiltBits P=>prefixTilt S ω=A))) :
    A⊆S := by
  by_contra hn
  have he : (univ.filter fun ω:TiltBits P=>prefixTilt S ω=A)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hw
    apply hn
    rw [←(mem_filter.mp hw).2]
    exact filter_subset _ _
  rw [he] at h
  simp [eventProb] at h

theorem prime_prefix_test (P:Finset ℕ) (hp:∀i:P,0 < i.val) (S T:Finset P) (hST:Disjoint S T)
    (w H:Finset P→ℝ) (D:Finset P→Finset P→ℝ)
    (hw:∀ A,0≤w A)
    (hD:∀ A⊆S,expect (fun ω:PrimeBits P=>D A (prefixPrime T ω))≤H A) :
    expect (fun ω:PrimeBits P=>w (prefixPrime S ω)*D (prefixPrime S ω) (prefixPrime T ω))≤
      expect (fun ω:PrimeBits P=>w (prefixPrime S ω)*H (prefixPrime S ω)) :=
  expect_independent_test (prefixPrime S) (prefixPrime T) w H D
    (prime_prefix_independent P hp S T hST) hw (fun A h=>hD A (positive_prime_mask_subset h))

theorem tilt_prefix_test (P:Finset ℕ) (S T:Finset P) (hST:Disjoint S T)
    (w H:Finset P→ℝ) (D:Finset P→Finset P→ℝ)
    (hw:∀ A,0≤w A)
    (hD:∀ A⊆S,expect (fun ω:TiltBits P=>D A (prefixTilt T ω))≤H A) :
    expect (fun ω:TiltBits P=>w (prefixTilt S ω)*D (prefixTilt S ω) (prefixTilt T ω))≤
      expect (fun ω:TiltBits P=>w (prefixTilt S ω)*H (prefixTilt S ω)) :=
  expect_independent_test (prefixTilt S) (prefixTilt T) w H D
    (tilt_prefix_independent P S T hST) hw (fun A h=>hD A (positive_tilt_mask_subset h))

theorem prefixPrime_union {P:Finset ℕ} (S T:Finset P) (hST:S⊆T) (ω:PrimeBits P) :
    prefixPrime S ω∪prefixPrime (T\S) ω=prefixPrime T ω := by
  ext i
  simp only [prefixPrime,mem_filter,mem_union,mem_sdiff]
  constructor
  · rintro (⟨hs,h⟩|⟨⟨ht,_⟩,h⟩)
    · exact ⟨hST hs,h⟩
    · exact ⟨ht,h⟩
  · rintro ⟨ht,h⟩
    by_cases hs:i∈S
    · exact Or.inl ⟨hs,h⟩
    · exact Or.inr ⟨⟨ht,hs⟩,h⟩

theorem prefixTilt_union {P:Finset ℕ} (S T:Finset P) (hST:S⊆T) (ω:TiltBits P) :
    prefixTilt S ω∪prefixTilt (T\S) ω=prefixTilt T ω := by
  ext i
  simp only [prefixTilt,mem_filter,mem_union,mem_sdiff]
  constructor
  · rintro (⟨hs,h⟩|⟨⟨ht,_⟩,h⟩)
    · exact ⟨hST hs,h⟩
    · exact ⟨ht,h⟩
  · rintro ⟨ht,h⟩
    by_cases hs:i∈S
    · exact Or.inl ⟨hs,h⟩
    · exact Or.inr ⟨⟨ht,hs⟩,h⟩

#print axioms expect_independent_test
#print axioms prime_prefix_test
#print axioms tilt_prefix_test
end
end Occupancy

