module

public import problems.nathanson_rminimal_bases.lean.TwoSum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section
namespace NathansonRMinimal
open Finset Filter Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 500000

def scaledClass (h a : ℕ) (D : Set ℕ) : Set ℕ :=
  {n | ∃ x∈D,n=h*x+a}

theorem count_mono {D E : Set ℕ} (h : D⊆E) (n : ℕ) :
    excludedCount D n≤excludedCount E n := by
  classical
  unfold excludedCount
  apply card_le_card
  intro x hx
  obtain ⟨hxR,hxD⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxR,h hxD⟩

theorem count_union_le (D E : Set ℕ) (n : ℕ) :
    excludedCount (D∪E) n≤excludedCount D n+excludedCount E n := by
  classical
  unfold excludedCount
  refine le_trans (card_le_card (t:=((range (n+1)).filter (·∈D)) ∪ ((range (n+1)).filter (·∈E))) ?_) (card_union_le _ _)
  intro x hx
  have H : x∈range (n+1) ∧ x∈D∪E := by simpa only [mem_filter] using hx
  simp only [mem_union,mem_filter]
  exact H.2.elim (fun h=>Or.inl ⟨H.1,h⟩) (fun h=>Or.inr ⟨H.1,h⟩)

/-- Dilation and nonnegative translation cannot increase the prefix count
of a sparse set of natural numbers. -/
theorem scaledClass_count_le (h a : ℕ) (hh : 0<h) (D : Set ℕ) (n : ℕ) :
    excludedCount (scaledClass h a D) n≤excludedCount D n := by
  classical
  unfold excludedCount
  let X := (range (n+1)).filter (·∈scaledClass h a D)
  let Y := (range (n+1)).filter (·∈D)
  let g : ℕ→ℕ := fun t=>(t-a)/h
  have hg (t x : ℕ) (he:t=h*x+a) : g t=x := by
    dsimp [g]
    rw [he,Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hh]
  have hmap : ∀ t∈X,g t∈Y := by
    intro t ht
    obtain ⟨htR,⟨x,hxD,hx⟩⟩ := mem_filter.mp ht
    have H := Nat.mul_le_mul_right x (show 1≤h by omega)
    simp only [Nat.one_mul] at H
    have htN : t≤n := by have := mem_range.mp htR; omega
    rw [hg t x hx]
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hxD⟩
  have hinj : Set.InjOn g (↑X : Set ℕ) := by
    intro t ht u hu he
    obtain ⟨htR,⟨x,hxD,hx⟩⟩ := mem_filter.mp ht
    obtain ⟨huR,⟨y,hyD,hy⟩⟩ := mem_filter.mp hu
    rw [hg t x hx,hg u y hy] at he
    rw [hx,hy,he]
  exact card_le_card_of_injOn g hmap hinj

theorem sparse_scaledClass (h a : ℕ) (hh : 0<h) (D : Set ℕ) (hD : SparseSet D) :
    SparseSet (scaledClass h a D) := by
  unfold SparseSet at *
  apply squeeze_zero (fun _=>by positivity) ?_ hD
  intro n
  exact div_le_div_of_nonneg_right (by exact_mod_cast scaledClass_count_le h a hh D n) (by positivity)

/-- Exact prefix count of the multiples of h including zero. -/
theorem multiples_count (h : ℕ) (hh : 0<h) (n : ℕ) :
    excludedCount (scaledClass h 0 Set.univ) n=n/h+1 := by
  classical
  unfold excludedCount
  have he : ((range (n+1)).filter (·∈scaledClass h 0 Set.univ)) =
      (range (n/h+1)).image (fun x=>h*x) := by
    ext t
    constructor
    · intro ht
      obtain ⟨htR,⟨x,_,hx⟩⟩ := mem_filter.mp ht
      rw [Nat.add_zero] at hx
      have htN : t≤n := by have := mem_range.mp htR; omega
      have hxN : x≤n/h := (Nat.le_div_iff_mul_le hh).mpr (by simpa [hx,Nat.mul_comm] using htN)
      exact mem_image.mpr ⟨x,mem_range.mpr (by omega),hx.symm⟩
    · intro ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      have hxN : x≤n/h := by have := mem_range.mp hx; omega
      have H := (Nat.le_div_iff_mul_le hh).mp hxN
      rw [Nat.mul_comm] at H
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),⟨x,Set.mem_univ _,by simp⟩⟩
  rw [he,card_image_of_injective _ (fun x y H=>Nat.eq_of_mul_eq_mul_left hh H),card_range]

theorem multiples_density (h : ℕ) (hh : 0<h) :
    Tendsto (fun n : ℕ=>(excludedCount (scaledClass h 0 Set.univ) n:ℝ)/(n+1:ℝ))
      atTop (𝓝 (1/(h:ℝ))) := by
  simp_rw [multiples_count h hh]
  have hlim : Tendsto (fun n : ℕ=>1/(h:ℝ)+1/((n:ℝ)+1)) atTop (𝓝 (1/(h:ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n
    have H := Nat.mod_add_div n h
    have H' := Nat.mod_lt n hh
    have Hlo : n+1≤h*(n/h+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have HloR : (n:ℝ)+1≤(h:ℝ)*(((n/h:ℕ):ℝ)+1) := by exact_mod_cast Hlo
    apply (div_le_div_iff₀ hhR (by positivity)).mpr
    push_cast
    nlinarith
  · intro n
    have Hhi : h*(n/h+1)≤n+h := by
      rw [Nat.mul_add,Nat.mul_one]
      have H := Nat.div_mul_le_self n h
      rw [Nat.mul_comm (n/h) h] at H
      omega
    have HhiR : (h:ℝ)*(((n/h:ℕ):ℝ)+1)≤n+h := by exact_mod_cast Hhi
    push_cast
    field_simp
    linarith

/-- The two residue classes used in the tagged construction:
sparse residue-one terms plus all but a sparse subset of the multiples. -/
def residueBasis (h : ℕ) (D F : Set ℕ) : Set ℕ :=
  scaledClass h 1 D ∪ scaledClass h 0 Fᶜ

theorem residue_basis_density (h : ℕ) (hh : 0<h) (D F : Set ℕ)
    (hD : SparseSet D) (hF : SparseSet F) :
    Tendsto (fun n : ℕ=>(excludedCount (residueBasis h D F) n:ℝ)/(n+1:ℝ))
      atTop (𝓝 (1/(h:ℝ))) := by
  let M := scaledClass h 0 Set.univ
  let B := scaledClass h 1 D
  let X := scaledClass h 0 F
  let A := residueBasis h D F
  have hsubLo : M⊆A∪X := by
    intro n hn
    obtain ⟨x,_,hx⟩ := hn
    by_cases h : x∈F
    · exact Or.inr ⟨x,h,hx⟩
    · exact Or.inl (Or.inr ⟨x,h,hx⟩)
  have hsubHi : A⊆M∪B := by
    intro n hn
    rcases hn with h | ⟨x,hx,he⟩
    · exact Or.inr h
    · exact Or.inl ⟨x,Set.mem_univ _,he⟩
  have hlo : ∀ n,excludedCount M n≤excludedCount A n+excludedCount X n :=
    fun n=>(count_mono hsubLo n).trans (count_union_le A X n)
  have hhi : ∀ n,excludedCount A n≤excludedCount M n+excludedCount B n :=
    fun n=>(count_mono hsubHi n).trans (count_union_le M B n)
  have hM := multiples_density h hh
  have hX := sparse_scaledClass h 0 hh F hF
  have hB := sparse_scaledClass h 1 hh D hD
  have hloLim : Tendsto (fun n : ℕ=>(excludedCount M n:ℝ)/(n+1:ℝ)-
      (excludedCount X n:ℝ)/(n+1:ℝ)) atTop (𝓝 (1/(h:ℝ))) := by
    simpa [M,X,SparseSet] using hM.sub hX
  have hhiLim : Tendsto (fun n : ℕ=>(excludedCount M n:ℝ)/(n+1:ℝ)+
      (excludedCount B n:ℝ)/(n+1:ℝ)) atTop (𝓝 (1/(h:ℝ))) := by
    simpa [M,B,SparseSet] using hM.add hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hloLim hhiLim
  · intro n
    dsimp only
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have H : (excludedCount M n:ℝ)≤excludedCount A n+excludedCount X n := by exact_mod_cast hlo n
    change (excludedCount M n:ℝ)-excludedCount X n≤excludedCount A n
    linarith
  · intro n
    dsimp only
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hhi n) (by positivity)

/-- The complement of a sparse set has natural density one. -/
theorem dense_complement (F : Set ℕ) (hF : SparseSet F) :
    Tendsto (fun n : ℕ => (excludedCount Fᶜ n:ℝ)/(n+1:ℝ))
      atTop (𝓝 1) := by
  classical
  have he : ∀ n : ℕ,
      (excludedCount Fᶜ n:ℝ)/(n+1:ℝ)=
        1-(excludedCount F n:ℝ)/(n+1:ℝ) := by
    intro n
    have H : excludedCount Fᶜ n+excludedCount F n=n+1 := by
      unfold excludedCount
      simpa [add_comm] using
        (card_filter_add_card_filter_not (s:=range (n+1)) (fun x=>x∈F))
    have HR : (excludedCount Fᶜ n:ℝ)+(excludedCount F n:ℝ)=n+1 := by exact_mod_cast H
    field_simp
    linarith
  simp_rw [he]
  simpa using tendsto_const_nhds.sub hF

#print axioms residue_basis_density
#print axioms dense_complement
end
end NathansonRMinimal

