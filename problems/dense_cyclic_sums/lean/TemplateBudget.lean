module
public import problems.dense_cyclic_sums.lean.TemplateFamily
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {P G C ι : Type*} [DecidableEq P] [DecidableEq G] [DecidableEq C]

/-- Total number of tagged vertices of an actual piece. -/
def templateVertexCount (A : AbsPiece G C) : ℕ := A.x.card+A.y.card+A.z.card

lemma templateVertexCount_cup (A B : AbsPiece G C) :
    templateVertexCount (A.cup B) ≤ templateVertexCount A+templateVertexCount B := by
  have hx := card_union_le A.x B.x
  have hy := card_union_le A.y B.y
  have hz := card_union_le A.z B.z
  simp only [templateVertexCount,AbsPiece.cup]
  omega

omit [DecidableEq P] in
lemma templateVertexCount_union (s : Finset P) (A : P → AbsPiece G C) :
    templateVertexCount (pieceUnion s A) ≤ ∑ i∈s, templateVertexCount (A i) := by
  unfold templateVertexCount pieceUnion
  simp only [sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add card_biUnion_le card_biUnion_le) card_biUnion_le

omit [DecidableEq P] in
lemma templateVertexCount_union_bound (s : Finset P) (A : P → AbsPiece G C) (k : ℕ)
    (h : ∀ i∈s, templateVertexCount (A i)≤k) :
    templateVertexCount (pieceUnion s A) ≤ s.card*k := by
  calc
    _ ≤ ∑ i∈s, templateVertexCount (A i) := templateVertexCount_union s A
    _ ≤ ∑ _i∈s, k := sum_le_sum h
    _ = _ := by simp

omit [DecidableEq G] [DecidableEq C] in
lemma template_pair_ids_card (s : Finset ι) (A B D : ι → Finset P) (m : ℕ)
    (hA : ∀ i∈s, (A i).card≤7*m) (hB : ∀ i∈s, (B i).card≤7*m) (hD : ∀ i∈s, (D i).card≤7*m) :
    (s.biUnion A ∪ s.biUnion B ∪ s.biUnion D).card≤21*s.card*m := by
  have h (T : ι→Finset P) (ht : ∀ i∈s,(T i).card≤7*m) : (s.biUnion T).card≤s.card*(7*m) := by
    exact card_biUnion_le.trans ((sum_le_sum ht).trans (by simp))
  have h1 := card_union_le (s.biUnion A) (s.biUnion B)
  have h2 := card_union_le (s.biUnion A ∪ s.biUnion B) (s.biUnion D)
  have ha := h A hA
  have hb := h B hB
  have hd := h D hD
  nlinarith

omit [DecidableEq P] in
/-- Size of all template endpoints plus all prebuilt edge absorbers. This
also bounds the occupied vertices at every earlier greedy step. -/
theorem template_absorber_size (Q : Finset P) (E : Finset (Edge P P))
    (pair : P→AbsPiece G C) (R : Edge P P→AbsPiece G C) (ell m N : ℕ)
    (hQ : Q.card≤21*ell*m) (hE : E.card≤ell*(7*m*256^2))
    (hpair : ∀ p∈Q, templateVertexCount (pair p)≤2)
    (hR : ∀ e∈E, templateVertexCount (R e)≤10*N) :
    templateVertexCount ((pieceUnion E R).cup (pieceUnion Q pair))≤42*ell*m+70*N*ell*m*256^2 := by
  have h₁ := templateVertexCount_cup (pieceUnion E R) (pieceUnion Q pair)
  have h₂ := templateVertexCount_union_bound E R (10*N) hR
  have h₃ := templateVertexCount_union_bound Q pair 2 hpair
  have he := Nat.mul_le_mul_right (10*N) hE
  have hq := Nat.mul_le_mul_right 2 hQ
  nlinarith

/-- Constants multiplying m in the source §7.3 reserve budget. -/
def templateCoeff (ell N : ℕ) : ℝ := (42:ℝ)*ell+70*N*ell*256^2

lemma templateCoeff_nonneg (ell N : ℕ) : 0≤templateCoeff ell N := by
  unfold templateCoeff
  positivity

/-- Choose beta uniformly. The first bound pays the retained-family Markov
union bound, the second pays greedy pair extension, and the third pays all
prebuilt template absorbers. -/
theorem template_choose_beta (ε κ : ℝ) (hε : 0<ε) (hκ : 0<κ) (ell N : ℕ) :
    ∃ β : ℝ, 0<β ∧ β≤1/100 ∧ 6*(ell:ℝ)*β≤1/2 ∧
      168*(ell:ℝ)*β<ε ∧ 2*β*templateCoeff ell N≤κ := by
  let β := min (1/(100*((ell:ℝ)+1)))
    (min (ε/(400*((ell:ℝ)+1))) (κ/(4*(templateCoeff ell N+1))))
  have he : 0<(ell:ℝ)+1 := by positivity
  have hc : 0<templateCoeff ell N+1 := by linarith [templateCoeff_nonneg ell N]
  have h₁ : β≤1/(100*((ell:ℝ)+1)) := min_le_left _ _
  have h₂ : β≤ε/(400*((ell:ℝ)+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : β≤κ/(4*(templateCoeff ell N+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hβ : 0<β := by dsimp [β]; positivity
  rw [le_div_iff₀ (by positivity)] at h₁ h₂ h₃
  have hle : 0≤(ell:ℝ)*β := mul_nonneg (Nat.cast_nonneg _) hβ.le
  have hlc : 0≤β*templateCoeff ell N := mul_nonneg hβ.le (templateCoeff_nonneg ell N)
  refine ⟨β,hβ,?_,?_,?_,?_⟩ <;> nlinarith

/-- The ceiling of beta*n lies between beta*n and twice beta*n when n is
large enough. -/
lemma template_choose_m (β : ℝ) (n : ℕ) (h : 1≤β*(n:ℝ)) :
    ∃ m : ℕ, β*(n:ℝ)≤m ∧ (m:ℝ)≤2*β*(n:ℝ) := by
  let m := ⌈β*(n:ℝ)⌉₊
  have h₁ : β*(n:ℝ)≤m := Nat.le_ceil _
  have h₂ : (m:ℝ)<β*(n:ℝ)+1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨m,h₁,by linarith⟩

/-- The same ceiling may also be required to exceed a fixed published
template threshold, without making that threshold depend on the group. -/
lemma template_choose_m_large (β : ℝ) (n m₀ : ℕ) (h : 1≤β*(n:ℝ))
    (hm₀ : (m₀:ℝ)≤β*(n:ℝ)) :
    ∃ m : ℕ, m₀≤m ∧ β*(n:ℝ)≤m ∧ (m:ℝ)≤2*β*(n:ℝ) := by
  obtain ⟨m,hm,hm'⟩ := template_choose_m β n h
  exact ⟨m,(Nat.cast_le (α:=ℝ)).mp (hm₀.trans hm),hm,hm'⟩

/-- Translate the budget to the actual n-scaled quantities. -/
lemma template_budget_of_m {β ε κ : ℝ} {ell N m n : ℕ}
    (_hβ : 0<β) (hm : (m:ℝ)≤2*β*(n:ℝ))
    (hε : 168*(ell:ℝ)*β<ε) (hκ : 2*β*templateCoeff ell N≤κ) (hn : 0<n) :
    (84*ell*m:ℕ)<ε*(n:ℝ) ∧
    ((42*ell*m+70*N*ell*m*256^2:ℕ):ℝ)≤κ*(n:ℝ) := by
  have hl := mul_le_mul_of_nonneg_left hm (show (0:ℝ)≤84*ell by positivity)
  have he := mul_lt_mul_of_pos_right hε (show (0:ℝ)<n by exact_mod_cast hn)
  have hc := mul_le_mul_of_nonneg_left hm (templateCoeff_nonneg ell N)
  have hk := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg n)
  constructor
  · push_cast
    nlinarith
  · unfold templateCoeff at hc hk
    push_cast
    nlinarith

/-- Choose xi so that all retained local absorber selections consume fewer
vertices than the surviving disjoint enlarged choices. The exponent is
exactly the one coming from the source retention argument. -/
lemma template_choose_xi (β : ℝ) (hβ : 0<β) (N : ℕ) :
    ∃ ξ : ℝ, 0<ξ ∧ ξ≤β ∧ 14*(N:ℝ)*ξ<β^(2*N+1)/2 := by
  let ξ := min (β/2) (β^(2*N+1)/(100*((N:ℝ)+1)))
  have hx : 0<ξ := by dsimp [ξ]; positivity
  have h₁ : ξ≤β/2 := min_le_left _ _
  have h₂ : ξ≤β^(2*N+1)/(100*((N:ℝ)+1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h₂
  have hp : 0<β^(2*N+1) := pow_pos hβ _
  have hn : 0≤(N:ℝ)*ξ := mul_nonneg (Nat.cast_nonneg _) hx.le
  refine ⟨ξ,hx,by linarith,?_⟩
  nlinarith

/-- The two-phase formal absorber uses 5t local pieces of enlarged size
at most 2N, and must avoid at most 3t external vertices. -/
lemma template_retained_budget {β ξ : ℝ} {N t n : ℕ}
    (hN : 1≤N) (ht : (t:ℝ)≤ξ*(n:ℝ)) (hn : 0<n)
    (hξ : 14*(N:ℝ)*ξ<β^(2*N+1)/2) :
    ((3*t+5*t*(2*N):ℕ):ℝ)<(β^(2*N+1)/2)*(n:ℝ) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hN' : (1:ℝ)≤N := by exact_mod_cast hN
  have hbudget := mul_lt_mul_of_pos_right hξ hn'
  have hprod := mul_le_mul_of_nonneg_left ht (show (0:ℝ)≤14*N by positivity)
  have hm := mul_le_mul_of_nonneg_right (show (3:ℝ)+10*N≤14*N by linarith) (Nat.cast_nonneg t)
  push_cast
  nlinarith

end DenseCyclicSums
