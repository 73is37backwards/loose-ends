module

public import problems.augmented_happy_functions.lean.CycleTargets

@[expose] public section

namespace Happy
open Function Finset

theorem word_shift_step (f : ℕ→ℕ) (n : ℕ) :
    Word f (fun x=>f (x+n)) := Word.comp Word.step (Word.shift n)

theorem word_two_steps (f : ℕ→ℕ) (n m : ℕ) :
    Word f (fun x=>f (f (x+n)+m)) :=
  @Word.comp f (fun x=>f (x+m)) (fun x=>f (x+n)) (word_shift_step f m) (word_shift_step f n)

theorem word_two_steps_shift (f : ℕ→ℕ) (n m k : ℕ) :
    Word f (fun x=>f (f (x+n)+m)+k) :=
  Word.comp (Word.shift k) (word_two_steps f n m)

/-- The main reductions needed from digit arithmetic. -/
def GapReduce (f : ℕ→ℕ) : Prop :=
  ∀ x y, x<y → ∃ n m a : ℕ, f (f (y+n)+m)=a ∧ f (f (x+n)+m)=a+(y-x)%2

def AdjacentToPair (f : ℕ→ℕ) (M : ℕ) : Prop :=
  ∀ a p q : ℕ, M≤p → p<q → p%2≠q%2 →
    ∃ w, Word f w ∧ ((w a=p ∧ w (a+1)=q) ∨ (w a=q ∧ w (a+1)=p))

theorem same_parity_merge {f : ℕ→ℕ} (h : GapReduce f) :
    ∀ x y, x%2=y%2 → ∃ w, Word f w ∧ w x=w y := by
  intro x y he
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · obtain ⟨n,m,a,hy,hx⟩:=h x y hxy
    refine ⟨_,word_two_steps f n m,?_⟩
    rw [hx,hy]
    omega
  · exact ⟨id,Word.id,rfl⟩
  · obtain ⟨n,m,a,hx,hy⟩:=h y x hyx
    refine ⟨_,word_two_steps f n m,?_⟩
    rw [hx,hy]
    omega

theorem opposite_parity_normalize {f : ℕ→ℕ} (h : GapReduce f) :
    ∀ x y, x%2≠y%2 → ∃ w a, Word f w ∧ ((w x=a ∧ w y=a+1) ∨ (w x=a+1 ∧ w y=a)) := by
  intro x y he
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · obtain ⟨n,m,a,hy,hx⟩:=h x y hxy
    refine ⟨_,a,word_two_steps f n m,Or.inr ⟨?_,?_⟩⟩
    · rw [hx]
      omega
    · exact hy
  · exact (he rfl).elim
  · obtain ⟨n,m,a,hx,hy⟩:=h y x hyx
    refine ⟨_,a,word_two_steps f n m,Or.inl ⟨?_,?_⟩⟩
    · exact hx
    · rw [hy]
      omega

theorem finite_attracted_of_reductions {b c u M : ℕ} (hb : 1<b)
    (hbo : b%2=1) (hco : c%2=1) (hu : 0<u) (hper : Periodic (S b c) u)
    (hg : GapReduce (S b c)) (ha : AdjacentToPair (S b c) M) (T : Finset ℕ) :
    ∃ n k : ℕ, ∀ t∈T, Attracted (S b c) u ((S b c)^[k] (t+n)) := by
  obtain ⟨p,q,hp,hpq,hpar,hpa,hqa⟩:=large_attracted_pair hb hbo hco hu hper M
  show Good (S b c) {x | Attracted (S b c) u x} T
  refine finite_good (digit_shift_lift hb) (same_parity_merge hg) ?_ T
  intro x y hxy
  obtain ⟨w,a,hw,hwa⟩:=opposite_parity_normalize hg x y hxy
  obtain ⟨v,hv,hva⟩:=ha a p q hp hpq hpar
  refine ⟨v∘w,Word.comp hv hw,?_⟩
  rcases hwa with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rcases hva with ⟨hv0,hv1⟩|⟨hv0,hv1⟩ <;>
    simp only [Function.comp_apply,hx,hy,hv0,hv1,Set.mem_ofPred_eq] <;> exact ⟨by assumption,by assumption⟩

theorem arbitrarily_long_of_reductions {b c u M : ℕ} (hb : 1<b)
    (hbo : b%2=1) (hco : c%2=1) (hu : 0<u) (hper : Periodic (S b c) u)
    (hg : GapReduce (S b c)) (ha : AdjacentToPair (S b c) M)
    (N : ℕ) : ∃ n : ℕ, 0<n ∧ ∀ t<N, Attracted (S b c) u (n+t) := by
  obtain ⟨n,k,h⟩:=finite_attracted_of_reductions hb hbo hco hu hper hg ha (Icc 1 N)
  refine ⟨n+1,by omega,?_⟩
  intro t ht
  have hh := h (t+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
  obtain ⟨j,hj⟩:=hh
  refine ⟨j+k,?_⟩
  rw [Function.iterate_add_apply]
  convert hj using 3; omega

theorem finite_uniform_bound {α : Type*} (T : Finset α) (P : α→ℕ→Prop)
    (h : ∀ t∈T, ∃ j, P t j) : ∃ J, ∀ t∈T, ∃ j≤J, P t j := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a T ha ih =>
    obtain ⟨j,hj⟩ := h a (mem_insert_self _ _)
    obtain ⟨J,hJ⟩ := ih (fun t ht=>h t (mem_insert_of_mem ht))
    refine ⟨max j J,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨j,le_max_left _ _,hj⟩
    · obtain ⟨k,hk,hpk⟩ := hJ t ht
      exact ⟨k,le_trans hk (le_max_right _ _),hpk⟩

/-- Finite-set formulation with a common iteration count taking each point
into the orbit (cycle) of u. -/
theorem finite_cycle_of_reductions {b c u M : ℕ} (hb : 1<b)
    (hbo : b%2=1) (hco : c%2=1) (hu : 0<u) (hper : Periodic (S b c) u)
    (hg : GapReduce (S b c)) (ha : AdjacentToPair (S b c) M) (T : Finset ℕ) :
    ∃ n k : ℕ, ∀ t∈T, ∃ j : ℕ, (S b c)^[j] u = (S b c)^[k] (t+n) := by
  obtain ⟨n,k,h⟩:=finite_attracted_of_reductions hb hbo hco hu hper hg ha T
  obtain ⟨J,hJ⟩:=finite_uniform_bound T (fun t j => (S b c)^[j] ((S b c)^[k] (t+n))=u) h
  refine ⟨n,J+k,?_⟩
  intro t ht
  obtain ⟨j,hj,hje⟩ := hJ t ht
  refine ⟨J-j,?_⟩
  rw [Function.iterate_add_apply, ←Nat.sub_add_cancel hj, Function.iterate_add_apply,hje]
  congr 2; omega

end Happy
