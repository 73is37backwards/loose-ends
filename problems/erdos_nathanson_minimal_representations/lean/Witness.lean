module
public import problems.erdos_nathanson_minimal_representations.lean.Defs
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace MinimalBasis.Witness
open MinimalBasis

/-- Every representation contains the chosen member. This does not assert that a
representation exists: noncentral tag slots are deliberately dead ends. -/
def Forces (A : Set ℕ) (h n a : ℕ) : Prop :=
  ∀ s, Rep A h n s → a ∈ s

theorem mem_le_sum {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) : x ≤ s.sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  simp

theorem sum_le_card_mul {s : Multiset ℕ} {L : ℕ} (hl : ∀ x ∈ s, x ≤ L) :
    s.sum ≤ s.card * L := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hl x (Multiset.mem_cons_self _ _)
    have hs := ih (fun y hy => hl y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.succ_mul]
    omega

/-- All usable numbers above L belong to the displayed tag family. Terms greater
than n are irrelevant; hence this condition survives every later stage. -/
def Band {ι : Type*} (A : Set ℕ) (L n : ℕ) (b : ι → ℕ) : Prop :=
  ∀ x ∈ A, L < x → x ≤ n → ∃ i, b i = x

theorem band_of_gap {ι : Type*} {A : Set ℕ} {L n U : ℕ} {b : ι → ℕ}
    (hu : n < U) (parts : ∀ x ∈ A, x ≤ L ∨ (∃ i, b i = x) ∨ U ≤ x) :
    Band A L n b := by
  intro x hx hxl hxn
  rcases parts x hx with h|h|h
  · omega
  · exact h
  · omega

/-- Peel a usable tag without assuming that representations are ordered. -/
theorem peel {ι : Type*} {A : Set ℕ} {L h n : ℕ} {b : ι → ℕ}
    (heavy : (h+1)*L < n) (band : Band A L n b)
    {s : Multiset ℕ} (hs : Rep A (h+1) n s) :
    ∃ i t, s = b i ::ₘ t ∧ Rep A h (n-b i) t ∧ b i ≤ n := by
  obtain ⟨hc,hn,hA⟩ := hs
  have large : ∃ x ∈ s, L < x := by
    by_contra! h
    have := sum_le_card_mul h
    rw [hc,hn] at this
    omega
  obtain ⟨x,hx,hxl⟩ := large
  have hxn := mem_le_sum hx
  rw [hn] at hxn
  obtain ⟨i, rfl⟩ := band x (hA x hx) hxl hxn
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hx
  simp only [Multiset.sum_cons,Multiset.card_cons] at hn hc
  exact ⟨i,t,rfl,⟨by omega,by omega,fun y hy => hA y (Multiset.mem_cons_of_mem hy)⟩,hxn⟩

/-- Affine indexing separates the forbidden residuals for earlier tags, while
a later tag is already larger than the total. -/
theorem base_force {A : Set ℕ} {a L B D m : ℕ} (v : Fin m → ℕ)
    (i : Fin m) (heavy : 2*L < B+i.val*D+v i)
    (small : v i < D)
    (band : Band A L (B+i.val*D+v i) (fun j : Fin m => B+j.val*D))
    (holes : ∀ j : Fin m, j < i → v i + (i.val-j.val)*D ∉ A)
    (slot : v i = a ∨ v i ∉ A) :
    Forces A 2 (B+i.val*D+v i) a := by
  intro s hs
  obtain ⟨j,t,rfl,ht,hj⟩ := peel (h:=1) heavy band hs
  obtain ⟨hc,hsum,hmem⟩ := ht
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp hc
  have hx := hmem x (by simp)
  simp only [Multiset.sum_singleton] at hsum
  change B + j.val * D ≤ B + i.val * D + v i at hj
  change x = B + i.val * D + v i - (B + j.val * D) at hsum
  rcases lt_trichotomy j i with hji|rfl|hij
  · have hh := holes j hji
    have hd : (i.val-j.val)*D = i.val*D-j.val*D := Nat.sub_mul ..
    have hm := Nat.mul_le_mul_right D (Nat.le_of_lt (show j.val < i.val from hji))
    have hxe : x = v i + (i.val-j.val)*D := by omega
    exact False.elim (hh (hxe ▸ hx))
  · have hxe : x = v j := by omega
    rcases slot with ha|hn
    · simp [hxe,ha]
    · exact False.elim (hn (hxe ▸ hx))
  · have hi : i.val+1 ≤ j.val := hij
    have hm := Nat.mul_le_mul_right D hi
    rw [Nat.add_mul,one_mul] at hm
    omega

/-- A single marker above hL inductively peels off without altering the witness. -/
theorem marker {A : Set ℕ} {h L H n a : ℕ}
    (heavy : (h+1)*L < H+n)
    (band : Band A L (H+n) (fun _ : Unit => H))
    (old : Forces A h n a) : Forces A (h+1) (H+n) a := by
  intro s hs
  obtain ⟨_,t,rfl,ht,_⟩ := peel heavy band hs
  exact Multiset.mem_cons_of_mem (old t (by simpa using ht))

/-- The last level consists of arbitrary complements T_i=N-w_i. -/
theorem outer {ι : Type*} {A : Set ℕ} {h L N a : ℕ} (T w : ι → ℕ)
    (heavy : (h+1)*L < N) (band : Band A L N T)
    (balance : ∀ i, T i + w i = N)
    (forced : ∀ i, Forces A h (w i) a) : Forces A (h+1) N a := by
  intro s hs
  obtain ⟨i,t,rfl,ht,_⟩ := peel heavy band hs
  have hi := balance i
  have hw : N-T i = w i := by omega
  rw [hw] at ht
  exact Multiset.mem_cons_of_mem (forced i t ht)

/-- Distinct completions in each offset slot give genuinely distinct multisets,
by uniqueness of their strictly largest member. -/
theorem count_slots {A : Set ℕ} {h n k : ℕ} (T : Fin k → ℕ)
    (u : Fin k → Multiset ℕ) (inject : Function.Injective T)
    (small : ∀ i x, x ∈ u i → x < T i)
    (hT : ∀ i, T i ∈ A) (rest : ∀ i, Rep A h (n-T i) (u i))
    (fits : ∀ i, T i ≤ n) : AtLeastReps A (h+1) n k := by
  classical
  let f (i : Fin k) := T i ::ₘ u i
  have le_of_eq : ∀ i j, f i = f j → T i ≤ T j := by
    intro i j he
    have hmem : T i ∈ f j := he ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hmem with eq|lt
    · exact eq.le
    · exact (small j _ lt).le
  have hf : Function.Injective f := fun i j he =>
    inject (le_antisymm (le_of_eq i j he) (le_of_eq j i he.symm))
  refine ⟨Finset.univ.map ⟨f,hf⟩,by simp,?_⟩
  intro s hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨hc,hn,ha⟩ := rest i
  have hi := fits i
  change Rep A (h+1) n (T i ::ₘ u i)
  refine ⟨by simp [hc],by simp [hn]; omega,?_⟩
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl|hx
  · exact hT i
  · exact ha _ hx


theorem complements_injective {ι : Type*} {N : ℕ} {T w : ι → ℕ}
    (balance : ∀ i, T i+w i=N) (inj : Function.Injective w) :
    Function.Injective T := by
  intro i j he
  apply inj
  have h₁ := balance i
  have h₂ := balance j
  omega

end MinimalBasis.Witness
