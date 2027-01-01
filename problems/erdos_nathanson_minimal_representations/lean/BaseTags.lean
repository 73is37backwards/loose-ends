module
public import problems.erdos_nathanson_minimal_representations.lean.TagData
public import problems.erdos_nathanson_minimal_representations.lean.Witness
@[expose] public section
namespace MinimalBasis.Tags
open Witness

def tag {m : ℕ} (B D : ℕ) (i : Fin m) : ℕ := B + i.val*D
noncomputable def tagged (A : Finset ℕ) (B D m : ℕ) : Finset ℕ :=
  A ∪ (Finset.univ.image (tag (m:=m) B D))

noncomputable def w (a c R k B D : ℕ) (i : Fin (count R k)) : ℕ :=
  tag B D i + v a c R k i

noncomputable def data (a c R k B D : ℕ) (i : Fin (count R k)) : Multiset ℕ :=
  tag B D i ::ₘ {smallTerm a c R k i}

theorem tagged_subset (A : Finset ℕ) (B D m : ℕ) : A ⊆ tagged A B D m :=
  Finset.subset_union_left

theorem mem_tagged_tag (A : Finset ℕ) (B D : ℕ) {m : ℕ} (i : Fin m) :
    tag B D i ∈ tagged A B D m :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem tagged_agrees {A : Finset ℕ} {L B D m : ℕ} (sep : L < B) :
    ∀ x ≤ L, x ∈ tagged A B D m → x ∈ A := by
  intro x hx h
  rcases Finset.mem_union.mp h with hh|hh
  · exact hh
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    dsimp [tag] at hx
    omega

theorem tagged_bounded {A : Finset ℕ} {Q B D m : ℕ}
    (low : ∀ x ∈ A, x ≤ Q) (hh : ∀ i : Fin m, tag B D i ≤ Q) :
    ∀ x ∈ tagged A B D m, x ≤ Q := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact low x hx
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hh i

theorem tagged_forced {A : Finset ℕ} {L B D a c R k : ℕ}
    (low : ∀ x ∈ A, x ≤ L) (sep : 2*L < B)
    (boundH : ∀ x ∈ holes a c R k D, x ≤ L)
    (disj : ∀ x ∈ holes a c R k D, x ∉ A)
    (ha : a ≤ c) (hD : c+R < D) (i : Fin (count R k)) :
    Forces (↑(tagged A B D (count R k))) 2 (w a c R k B D i) a := by
  have gap : ∀ x ∈ holes a c R k D, x ∉ tagged A B D (count R k) := by
    intro x h hx
    exact disj x h (tagged_agrees (by omega : L < B) x (boundH x h) hx)
  apply base_force (L:=L) (v a c R k) i
  · omega
  · exact (v_le i ha).trans_lt hD
  · intro x hx hL _
    rcases Finset.mem_union.mp hx with hx|hx
    · have := low x hx
      omega
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j,rfl⟩
  · exact fun j hji => gap _ (earlier i j hji)
  · exact (slot i).imp_right (gap _)

theorem data_spec {A : Finset ℕ} {a c R k B D : ℕ}
    (ha : a ∈ A) (hc : c ∈ A) (hR : R ≤ c) (i : Fin (count R k)) :
    (data a c R k B D i).card = 2 ∧
    (data a c R k B D i).sum+R = w a c R k B D i + row i ∧
    ∀ x ∈ data a c R k B D i, x ∈ tagged A B D (count R k) := by
  have h := v_eq i (a:=a) (c:=c) hR
  refine ⟨by simp [data], ?_,?_⟩
  · simp [data,w]
    omega
  · intro x hx
    simp only [data,Multiset.mem_cons,Multiset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_tagged_tag ..
    · apply tagged_subset
      unfold smallTerm
      split <;> assumption

theorem w_injective {a c R k B D : ℕ} (ha : a ≤ c) (hD : c+R < D) :
    Function.Injective (w a c R k B D) := by
  intro i j hi
  apply Fin.ext
  exact separated_tags hD (v_le i ha) (v_le j ha) hi

/-- Count at any point in the protected buffer; equalities are natural-number
balances, so no underflow of a negative offset is possible. -/
theorem count_offset {A : Set ℕ} {N n R k q : ℕ}
    (d : Fin (2*R+1)) (hne : n+R = N+d.val)
    (T z : Fin (count R k) → ℕ) (u : Fin (count R k) → Multiset ℕ)
    (balance : ∀ i, T i+z i=N) (inject : Function.Injective z)
    (card : ∀ i, (u i).card=q) (sum : ∀ i, (u i).sum+R=z i+row i)
    (memT : ∀ i, T i ∈ A) (memu : ∀ i x, x ∈ u i → x ∈ A)
    (small : ∀ i x, x ∈ u i → x < T i) : AtLeastReps A (q+1) n k := by
  let f (j : Fin k) := enc R k (d,j)
  have hf : Function.Injective f := by
    intro j l heq
    have := (enc R k).injective heq
    exact (Prod.mk.inj this).2
  have hi := complements_injective balance inject
  have he (j : Fin k) : T (f j)+(u (f j)).sum=n := by
    have hb := balance (f j)
    have hs := sum (f j)
    have hr : row (f j) = d.val := row_enc d j
    omega
  apply count_slots (fun j => T (f j)) (fun j => u (f j)) (hi.comp hf)
    (fun j => small (f j)) (fun j => memT (f j))
  · intro j
    have := he j
    exact ⟨card _,by omega,memu _⟩
  · intro j
    have := he j
    omega

end MinimalBasis.Tags
