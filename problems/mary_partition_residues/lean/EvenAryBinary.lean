module

public import problems.mary_partition_residues.lean.EvenAryUnbounded

@[expose] public section
namespace EvenAry
variable {B : ℕ → ℕ}

theorem binary_even (h0 : B 0 = 1) (hs : ∀ t, B (t+1)=B t+B ((t+1)/2)) :
    ∀ t, 0<t → B t %2=0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    rw [hs k]
    by_cases hk:k=0
    · subst k
      simp [h0]
    · have h1 := ih k (by omega) (by omega)
      have h2 := ih ((k+1)/2) (by omega) (by omega)
      omega

theorem binary_unbounded (h0 : B 0 = 1) (hs : ∀ t, B (t+1)=B t+B ((t+1)/2))
    (r : ℕ) (hr : r=0 ∨ r=2) (N : ℕ) : ∃ t, N<t ∧ B t %4=r := by
  have h1 : B 1=2 := by rw [hs 0]; norm_num [h0]
  have h2 : B 2=4 := by rw [hs 1]; norm_num [h1]
  have hh : ∃ s, Reach 1 B r s := by
    rcases hr with rfl|rfl
    · exact ⟨Prefix B 2,2,by omega,by constructor <;> simp [Nat.ModEq,h2]⟩
    · exact ⟨Prefix B 1,1,by omega,by constructor <;> simp [Nat.ModEq,h1]⟩
  obtain ⟨s,hreach⟩ := hh
  have hg (t : ℕ) (ht:0<t) (hst:State 1 B t r s) : ∃ t',t<t'∧State 1 B t' r s := by
    have d1 := state_digit (v:=1) (by omega) (by simpa using hs) hst (j:=1) (by omega)
    simp [tri] at d1
    have d2 := state_digit (v:=1) (by omega) (by simpa using hs) d1 (j:=1) (by omega)
    simp [tri] at d2
    refine ⟨2*(2*t),by omega,state_reduce d2 ?_ (Nat.ModEq.refl _)⟩
    unfold Nat.ModEq
    omega
  obtain ⟨t,ht,hst⟩ := unbounded_state hreach hg N
  refine ⟨t,ht,?_⟩
  have hb := hst.1
  unfold Nat.ModEq at hb
  norm_num at hb
  rwa [Nat.mod_eq_of_lt (by omega : r<4)] at hb

end EvenAry
