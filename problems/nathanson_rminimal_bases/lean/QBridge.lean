module

public import problems.nathanson_rminimal_bases.lean.Chain
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

@[expose] public section

namespace NathansonRMinimal

def qRep (k : ℕ) (D F : Set ℕ) (N : ℕ) (t : Multiset ℕ) (d : ℕ) : Prop :=
  t.card=k ∧ (∀x∈t,x∈D) ∧ t.sum+d=N ∧ d∉F

def liftRep (h : ℕ) (t : Multiset ℕ) (d : ℕ) : Multiset ℕ :=
  t.map (fun x => h*x+1) + {h*d}

theorem sum_map_affine (h a : ℕ) (t : Multiset ℕ) :
    (t.map (fun x => h*x+a)).sum=h*t.sum+a*t.card := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    ring

theorem liftRep_card (h : ℕ) (t : Multiset ℕ) (d : ℕ) :
    (liftRep h t d).card=t.card+1 := by simp [liftRep]

theorem liftRep_sum (h : ℕ) (t : Multiset ℕ) (d : ℕ) :
    (liftRep h t d).sum=h*(t.sum+d)+t.card := by
  rw [liftRep, Multiset.sum_add, sum_map_affine]
  simp
  ring

theorem liftRep_mem {h k N : ℕ} {D F : Set ℕ} {t : Multiset ℕ} {d : ℕ}
    (ht : qRep k D F N t d) : ∀ x∈liftRep h t d, x∈AOf h D F := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx|hx
  · obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    exact Or.inl ⟨y,ht.2.1 y hy,rfl⟩
  · simp only [Multiset.mem_singleton] at hx
    subst x
    exact Or.inr ⟨d,ht.2.2.2,rfl⟩

/-- Decompose every finite multiset of actual basis elements into its tagged
residue-one quotients and residue-zero quotients. -/
theorem actual_decompose (h : ℕ) (D F : Set ℕ) (u : Multiset ℕ)
    (hu : ∀ x∈u,x∈AOf h D F) :
    ∃ b c : Multiset ℕ, u=b.map (fun x=>h*x+1)+c.map (fun x=>h*x) ∧
      (∀ x∈b,x∈D) ∧ (∀ x∈c,x∉F) := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp, by simp, by simp⟩
  | cons x u ih =>
    obtain ⟨b,c,hbc,hb,hc⟩ := ih (fun y hy => hu y (Multiset.mem_cons_of_mem hy))
    rcases hu x (Multiset.mem_cons_self _ _) with ⟨d,hd,hx⟩|⟨d,hd,hx⟩
    · refine ⟨d::ₘ b,c,?_,?_,hc⟩
      · change h*d+1=x at hx
        rw [Multiset.map_cons, Multiset.cons_add, hx, ← hbc]
      · intro y hy
        rcases Multiset.mem_cons.mp hy with rfl|hy
        · exact hd
        · exact hb y hy
    · refine ⟨b,d::ₘ c,?_,hb,?_⟩
      · change h*d=x at hx
        rw [Multiset.map_cons, Multiset.add_cons, hx, ← hbc]
      · intro y hy
        rcases Multiset.mem_cons.mp hy with rfl|hy
        · exact hd
        · exact hc y hy

/-- Exact h-term representations of the residue h−1 target are exactly
lifts of k=h−1 quotient sums with one complement. -/
theorem qRep_of_actual {h k N : ℕ} (hk : k+1=h) (hk0 : 0<k)
    {D F : Set ℕ} {u : Multiset ℕ}
    (hc : u.card=h) (hs : u.sum=h*N+k)
    (hu : ∀ x∈u,x∈AOf h D F) :
    ∃ t d, qRep k D F N t d ∧ u=liftRep h t d := by
  have hh : 0<h := by omega
  have hkh : k<h := by omega
  obtain ⟨b,c,he,hb,hc'⟩ := actual_decompose h D F u hu
  have hcards : b.card+c.card=h := by simpa [he] using hc
  have hsB := sum_map_affine h 1 b
  have hsC : (c.map (fun x=>h*x)).sum=h*c.sum := by simpa using sum_map_affine h 0 c
  have hs' := hs
  rw [he, Multiset.sum_add, hsB, hsC] at hs'
  have hsums : h*(b.sum+c.sum)+b.card=h*N+k := by
    rw [← hs']
    ring
  have hmod := congrArg (fun z : ℕ => z%h) hsums
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hkh] at hmod
  have hbk : b.card=k := by
    by_cases hbh : b.card=h
    · rw [hbh,Nat.mod_self] at hmod
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod
  have hc1 : c.card=1 := by omega
  obtain ⟨d,hd⟩ := Multiset.card_eq_one.mp hc1
  have hsum : b.sum+d=N := by
    rw [hbk,hd] at hsums
    simp only [Multiset.sum_singleton] at hsums
    exact Nat.eq_of_mul_eq_mul_left hh (Nat.add_right_cancel hsums)
  refine ⟨b,d,⟨hbk,hb,hsum,?_⟩,?_⟩
  · exact hc' d (by simp [hd])
  · rw [he,hd,liftRep]
    simp

theorem rep_iff_qRep {h k N : ℕ} (hk : k+1=h) (hk0 : 0<k)
    {D F S : Set ℕ} :
    HasSumRep h (AOf h D F \ S) (h*N+k) ↔
      ∃ t d, qRep k D F N t d ∧ ∀ x∈liftRep h t d,x∉S := by
  constructor
  · rintro ⟨u,hc,hs,hm⟩
    obtain ⟨t,d,ht,he⟩ := qRep_of_actual hk hk0 hc hs (fun x hx=>(hm x hx).1)
    refine ⟨t,d,ht,fun x hx => (hm x ?_).2⟩
    rwa [he]
  · rintro ⟨t,d,ht,hm⟩
    refine ⟨liftRep h t d, ?_, ?_,fun x hx=>⟨liftRep_mem ht x hx,hm x hx⟩⟩
    · rw [liftRep_card,ht.1,hk]
    · rw [liftRep_sum,ht.1,ht.2.2.1]

#print axioms qRep_of_actual
#print axioms rep_iff_qRep

end NathansonRMinimal

