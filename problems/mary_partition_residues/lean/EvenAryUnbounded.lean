module

public import problems.mary_partition_residues.lean.EvenAryReach

@[expose] public section
namespace EvenAry
variable {B : ℕ → ℕ} {v : ℕ}
variable (h0 : B 0 = 1)
variable (hv:1≤v) (hev:∀ t,B (t+1)=B t+B ((t+1)/(2*v)))

theorem unbounded_state {a s : ℕ} (h : Reach v B a s)
    (hg : ∀ t, 0<t → State v B t a s → ∃ t', t<t' ∧ State v B t' a s)
    (N : ℕ) : ∃ t, N<t ∧ State v B t a s := by
  induction N with
  | zero => exact h
  | succ N ih =>
    obtain ⟨t,ht,hs⟩ := ih
    obtain ⟨t',ht',hs'⟩ := hg t (by omega) hs
    exact ⟨t',by omega,hs'⟩

include h0 hv hev

theorem unbounded_residue (hv2 : 2≤v)
    (hw : v%2=1 → OddUnitWitness v)
    (hg : ∀ a s t, Suitable v a s → 0<t → State v B t a s →
      ∃ t', t<t' ∧ State v B t' a s)
    {r : ℕ} (hr : r<4*v) (N : ℕ) : ∃ t, N<t ∧ B t % (4*v)=r := by
  obtain ⟨s,hs,hsuit⟩ := reach_all h0 hv hev hv2 hw hr
  obtain ⟨t,ht,hst⟩ := unbounded_state hs (fun t ht htst => hg r s t hsuit ht htst) N
  refine ⟨t,ht,?_⟩
  have hb := hst.1
  unfold Nat.ModEq at hb
  rwa [Nat.mod_eq_of_lt hr] at hb

end EvenAry
