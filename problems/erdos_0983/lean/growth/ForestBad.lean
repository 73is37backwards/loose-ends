module
public import problems.erdos_0983.lean.growth.ForestBuild
public import problems.erdos_0983.lean.growth.ForestPacking
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators
variable {α β : Type*} [DecidableEq β]
namespace RootForest
variable {C:Finset α} {V:Finset β} {g h:α→β} {L:ℕ} (F:RootForest C V g h L)

theorem parent_ball (v:β) (hv:v∈V) : F.par v∈ball C g h v 1 := by
  by_cases H:v∈F.roots
  · rw [(F.root_fixed v H).2.1]
    exact ball_root C g h v 1
  · obtain ⟨he,_,H'⟩ := F.parent_spec v hv H
    rcases H' with ⟨H1,H2⟩|⟨H1,H2⟩
    · rw [←H2]
      exact (ball_step_endpoints (g:=g) (h:=h) (v:=v) (i:=0) he (Or.inl (by simp [ball,H1]))).2
    · rw [←H2]
      exact (ball_step_endpoints (g:=g) (h:=h) (v:=v) (i:=0) he (Or.inr (by simp [ball,H1]))).1

theorem chain_ball (i:ℕ) (v:β) (hv:v∈V) : chain F.par v i⊆ball C g h v i := by
  induction i generalizing v with
  | zero => exact Subset.refl _
  | succ i ih =>
    intro w hw
    rcases mem_insert.mp hw with Hw|Hw
    · rw [Hw]
      exact ball_root C g h v (i+1)
    · have H := ih (F.par v) (F.par_mem v hv) Hw
      simpa only [Nat.add_comm] using ball_triangle (F.parent_ball v hv) H

theorem root_ball (v:β) (hv:v∈V) : F.root v∈ball C g h v L :=
  F.chain_ball L v hv (F.rooted_chain L v hv (F.depth_le v hv)).1

noncomputable def multiRoots : Finset β := by
  classical
  exact F.roots.filter (fun r=>∃ q∈F.roots,q≠r∧∃ i,q∈ball C g h r i)

theorem multiRoots_packing {S:Finset β} (hs:∀ e∈C,g e∈S∨h e∈S)
    (hsep:separated C g h L F.roots) :
    F.multiRoots.card*(L/4)≤S.card := by
  classical
  -- The reachable other root may be any root. It too lies in multiRoots.
  apply separated_roots_small_packing hs
  · intro r hr q hq hne
    exact hsep r (mem_filter.mp hr).1 q (mem_filter.mp hq).1 hne
  · intro r hr
    obtain ⟨q,hq,hqr,i,hi⟩ := (mem_filter.mp hr).2
    have hr' := (mem_filter.mp hr).1
    have hq' : q∈F.multiRoots := mem_filter.mpr ⟨hq,r,hr',hqr.symm, i,ball_symm hi⟩
    exact ⟨q,hq',hqr,i,hi⟩

theorem interroot_mem {e:α} (he:e∈C) (hg:g e∈V) (hh:h e∈V)
    (hne:F.root (g e)≠F.root (h e)) :
    F.root (g e)∈F.multiRoots ∧ F.root (h e)∈F.multiRoots := by
  classical
  have H := F.root_ball (g e) hg
  have J := F.root_ball (h e) hh
  have K : h e∈ball C g h (g e) 1 :=
    (ball_step_endpoints (g:=g) (h:=h) (v:=g e) (i:=0) he (Or.inl (by simp [ball]))).2
  have HK := ball_triangle (ball_symm H) K
  have HJ := ball_triangle HK J
  exact ⟨mem_filter.mpr ⟨F.root_mem _ hg,F.root (h e),F.root_mem _ hh,hne.symm,L+1+L,HJ⟩,
    mem_filter.mpr ⟨F.root_mem _ hh,F.root (g e),F.root_mem _ hg,hne,L+1+L,ball_symm HJ⟩⟩

#print axioms multiRoots_packing
#print axioms interroot_mem
end RootForest
end Erdos983Intermediate.Growth
