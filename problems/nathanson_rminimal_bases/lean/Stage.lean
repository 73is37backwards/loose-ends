module

public import Mathlib.Data.Set.Card
public import problems.nathanson_rminimal_bases.lean.Schedule

@[expose] public section

namespace NathansonRMinimal

def AOf (h : ℕ) (D F : Set ℕ) : Set ℕ :=
  (fun x : ℕ => h*x+1) '' D ∪ (fun x : ℕ => h*x) '' Fᶜ

structure Stage where
  D : Finset ℕ
  F : Finset ℕ
  M : ℕ
  D_bound : ∀ x ∈ D, x ≤ M
  F_bound : ∀ x ∈ F, x ≤ M

def Eligible (h r : ℕ) (s : Stage) (S : Finset ℕ) : Prop :=
  S.card = r ∧ ∀ x ∈ S, ∃ d ≤ s.M,
    (x = h*d+1 ∧ d ∈ s.D) ∨ (x = h*d ∧ d ∉ s.F)

theorem eligible_subset {h r : ℕ} {s : Stage} {S : Finset ℕ}
    (hs : Eligible h r s S) : (↑S : Set ℕ) ⊆ AOf h s.D s.F := by
  intro x hx
  obtain ⟨d, -, hd | hd⟩ := hs.2 x hx
  · exact Or.inl ⟨d, hd.2, hd.1.symm⟩
  · exact Or.inr ⟨d, hd.2, hd.1.symm⟩

/-- One step records its new quotient level, groups, and forbidden interval. -/
structure Extension (s : Stage) where
  level : Finset ℕ
  del : Finset ℕ
  groups : Finset (Finset ℕ)
  L : ℕ
  N : ℕ
  L_gt : s.M < L
  N_gt : L < N
  level_low : ∀ x ∈ level, L < x
  level_high : ∀ x ∈ level, x ≤ N
  del_low : ∀ x ∈ del, L < x
  del_high : ∀ x ∈ del, x ≤ N

def Extension.out {s : Stage} (e : Extension s) : Stage where
  D := s.D ∪ e.level
  F := s.F ∪ e.del
  M := e.N
  D_bound := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (s.D_bound x h).trans (le_of_lt (e.L_gt.trans e.N_gt))
    · exact e.level_high x h
  F_bound := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (s.F_bound x h).trans (le_of_lt (e.L_gt.trans e.N_gt))
    · exact e.del_high x h

theorem Extension.out_M_gt {s : Stage} (e : Extension s) : s.M < e.out.M :=
  e.L_gt.trans e.N_gt

theorem Extension.D_mono {s : Stage} (e : Extension s) : s.D ⊆ e.out.D :=
  Finset.subset_union_left

theorem Extension.F_mono {s : Stage} (e : Extension s) : s.F ⊆ e.out.F :=
  Finset.subset_union_left

theorem Extension.D_freeze {s : Stage} (e : Extension s) {d : ℕ} (hd : d≤s.M) :
    d∈e.out.D ↔ d∈s.D := by
  change d∈s.D∪e.level ↔ _
  rw [Finset.mem_union]
  exact ⟨fun h => h.elim id fun he => False.elim
    (not_lt_of_ge (hd.trans (le_of_lt e.L_gt)) (e.level_low d he)), Or.inl⟩

theorem Extension.F_freeze {s : Stage} (e : Extension s) {d : ℕ} (hd : d≤s.M) :
    d∈e.out.F ↔ d∈s.F := by
  change d∈s.F∪e.del ↔ _
  rw [Finset.mem_union]
  exact ⟨fun h => h.elim id fun he => False.elim
    (not_lt_of_ge (hd.trans (le_of_lt e.L_gt)) (e.del_low d he)), Or.inl⟩

theorem Extension.eligible_mono {h r : ℕ} {s : Stage} (e : Extension s)
    {S : Finset ℕ} (hS : Eligible h r s S) : Eligible h r e.out S := by
  refine ⟨hS.1, ?_⟩
  intro x hx
  obtain ⟨d, hd, he|he⟩ := hS.2 x hx
  refine ⟨d, hd.trans (le_of_lt e.out_M_gt), Or.inl ⟨he.1, (e.D_freeze hd).mpr he.2⟩⟩
  exact ⟨d, hd.trans (le_of_lt e.out_M_gt), Or.inr ⟨he.1, fun hbad => he.2 ((e.F_freeze hd).mp hbad)⟩⟩

/-- Generic recurrence preserves a fixed eligible fallback while trying every
scheduled finite set. Arbitrary stage-local conditions are retained via proof. -/
structure BasedStage (h r : ℕ) (base : Finset ℕ) extends Stage where
  hbase : Eligible h r toStage base

noncomputable def chooseSelected (h r : ℕ) (base : Finset ℕ) (j : ℕ)
    (s : BasedStage h r base) : Finset ℕ := by
  classical
  exact if Eligible h r s.toStage (recurFinset j) then recurFinset j else base

theorem chooseSelected_eligible (h r : ℕ) (base : Finset ℕ) (j : ℕ)
    (s : BasedStage h r base) :
    Eligible h r s.toStage (chooseSelected h r base j s) := by
  classical
  unfold chooseSelected
  split
  · assumption
  · exact s.hbase

theorem chooseSelected_eq {h r : ℕ} {base : Finset ℕ} {j : ℕ}
    {s : BasedStage h r base}
    (hS : Eligible h r s.toStage (recurFinset j)) :
    chooseSelected h r base j s = recurFinset j := by
  classical
  simp [chooseSelected, hS]

def protection (k r j : ℕ) (s : Stage) : ℕ :=
  s.M + 1 + j + (j+1)^2 * (s.F.card + (s.D.card+2*r*k)^k + s.D.card+2*r*k)

theorem protection_gt (k r j : ℕ) (s : Stage) : s.M < protection k r j s := by
  unfold protection
  omega

variable {h r k : ℕ} {base : Finset ℕ}
variable (Good : (j : ℕ) → (s : Stage) → Finset ℕ → Extension s → Prop)

/-- This continuation interface is discharged by the explicit numerical witness
construction. It does not assume any global or limiting assertion. -/
def LocalBuilder : Prop :=
  ∀ j (s : Stage) S, Eligible h r s S →
    ∃ e : Extension s, e.L = protection k r j s ∧ Good j s S e

noncomputable def pickExtension
    (build : LocalBuilder (h:=h) (r:=r) (k:=k) Good)
    (j : ℕ) (s : BasedStage h r base) : Extension s.toStage :=
  Classical.choose (build j s.toStage (chooseSelected h r base j s)
    (chooseSelected_eligible h r base j s))

theorem pickExtension_spec
    (build : LocalBuilder (h:=h) (r:=r) (k:=k) Good)
    (j : ℕ) (s : BasedStage h r base) :
    (pickExtension Good build j s).L = protection k r j s.toStage ∧
      Good j s.toStage (chooseSelected h r base j s) (pickExtension Good build j s) :=
  Classical.choose_spec (build j s.toStage (chooseSelected h r base j s)
    (chooseSelected_eligible h r base j s))

noncomputable def history
    (build : LocalBuilder (h:=h) (r:=r) (k:=k) Good) (init : BasedStage h r base) :
    ℕ → BasedStage h r base
  | 0 => init
  | j+1 =>
      let s := history build init j
      let e := pickExtension Good build j s
      ⟨e.out, e.eligible_mono s.hbase⟩

noncomputable def stages
    (build : LocalBuilder (h:=h) (r:=r) (k:=k) Good) (init : BasedStage h r base)
    (j : ℕ) : Stage := (history Good build init j).toStage

noncomputable def extensions
    (build : LocalBuilder (h:=h) (r:=r) (k:=k) Good) (init : BasedStage h r base)
    (j : ℕ) : Extension (stages Good build init j) :=
  pickExtension Good build j (history Good build init j)

theorem stages_succ
    (build : LocalBuilder (h:=h) (r:=r) (k:=k) Good) (init : BasedStage h r base)
    (j : ℕ) : stages Good build init (j+1) = (extensions Good build init j).out := rfl

theorem extensions_spec
    (build : LocalBuilder (h:=h) (r:=r) (k:=k) Good) (init : BasedStage h r base)
    (j : ℕ) :
    (extensions Good build init j).L = protection k r j (stages Good build init j) ∧
      Good j (stages Good build init j)
        (chooseSelected h r base j (history Good build init j))
        (extensions Good build init j) :=
  pickExtension_spec Good build j (history Good build init j)

end NathansonRMinimal

