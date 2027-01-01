module
public import problems.erdos_nathanson_minimal_representations.lean.Defs
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Monotone.Basic
@[expose] public section
namespace MinimalBasis

structure Stage (k : ℕ) where
  A : Finset ℕ
  P : ℕ
  R : ℕ
  bounded : ∀ x ∈ A, x ≤ P
  hR : R ≤ P
  zero : 0 ∈ A
  anchors : k ≤ (A.filter (· ≤ R)).card

structure Extension (h k : ℕ) (e : Stage k) (a : ℕ) (f : Stage (k+1)) : Prop where
  grow : e.P + e.R < f.P
  agrees : ∀ x ≤ e.P, x ∈ f.A → x ∈ e.A
  subset : e.A ⊆ f.A
  coverage : ∀ n, e.P+e.R < n → n ≤ f.P+f.R → AtLeastReps (↑f.A) h n k
  forced : ∀ s, Rep (↑f.A) h f.P s → a ∈ s

def initial : Stage 1 where
  A := {0}
  P := 0
  R := 0
  bounded := by simp
  hR := by simp
  zero := by simp
  anchors := by decide

def scheduled {k : ℕ} (e : Stage k) (j : ℕ) : ℕ :=
  if (Nat.unpair j).1 ∈ e.A then (Nat.unpair j).1 else 0

theorem scheduled_mem {k : ℕ} (e : Stage k) (j : ℕ) : scheduled e j ∈ e.A := by
  unfold scheduled
  split <;> simp_all [e.zero]

def ExtensionProperty (h : ℕ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (e : Stage k) (a : ℕ), a ∈ e.A →
    ∃ f : Stage (k+1), Extension h k e a f

noncomputable def stages (h : ℕ) (H : ExtensionProperty h) : (j : ℕ) → Stage (j+1)
  | 0 => initial
  | j+1 => Classical.choose (H (j+1) (by omega) (stages h H j)
        (scheduled (stages h H j) j) (scheduled_mem _ _))

theorem stages_ext (h : ℕ) (H : ExtensionProperty h) (j : ℕ) :
    Extension h (j+1) (stages h H j) (scheduled (stages h H j) j) (stages h H (j+1)) :=
  Classical.choose_spec (H (j+1) (by omega) (stages h H j) _ (scheduled_mem _ _))

variable {h : ℕ} {H : ExtensionProperty h}

theorem stages_mono {i j : ℕ} (hij : i ≤ j) :
    (stages h H i).A ⊆ (stages h H j).A := by
  induction j, hij using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ j hij ih => exact ih.trans (stages_ext h H j).subset

theorem stages_P_mono : StrictMono (fun j => (stages h H j).P) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hh := (stages_ext h H j).grow
  omega

theorem stages_B_mono : StrictMono (fun j => (stages h H j).P + (stages h H j).R) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hh := (stages_ext h H j).grow
  omega

theorem stages_P_ge (j : ℕ) : j ≤ (stages h H j).P := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hh := (stages_ext h H j).grow
    omega

theorem stages_agree {i j x : ℕ} (hij : i ≤ j) (hx : x ≤ (stages h H i).P)
    (hj : x ∈ (stages h H j).A) : x ∈ (stages h H i).A := by
  induction j, hij using Nat.le_induction with
  | base => exact hj
  | succ j hij ih =>
    apply ih
    apply (stages_ext h H j).agrees x _ hj
    exact hx.trans ((stages_P_mono (h := h) (H := H)).monotone hij)

def finalSet (h : ℕ) (H : ExtensionProperty h) : Set ℕ :=
  {x | ∃ j, x ∈ (stages h H j).A}

theorem subset_final (j : ℕ) : (↑(stages h H j).A : Set ℕ) ⊆ finalSet h H :=
  fun _ hx => ⟨j,hx⟩

theorem final_agree {j x : ℕ} (hx : x ≤ (stages h H j).P)
    (ha : x ∈ finalSet h H) : x ∈ (stages h H j).A := by
  obtain ⟨i,hi⟩ := ha
  by_cases hh : i ≤ j
  · exact stages_mono (H := H) hh hi
  · exact stages_agree (H := H) (by omega) hx hi

theorem final_many (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, AtLeastReps (finalSet h H) h n k := by
  refine ⟨(stages h H k).P + (stages h H k).R + 1, ?_⟩
  intro n hn
  let B : ℕ → ℕ := fun j => (stages h H j).P + (stages h H j).R
  have hel : ∃ i : ℕ, k < i ∧ n ≤ B i := by
    refine ⟨max (k+1) n, by omega, ?_⟩
    have hh := stages_P_ge (h := h) (H := H) (max (k+1) n)
    dsimp [B]
    omega
  let i := Nat.find hel
  have hi : k < i ∧ n ≤ B i := Nat.find_spec hel
  have hi0 : 0 < i := by omega
  let j := i-1
  have hji : j+1 = i := by omega
  have hkj : k ≤ j := by omega
  have hb : B j < n := by
    by_contra! hbad
    by_cases hj : k < j
    · have hmin := Nat.find_min' hel (show k < j ∧ n ≤ B j from ⟨hj,hbad⟩)
      omega
    · have heq : j = k := by omega
      rw [heq] at hbad
      dsimp [B] at hbad
      omega
  have hcov := (stages_ext h H j).coverage n hb (by rw [hji]; exact hi.2)
  obtain ⟨S,hS,hR⟩ := hcov.mono (subset_final (h := h) (H := H) (j+1))
  exact ⟨S,by omega,hR⟩

theorem final_essential {a : ℕ} (ha : a ∈ finalSet h H) (N : ℕ) :
    ∃ n ≥ N, ∀ s, Rep (finalSet h H) h n s → a ∈ s := by
  obtain ⟨i,hi⟩ := ha
  let j := Nat.pair a (max i N)
  have hij : i ≤ j := by
    have hh := Nat.right_le_pair a (max i N)
    omega
  have hNj : N ≤ j := by
    have hh := Nat.right_le_pair a (max i N)
    omega
  have hja : a ∈ (stages h H j).A := stages_mono (H := H) hij hi
  have hsch : scheduled (stages h H j) j = a := by
    unfold scheduled
    have hj : Nat.unpair j = (a,max i N) := Nat.unpair_pair _ _
    simp [hj,hja]
  let n := (stages h H (j+1)).P
  refine ⟨n,by
    have hh := stages_P_ge (h := h) (H := H) (j+1)
    omega,?_⟩
  intro s hs
  have hrep : Rep (↑(stages h H (j+1)).A) h n s :=
    ⟨hs.1,hs.2.1,fun x hx => final_agree (H := H) (rep_mem_le hs hx) (hs.2.2 x hx)⟩
  have hmem := (stages_ext h H j).forced s hrep
  rwa [hsch] at hmem

theorem exists_from_extension (h : ℕ) (H : ExtensionProperty h) :
    ∃ A : Set ℕ,
      (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, AtLeastReps A h n k) ∧
      (∀ a ∈ A, ∀ N : ℕ, ∃ n ≥ N, ∀ s, Rep A h n s → a ∈ s) :=
  ⟨finalSet h H, final_many, fun _ ha => final_essential ha⟩

end MinimalBasis
