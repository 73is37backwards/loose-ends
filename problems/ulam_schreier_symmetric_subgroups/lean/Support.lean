module
public import problems.ulam_schreier_symmetric_subgroups.lean.Defs
@[expose] public section

namespace UlamSchreier
open Set MeasurableSpace

abbrev Bin (k : ℕ) := Fin k → Bool

def binCode {α : Type*} (c : α → ℕ → Bool) (k : ℕ) (x : α) : Bin k :=
  fun j => c x j

/-- The support of the finitely supported rational vector meets `A`. -/
def hit {α : Type*} (A : Set α) : Set (α →₀ ℚ) :=
  {v | ∃ a ∈ v.support, a ∈ A}

theorem measurable_hit {α : Type*} (A : Set α) :
    @MeasurableSet _ (subgroupSigma (α →₀ ℚ)) (hit A) := by
  classical
  have he : hit A = ((Finsupp.supported ℚ ℚ Aᶜ).toAddSubgroup : Set (α →₀ ℚ))ᶜ := by
    ext v
    change (∃ a ∈ v.support, a ∈ A) ↔ ¬ v ∈ Finsupp.supported ℚ ℚ Aᶜ
    rw [Finsupp.mem_supported]
    constructor
    · rintro ⟨a, ha, hA⟩ hsub
      exact hsub ha hA
    · intro hnot
      by_contra hn
      apply hnot
      intro a ha hA
      exact hn ⟨a, ha, hA⟩
  rw [he]
  exact (measurable_subgroup (Finsupp.supported ℚ ℚ Aᶜ).toAddSubgroup).compl

/-- Each length-`k` binary bin contains at most one support point. -/
def goodShell {α : Type*} (c : α → ℕ → Bool) (k : ℕ) : Set (α →₀ ℚ) :=
  {v | ∀ a ∈ v.support, ∀ b ∈ v.support, binCode c k a = binCode c k b → a = b}

def binSet {α : Type*} (c : α → ℕ → Bool) (k : ℕ) (s : Bin k) : Set α :=
  {a | binCode c k a = s}

def bitSet {α : Type*} (c : α → ℕ → Bool) (n : ℕ) (b : Bool) : Set α :=
  {a | c a n = b}

theorem goodShell_eq {α : Type*} (c : α → ℕ → Bool) (hc : Function.Injective c) (k : ℕ) :
    goodShell c k = ⋂ s : Bin k, ⋂ n : ℕ,
      (hit (binSet c k s ∩ bitSet c n false) ∩
        hit (binSet c k s ∩ bitSet c n true))ᶜ := by
  classical
  ext v
  simp only [goodShell, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,
    Set.mem_inter_iff, hit, binSet, bitSet]
  constructor
  · intro h s n hh
    obtain ⟨⟨a, ha, has, hab⟩, ⟨b, hb, hbs, hbb⟩⟩ := hh
    have he := h a ha b hb (has.trans hbs.symm)
    subst b
    simp_all
  · intro h a ha b hb hs
    apply hc
    funext n
    by_contra hn
    have hh := h (binCode c k a) n
    cases ha' : c a n <;> cases hb' : c b n
    · simp_all
    · exact hh ⟨⟨a, ha, rfl, ha'⟩, ⟨b, hb, hs.symm, hb'⟩⟩
    · exact hh ⟨⟨b, hb, hs.symm, hb'⟩, ⟨a, ha, rfl, ha'⟩⟩
    · simp_all

theorem measurable_goodShell {α : Type*} (c : α → ℕ → Bool)
    (hc : Function.Injective c) (k : ℕ) :
    @MeasurableSet _ (subgroupSigma (α →₀ ℚ)) (goodShell c k) := by
  rw [goodShell_eq c hc k]
  apply MeasurableSet.iInter
  intro s
  apply MeasurableSet.iInter
  intro n
  exact ((measurable_hit _).inter (measurable_hit _)).compl

theorem goodShell_cover {α : Type*} (c : α → ℕ → Bool)
    (hc : Function.Injective c) (v : α →₀ ℚ) : ∃ k, v ∈ goodShell c k := by
  classical
  have diff (a b : α) (h : a ≠ b) : ∃ n, c a n ≠ c b n := by
    by_contra hn
    push Not at hn
    exact h (hc (funext hn))
  let w (a b : α) : ℕ := if h : a ≠ b then Classical.choose (diff a b h) else 0
  let k := (v.support ×ˢ v.support).sup (fun p => w p.1 p.2) + 1
  refine ⟨k, ?_⟩
  intro a ha b hb h
  by_contra hne
  have hw : w a b < k := by
    have hm : (a,b) ∈ v.support ×ˢ v.support := Finset.mem_product.mpr ⟨ha,hb⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun p : α × α => w p.1 p.2) hm)
  have he := congrFun h (⟨w a b, hw⟩ : Fin k)
  have hwne : c a (w a b) ≠ c b (w a b) := by
    simpa [w, hne] using Classical.choose_spec (diff a b hne)
  exact hwne he

end UlamSchreier
