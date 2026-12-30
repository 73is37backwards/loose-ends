module
public import problems.dense_cyclic_sums.lean.MarkedProbability

@[expose] public section

noncomputable section

namespace DenseCyclicSums

namespace FinLaw

variable {Ω Q : Type*} [Fintype Ω]

/-- Mutual independence of a finite family of events, including every subfamily. -/
def IndependentOn (P : FinLaw Ω) (E : Q → Ω → Prop) (s : Finset Q) : Prop :=
  ∀ t ⊆ s, P.eventProb (fun ω => ∀ q∈t, E q ω) = ∏ q∈t, P.eventProb (E q)

/-- The ordinary multiplicative Chernoff lower-tail bound for a finite collection of
mutually independent indicator variables, not necessarily identically distributed. -/
def FiniteChernoffHalf (Ω Q : Type*) [Fintype Ω] : Prop :=
  ∀ (P : FinLaw Ω) (E : Q → Ω → Prop) (s : Finset Q),
    P.IndependentOn E s →
    0 < ∑ q∈s, P.eventProb (E q) →
    P.eventProb (fun ω => (eventCount s E ω : ℝ) ≤ (∑ q∈s, P.eventProb (E q))/2) ≤
      Real.exp (-(∑ q∈s, P.eventProb (E q))/8)

end FinLaw

variable {V ι Q : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
/-- Local indicators depend on exactly their designated coordinate sets. -/
theorem goodLocal_depends (A : LocalMark V ι) :
    FinLaw.dependsOn A.vertices (FinLaw.eventIndicator (fun ω => goodLocal ω A)) := by
  classical
  intro ω ω' h
  have he : goodLocal ω A ↔ goodLocal ω' A := by
    constructor <;> intro H v hv
    · rw [← h v hv]; exact H v hv
    · rw [h v hv]; exact H v hv
  simp [FinLaw.eventIndicator,he]

omit [DecidableEq ι] in
/-- The indicators of pairwise vertex-disjoint local objects are mutually independent.
This is derived from the product-law coordinate-disjoint expectation theorem. -/
theorem local_events_independent (β : ℝ) (hβ : 0 ≤ β)
    (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1) (s : Finset Q) (A : Q → LocalMark V ι)
    (hd : ∀ q∈s, ∀ q'∈s, q≠q' → Disjoint (A q).vertices (A q').vertices) :
    (markings β hβ hmass).IndependentOn (fun q ω => goodLocal ω (A q)) s := by
  classical
  let P : FinLaw (Marking V ι) := markings β hβ hmass
  intro t ht
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact P.eventProb_true _ (by simp)
  | @insert q t hqt ih =>
    have hqs : q∈s := ht (Finset.mem_insert_self _ _)
    have hts : t⊆s := fun x hx => ht (Finset.mem_insert_of_mem hx)
    let S := t.biUnion (fun q' => (A q').vertices)
    let f : Marking V ι → ℝ := FinLaw.eventIndicator (fun ω => goodLocal ω (A q))
    let g : Marking V ι → ℝ := FinLaw.eventIndicator (fun ω => ∀ q'∈t, goodLocal ω (A q'))
    have hfg : FinLaw.eventIndicator (fun ω => ∀ q'∈insert q t, goodLocal ω (A q')) =
        fun ω => f ω*g ω := by
      funext ω
      by_cases h1 : goodLocal ω (A q) <;> by_cases h2 : ∀ q'∈t, goodLocal ω (A q') <;>
        simp [f,g,FinLaw.eventIndicator,h1,h2]
    have hf : FinLaw.dependsOn (A q).vertices f := goodLocal_depends (A q)
    have hg : FinLaw.dependsOn S g := by
      intro ω ω' h
      have he : (∀ q'∈t, goodLocal ω (A q')) ↔ (∀ q'∈t, goodLocal ω' (A q')) := by
        constructor <;> intro H q' hq' v hv
        · rw [← h v (Finset.mem_biUnion.mpr ⟨q',hq',hv⟩)]
          exact H q' hq' v hv
        · rw [h v (Finset.mem_biUnion.mpr ⟨q',hq',hv⟩)]
          exact H q' hq' v hv
      simp [g,FinLaw.eventIndicator,he]
    have hdis : Disjoint (A q).vertices S := by
      apply Finset.disjoint_left.mpr
      intro v hv hvs
      obtain ⟨q',hq',hv'⟩ := Finset.mem_biUnion.mp hvs
      have hne : q≠q' := fun he => hqt (he.symm ▸ hq')
      exact Finset.disjoint_left.mp (hd q hqs q' (hts hq') hne) hv hv'
    have H := FinLaw.expect_mul_of_disjoint (fun _ : V => markingLaw β hβ hmass) hf hg hdis
    change P.expect (fun ω => f ω*g ω) = P.expect f * P.expect g at H
    change P.expect (FinLaw.eventIndicator (fun ω => ∀ q'∈insert q t, goodLocal ω (A q'))) = _
    rw [hfg,H,Finset.prod_insert hqt]
    change P.eventProb (fun ω => goodLocal ω (A q)) * P.eventProb (fun ω => ∀ q'∈t, goodLocal ω (A q')) = _
    rw [ih hts]

omit [Fintype V] [Fintype ι] in
/-- Different retained pairs cannot share a vertex, since opposite signs cannot
coincide and each fixed-index family is an injective partial map, with disjoint roles. -/
theorem retainedPairs_disjoint {J : Type*} (pairs : ι → J → Finset (V×V))
    (hinj : ∀ i j j' (ab cd : V×V), ab∈pairs i j → cd∈pairs i j' →
      (ab.1=cd.1 ∨ ab.2=cd.2) → j=j' ∧ ab=cd)
    {ω : Marking V ι} {i i' : ι} {j j' : J} {ab cd : V×V}
    (hab : ab∈retainedPairs ω i (pairs i j)) (hcd : cd∈retainedPairs ω i' (pairs i' j'))
    (hne : ¬(i=i' ∧ j=j' ∧ ab=cd)) : Disjoint ({ab.1,ab.2} : Finset V) {cd.1,cd.2} := by
  obtain ⟨hab,ha,hb⟩ := mem_retainedPairs.mp hab
  obtain ⟨hcd,hc,hd⟩ := mem_retainedPairs.mp hcd
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv hv'
  rcases hv with he|he <;> rcases hv' with he'|he'
  · have hh := he.symm.trans he'
    have hii : i=i' := by rw [hh,hc] at ha; injection ha with H; exact (congrArg Prod.fst H).symm
    subst i'
    exact hne ⟨rfl,hinj i j j' ab cd hab hcd (Or.inl hh)⟩
  · have hh := he.symm.trans he'
    rw [hh,hd] at ha
    simp at ha
  · have hh := he.symm.trans he'
    rw [hh,hc] at hb
    simp at hb
  · have hh := he.symm.trans he'
    have hii : i=i' := by rw [hh,hd] at hb; injection hb with H; exact (congrArg Prod.fst H).symm
    subst i'
    exact hne ⟨rfl,hinj i j j' ab cd hab hcd (Or.inr hh)⟩

/-- For each family of at most n distinct-ended pairs, Markov bounds the
probability of selecting more than beta*n of them by beta. -/
theorem retainedPairs_bad_prob (β : ℝ) (hβ : 0 < β) (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1)
    (n : ℝ) (hn : 0 < n) (i : ι) (P : Finset (V×V)) (hP : ∀ ab∈P, ab.1≠ab.2) (hcard : (P.card : ℝ)≤n) :
    (markings β hβ.le hmass).eventProb (fun ω => β*n < (retainedPairs ω i P).card) ≤ β := by
  have h := (markings β hβ.le hmass).eventProb_large
    (f := fun ω => ((retainedPairs ω i P).card : ℝ)) (fun _ => by positivity) (t := β*n) (by positivity)
  rw [retainedPairs_expect β hβ.le hmass i P hP] at h
  apply h.trans
  apply (div_le_iff₀ (mul_pos hβ hn)).2
  nlinarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg β)]

/-- Every local object uses at most `2N` distinct mark coordinates, so each succeeds
with probability at least beta^(2N). A disjoint family of at least beta*n such
objects therefore has a lower-tail bound at half its minimum expected count. -/
theorem localForm_bad_prob (C : FinLaw.FiniteChernoffHalf (Marking V ι) Q)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1)
    (n : ℝ) (hn : 0 < n) (N : ℕ) (s : Finset Q) (A : Q → LocalMark V ι)
    (hs : β*n ≤ s.card) (hA : ∀ q∈s, (A q).vertices.card ≤ 2*N)
    (hd : ∀ q∈s, ∀ q'∈s, q≠q' → Disjoint (A q).vertices (A q').vertices) :
    (markings β hβ.le hmass).eventProb (fun ω =>
      (FinLaw.eventCount s (fun q w => goodLocal w (A q)) ω : ℝ) < β^(2*N+1)*n/2) ≤
        Real.exp (-(β^(2*N+1)*n)/8) := by
  let P : FinLaw (Marking V ι) := markings β hβ.le hmass
  let E : Q → Marking V ι → Prop := fun q ω => goodLocal ω (A q)
  let μ : ℝ := ∑ q∈s, P.eventProb (E q)
  let b : ℝ := β^(2*N+1)*n
  have hμ : b ≤ μ := by
    calc
      b = β^ (2*N)*(β*n) := by dsimp [b]; rw [pow_succ]; ring
      _ ≤ β^(2*N)*(s.card : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = ∑ q∈s, β^(2*N) := by simp [mul_comm]
      _ ≤ μ := by
        apply Finset.sum_le_sum
        intro q hq
        change _ ≤ (markings β hβ.le hmass).eventProb (fun ω => goodLocal ω (A q))
        rw [local_mark_prob]
        exact pow_le_pow_of_le_one hβ.le hβ1 (hA q hq)
  have hb : 0 < b := by unfold b; positivity
  have hμp : 0 < μ := hb.trans_le hμ
  have hC := C P E s (local_events_independent β hβ.le hmass s A hd) hμp
  change P.eventProb (fun ω => (FinLaw.eventCount s E ω : ℝ) < b/2) ≤ Real.exp (-b/8)
  apply le_trans (P.eventProb_mono (F := fun ω => (FinLaw.eventCount s E ω : ℝ) ≤ μ/2) (fun ω hω => by linarith))
  apply le_trans hC
  exact Real.exp_le_exp.mpr (by linarith)

/-- A simultaneous marking exists whenever the union of the elementary bad-event
bounds has mass below one. This includes all forms and all pair families at once. -/
theorem exists_retained_marking {J F : Type*} [Fintype J] [Fintype F]
    (C : FinLaw.FiniteChernoffHalf (Marking V ι) Q)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hmass : 2*(Fintype.card ι : ℝ)*β ≤ 1)
    (n : ℝ) (hn : 0 < n) (N : ℕ)
    (pairs : ι → J → Finset (V×V)) (choices : F → Finset Q) (A : Q → LocalMark V ι)
    (hpairs : ∀ i j ab, ab∈pairs i j → ab.1≠ab.2)
    (hcard : ∀ i j, ((pairs i j).card : ℝ)≤n)
    (hchoices : ∀ f, β*n ≤ (choices f).card)
    (hA : ∀ f q, q∈choices f → (A q).vertices.card ≤ 2*N)
    (hd : ∀ f q, q∈choices f → ∀ q', q'∈choices f → q≠q' → Disjoint (A q).vertices (A q').vertices)
    (hbudget : (Fintype.card ι : ℝ)*(Fintype.card J : ℝ)*β +
      (Fintype.card F : ℝ)*Real.exp (-(β^(2*N+1)*n)/8) < 1) :
    ∃ ω : Marking V ι,
      (∀ i j, ((retainedPairs ω i (pairs i j)).card : ℝ) ≤ β*n) ∧
      (∀ f, β^(2*N+1)*n/2 ≤ (FinLaw.eventCount (choices f) (fun q w => goodLocal w (A q)) ω : ℝ)) := by
  classical
  let P : FinLaw (Marking V ι) := markings β hβ.le hmass
  let E : ι×J → Marking V ι → Prop := fun ij ω => β*n < (retainedPairs ω ij.1 (pairs ij.1 ij.2)).card
  let H : F → Marking V ι → Prop := fun f ω =>
    (FinLaw.eventCount (choices f) (fun q w => goodLocal w (A q)) ω : ℝ) < β^(2*N+1)*n/2
  have hE : P.eventProb (fun ω => ∃ ij, E ij ω) ≤ (Fintype.card ι : ℝ)*(Fintype.card J : ℝ)*β := by
    apply le_trans (P.eventProb_exists_le E)
    calc
      (∑ ij : ι×J, P.eventProb (E ij)) ≤ ∑ _ : ι×J, β := by
        apply Finset.sum_le_sum
        intro ij _
        exact retainedPairs_bad_prob β hβ hmass n hn ij.1 (pairs ij.1 ij.2)
          (hpairs ij.1 ij.2) (hcard ij.1 ij.2)
      _ = _ := by simp [Fintype.card_prod]
  have hH : P.eventProb (fun ω => ∃ f, H f ω) ≤ (Fintype.card F : ℝ)*Real.exp (-(β^(2*N+1)*n)/8) := by
    apply le_trans (P.eventProb_exists_le H)
    calc
      (∑ f : F, P.eventProb (H f)) ≤ ∑ _ : F, Real.exp (-(β^(2*N+1)*n)/8) := by
        apply Finset.sum_le_sum
        intro f _
        exact localForm_bad_prob C β hβ hβ1 hmass n hn N (choices f) A (hchoices f) (hA f) (hd f)
      _ = _ := by simp
  have hu := P.eventProb_or_le (fun ω => ∃ ij, E ij ω) (fun ω => ∃ f, H f ω)
  have hfail : P.eventProb (fun ω => (∃ ij, E ij ω) ∨ ∃ f, H f ω) < 1 := by linarith
  obtain ⟨ω,hω⟩ := P.exists_of_eventProb_lt_one _ hfail
  push Not at hω
  exact ⟨ω,fun i j => le_of_not_gt (hω.1 (i,j)),fun f => le_of_not_gt (hω.2 f)⟩

end DenseCyclicSums
