module
public import problems.dense_cyclic_sums.lean.SignedPartnerEnlargement
public import problems.dense_cyclic_sums.lean.FiniteChernoff
public import problems.dense_cyclic_sums.lean.MarkedThreshold

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {G F Q : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype F] [DecidableEq Q]

/-- Actual successful local choices in a fixed previously enlarged family. -/
def successfulChoices {ell : ℕ} (s : Finset Q) (A : Q→LocalMark (PartnerVertex G) (Fin ell))
    (ω : Marking (PartnerVertex G) (Fin ell)) : Finset Q := by
  classical
  exact s.filter (fun q => goodLocal ω (A q))

omit [Fintype G] [DecidableEq G] [AddCommGroup G] [DecidableEq Q] in
@[simp] theorem mem_successfulChoices {ell : ℕ} {s : Finset Q} {A : Q→LocalMark (PartnerVertex G) (Fin ell)}
    {ω : Marking (PartnerVertex G) (Fin ell)} {q : Q} :
    q∈successfulChoices s A ω ↔ q∈s ∧ goodLocal ω (A q) := by simp [successfulChoices]

/-- The probability selection applies simultaneously to every actual form,
with its own finite family of enlarged (pairwise disjoint) local objects.
The product index F×Q keeps distinct form identifiers apart. -/
theorem signed_marked_catalogue {ell : ℕ} (X Y Z : Finset G) (param : Fin ell→G×G)
    (β : ℝ) (hβ : 0<β) (hβ1 : β≤1) (hmass : 2*(ell:ℝ)*β≤1)
    (hn : 0<Fintype.card G) (N : ℕ) (s : F→Finset Q)
    (A : F→Q→LocalMark (PartnerVertex G) (Fin ell))
    (hcard : ∀ f, β*(Fintype.card G : ℝ) ≤ (s f).card)
    (hsize : ∀ f q, q∈s f → (A f q).vertices.card≤2*N)
    (hd : ∀ f q, q∈s f → ∀ r, r∈s f → q≠r→Disjoint (A f q).vertices (A f r).vertices)
    (hbudget : (ell:ℝ)*3*β+(Fintype.card F:ℝ)*Real.exp (-(β^(2*N+1)*(Fintype.card G:ℝ))/8)<1) :
    ∃ ω : Marking (PartnerVertex G) (Fin ell),
      (∀ i j, ((retainedPairs ω i (signedPartnerPairs X Y Z (param i).1 (param i).2 j)).card:ℝ)≤β*(Fintype.card G:ℝ)) ∧
      ∀ f, β^(2*N+1)*(Fintype.card G:ℝ)/2 ≤ ((successfulChoices (s f) (A f) ω).card:ℝ) := by
  classical
  let choices (f : F) : Finset (F×Q) := (s f).image (fun q => (f,q))
  let A' (fq : F×Q) := A fq.1 fq.2
  let pairs (i : Fin ell) (j : Fin 3) := signedPartnerPairs X Y Z (param i).1 (param i).2 j
  have hinj (f : F) : Function.Injective (fun q : Q => (f,q)) := fun _ _ h => congrArg Prod.snd h
  have hchoices (f : F) : β*(Fintype.card G:ℝ)≤(choices f).card := by
    change _ ≤ (((s f).image (fun q => (f,q))).card : ℝ)
    rw [Finset.card_image_of_injective _ (hinj f)]
    exact hcard f
  have hA' (f : F) (fq : F×Q) (h : fq∈choices f) : (A' fq).vertices.card≤2*N := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    exact hsize f q hq
  have hd' (f : F) (fq : F×Q) (hq : fq∈choices f) (fr : F×Q) (hr : fr∈choices f) (hne : fq≠fr) :
      Disjoint (A' fq).vertices (A' fr).vertices := by
    obtain ⟨q,hq0,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨r,hr0,rfl⟩ := Finset.mem_image.mp hr
    exact hd f q hq0 r hr0 (fun he => hne (Prod.ext rfl he))
  have hpairs (i : Fin ell) (j : Fin 3) (ab : PartnerVertex G×PartnerVertex G) (h : ab∈pairs i j) : ab.1≠ab.2 :=
    (mem_signedPartnerPairs.mp h).2.2.2.1.symm
  have hpCard (i : Fin ell) (j : Fin 3) : ((pairs i j).card:ℝ)≤(Fintype.card G:ℝ) := by exact_mod_cast signedPartnerPairs_card X Y Z (param i).1 (param i).2 j
  obtain ⟨ω,hω,hforms⟩ := exists_retained_marking (FinLaw.finiteChernoffHalf _ (F×Q)) β hβ hβ1
    (by simpa using hmass) (Fintype.card G:ℝ) (by exact_mod_cast hn) N pairs choices A'
    hpairs hpCard hchoices hA' hd' (by simpa using hbudget)
  refine ⟨ω,hω,?_⟩
  intro f
  have H := hforms f
  have he : FinLaw.eventCount (choices f) (fun fq w => goodLocal w (A' fq)) ω = (successfulChoices (s f) (A f) ω).card := by
    unfold FinLaw.eventCount
    have Hset : (choices f).filter (fun fq => goodLocal ω (A' fq)) =
        (successfulChoices (s f) (A f) ω).image (fun q => (f,q)) := by
      ext fq
      constructor
      · intro h
        obtain ⟨h,hgood⟩ := Finset.mem_filter.mp h
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨q,mem_successfulChoices.mpr ⟨hq,hgood⟩,rfl⟩
      · intro h
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hq,hgood⟩ := mem_successfulChoices.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q,hq,rfl⟩,hgood⟩
    rw [Hset,Finset.card_image_of_injective _ (hinj f)]
  rw [he] at H
  exact H

/-- Signed-core catalogue construction: prepare all disjoint local matching
families, enlarge each by partner edges, and mark all forms simultaneously.
Every retained successful choice has a certified actual partner enlargement. -/
theorem signed_prepare_catalogue {ell : ℕ} [NeZero ell]
    (X Y Z : Finset G) (param : Fin ell→G×G) (ε β : ℝ) (D : ℕ)
    (hβ : 0<β) (hβ1 : β≤1) (hmass : 2*(ell:ℝ)*β≤1) (hn : 0<Fintype.card G)
    (choices : F→Finset Q) (M : F→Q→Finset (CoreEdge G)) (R S : F→Q→AbsPiece G G)
    (N B m : ℕ) (hm : β*(Fintype.card G:ℝ)≤m)
    (hM : ∀ f q, q∈choices f → CorePerfect X Y Z
      (restrictedBadEdges (partnerBadEdges X Y Z param ε) D) (R f q) (M f q))
    (havoid : ∀ f q, q∈choices f → Disjoint (signedPieceVerts (R f q))
      (badPartnerVertices (partnerBadEdges X Y Z param ε) D))
    (hR : ∀ f q, q∈choices f → (signedPieceVerts (R f q)).card≤N)
    (hS : ∀ f q, q∈choices f → (signedPieceVerts (S f q)).card≤B)
    (hRd : ∀ f q, q∈choices f → ∀ r, r∈choices f → q≠r → (R f q).disj (R f r))
    (hg : 2*(N:ℝ)+B<ε*(ell:ℝ)/4)
    (hroom : ∀ f, m+(ell+1)*(2*N*m)<(choices f).card)
    (hbudget : (ell:ℝ)*3*β+(Fintype.card F:ℝ)*Real.exp (-(β^(2*N+1)*(Fintype.card G:ℝ))/8)<1) :
    ∃ (ω : Marking (PartnerVertex G) (Fin ell)) (s : F→Finset Q)
      (idx : F→Q→CoreEdge G→Fin ell) (A : F→Q→LocalMark (PartnerVertex G) (Fin ell)),
      (∀ i j, ((retainedPairs ω i (signedPartnerPairs X Y Z (param i).1 (param i).2 j)).card:ℝ)≤β*(Fintype.card G:ℝ)) ∧
      (∀ f, s f⊆choices f ∧ β^(2*N+1)*(Fintype.card G:ℝ)/2≤((s f).card:ℝ)) ∧
      (∀ f q, q∈s f→PartnerEnlarged (indexedPartnerPerm param) signedEdgeVerts
        (M f q) (signedPieceVerts (R f q)) (signedPieceVerts (S f q))
        (partnerGoodIndices X Y Z param ε) (idx f q) (A f q) ∧ goodLocal ω (A f q)) ∧
      ∀ f q, q∈s f→∀ r, r∈s f→q≠r→Disjoint (A f q).vertices (A f r).vertices := by
  classical
  have hex (f : F) := signed_many_partner_enlarged X Y Z param ε D (choices f) (M f) (R f) (S f) N B m
    (hM f) (havoid f) (hR f) (hS f) (hRd f) hg (hroom f)
  choose s idx A H using hex
  have hc (f : F) : β*(Fintype.card G:ℝ)≤(s f).card := by rw [(H f).2.1]; exact hm
  have hsz (f : F) (q : Q) (hq : q∈s f) : (A f q).vertices.card≤2*N :=
    ((H f).2.2.1 q hq).2.2.2.2.1.trans (Nat.mul_le_mul_left 2 (hR f q ((H f).1 hq)))
  obtain ⟨ω,hω,hforms⟩ := signed_marked_catalogue X Y Z param β hβ hβ1 hmass hn N s A hc hsz
    (fun f => (H f).2.2.2) hbudget
  let T (f : F) := successfulChoices (s f) (A f) ω
  refine ⟨ω,T,idx,A,hω,?_,?_,?_⟩
  · intro f
    exact ⟨(Finset.filter_subset _ _).trans (H f).1,hforms f⟩
  · intro f q hq
    obtain ⟨hq,hgood⟩ := mem_successfulChoices.mp hq
    exact ⟨(H f).2.2.1 q hq,hgood⟩
  · intro f q hq r hr hne
    exact (H f).2.2.2 q (mem_successfulChoices.mp hq).1 r (mem_successfulChoices.mp hr).1 hne

end DenseCyclicSums
