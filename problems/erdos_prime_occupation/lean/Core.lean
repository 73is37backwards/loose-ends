module
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeTransfer
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.MertensCore
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF

@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

/-- Number of selected primes at most p; for a selected prime this is its one-based rank. -/
def rankLE (A:Finset ℕ) (p:ℕ) : ℕ := (A.filter (·≤p)).card

def hit (A:Finset ℕ) (p:ℕ) : Prop :=
  (rankLE A p:ℝ) < Real.log (Real.log p) ∧ Real.log (Real.log p) < (rankLE A p:ℝ)+1

def hitSet (A:Finset ℕ) : Finset ℕ := A.filter (hit A)

def primeOccupation (n:ℕ) : ℕ := (hitSet n.primeFactors).card

def partialOccupation (A:Finset ℕ) (N:ℕ) : ℕ :=
  (hitSet A |>.filter (fun p=>rankLE A p≤N)).card

def hitsAt (A:Finset ℕ) (k:ℕ) : Prop :=
  ∃ p∈A, rankLE A p = k ∧ hit A p

def rankHits (A:Finset ℕ) (N:ℕ) : Finset ℕ := (Icc 1 N).filter (hitsAt A)

def halfNormalCDF (t:ℝ) : ℝ := (gaussianReal 0 1).real {x:ℝ | |x|≤t}

def occupationNormalized (n:ℕ) : ℝ :=
  (primeOccupation n:ℝ)/Real.sqrt (Real.log (Real.log n))

def empiricalOccupationCDF (X:ℕ) (t:ℝ) : ℝ :=
  (((Icc 1 X).filter (fun n=>occupationNormalized n≤t)).card:ℝ)/X

/-- Literal distribution question in Erdős (1979), printed p.77, Eq.(4). -/
def HalfNormalOccupationLaw : Prop :=
  ∀ t:ℝ,Tendsto (fun X:ℕ=>empiricalOccupationCDF X t) atTop (𝓝 (halfNormalCDF t))

theorem rankLE_pos {A:Finset ℕ} {p:ℕ} (hp:p∈A) : 0<rankLE A p :=
  card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,le_rfl⟩⟩

theorem rankLE_strict {A:Finset ℕ} {p q:ℕ} (hq:q∈A) (hpq:p<q) :
    rankLE A p<rankLE A q := by
  unfold rankLE
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans hpq.le⟩
  intro he
  have H:q∈A.filter (·≤q):=mem_filter.mpr ⟨hq,le_rfl⟩
  rw [←he] at H
  exact (not_le_of_gt hpq) (mem_filter.mp H).2

theorem rankLE_injOn (A:Finset ℕ) : Set.InjOn (rankLE A) A := by
  intro p hp q hq he
  rcases lt_trichotomy p q with h|h|h
  · exact False.elim ((rankLE_strict hq h).ne he)
  · exact h
  · exact False.elim ((rankLE_strict hp h).ne he.symm)

theorem partialOccupation_eq_rankHits (A:Finset ℕ) (N:ℕ) :
    partialOccupation A N = (rankHits A N).card := by
  classical
  let S:Finset ℕ := (hitSet A).filter (fun p=>rankLE A p≤N)
  have he : S.image (rankLE A)=rankHits A N := by
    ext k
    simp only [mem_image,rankHits,mem_filter,mem_Icc,hitsAt,S,hitSet]
    constructor
    · rintro ⟨p,⟨⟨hp,hp'⟩,hN⟩,rfl⟩
      exact ⟨⟨rankLE_pos hp,hN⟩,p,hp,rfl,hp'⟩
    · rintro ⟨⟨_,hk⟩,p,hp,he,hp'⟩
      exact ⟨p,⟨⟨hp,hp'⟩,he ▸ hk⟩,he⟩
  change S.card=_
  rw [←he]
  symm
  apply card_image_of_injOn
  intro p hp q hq h
  have hpA:p∈A := by change p∈S at hp; simp only [S,hitSet,mem_filter] at hp; exact hp.1.1
  have hqA:q∈A := by change q∈S at hq; simp only [S,hitSet,mem_filter] at hq; exact hq.1.1
  exact rankLE_injOn A hpA hqA h

theorem rank_restrict_eq (A P:Finset ℕ) {p:ℕ} (hP:∀ q∈A,q≤p→q∈P) :
    rankLE (A∩P) p=rankLE A p := by
  unfold rankLE
  congr 1
  ext q; simp only [mem_filter,mem_inter]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hP q h.1 h.2⟩,h.2⟩⟩

/-- The probability target event depends only on prime factors whose log-log
coordinate lies below the top endpoint of its window. -/
theorem hitsAt_restrict (A P:Finset ℕ) (k:ℕ)
    (hP:∀ p∈A,Real.log (Real.log p)<(k:ℝ)+1 → p∈P)
    (hprime:∀ p∈A,p.Prime) :
    hitsAt (A∩P) k ↔ hitsAt A k := by
  have hr (p:ℕ) (hp:p∈A) (hlog:Real.log (Real.log p)<(k:ℝ)+1) :
      rankLE (A∩P) p=rankLE A p := by
    apply rank_restrict_eq
    intro q hq hqp
    have hq2 := (hprime q hq).two_le
    have hlq : 0<Real.log q := Real.log_pos (by exact_mod_cast (show 1<q by omega))
    have hlogq : Real.log (Real.log q)≤Real.log (Real.log p) :=
      Real.log_le_log hlq (Real.log_le_log (by exact_mod_cast (hprime q hq).pos) (by exact_mod_cast hqp))
    exact hP q hq (hlogq.trans_lt hlog)
  constructor
  · rintro ⟨p,hp,hk,hl⟩
    have hpA := (mem_inter.mp hp).1
    unfold hit at hl
    have hlog : Real.log (Real.log p)<(k:ℝ)+1 := by simpa [hk] using hl.2
    have H:=hr p hpA hlog
    exact ⟨p,hpA,H ▸ hk,by simpa only [hit,←H] using hl⟩
  · rintro ⟨p,hp,hk,hl⟩
    unfold hit at hl
    have hlog : Real.log (Real.log p)<(k:ℝ)+1 := by simpa [hk] using hl.2
    have H:=hr p hp hlog
    exact ⟨p,mem_inter.mpr ⟨hp,hP p hp hlog⟩,H.symm ▸ hk,by simpa only [hit,H] using hl⟩

theorem partialOccupation_restrict (A P:Finset ℕ) (N:ℕ)
    (hP:∀ p∈A,Real.log (Real.log p)<(N:ℝ)+1 → p∈P)
    (hprime:∀ p∈A,p.Prime) :
    partialOccupation (A∩P) N=partialOccupation A N := by
  rw [partialOccupation_eq_rankHits,partialOccupation_eq_rankHits]
  congr 1
  ext k
  simp only [rankHits,mem_filter,mem_Icc]
  by_cases hk:1≤k ∧ k≤N
  · simp only [hk,true_and]
    apply hitsAt_restrict _ _ _ _ hprime
    intro p hp hl
    exact hP p hp (hl.trans_le (by exact_mod_cast Nat.add_le_add_right hk.2 1))
  · simp [hk]

#print axioms partialOccupation_eq_rankHits
#print axioms partialOccupation_restrict
end
end PrimeOccupation

