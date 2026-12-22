module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeBits
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshCandidate
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open ErdosHall
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

def restrictBits {P Q:Finset ℕ} (h:P⊆Q) (ω:PrimeBits Q) : PrimeBits P :=
  fun i=>ω ⟨i.val,h i.property⟩

def freshBits {P Q:Finset ℕ} (ω:PrimeBits Q) : PrimeBits (Q\P) :=
  restrictBits Finset.sdiff_subset ω

def splitBits {P Q:Finset ℕ} (h:P⊆Q) :
    PrimeBits Q ≃ PrimeBits P × PrimeBits (Q\P) where
  toFun ω := (restrictBits h ω,freshBits (P:=P) ω)
  invFun x i := if hi:i.val∈P then x.1 ⟨i.val,hi⟩ else x.2 ⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,hi⟩⟩
  left_inv ω := by
    funext i
    dsimp [restrictBits,freshBits]
    split <;> rfl
  right_inv x := by
    apply Prod.ext
    · funext i
      simp [restrictBits,i.property]
    · funext i
      have hi:= (Finset.mem_sdiff.mp i.property).2
      simp [freshBits,restrictBits,hi]

theorem eventProb_map_equiv {α β:Type*} [Fintype α] [Fintype β]
    (e:α≃β) (E:Finset α) : eventProb (E.map e.toEmbedding)=eventProb E := by
  unfold eventProb
  rw [Finset.card_map,Fintype.card_congr e]

def fiberEvent {α β:Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A:Finset α) (F:α→Finset β) : Finset (α×β) :=
  A.biUnion (fun x=>(F x).image (Prod.mk x))

theorem mem_fiberEvent {α β:Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A:Finset α} {F:α→Finset β} {x:α×β} :
    x∈fiberEvent A F ↔ x.1∈A ∧ x.2∈F x.1 := by
  simp only [fiberEvent,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨a,ha,b,hb,hx⟩
    rw [←hx]
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨x.1,ha,x.2,hb,Prod.ext rfl rfl⟩

theorem fiberEvent_prob {α β:Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A:Finset α) (F:α→Finset β) :
    eventProb (fiberEvent A F)=(∑ x∈A,eventProb (F x))/(Fintype.card α:ℝ) := by
  classical
  have hd : (↑A:Set α).PairwiseDisjoint (fun x=>(F x).image (Prod.mk x)) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨u,hu,hu'⟩:=Finset.mem_image.mp ha
    obtain ⟨v,hv,hv'⟩:=Finset.mem_image.mp hb
    exact hxy (congrArg Prod.fst (hu'.trans hv'.symm))
  unfold fiberEvent eventProb
  rw [Finset.card_biUnion hd,Fintype.card_prod,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div]
  have hcard : ∀ x:α, ((F x).image (Prod.mk x)).card=(F x).card :=
    fun x=>Finset.card_image_of_injective _ (fun u v h=>congrArg Prod.snd h)
  simp_rw [hcard]
  rw [div_div]
  congr 1
  ring

/-- Probability of the next failure event, obtained by partitioning by the
old sample and averaging the fresh fibres. -/
theorem conditional_failure_bound {α β:Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β]
    (A B:Finset α) (F:α→Finset β) (ε γ:ℝ)
    (hγ:0≤γ) (_hγ1:γ≤1) (hbad:eventProb B≤ε)
    (hfail:∀ x∈A,x∉B→eventProb (F x)≤1-γ) :
    eventProb (fiberEvent A F)≤(1-γ)*eventProb A+γ*ε := by
  classical
  rw [fiberEvent_prob]
  have hcard : (0:ℝ)<Fintype.card α := by positivity
  have hle : ∀ x:α,eventProb (F x)≤1 := by
    intro x
    unfold eventProb
    exact (div_le_one₀ (by positivity)).2 (by exact_mod_cast Finset.card_le_univ (F x))
  have hpoint : ∀ x∈A,eventProb (F x)≤1-γ+γ*ind B x := by
    intro x hx
    by_cases h : x∈B
    · simp [ind,h]; linarith [hle x]
    · simpa [ind,h] using hfail x hx h
  have H := Finset.sum_le_sum hpoint
  apply (div_le_div_of_nonneg_right H hcard.le).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,add_div]
  rw [mul_comm (A.card:ℝ) (1-γ),mul_div_assoc,mul_div_assoc]
  have hh : (∑ x∈A,ind B x)/(Fintype.card α:ℝ)≤ε := by
    apply le_trans _ hbad
    rw [←expect_ind]
    unfold expect
    apply div_le_div_of_nonneg_right _ hcard.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun x _ _=>ind_nonneg B x)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hh hγ) _

/-- This is the exact finite-prime conditioning step used by the recurrence.
The bad past bound is unconditional. -/
theorem prime_failure_bound {P Q:Finset ℕ} (h:P⊆Q) (hp:∀ i : Q, 0 < i.val)
    (A B:Finset (PrimeBits P)) (F:PrimeBits P→Finset (PrimeBits (Q\P)))
    (ε γ:ℝ) (hγ:0≤γ) (hγ1:γ≤1) (hbad:eventProb B≤ε)
    (hfail:∀ x∈A,x∉B→eventProb (F x)≤1-γ)
    (N:Finset (PrimeBits Q))
    (hN:∀ ω∈N,restrictBits h ω∈A ∧ freshBits (P:=P) ω∈F (restrictBits h ω)) :
    eventProb N≤(1-γ)*eventProb A+γ*ε := by
  classical
  let : Nonempty (PrimeBits P) := ⟨fun i=>⟨0,hp ⟨i.val,h i.property⟩⟩⟩
  let : Nonempty (PrimeBits (Q\P)) := ⟨fun i=>⟨0,hp ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩⟩⟩
  have H := conditional_failure_bound A B F ε γ hγ hγ1 hbad hfail
  rw [←eventProb_map_equiv (splitBits h) N]
  apply le_trans _ H
  apply eventProb_mono
  intro z hz
  obtain ⟨ω,hω,rfl⟩ := Finset.mem_map.mp hz
  exact mem_fiberEvent.mpr (hN ω hω)

#print axioms splitBits
#print axioms conditional_failure_bound
#print axioms prime_failure_bound
end
end Occupancy

