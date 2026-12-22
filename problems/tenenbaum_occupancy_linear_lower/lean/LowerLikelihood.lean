module
public import problems.tenenbaum_occupancy_linear_lower.lean.TiltBits
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeTransfer
@[expose] public section
open Finset ErdosHall MeasureTheory
open scoped BigOperators Classical ENNReal
namespace Occupancy
noncomputable section

/-- Prefix masks in the two finite models, with identical coordinate sets. -/
def prefixTilt {P:Finset ℕ} (S:Finset P) (ω:TiltBits P) : Finset P :=
  S.filter (tiltChosen ω)
def prefixPrime {P:Finset ℕ} (S:Finset P) (ω:PrimeBits P) : Finset P :=
  S.filter (chosen ω)

theorem prefixTilt_mass (P:Finset ℕ) (hp:∀i:P, 1 ≤ i.val)
    (S A:Finset P) (hA:A⊆S) :
    eventProb (univ.filter (fun ω:TiltBits P=>prefixTilt S ω=A)) =
      ∏ i∈S, (if i∈A then 2/((i.val:ℝ)+1) else 1-2/((i.val:ℝ)+1)) := by
  let C (i:P) : Finset (Fin (i.val+1)) :=
    if i∈S then if i∈A then tiltYes i.val else tiltNo i.val else univ
  have he:univ.filter (fun ω:TiltBits P=>prefixTilt S ω=A)=box (fun i:P=>Fin (i.val+1)) C := by
    ext ω
    simp only [mem_filter,mem_univ,true_and,box]
    constructor
    · intro he i
      have hh:i∈prefixTilt S ω ↔ i∈A:=by rw [he]
      simp only [prefixTilt,mem_filter,tiltChosen] at hh
      by_cases hi:i∈S
      · by_cases ha:i∈A
        · simp only [C,hi,ha,ite_true,tiltYes,mem_filter,mem_univ,true_and]
          exact (hh.mpr ha).2
        · simp only [C,hi,ha,ite_true,ite_false,tiltNo,mem_sdiff,mem_univ,true_and,tiltYes,mem_filter]
          exact fun h=>ha (hh.mp ⟨hi,h⟩)
      · simp [C,hi]
    · intro hh
      ext i
      specialize hh i
      by_cases hi:i∈S
      · by_cases ha:i∈A
        · simp [prefixTilt,hi,ha,tiltChosen]
          have hh' : (ω i).val<2:=by simpa only [C,hi,ha,ite_true,tiltYes,mem_filter,mem_univ,true_and] using hh
          omega
        · simp only [C,hi,ha,ite_true,ite_false,tiltNo,mem_sdiff,mem_univ,true_and,tiltYes,mem_filter] at hh
          simp [prefixTilt,hi,ha,tiltChosen,hh]
      · simp [prefixTilt,hi,show i∉A from fun h=>hi (hA h)]
  rw [he,box_probability]
  rw [←prod_subset (subset_univ S) (fun i _ hi=>show eventProb (C i)=1 by simp [C,hi,eventProb,Fintype.card_fin];positivity)]
  apply prod_congr rfl
  intro i hi
  by_cases ha:i∈A <;> simp [C,hi,ha,tiltYes_mass (hp i),tiltNo_mass (hp i)]

theorem prefixPrime_mass (P:Finset ℕ) (hp:∀i:P, 1 ≤ i.val)
    (S A:Finset P) (hA:A⊆S) :
    eventProb (univ.filter (fun ω:PrimeBits P=>prefixPrime S ω=A)) =
      ∏ i∈S, (if i∈A then 1/(i.val:ℝ) else 1-1/(i.val:ℝ)) := by
  let C (i:P) : Finset (Fin i.val) :=
    if i∈S then if i∈A then localYes i.val else localNo i.val else univ
  have he:univ.filter (fun ω:PrimeBits P=>prefixPrime S ω=A)=box (fun i:P=>Fin i.val) C := by
    ext ω
    simp only [mem_filter,mem_univ,true_and,box]
    constructor
    · intro he i
      have hh:i∈prefixPrime S ω ↔ i∈A:=by rw [he]
      simp only [prefixPrime,mem_filter,chosen] at hh
      by_cases hi:i∈S
      · by_cases ha:i∈A
        · simp only [C,hi,ha,ite_true,localYes,mem_filter,mem_univ,true_and]
          exact (hh.mpr ha).2
        · simp only [C,hi,ha,ite_true,ite_false,localNo,mem_sdiff,mem_univ,true_and,localYes,mem_filter]
          exact fun h=>ha (hh.mp ⟨hi,h⟩)
      · simp [C,hi]
    · intro hh
      ext i
      specialize hh i
      by_cases hi:i∈S
      · by_cases ha:i∈A
        · simp [prefixPrime,hi,ha,chosen]
          simpa only [C,hi,ha,ite_true,localYes,mem_filter,mem_univ,true_and] using hh
        · simp only [C,hi,ha,ite_true,ite_false,localNo,mem_sdiff,mem_univ,true_and,localYes,mem_filter] at hh
          simp [prefixPrime,hi,ha,chosen,hh]
      · simp [prefixPrime,hi,show i∉A from fun h=>hi (hA h)]
  rw [he,box_probability]
  have hpos:∀ i:P,(i.val:ℝ)≠0:=fun i=>by exact_mod_cast (show i.val≠0 by have:=hp i;omega)
  rw [←prod_subset (subset_univ S) (fun i _ hi=>show eventProb (C i)=1 by simp [C,hi,eventProb,Fintype.card_fin,hpos i])]
  apply prod_congr rfl
  intro i hi
  by_cases ha:i∈A <;> simp [C,hi,ha,localYes_mass (hp i),localNo_mass (hp i)]

def likelihoodFactor (P:Finset ℕ) (S A:Finset P) : ℝ :=
  (∏ i∈S,(1+1/(i.val:ℝ)))*(1/2:ℝ)^A.card

theorem prefix_likelihood (P:Finset ℕ) (hp:∀ i:P, 1 ≤ i.val)
    (S A:Finset P) (hA:A⊆S) :
    eventProb (univ.filter (fun ω:PrimeBits P=>prefixPrime S ω=A)) =
      likelihoodFactor P S A*eventProb (univ.filter (fun ω:TiltBits P=>prefixTilt S ω=A)) := by
  rw [prefixPrime_mass P hp _ _ hA,prefixTilt_mass P hp _ _ hA,likelihoodFactor]
  have hcount:∏i∈S,(if i∈A then (1/2:ℝ) else 1)=(1/2:ℝ)^A.card := by
    rw [←prod_filter,show S.filter (·∈A)=A by ext i; simp [hA]]
    simp
  rw [←hcount,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hp0 : (0:ℝ) < i.val := by exact_mod_cast (show 0 < i.val by have:=hp i;omega)
  have hp1:(0:ℝ)<(i.val:ℝ)+1:=by positivity
  by_cases hi:i∈A <;> simp only [hi,ite_true,ite_false] <;> field_simp [hp0.ne',hp1.ne']; ring

/-- Decompose event probabilities by a finite collection of mask values. -/
theorem mask_event_sum {Ω ι:Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] (f:Ω→ι) (G:Finset ι) :
    eventProb (univ.filter (fun ω=>f ω∈G))=
      ∑ A∈G,eventProb (univ.filter (fun ω=>f ω=A)) := by
  have he:univ.filter (fun ω=>f ω∈G)=G.biUnion (fun A=>univ.filter (fun ω=>f ω=A)):=by
    ext ω
    simp only [mem_filter,mem_univ,true_and,mem_biUnion]
    exact ⟨fun h=>⟨f ω,h,rfl⟩,fun ⟨a,ha,he⟩=>he.symm ▸ ha⟩
  rw [he]
  unfold eventProb
  rw [←sum_div,←Nat.cast_sum,card_biUnion]
  intro a _ b _ hab
  change Disjoint (univ.filter (fun ω:Ω=>f ω=a)) (univ.filter (fun ω:Ω=>f ω=b))
  rw [disjoint_left]
  intro ω ha hb
  exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

theorem prefix_likelihood_event (P:Finset ℕ) (hp:∀ i:P, 1 ≤ i.val)
    (S:Finset P) (G:Finset (Finset P)) (c:ℝ)
    (hG:∀A∈G,A⊆S) (hc:∀A∈G,c≤likelihoodFactor P S A) :
    c*eventProb (univ.filter (fun ω:TiltBits P=>prefixTilt S ω∈G))≤
      eventProb (univ.filter (fun ω:PrimeBits P=>prefixPrime S ω∈G)) := by
  rw [mask_event_sum (prefixTilt S),mask_event_sum (prefixPrime S),mul_sum]
  apply sum_le_sum
  intro A hA
  rw [prefix_likelihood P hp S A (hG A hA)]
  exact mul_le_mul_of_nonneg_right (hc A hA) (eventProb_nonneg _)

theorem eventProb_disjoint_union {Ω:Type*} [Fintype Ω] [DecidableEq Ω]
    (G:ℕ→Finset Ω) (N:ℕ) (hG:Pairwise (fun i j=>Disjoint (G i) (G j))) :
    eventProb ((range (N+1)).biUnion G)=∑ j∈range (N+1),eventProb (G j) := by
  unfold eventProb
  rw [←sum_div,←Nat.cast_sum,card_biUnion (fun i _ j _ hij=>hG hij)]

/-- Finite disjoint stopped-event likelihood comparison. -/
theorem stopped_likelihood {Ω Ω':Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype Ω'] [DecidableEq Ω']
    (E:ℕ→Finset Ω) (F:ℕ→Finset Ω') (N:ℕ) (c:ℝ)
    (hE:Pairwise (fun i j=>Disjoint (E i) (E j)))
    (hF:Pairwise (fun i j=>Disjoint (F i) (F j)))
    (hcomp:∀j≤N,c*eventProb (F j)≤eventProb (E j)) :
    c*eventProb ((range (N+1)).biUnion F)≤eventProb ((range (N+1)).biUnion E) := by
  rw [eventProb_disjoint_union E N hE,eventProb_disjoint_union F N hF,mul_sum]
  exact sum_le_sum (fun j hj=>hcomp j (by have:=mem_range.mp hj;omega))

#print axioms prefix_likelihood
#print axioms prefix_likelihood_event
#print axioms stopped_likelihood
#print axioms prefixTilt_mass
#print axioms prefixPrime_mass
end
end Occupancy

