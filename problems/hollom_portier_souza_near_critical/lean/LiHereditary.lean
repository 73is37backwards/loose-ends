module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic
@[expose] public section

namespace RLONearCritical
open Finset
open scoped BigOperators Classical
noncomputable section

def liSign (s:Bool):ℝ:=if s then 1 else -1

def liSum {ι:Type*} [Fintype ι] (w:ι→ℝ)(s:ι→Bool):ℝ:=
  ∑ i,liSign (s i)*w i

/-- Distance at most one from the horizontal segment [−1,1]. -/
def LiStadium (A B:ℝ):Prop:=
  ∃ t:ℝ,-1≤t ∧ t≤1 ∧ (A-t)^2+B^2≤1

theorem li_stadium_midpoint {A₁ A₂ B₁ B₂:ℝ}
    (h₁:LiStadium A₁ B₁)(h₂:LiStadium A₂ B₂):
    LiStadium ((A₁+A₂)/2) ((B₁+B₂)/2):=by
  obtain ⟨t₁,ht₁,ht₁',hball₁⟩:=h₁
  obtain ⟨t₂,ht₂,ht₂',hball₂⟩:=h₂
  refine ⟨(t₁+t₂)/2,by linarith,by linarith,?_⟩
  nlinarith [sq_nonneg ((A₁-t₁)-(A₂-t₂)),sq_nonneg (B₁-B₂)]

def liExtend {ι:Type*}[DecidableEq ι] (D:Finset ι)(σ:↥D→Bool)(s:Bool)(i:ι):Bool:=
  if hi:i∈D then σ ⟨i,hi⟩ else s

/-- A common sign on all omitted labels splits off their sum exactly. -/
theorem li_extend_sum {ι:Type*}[Fintype ι][DecidableEq ι]
    (D:Finset ι)(w:ι→ℝ)(σ:↥D→Bool)(s:Bool):
    liSum w (liExtend D σ s)=
      liSign s*(∑ i∈univ\D,w i)+liSum (fun i:↥D=>w i.val) σ:=by
  unfold liSum
  rw [←sum_sdiff (subset_univ D),mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp [liExtend,(mem_sdiff.mp hi).2]
  · rw [←sum_attach D,←univ_eq_attach]
    apply sum_congr rfl
    intro i hi
    simp [liExtend,i.property]

theorem li_restrict_sum_midpoint {ι:Type*}[Fintype ι][DecidableEq ι]
    (D:Finset ι)(w:ι→ℝ)(σ:↥D→Bool):
    (liSum w (liExtend D σ true)+liSum w (liExtend D σ false))/2=
      liSum (fun i:↥D=>w i.val) σ:=by
  rw [li_extend_sum,li_extend_sum]
  simp [liSign]
  ring

/-- The geometric data used by Li's monotone sign-cube argument. The
absolute vertical chord sums are separately bounded for subfamilies
having one vertical sign, including zero components in either class. -/
structure LiConditions {ι:Type*}[Fintype ι](a b:ι→ℝ):Prop where
  horizontal_nonneg:∀ i,0≤a i
  all_stadium:∀ σ:ι→Bool,LiStadium (liSum a σ) (liSum b σ)
  displacement:∀ J:Finset ι,
    ((∀ i∈J,0≤b i)∨(∀ i∈J,b i≤0)) →
    0≤(∑ i∈J,|b i|) ∧ (∑ i∈J,|b i|)≤1/2 ∧
    2*(∑ i∈J,a i)≥1-Real.sqrt (1-(2*(∑ i∈J,|b i|))^2)

/-- Hereditary transfer: the parent stadium and displacement conditions
are retained by every indexed subfamily. For the stadium, average the
two full signings that assign opposite constant signs to all omitted
labels, cancelling all omitted chords. For the displacement conditions,
the subset is simply the same subset of original labels. -/
theorem li_conditions_restrict {ι:Type*}[Fintype ι][DecidableEq ι]
    (a b:ι→ℝ)(D:Finset ι)(h:LiConditions a b):
    LiConditions (fun i:↥D=>a i.val) (fun i:↥D=>b i.val):=by
  refine ⟨fun i=>h.horizontal_nonneg i.val,?_ ,?_⟩
  · intro σ
    have H:=li_stadium_midpoint (h.all_stadium (liExtend D σ true))
      (h.all_stadium (liExtend D σ false))
    rw [li_restrict_sum_midpoint,li_restrict_sum_midpoint] at H
    exact H
  · intro J hJ
    let K:Finset ι:=J.image Subtype.val
    have hK:(∀ i∈K,0≤b i)∨(∀ i∈K,b i≤0):=by
      rcases hJ with hp|hn
      · left
        intro i hi
        obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
        exact hp j hj
      · right
        intro i hi
        obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
        exact hn j hj
    have ha:(∑ i∈K,a i)=∑ j∈J,a j.val:=by
      unfold K
      rw [sum_image (fun _ _ _ _ hh=>Subtype.val_injective hh)]
    have hb:(∑ i∈K,|b i|)=∑ j∈J,|b j.val|:=by
      unfold K
      rw [sum_image (fun _ _ _ _ hh=>Subtype.val_injective hh)]
    have H:=h.displacement K hK
    rw [ha,hb] at H
    exact H

/-- The horizontal coordinate of the chord sum is minus the weighted
horizontal sum. At least one anchor sign gives squared norm at most one. -/
def LiAdmissible {ι:Type*}[Fintype ι](a b:ι→ℝ)(σ:ι→Bool):Prop:=
  ∃ s:Bool,(liSum a σ-liSign s)^2+(liSum b σ)^2≤1

def liAdmissibleCount {ι:Type*}[Fintype ι][DecidableEq ι](a b:ι→ℝ):ℕ:=
  (univ.filter (LiAdmissible a b)).card

/-- Mulong Li, Hexagon:2612.00796v1, Proposition4.2, proof by monotone
matching (Lemma4.1) and four-combination blocks. The geometric inputs
are precisely Lemmas3.2 and 3.3, which are isolated as LiConditions.
This interface, established in LiCount, counts paired signings, BEFORE selection of the anchor
sign. The deletion transfer above is a theorem, not part of this interface. -/
def LiCountingPremise:Prop:=
  ∀ (ι:Type) [Fintype ι] [DecidableEq ι] (a b:ι→ℝ),LiConditions a b →
    Fintype.card (ι→Bool)≤2*liAdmissibleCount a b

theorem li_counting_restrict (hCount:LiCountingPremise)
    {ι:Type}[Fintype ι][DecidableEq ι](a b:ι→ℝ)(D:Finset ι)(h:LiConditions a b):
    Fintype.card (↥D→Bool)≤2*liAdmissibleCount (fun i:↥D=>a i.val) (fun i:↥D=>b i.val):=
  hCount (↥D) (fun i=>a i.val) (fun i=>b i.val) (li_conditions_restrict a b D h)

/-- Setting omitted weights to zero allows us to keep the whole sign cube. -/
def liMask {ι:Type*}[DecidableEq ι](D:Finset ι)(w:ι→ℝ)(i:ι):ℝ:=
  if i∈D then w i else 0

theorem li_mask_sum {ι:Type*}[Fintype ι][DecidableEq ι]
    (D:Finset ι)(w:ι→ℝ)(σ:ι→Bool):
    liSum (liMask D w) σ=liSum (fun i:↥D=> w i.val) (fun i:↥D=>σ i.val):=by
  unfold liSum
  rw [←sum_sdiff (subset_univ D)]
  have H:(∑ i∈univ\D,liSign (σ i)*liMask D w i)=0:=by
    apply sum_eq_zero
    intro i hi
    simp [liMask,(mem_sdiff.mp hi).2]
  rw [H,zero_add,←sum_attach D,←univ_eq_attach]
  apply sum_congr rfl
  intro i hi
  simp [liMask,i.property]

theorem li_conditions_mask {ι:Type*}[Fintype ι][DecidableEq ι]
    (a b:ι→ℝ)(D:Finset ι)(h:LiConditions a b):
    LiConditions (liMask D a) (liMask D b):=by
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases hi:i∈D
    · simp [liMask,hi,h.horizontal_nonneg i]
    · simp [liMask,hi]
  · intro σ
    rw [li_mask_sum,li_mask_sum]
    exact (li_conditions_restrict a b D h).all_stadium (fun i=>σ i.val)
  · intro J hJ
    have Hsign:(∀ i∈J∩D,0≤b i)∨(∀ i∈J∩D,b i≤0):=by
      rcases hJ with hp|hn
      · left
        intro i hi
        have H:=hp i (mem_inter.mp hi).1
        simpa [liMask,(mem_inter.mp hi).2] using H
      · right
        intro i hi
        have H:=hn i (mem_inter.mp hi).1
        simpa [liMask,(mem_inter.mp hi).2] using H
    have Ha:(∑ i∈J,liMask D a i)=∑ i∈J∩D,a i:=by
      rw [←filter_mem_eq_inter,sum_filter]
      rfl
    have Hb:(∑ i∈J,|liMask D b i|)=∑ i∈J∩D,|b i|:=by
      rw [←filter_mem_eq_inter,sum_filter]
      apply sum_congr rfl
      intro i hi
      by_cases hmem:i∈D <;> simp [liMask,hmem]
    rw [Ha,Hb]
    exact h.displacement (J∩D) Hsign

theorem li_counting_mask (hCount:LiCountingPremise)
    {ι:Type}[Fintype ι][DecidableEq ι](a b:ι→ℝ)(D:Finset ι)(h:LiConditions a b):
    Fintype.card (ι→Bool)≤2*liAdmissibleCount (liMask D a) (liMask D b):=
  hCount ι _ _ (li_conditions_mask a b D h)

#print axioms li_stadium_midpoint
#print axioms li_conditions_restrict
#print axioms li_counting_restrict
#print axioms li_counting_mask

end
end RLONearCritical
