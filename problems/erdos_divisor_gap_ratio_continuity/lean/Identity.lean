module

public import problems.erdos_divisor_gap_ratio_continuity.lean.Def
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open MeasureTheory Set Finset
open Occupancy
namespace GapRatio
noncomputable section
set_option maxHeartbeats 500000

def expGapSum (r:ℝ) : List ℝ→ℝ
  | [] => 0
  | [_] => 0
  | a::b::l => Real.exp (-r*(b-a))+expGapSum r (b::l)

def poweredGapSum (r:ℝ) : List ℕ→ℝ
  | [] => 0
  | [_] => 0
  | a::b::l => ((a:ℝ)/b)^r+poweredGapSum r (b::l)

def meanDivisorRatio (r:ℝ) (n:ℕ) : ℝ :=
  poweredGapSum r n.divisors.sort / (n.divisors.card:ℝ)

theorem kernel_tail_integral (r a b:ℝ) (hr:0<r) (hab:a≤b) :
    (∫ x in Ici b,kernel r a x)=Real.exp (-r*(b-a))/r := by
  have he : ∫ x in Ici b,kernel r a x =
      ∫ x in Ici b,Real.exp (r*a)*Real.exp (-r*x) := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    have H : a≤x := hab.trans hx
    simp [kernel,H,←Real.exp_add]
    ring
  rw [he,integral_Ici_eq_integral_Ioi,integral_const_mul,integral_exp_mul_Ioi (by linarith : -r<0)]
  rw [show -r*(b-a)=r*a+(-r*b) by ring,Real.exp_add]
  ring

theorem kernel_interval_integral (r a b:ℝ) (hr:0<r) (hab:a≤b) :
    (∫ x in Ico a b,kernel r a x)=(1-Real.exp (-r*(b-a)))/r := by
  rw [←intervalIntegral.integral_Ici_sub_Ici (kernel_integrable r a hr).integrableOn hab,
    kernel_tail_integral r a a hr le_rfl,kernel_tail_integral r a b hr hab]
  simp [sub_div]

theorem envelope_cons_cons (r a b:ℝ) (l:List ℝ) (hr:0<r) (hab:a≤b)
    (hbl:(b::l).Pairwise (·≤·)) :
    envelope r (a::b::l).toFinset =
      fun x=>(Ico a b).indicator (kernel r a) x+envelope r (b::l).toFinset x := by
  classical
  funext x
  rw [List.toFinset_cons,envelope_insert]
  have hge : ∀ c∈(b::l).toFinset,b≤c := by
    intro c hc
    rcases List.mem_cons.mp (List.mem_toFinset.mp hc) with rfl|hc
    · exact le_rfl
    · exact (List.pairwise_cons.mp hbl).1 c hc
  by_cases hx:x<b
  · have hzero : envelope r (b::l).toFinset x=0 := by
      apply le_antisymm _ (envelope_nonneg _ _ _)
      apply envelope_le _ _ _ _ le_rfl
      intro c hc
      have hh : ¬c≤x := fun h=>not_lt_of_ge ((hge c hc).trans h) hx
      simp [kernel,hh]
    rw [hzero,max_eq_left (kernel_nonneg _ _ _),add_zero]
    by_cases h:a≤x
    · exact (Set.indicator_of_mem (show x∈Ico a b from ⟨h,hx⟩) _).symm
    · simp [Set.indicator,Set.mem_Ico,kernel,h]
  · have hbx:b≤x := le_of_not_gt hx
    have hka : kernel r a x≤kernel r b x := by
      simp [kernel,hab.trans hbx,hbx]
      nlinarith
    have hkb := kernel_le_envelope r (b::l).toFinset b x (by simp)
    rw [max_eq_right (hka.trans hkb)]
    have hi : x∉Ico a b := fun H=>hx H.2
    rw [Set.indicator_of_notMem hi,zero_add]

theorem envelope_sorted_integral (r:ℝ) (hr:0<r) (l:List ℝ) (hs:l.Pairwise (·≤·)) :
    r*(∫ x,envelope r l.toFinset x)=(l.length:ℝ)-expGapSum r l := by
  classical
  induction l with
  | nil => simp [expGapSum]
  | cons a l ih =>
    cases l with
    | nil =>
      have he : envelope r ([a]:List ℝ).toFinset=kernel r a := by
        funext x
        rw [List.toFinset_cons,List.toFinset_nil,envelope_insert,envelope_empty,max_eq_left (kernel_nonneg _ _ _)]
      rw [he,integral_kernel _ _ hr]
      simp only [List.length_cons,List.length_nil,Nat.zero_add,expGapSum,sub_zero]
      field_simp [hr.ne']
      norm_num
    | cons b l =>
      have hab := (List.pairwise_cons.mp hs).1 b (by simp)
      have hs' := (List.pairwise_cons.mp hs).2
      have H := ih hs'
      rw [envelope_cons_cons r a b l hr hab hs',
        integral_add ((kernel_integrable r a hr).integrableOn.integrable_indicator measurableSet_Ico)
          (envelope_integrable r (b::l).toFinset hr),
        integral_indicator measurableSet_Ico,kernel_interval_integral r a b hr hab,mul_add,H]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,expGapSum]
      field_simp [hr.ne']
      ring

theorem logb_gap_ratio (r:ℝ) (a b:ℕ) (ha:0<a) (hb:0<b) :
    Real.exp (-(r*Real.log 2)*(Real.logb 2 b-Real.logb 2 a))=((a:ℝ)/b)^r := by
  have ha0:(0:ℝ)<a := by exact_mod_cast ha
  have hb0:(0:ℝ)<b := by exact_mod_cast hb
  rw [Real.rpow_def_of_pos (div_pos ha0 hb0),Real.log_div ha0.ne' hb0.ne']
  unfold Real.logb
  congr 1
  field_simp [Real.log_pos (by norm_num : (1:ℝ)<2) |>.ne']
  ring

theorem expGapSum_map_logb (r:ℝ) (l:List ℕ) (hl:∀ a∈l,0<a) :
    expGapSum (r*Real.log 2) (l.map (fun d:ℕ=>Real.logb 2 (d:ℝ)))=poweredGapSum r l := by
  induction l with
  | nil => simp [expGapSum,poweredGapSum]
  | cons a l ih =>
    cases l with
    | nil => simp [expGapSum,poweredGapSum]
    | cons b l =>
      simp only [List.map_cons,expGapSum,poweredGapSum]
      rw [logb_gap_ratio r a b (hl a (by simp)) (hl b (by simp))]
      congr 1
      exact ih (fun d hd=>hl d (by simp [hd]))

theorem ratioDeficit_eq_one_sub_mean (r:ℝ) (hr:0<r) (n:ℕ) (hn:0<n) :
    ratioDeficit r n=1-meanDivisorRatio r n := by
  classical
  let l:=n.divisors.sort
  let L:=l.map (fun d:ℕ=>Real.logb 2 (d:ℝ))
  have hlpos : ∀ a∈l,0<a := fun a ha=>Nat.pos_of_mem_divisors ((Finset.mem_sort (·≤·)).mp ha)
  have hsort : L.Pairwise (·≤·) := by
    unfold L
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (Finset.pairwise_sort n.divisors (·≤·))
    intro a b ha hb h
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hlpos a ha) (by exact_mod_cast h)
  have hcent : L.toFinset=divisorCenters n := by
    ext x
    simp [L,l,divisorCenters,List.mem_toFinset,Finset.mem_sort]
  have hlen : L.length=n.divisors.card := by simp [L,l]
  have he:=envelope_sorted_integral (r*Real.log 2) (ratioRate_pos r hr) L hsort
  rw [hcent,hlen,show expGapSum (r*Real.log 2) L=poweredGapSum r l from expGapSum_map_logb r l hlpos] at he
  unfold ratioDeficit meanDivisorRatio
  change _=1-poweredGapSum r l/(n.divisors.card:ℝ)
  have hc : (0:ℝ)<n.divisors.card := by exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩⟩
  rw [he,sub_div,div_self hc.ne']

#print axioms ratioDeficit_eq_one_sub_mean
end
end GapRatio

