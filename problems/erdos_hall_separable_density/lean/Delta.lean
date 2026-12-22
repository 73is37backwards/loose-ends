module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

@[expose] public section
namespace ErdosHall
open Finset
noncomputable section
local instance deltaPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Divisors with logarithms in a closed interval of length one. -/
def logWindow (n : ℕ) (t : ℝ) : Finset ℕ :=
  n.divisors.filter (fun d=>t≤Real.log (d:ℝ) ∧ Real.log (d:ℝ)≤t+1)

/-- The literal fixed-threshold version of Hooley's Δ concentration. -/
def LargeDelta (n H : ℕ) : Prop :=
  ∃ t : ℝ,H<(logWindow n t).card

theorem mem_logWindow {n d : ℕ} {t : ℝ} :
    d∈logWindow n t ↔ d∈n.divisors ∧ t≤Real.log (d:ℝ) ∧ Real.log (d:ℝ)≤t+1 := by
  simp [logWindow]

theorem three_ordered_of_card (s : Finset ℕ) (h : 3≤s.card) :
    ∃ a b c : ℕ,a∈s ∧ b∈s ∧ c∈s ∧ a<b ∧ b<c := by
  let f := s.orderEmbOfFin rfl
  let i : Fin s.card := ⟨0,by omega⟩
  let j : Fin s.card := ⟨1,by omega⟩
  let k : Fin s.card := ⟨2,by omega⟩
  refine ⟨f i,f j,f k,?_,?_,?_,?_,?_⟩
  · exact orderEmbOfFin_mem s rfl i
  · exact orderEmbOfFin_mem s rfl j
  · exact orderEmbOfFin_mem s rfl k
  · exact f.strictMono (show i<j from by change (0:ℕ)<1; decide)
  · exact f.strictMono (show j<k from by change (1:ℕ)<2; decide)

/-- If no three nontrivial divisors fit within logarithmic length 1/J, then
a unit logarithmic window has at most 2(J+1)+1 divisors. -/
theorem logWindow_card_bound (n J : ℕ) (hJ:0<J) (t : ℝ)
    (hNo : ∀ a b c : ℕ,a∈n.divisors → b∈n.divisors → c∈n.divisors →
      1<a → a<b → b<c → (1/(J:ℝ))≤Real.log (c:ℝ)-Real.log (a:ℝ)) :
    (logWindow n t).card≤2*(J+1)+1 := by
  let s := (logWindow n t).erase 1
  let f : ℕ→ℕ := fun d=>Nat.floor ((Real.log (d:ℝ)-t)*(J:ℝ))
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  have hslog (d : ℕ) (hd:d∈s) :
      d∈n.divisors ∧ t≤Real.log (d:ℝ) ∧ Real.log (d:ℝ)≤t+1 :=
    mem_logWindow.mp (mem_erase.mp hd).2
  have hnonneg (d : ℕ) (hd:d∈s) :
      0≤(Real.log (d:ℝ)-t)*(J:ℝ) :=
    mul_nonneg (sub_nonneg.mpr (hslog d hd).2.1) hJ'.le
  have hmap (d : ℕ) (hd:d∈s) : f d∈range (J+1) := by
    have H := Nat.floor_le (hnonneg d hd)
    have H1 : (Real.log (d:ℝ)-t)*(J:ℝ)≤J := by
      have hh := (hslog d hd).2.2
      nlinarith
    have H2 : f d≤J := by exact_mod_cast (H.trans H1)
    exact mem_range.mpr (by omega)
  have hcount (i : ℕ) (_hi:i∈range (J+1)) : (s.filter (fun d=>f d=i)).card≤2 := by
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,hab,hbc⟩ := three_ordered_of_card (s.filter (fun d=>f d=i)) (by omega)
    obtain ⟨has,haf⟩ := mem_filter.mp ha
    obtain ⟨hbs,hbf⟩ := mem_filter.mp hb
    obtain ⟨hcs,hcf⟩ := mem_filter.mp hc
    have hda := (hslog a has).1
    have hdb := (hslog b hbs).1
    have hdc := (hslog c hcs).1
    have ha1 : 1<a := by have := Nat.pos_of_mem_divisors hda; have := (mem_erase.mp has).1; omega
    have hlow : (f a:ℝ)≤(Real.log (a:ℝ)-t)*(J:ℝ) := Nat.floor_le (hnonneg a has)
    have hup : (Real.log (c:ℝ)-t)*(J:ℝ)<(f c:ℝ)+1 := Nat.lt_floor_add_one _
    rw [haf] at hlow
    rw [hcf] at hup
    have hspan : Real.log (c:ℝ)-Real.log (a:ℝ)<1/(J:ℝ) := by
      apply (lt_div_iff₀ hJ').2
      linarith
    exact (not_lt_of_ge (hNo a b c hda hdb hdc ha1 hab hbc)) hspan
  have H := card_le_mul_card_image_of_maps_to hmap 2 hcount
  simp at H
  have hW : (logWindow n t).card≤s.card+1 := by
    dsimp [s]
    by_cases h : 1∈logWindow n t
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]
      omega
  omega

theorem exists_log_bin_count (P : ℕ) (hP:0<P) :
    ∃ J:ℕ,0<J ∧ 1/(J:ℝ)<Real.log (1+1/(P:ℝ)) := by
  let δ := Real.log (1+1/(P:ℝ))
  have hδ:0<δ := by
    apply Real.log_pos
    have hP' : (0:ℝ)<P := by exact_mod_cast hP
    have : 0<(1:ℝ)/(P:ℝ) := by positivity
    linarith
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/δ)
  have H : 0<(J:ℝ) := (div_pos (by norm_num) hδ).trans hJ
  have H' : 0<J := by exact_mod_cast H
  refine ⟨J,H',?_⟩
  change 1/(J:ℝ)<δ
  apply (div_lt_iff₀ H).2
  have := (div_lt_iff₀ hδ).1 hJ
  nlinarith

theorem log_span_of_ratio {a c P : ℕ} (ha:0<a) (hc:0<c) (hP:0<P)
    (h:(P+1)*a<P*c) :
    Real.log (1+1/(P:ℝ))<Real.log (c:ℝ)-Real.log (a:ℝ) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hc' : (0:ℝ)<c := by exact_mod_cast hc
  have hP' : (0:ℝ)<P := by exact_mod_cast hP
  have hh : ((P:ℝ)+1)*a<(P:ℝ)*c := by exact_mod_cast h
  have hratio : (1+1/(P:ℝ))<(c:ℝ)/a := by
    have H : ((P:ℝ)+1)/(P:ℝ)<(c:ℝ)/a := by
      apply (div_lt_div_iff₀ hP' ha').2
      nlinarith
    convert H using 1
    field_simp
  have H := Real.log_lt_log (by positivity : 0<1+1/(P:ℝ)) hratio
  rwa [Real.log_div hc'.ne' ha'.ne'] at H

#print axioms logWindow_card_bound
#print axioms exists_log_bin_count
#print axioms log_span_of_ratio
end
end ErdosHall
