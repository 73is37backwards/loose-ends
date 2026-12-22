module

public import problems.nathanson_binary_dense_comparison.lean.DenseProbability
public import problems.nathanson_binary_dense_comparison.lean.ResidueWitness
public import problems.nathanson_binary_dense_comparison.lean.TailAsymptotic

@[expose] public section

namespace DenseBinary
open Finset Function
noncomputable section
theorem bitSet_injective (N : ℕ) : Injective (bitSet N) := by
  intro ω₁ ω₂ he
  funext i
  cases h₁ : ω₁ i <;> cases h₂ : ω₂ i
  · rfl
  · have H := mem_bitSet_of_true h₂
    rw [←he] at H
    exact False.elim (Bool.noConfusion (h₁.symm.trans (true_of_mem_bitSet H)))
  · have H := mem_bitSet_of_true h₁
    rw [he] at H
    exact False.elim (Bool.noConfusion (h₂.symm.trans (true_of_mem_bitSet H)))
  · rfl

theorem bitSet_exists (N : ℕ) (A : Finset ℕ) (hA : A⊆range (N+1)) :
    ∃ ω : Fin (N+1)→Bool,bitSet N ω=A := by
  refine ⟨fun i=>decide (i.val∈A),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,rfl,hi⟩ := mem_bitSet.mp hx
    exact of_decide_eq_true hi
  · intro hx
    let i : Fin (N+1) := ⟨x,mem_range.mp (hA hx)⟩
    exact mem_bitSet_of_true (i:=i) (by exact decide_eq_true hx)

theorem bit_sample_card (N : ℕ) : Fintype.card (Fin (N+1)→Bool)=2^(N+1) := by simp

#print axioms bitSet_injective
#print axioms bitSet_exists
end
end DenseBinary

namespace DenseBinary
open Finset Function Filter NathansonComparison DenseBinary.Fringe
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false
local instance densePropDecidable' (p : Prop) : Decidable p := Classical.propDecidable p

def domProb (u v a b : ℕ) (fn gn : Bool) (N : ℕ) : ℝ :=
  prob (fun ω : Fin (N+1)→Bool =>
    (normImage a b gn N (bitSet N ω)).card < (normImage u v fn N (bitSet N ω)).card)

def literalDomProb (u v a b : ℕ) (fn gn : Bool) (N : ℕ) : ℝ :=
  prob (fun ω : Fin (N+1)→Bool =>
    (literalImage a b gn (bitSet N ω)).card < (literalImage u v fn (bitSet N ω)).card)

theorem domProb_eq_literal (u v a b : ℕ) (fn gn : Bool) (N : ℕ) :
    domProb u v a b fn gn N = literalDomProb u v a b fn gn N := by
  apply prob_congr
  intro ω
  rw [normImage_card_literal gn (bitSet_subset N ω),normImage_card_literal fn (bitSet_subset N ω)]

theorem domProb_nonneg (u v a b : ℕ) (fn gn : Bool) (N : ℕ) :
    0≤domProb u v a b fn gn N := prob_nonneg _

theorem domProb_le_one (u v a b : ℕ) (fn gn : Bool) (N : ℕ) :
    domProb u v a b fn gn N≤1 := prob_le_one _

theorem opposed_prob (u v a b : ℕ) (fn gn : Bool) (N : ℕ) :
    domProb u v a b fn gn N ≤ 1-domProb a b u v gn fn N := by
  unfold domProb
  rw [←prob_compl]
  apply prob_mono
  intro ω h
  omega

theorem larger_span_dominates (u v a b : ℕ) (hu : 0<u) (hv : 0<v)
    (hc : Nat.Coprime u v) (fn gn : Bool) (hS : a+b<u+v) :
    Tendsto (domProb u v a b fn gn) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro l hl
    obtain ⟨T,H0,hT,hbudget⟩ := fringe_budget_choose (3/4:ℝ) (by norm_num) (by norm_num)
      (4*u*v) (u+v) (min u v) (by positivity) (lt_min hu hv) (1-l) (by linarith)
    refine eventually_atTop.2 ⟨max H0 (2*T+1),?_⟩
    intro N hN
    have HN0 : H0≤N := le_trans (le_max_left _ _) hN
    have HNt : 2*T+1≤N := le_trans (le_max_right _ _) hN
    let P : (Fin (N+1)→Bool)→Prop :=
      fun ω => middleFullBox N u v 0 T fn (bitSet N ω)
    have hbad : prob (fun ω=>¬P ω)<1-l := by
      have hh := middle_failure_le N u v 0 T hu hv hc (by omega) fn id
        (fun ω i _ _ h=>h)
      exact lt_of_le_of_lt (by simpa [P] using hh) (hbudget N HN0)
    have hgood : l<prob P := by
      rw [prob_compl] at hbad
      linarith
    have hP : prob P≤domProb u v a b fn gn N := by
      apply prob_mono
      intro ω hω
      let A := bitSet N ω
      have hA := bitSet_subset N ω
      have hsub : Icc T ((u+v)*N-T)⊆normImage u v fn N A := by
        intro j hj
        have H := hω j (by simpa using hj)
        simpa using H
      have Hcard := card_le_card hsub
      have Hg := card_le_card (normImage_subset (u:=a) (v:=b) gn hA)
      have hSn : N≤(u+v)*N := by simpa using Nat.mul_le_mul_right N (show 1≤u+v by omega)
      have hdiff := Nat.mul_le_mul_right N (show a+b+1≤u+v by omega)
      rw [Nat.add_mul,one_mul] at hdiff
      rw [Nat.card_Icc] at Hcard
      simp only [card_range] at Hg
      change (normImage a b gn N A).card < (normImage u v fn N A).card
      dsimp [A] at Hcard Hg ⊢
      omega
    exact hgood.trans_le hP
  · intro l hl
    exact Filter.Eventually.of_forall (fun N => (domProb_le_one u v a b fn gn N).trans_lt hl)

/-- For equal spans and distinct normalized forms, either direction occurs
on a fixed positive proportion of all subsets, for all sufficiently large N. -/
theorem equal_span_positive (u v a b : ℕ) (hu : 0<u) (hv : 0<v)
    (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime u v)
    (huv : v≤u) (hab : b≤a) (hS : u+v=a+b)
    (fn gn : Bool) (hne : u≠a ∨ fn≠gn) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ N in atTop,c≤domProb u v a b fn gn N := by
  obtain ⟨q,hq,L,R,z,hL,hR,hbad⟩ :=
    equal_span_residue_witness u v a b hu hv ha hb huv hab hS fn gn hne
  letI : Fact q.Prime := ⟨hq⟩
  have hq0 : 0<q := hq.pos
  let S := u+v
  let D := q*(u*v+u+v)
  let B0 := 2*(2*D+S+u*v+1)
  let M := B0+D+u+v+1
  let K := q*M-1
  let C := K+1
  have hM : u≤M-1 ∧ v≤M-1 := by dsimp [M]; omega
  have hK : K=q*M-1 := rfl
  have hSK : D≤(u+v)*K := by
    have hMK : M≤q*M := by simpa using Nat.mul_le_mul_right M (show 1≤q by omega)
    have hDK : D≤K := by dsimp [K,M] at *; omega
    exact hDK.trans (by simpa using Nat.mul_le_mul_right K (show 1≤u+v by omega))
  obtain ⟨T,H0,hT,hbudget⟩ := fringe_budget_choose (3/4:ℝ) (by norm_num) (by norm_num)
    (4*u*v) (u+v) (min u v) (by positivity) (lt_min hu hv) (1/2) (by norm_num)
  let J := C+T+u+v+u*v+1
  have hJ : u≤J-K-1 ∧ v≤J-K-1 := by dsimp [J,C]; omega
  have hKJ : K≤J := by dsimp [J,C]; omega
  have hC : C≤J := by dsimp [J]; omega
  have hJC : S*C+T≤S*J-u*v := by
    have hJ1 : J=C+(T+u+v+u*v+1) := by dsimp [J]; omega
    have hJexp : S*J=S*C+S*(T+u+v+u*v+1) := by rw [hJ1,Nat.mul_add]
    have h1 : (T+u+v+u*v+1)≤S*(T+u+v+u*v+1) := by
      simpa using Nat.mul_le_mul_right (T+u+v+u*v+1) (show 1≤S by dsimp [S]; omega)
    omega
  refine ⟨(1/2:ℝ)^(2*(J+1))*(1/2),by positivity,?_⟩
  refine eventually_atTop.2 ⟨max (2*J+1) (2*C+H0),?_⟩
  intro N hN
  have hNJ : 2*J<N := by have := le_trans (le_max_left _ _) hN; omega
  have hNC : 2*C≤N := by have := le_trans (le_max_right _ _) hN; omega
  have hH0 : H0≤N-2*C := by have := le_trans (le_max_right _ _) hN; omega
  let W := fixedSlots N J
  let bits := fixedBits q N K L R
  let P := overrideBits W bits
  have hP : ∀ ω i, C ≤ i.val → i.val≤N-C → ω i=true → P ω i=true :=
    fun ω i => override_preserves_middle q N K J L R ω i
  let middle : (Fin (N+1)→Bool)→Prop :=
    fun ω => middleFullBox N u v C T fn (bitSet N (P ω))
  have hbadP : prob (fun ω=>¬middle ω)<1/2 := by
    exact lt_of_le_of_lt (middle_failure_le N u v C T hu hv hc hNC fn P hP)
      (by simpa only [Nat.cast_add,Nat.cast_one] using hbudget (N-2*C) hH0)
  have hmiddleP : (1/2:ℝ)≤prob middle := by rw [prob_compl] at hbadP; linarith
  let event : (Fin (N+1)→Bool)→Prop :=
    fun ω => (normImage a b gn N (bitSet N ω)).card < (normImage u v fn N (bitSet N ω)).card
  have hEvent : prob middle≤prob (fun ω=>event (P ω)) := by
    apply prob_mono
    intro ω hω
    let A := bitSet N (P ω)
    have hA := bitSet_subset N (P ω)
    obtain ⟨hf,hs⟩ := override_forces_fringe q N K J hKJ hNJ L R ω
    have hmid : ∀ t, S*J-u*v≤t → t≤S*N-(S*J-u*v) → t∈normImage u v fn N A := by
      intro t ht ht'
      have htl : S*C+T≤t := hJC.trans ht
      let j := t-S*C
      have htj : S*C+j=t := by omega
      have HN : N=2*C+(N-2*C) := by omega
      have hSN : S*N=2*(S*C)+S*(N-2*C) := by
        calc
          S*N = S*(2*C+(N-2*C)) := congrArg (S*·) HN
          _ = _ := by ring
      have hjU : j≤S*(N-2*C)-T := by omega
      have hjL : T≤j := by omega
      have H := hω j (mem_Icc.mpr ⟨hjL,hjU⟩)
      change S*C+j∈normImage u v fn N A at H
      rwa [htj] at H
    have Hf := good_fringe_holes_bound hu hv hc hM hK hSK hJ (by omega : 2*J≤N)
      A fn L R hA hf hs hL hR hmid
    have Hg := missing_fringe_holes (M:=M) ha hb (by rw [hK]) (by omega : K≤N)
      A gn L R hA hf z hbad
    have Hf' : (holes N u v fn A).card≤B0 := Hf
    have Hg' : M≤(holes N a b gn A).card := Hg
    have hBM : B0<M := by dsimp [M]; omega
    exact image_card_gt_of_holes_lt hA fn gn hS (lt_of_le_of_lt Hf' (hBM.trans_le Hg'))
  have hEvent' : (1/2:ℝ)≤prob (fun ω=>event (P ω)) := hmiddleP.trans hEvent
  have hCouple := prob_override_lower W bits event (1/2) hEvent'
  have hcW : W.card≤2*(J+1) := fixedSlots_card_le N J
  calc
    _ ≤ (1/2:ℝ)^W.card*(1/2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcW) (by norm_num)
    _ ≤ _ := hCouple

theorem almost_all_normalized_iff (u v a b : ℕ) (hu : 0<u) (hv : 0<v)
    (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime u v) (hc' : Nat.Coprime a b)
    (huv : v≤u) (hab : b≤a) (fn gn : Bool) :
    Tendsto (domProb u v a b fn gn) atTop (𝓝 1) ↔ a+b<u+v := by
  constructor
  · intro H
    by_contra hn
    by_cases hlt : u+v<a+b
    · have Hr := larger_span_dominates a b u v ha hb hc' gn fn hlt
      have h1 := H.eventually (lt_mem_nhds (show (3/4:ℝ)<1 by norm_num))
      have h2 := Hr.eventually (lt_mem_nhds (show (3/4:ℝ)<1 by norm_num))
      obtain ⟨N,hN,hN'⟩ := (h1.and h2).exists
      have HD := opposed_prob u v a b fn gn N
      change (3/4:ℝ)<domProb u v a b fn gn N at hN
      change (3/4:ℝ)<domProb a b u v gn fn N at hN'
      linarith
    · have hS : u+v=a+b := by omega
      by_cases hne : a≠u ∨ gn≠fn
      · obtain ⟨c,hc0,hcN⟩ := equal_span_positive a b u v ha hb hu hv hc' hab huv hS.symm gn fn hne
        have hf := H.eventually (lt_mem_nhds (show (1:ℝ)-c/2<1 by linarith))
        obtain ⟨N,hN,hN'⟩ := (hf.and hcN).exists
        have HD := opposed_prob u v a b fn gn N
        change (1:ℝ)-c/2 < domProb u v a b fn gn N at hN
        linarith
      · push Not at hne
        have hua := hne.1
        have hgn := hne.2
        subst a
        subst gn
        have hvb : v=b := by omega
        subst b
        have hzero : ∀ N,domProb u v u v fn fn N=0 := by
          intro N
          rw [domProb,prob_eq_card]
          simp
        have hpos := H.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))
        obtain ⟨N,hN⟩ := hpos.exists
        change 0<domProb u v u v fn fn N at hN
        rw [hzero] at hN
        linarith
  · exact larger_span_dominates u v a b hu hv hc fn gn

/-- Literal binary forms on uniformly sampled finite subsets of [0,N]. -/
theorem nathanson_problem7_almost_all (u v a b : ℕ) (hu : 0<u) (hv : 0<v)
    (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime u v) (hc' : Nat.Coprime a b)
    (huv : v≤u) (hab : b≤a) (fn gn : Bool) :
    Tendsto (literalDomProb u v a b fn gn) atTop (𝓝 1) ↔ a+b<u+v := by
  have H := almost_all_normalized_iff u v a b hu hv ha hb hc hc' huv hab fn gn
  have he : domProb u v a b fn gn = literalDomProb u v a b fn gn := funext (domProb_eq_literal u v a b fn gn)
  rwa [he] at H

theorem equal_span_literal_both (u v a b : ℕ) (hu : 0<u) (hv : 0<v)
    (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime u v) (hc' : Nat.Coprime a b)
    (huv : v≤u) (hab : b≤a) (hS : u+v=a+b)
    (fn gn : Bool) (hne : u≠a ∨ fn≠gn) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ N in atTop,
      c≤literalDomProb u v a b fn gn N ∧ c≤literalDomProb a b u v gn fn N := by
  obtain ⟨cf,hcf,hf⟩ := equal_span_positive u v a b hu hv ha hb hc huv hab hS fn gn hne
  have hne' : a≠u ∨ gn≠fn := hne.imp Ne.symm Ne.symm
  obtain ⟨cg,hcg,hg⟩ := equal_span_positive a b u v ha hb hu hv hc' hab huv hS.symm gn fn hne'
  refine ⟨min cf cg,lt_min hcf hcg,?_⟩
  filter_upwards [hf,hg] with N hfN hgN
  rw [←domProb_eq_literal,←domProb_eq_literal]
  exact ⟨(min_le_left _ _).trans hfN,(min_le_right _ _).trans hgN⟩

/-- If the first form has strictly smaller span, its strict-winning
probability on uniform subsets of [0,N] tends to zero. -/
theorem smaller_span_literal_zero (u v a b : ℕ) (_hu : 0<u) (_hv : 0<v)
    (ha : 0<a) (hb : 0<b) (_hc : Nat.Coprime u v) (hc' : Nat.Coprime a b)
    (_huv : v≤u) (_hab : b≤a) (fn gn : Bool) (hS : u+v<a+b) :
    Tendsto (literalDomProb u v a b fn gn) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro l hl
    exact Filter.Eventually.of_forall (fun N => by
      rw [←domProb_eq_literal]
      exact hl.trans_le (domProb_nonneg u v a b fn gn N))
  · intro l hl
    have Hr := larger_span_dominates a b u v ha hb hc' gn fn hS
    have hh := Hr.eventually (lt_mem_nhds (show (1:ℝ)-l<1 by linarith))
    filter_upwards [hh] with N hN
    change (1:ℝ)-l<domProb a b u v gn fn N at hN
    rw [←domProb_eq_literal]
    have HD := opposed_prob u v a b fn gn N
    linarith

#print axioms smaller_span_literal_zero

#print axioms equal_span_literal_both
#print axioms nathanson_problem7_almost_all
#print axioms equal_span_positive
end
end DenseBinary
