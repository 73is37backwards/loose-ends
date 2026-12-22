module

public import problems.erdos_hall_separable_density.lean.CRT
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section
open Finset Filter Function
open scoped BigOperators Topology
namespace ErdosHall
noncomputable section
set_option maxHeartbeats 500000

def periodicSet (M : ℕ) (hM:0<M) (E : Finset (Fin M)) : Set ℕ :=
  {n | residue M hM n∈E}

def periodPrefix (M : ℕ) (hM:0<M) (E : Finset (Fin M)) (N : ℕ) : ℕ :=
  ((range N).filter (fun n=>residue M hM n∈E)).card

theorem periodPrefix_base (M : ℕ) (hM:0<M) (E : Finset (Fin M)) :
    periodPrefix M hM E M=E.card := by
  have he : E.image Fin.val = (range M).filter (fun n=>residue M hM n∈E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      refine mem_filter.mpr ⟨mem_range.mpr i.isLt,?_⟩
      have h : residue M hM i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rwa [h]
    · intro hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨residue M hM x,he,Nat.mod_eq_of_lt (mem_range.mp hx)⟩
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ Fin.val_injective] at hc
  exact hc.symm

theorem periodPrefix_mul (M : ℕ) (hM:0<M) (E : Finset (Fin M)) (k : ℕ) :
    periodPrefix M hM E (k*M)=k*E.card := by
  induction k with
  | zero => simp [periodPrefix]
  | succ k ih =>
    have hsum : periodPrefix M hM E ((k+1)*M)=
        periodPrefix M hM E (k*M)+periodPrefix M hM E M := by
      simp only [periodPrefix,card_filter,Nat.add_mul,Nat.one_mul,sum_range_add]
      congr 1
      apply sum_congr rfl
      intro x _
      have h : residue M hM (k*M+x)=residue M hM x := by
        apply Fin.ext
        change (k*M+x)%M=x%M
        rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
      rw [h]
    rw [hsum,ih,periodPrefix_base,Nat.add_mul,Nat.one_mul]

theorem periodPrefix_mono (M : ℕ) (hM:0<M) (E : Finset (Fin M))
    {a b : ℕ} (h:a≤b) : periodPrefix M hM E a≤periodPrefix M hM E b :=
  card_le_card (filter_subset_filter _ (range_mono h))

def periodPositiveCount (M : ℕ) (hM:0<M) (E : Finset (Fin M)) (N : ℕ) : ℕ :=
  ((Icc 1 N).filter (fun n=>residue M hM n∈E)).card

theorem periodPositiveCount_bounds (M : ℕ) (hM:0<M) (E : Finset (Fin M)) (N : ℕ) :
    (N/M)*E.card≤periodPositiveCount M hM E N+1 ∧
    periodPositiveCount M hM E N≤(N/M+1)*E.card+1 := by
  let X := (range N).filter (fun n=>residue M hM n∈E)
  let Y := (Icc 1 N).filter (fun n=>residue M hM n∈E)
  have hlo : X.card≤Y.card+1 := by
    refine (card_le_card (t:=insert 0 Y) ?_).trans (card_insert_le _ _)
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    by_cases h0:x=0
    · exact mem_insert.mpr (Or.inl h0)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by have := mem_range.mp hx; omega⟩,he⟩))
  have hhi : Y.card≤X.card+1 := by
    refine (card_le_card (t:=insert N X) ?_).trans (card_insert_le _ _)
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    by_cases h0:x=N
    · exact mem_insert.mpr (Or.inl h0)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_range.mpr (by have := (mem_Icc.mp hx).2; omega),he⟩))
  have hqL : (N/M)*M≤N := Nat.div_mul_le_self _ _
  have hqU : N≤(N/M+1)*M := by
    have H := Nat.mod_add_div N M
    have H' := Nat.mod_lt N hM
    rw [Nat.add_mul,Nat.one_mul,mul_comm (N/M) M]
    omega
  have h1 := periodPrefix_mono M hM E hqL
  have h2 := periodPrefix_mono M hM E hqU
  rw [periodPrefix_mul] at h1 h2
  change _ ≤ X.card at h1
  change X.card ≤ _ at h2
  change _ ≤ Y.card+1 ∧ Y.card≤_
  omega

/-- Explicit discrepancy of the positive-integer periodic density. -/
theorem period_density_error (M : ℕ) (hM:0<M) (E : Finset (Fin M))
    (N : ℕ) (hN:0<N) :
    |(periodPositiveCount M hM E N:ℝ)/(N:ℝ)-(E.card:ℝ)/(M:ℝ)|≤
      ((E.card:ℝ)+1)/(N:ℝ) := by
  let C : ℝ := periodPositiveCount M hM E N
  let e : ℝ := E.card
  let k : ℝ := ((N/M:ℕ):ℝ)
  have hMR : (0:ℝ)<M := by exact_mod_cast hM
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have he : 0≤e := by dsimp [e]; positivity
  obtain ⟨hlo,hhi⟩ := periodPositiveCount_bounds M hM E N
  have h1 : k*e≤C+1 := by dsimp [k,e,C]; exact_mod_cast hlo
  have h2 : C≤(k+1)*e+1 := by dsimp [k,e,C]; exact_mod_cast hhi
  have hqL : k*(M:ℝ)≤N := by dsimp [k]; exact_mod_cast Nat.div_mul_le_self N M
  have hqU0 : N≤(N/M+1)*M := by
    have H := Nat.mod_add_div N M
    have H' := Nat.mod_lt N hM
    rw [Nat.add_mul,Nat.one_mul,mul_comm (N/M) M]
    omega
  have hqU : (N:ℝ)≤(k+1)*(M:ℝ) := by dsimp [k]; exact_mod_cast hqU0
  have HL : (N:ℝ)*e≤(M:ℝ)*C+(M:ℝ)*(e+1) := by
    have H1 := mul_le_mul_of_nonneg_right hqU he
    have H2 := mul_le_mul_of_nonneg_left h1 hMR.le
    nlinarith
  have HU : (M:ℝ)*C≤(N:ℝ)*e+(M:ℝ)*(e+1) := by
    have H1 := mul_le_mul_of_nonneg_right hqL he
    have H2 := mul_le_mul_of_nonneg_left h2 hMR.le
    nlinarith
  have Habs : |(M:ℝ)*C-(N:ℝ)*e|≤(M:ℝ)*(e+1) := by
    apply abs_le.mpr
    constructor <;> linarith
  change |C/(N:ℝ)-e/(M:ℝ)|≤(e+1)/(N:ℝ)
  have hfrac : C/(N:ℝ)-e/(M:ℝ)=
      ((M:ℝ)*C-(N:ℝ)*e)/((M:ℝ)*(N:ℝ)) := by field_simp
  rw [hfrac,abs_div,abs_of_pos (mul_pos hMR hNR)]
  calc
    _ ≤ ((M:ℝ)*(e+1))/((M:ℝ)*(N:ℝ)) := div_le_div_of_nonneg_right Habs (by positivity)
    _ = _ := by field_simp

theorem periodic_density_raw (M : ℕ) (hM:0<M) (E : Finset (Fin M)) :
    Tendsto (fun N=> (periodPositiveCount M hM E N:ℝ)/(N:ℝ)) atTop
      (𝓝 ((E.card:ℝ)/(M:ℝ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ=>((E.card:ℝ)+1)/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  simpa only [Real.norm_eq_abs] using period_density_error M hM E N (by omega)

#print axioms periodic_density_raw
/-- Any event on a finite CRT product has exactly its uniform product
probability as the natural density of its pullback. -/
theorem crt_periodic_density_raw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι→ℕ) (hm : ∀ i,0<m i)
    (hc : Pairwise (fun i j => (m i).Coprime (m j)))
    (E : Finset (∀ i,Fin (m i))) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter
      (fun n => (fun i=>residue (m i) (hm i) n)∈E)).card:ℝ)/(N:ℝ))
      atTop (𝓝 ((E.card:ℝ)/(Fintype.card (∀ i,Fin (m i)):ℝ))) := by
  let M := ∏ i,m i
  have hM : 0<M := prod_pos (fun i _=>hm i)
  let e := crtResidueEquiv m hm hc
  let F : Finset (Fin M) := E.map e.symm.toEmbedding
  have he : ∀ n, residue M hM n∈F ↔ (fun i=>residue (m i) (hm i) n)∈E := by
    intro n
    have H := crt_residue_natural m hm hc n
    change e (residue M hM n)=(fun i=>residue (m i) (hm i) n) at H
    rw [←H]
    constructor
    · intro h
      obtain ⟨b,hb,Hb⟩ := mem_map.mp h
      change e.symm b=residue M hM n at Hb
      rw [←Hb,e.apply_symm_apply]
      exact hb
    · intro h
      exact mem_map.mpr ⟨_,h,e.symm_apply_apply _⟩
  have hcard : F.card=E.card := card_map _
  have hMcard : Fintype.card (∀ i,Fin (m i))=M := by simp [Fintype.card_pi,M]
  have hC : ∀ N : ℕ, periodPositiveCount M hM F N=
      ((Icc 1 N).filter (fun n => (fun i=>residue (m i) (hm i) n)∈E)).card := by
    intro N
    unfold periodPositiveCount
    congr 1
    ext x
    simp [he]
  have H := periodic_density_raw M hM F
  simp_rw [hC,hcard,←hMcard] at H
  exact H

/-- The density of integers avoiding any fixed finite list of distinct primes. -/
theorem rough_density_raw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι→ℕ) (hp : ∀ i,(p i).Prime) (hinj : Injective p) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter
      (fun n => ∀ i : ι, ¬p i∣n)).card:ℝ)/(N:ℝ)) atTop
      (𝓝 (∏ i : ι,(1-1/(p i:ℝ)))) := by
  classical
  let cap : ι→ℕ := fun _=>0
  let m : ι→ℕ := fun i=>p i^(cap i+1)
  have hm : ∀ i,0<m i := fun i=>pow_pos (hp i).pos _
  have hc := prime_power_coprime p cap hp hinj
  let S : ∀ i,Finset (Fin (m i)) := fun i=>exactEvent (p i) 0 0
  let E := Fintype.piFinset S
  have hmem : ∀ n : ℕ, (fun i=>residue (m i) (hm i) n)∈E ↔ ∀ i : ι,¬p i∣n := by
    intro n
    rw [Fintype.mem_piFinset]
    have hloc : ∀ i, residue (m i) (hm i) n∈S i ↔ ¬p i∣n := by
      intro i
      have H := dvd_residue_iff (p i) 0 1 n (hp i).pos (by omega)
      change p i^1∣(residue (m i) (hm i) n).val ↔ p i^1∣n at H
      simp only [pow_one] at H
      simp [S,exactEvent,tailEvent,pow_one,H]
    simp_rw [hloc]
  have hC : ∀ N : ℕ, ((Icc 1 N).filter
      (fun n => (fun i=>residue (m i) (hm i) n)∈E)).card=
      ((Icc 1 N).filter (fun n=>∀ i : ι,¬p i∣n)).card := by
    intro N
    congr 1
    ext n
    simp [hmem]
  have hmass : (E.card:ℝ)/(Fintype.card (∀ i,Fin (m i)):ℝ)=
      ∏ i : ι,(1-1/(p i:ℝ)) := by
    rw [show E=Fintype.piFinset S from rfl,piFinset_mass]
    apply prod_congr rfl
    intro i _
    have H := exactEvent_mass (p i) 0 0 (hp i).pos (by omega)
    simpa [S,m,cap] using H
  have H := crt_periodic_density_raw m hm hc E
  simp_rw [hC,hmass] at H
  exact H

#print axioms crt_periodic_density_raw
#print axioms rough_density_raw
end
end ErdosHall
