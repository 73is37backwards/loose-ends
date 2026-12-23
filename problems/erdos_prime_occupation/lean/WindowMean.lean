module
public import problems.erdos_prime_occupation.lean.LocalMean
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def windowMass (P:Finset ℕ) (k:ℕ) : ℝ :=
  ∑ p∈P.filter (fun p:ℕ=> (k:ℝ)<Real.log (Real.log p) ∧ Real.log (Real.log p)<(k:ℝ)+1),1/(p:ℝ)

theorem windowMass_nonneg (P:Finset ℕ) (k:ℕ) : 0≤windowMass P k :=
  sum_nonneg (fun _ _=>by positivity)

theorem sum_admissible_weights (P:Finset ℕ) {r:ℕ} (k:Fin r→ℕ) :
    (∑ q∈admissibleTuples P k,∏ i,(1/(q i).val:ℝ))=∏ i,windowMass P (k i) := by
  let f : (i:Fin r)→P→ℝ := fun i p=>if windowPrime (k i) p then 1/(p.val:ℝ) else 0
  have H : (∑ q∈admissibleTuples P k,∏ i,(1/(q i).val:ℝ)) =
      ∑ q:Fin r→P,∏ i,f i (q i) := by
    unfold admissibleTuples
    rw [sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases h : ∀ i,windowPrime (k i) (q i)
    · simp [f,h]
    · obtain ⟨i,hi⟩:=not_forall.mp h
      rw [ite_eq_right h]
      symm
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  rw [H]
  have he := (Finset.prod_univ_sum (fun _ : Fin r=>(univ:Finset P)) f).symm
  simp only [Fintype.piFinset_univ] at he
  rw [he]
  apply prod_congr rfl
  intro i _
  unfold windowMass
  rw [sum_filter,←Finset.sum_coe_sort P]
  apply sum_congr rfl
  intro p _
  simp only [f,windowPrime]
  split_ifs with h <;> simp [h]

theorem mem_logPrimes_exp_iff {k p:ℕ} :
    p∈logPrimes (Real.exp (k:ℝ)) ↔ p.Prime ∧ Real.log (Real.log p)≤k := by
  rw [mem_logPrimes]
  constructor
  · rintro ⟨hp,hp'⟩
    exact ⟨hp,(Real.log_le_iff_le_exp (Real.log_pos (by exact_mod_cast hp.one_lt))).mpr hp'⟩
  · rintro ⟨hp,hp'⟩
    exact ⟨hp,(Real.log_le_iff_le_exp (Real.log_pos (by exact_mod_cast hp.one_lt))).mp hp'⟩

theorem windowMass_approx (C K:ℝ) (hK:0≤K)
    (hM:∀ s≥Real.log 2,|primeRecipLog s-Real.log s-C|≤K/s^2)
    (N k:ℕ) (hk:k≤N) :
    |windowMass (modelPrimes N) k-1|≤2*K/(Real.exp (k:ℝ))^2+Real.exp (-(k:ℝ)) := by
  let B:=logPrimes (Real.exp ((k+1:ℕ):ℝ))
  let L:=logPrimes (Real.exp (k:ℝ))
  let W:=(modelPrimes N).filter
    (fun p:ℕ=>(k:ℝ)<Real.log (Real.log p) ∧ Real.log (Real.log p)<(k:ℝ)+1)
  let Z:=(B\L).filter (fun p:ℕ=>Real.log (Real.log p)=(k:ℝ)+1)
  have he : B\L=W∪Z := by
    ext p
    have Hk : ((k+1:ℕ):ℝ)=(k:ℝ)+1 := by push_cast; ring
    change p∈B\L ↔ p∈W∪Z
    rw [Finset.mem_sdiff,Finset.mem_union,show p∈W ↔ p∈modelPrimes N ∧ (k:ℝ)<Real.log (Real.log p) ∧ Real.log (Real.log p)<(k:ℝ)+1 from Finset.mem_filter,
      show p∈Z ↔ p∈B\L ∧ Real.log (Real.log p)=(k:ℝ)+1 from Finset.mem_filter]
    rw [show p∈B ↔ p.Prime ∧ Real.log (Real.log p)≤(k:ℝ)+1 from by dsimp [B]; rw [mem_logPrimes_exp_iff,Hk],
      show p∈L ↔ p.Prime ∧ Real.log (Real.log p)≤k from mem_logPrimes_exp_iff,
      mem_modelPrimes,Finset.mem_sdiff]
    rw [show p∈B ↔ p.Prime ∧ Real.log (Real.log p)≤(k:ℝ)+1 from by dsimp [B]; rw [mem_logPrimes_exp_iff,Hk],
      show p∈L ↔ p.Prime ∧ Real.log (Real.log p)≤k from mem_logPrimes_exp_iff]
    constructor
    · rintro ⟨⟨hp,hb⟩,hn⟩
      have hl : (k:ℝ)<Real.log (Real.log p) := by
        by_contra! h
        exact hn ⟨hp,h⟩
      by_cases h : Real.log (Real.log p)<(k:ℝ)+1
      · exact Or.inl ⟨⟨hp,hb.trans (by exact_mod_cast Nat.add_le_add_right hk 1)⟩,hl,h⟩
      · exact Or.inr ⟨⟨⟨hp,hb⟩,hn⟩,by linarith⟩
    · rintro (⟨⟨hp,_⟩,hl,hb⟩|⟨hh,_⟩)
      · exact ⟨⟨hp,hb.le⟩,fun h=>(not_le_of_gt hl) h.2⟩
      · exact hh
  have hd : Disjoint W Z := by
    apply Finset.disjoint_left.mpr
    intro p hw hz
    have H := (mem_filter.mp hw).2.2
    have J := (mem_filter.mp hz).2
    linarith
  have hcard : Z.card≤1 := by
    apply card_le_one.mpr
    intro p hp q hq
    have hpl := (mem_filter.mp hp).2
    have hql := (mem_filter.mp hq).2
    have hpprime: p.Prime := (mem_logPrimes_exp_iff.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).1
    have hqprime: q.Prime := (mem_logPrimes_exp_iff.mp (Finset.mem_sdiff.mp (mem_filter.mp hq).1).1).1
    have hlogp : 0<Real.log p := Real.log_pos (by exact_mod_cast hpprime.one_lt)
    have hlogq : 0<Real.log q := Real.log_pos (by exact_mod_cast hqprime.one_lt)
    have H := Real.log_injOn_pos (x₁:=Real.log p) (x₂:=Real.log q) hlogp hlogq (hpl.trans hql.symm)
    have H' := Real.log_injOn_pos (x₁:=(p:ℝ)) (x₂:=(q:ℝ)) (show (0:ℝ)<p by exact_mod_cast hpprime.pos)
      (show (0:ℝ)<q by exact_mod_cast hqprime.pos) H
    exact_mod_cast H'
  have hzsum : (∑ p∈Z,1/(p:ℝ))≤Real.exp (-(k:ℝ)) := by
    calc
      _ ≤ ∑ _p∈Z,Real.exp (-(k:ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hpp : p.Prime := (mem_logPrimes_exp_iff.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).1
        have hpl := (mem_filter.mp hp).2
        have h1 : Real.exp ((k:ℝ)+1)=Real.log p := by
          rw [←hpl,Real.exp_log (Real.log_pos (by exact_mod_cast hpp.one_lt))]
        have h2 : (k:ℝ)≤Real.log p := by
          rw [←h1]; linarith [Real.add_one_le_exp ((k:ℝ)+1)]
        have h3 : Real.exp (k:ℝ)≤p := (Real.le_log_iff_exp_le (by exact_mod_cast hpp.pos)).mp h2
        rw [Real.exp_neg,←one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) h3
      _ = (Z.card:ℝ)*Real.exp (-(k:ℝ)) := by simp
      _ ≤ _ := by
        have H : (Z.card:ℝ)≤1 := by exact_mod_cast hcard
        exact (mul_le_mul_of_nonneg_right H (Real.exp_nonneg _)).trans_eq (one_mul _)
  have hsub : L⊆B:=logPrimes_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ k))
  have hs : primeRecipLog (Real.exp ((k+1:ℕ):ℝ))-primeRecipLog (Real.exp (k:ℝ)) =
      windowMass (modelPrimes N) k + ∑ p∈Z,1/(p:ℝ) := by
    change (∑ p∈B,1/(p:ℝ))-(∑ p∈L,1/(p:ℝ))=(∑ p∈W,1/(p:ℝ))+∑ p∈Z,1/(p:ℝ)
    rw [←sum_sdiff hsub,he,sum_union hd]
    ring
  have h1 : Real.log 2≤Real.exp (k:ℝ) := by
    linarith [Real.one_le_exp (Nat.cast_nonneg k),Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have h2 : Real.log 2≤Real.exp ((k+1:ℕ):ℝ) := h1.trans (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ k))
  have M1 := hM _ h1
  have M2 := hM _ h2
  rw [Real.log_exp] at M1 M2
  have E : K/(Real.exp ((k+1:ℕ):ℝ))^2≤K/(Real.exp (k:ℝ))^2 := by
    gcongr
    exact_mod_cast Nat.le_succ k
  have H1 := abs_le.mp M1
  have H2 := abs_le.mp (M2.trans E)
  push_cast at H2 hs
  have hz0 : 0≤∑ p∈Z,1/(p:ℝ) := sum_nonneg (fun _ _=>by positivity)
  rw [mul_div_assoc]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms windowMass_approx
#print axioms sum_admissible_weights
end
end PrimeOccupation

