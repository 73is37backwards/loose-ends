module
public import problems.erdos_sarkozy_divisor_constant.lean.NegProfileMeanCore
public import problems.erdos_sarkozy_divisor_constant.lean.Euler
public import problems.erdos_sarkozy_divisor_constant.lean.WeightCut
public import problems.erdos_sarkozy_divisor_constant.lean.ShiftedHarmonic
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

noncomputable def negProfileWeight (y:ℕ) (bin:Finset ℕ) (p:ℕ) : ℝ :=
  if p≤y then 0 else if p∈bin then 2 else 1

noncomputable def negProfile (y:ℕ) (bin:Finset ℕ) (a:ℕ) : ℝ :=
  ∏p∈a.primeFactors,negProfileWeight y bin p

theorem negProfileWeight_bounds (y:ℕ) (bin:Finset ℕ) (p:ℕ) :
    0≤negProfileWeight y bin p ∧ negProfileWeight y bin p≤2 := by
  unfold negProfileWeight
  split_ifs <;> norm_num

theorem negProfile_nonneg (y:ℕ) (bin:Finset ℕ) (a:ℕ) : 0≤negProfile y bin a :=
  prod_nonneg (fun p _=>(negProfileWeight_bounds y bin p).1)

theorem negProfile_mul_primepower (y:ℕ) (bin:Finset ℕ) {m d:ℕ}
    (hm:0<m) (hd:ArithmeticFunction.vonMangoldt d≠0) :
    negProfile y bin (m*d)≤2*negProfile y bin m := by
  have hdP:=ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hd
  obtain ⟨p,hp⟩:=Finset.card_eq_one.mp (isPrimePow_iff_card_primeFactors_eq_one.mp hdP)
  have hd0:d≠0:=by
    rintro rfl
    simp at hp
  unfold negProfile
  rw [Nat.primeFactors_mul hm.ne' hd0,hp,Finset.union_singleton]
  by_cases h:p∈m.primeFactors
  · rw [insert_eq_of_mem h]
    have H:=negProfile_nonneg y bin m
    unfold negProfile at H
    linarith
  · rw [prod_insert h]
    exact mul_le_mul_of_nonneg_right (negProfileWeight_bounds y bin p).2 (negProfile_nonneg y bin m)

theorem neg_profile_value {y a:ℕ} (bin:Finset ℕ)
    (hrough:∀p∈a.primeFactors,y<p) :
    negProfile y bin a=(2:ℝ)^(a.primeFactors∩bin).card := by
  unfold negProfile negProfileWeight
  rw [show (∏p∈a.primeFactors,(if p≤y then (0:ℝ) else if p∈bin then 2 else 1))=
      ∏p∈a.primeFactors,(if p∈bin then (2:ℝ) else 1) from by
        apply prod_congr rfl
        intro p hp
        simp [not_le_of_gt (hrough p hp)]]
  rw [←prod_filter,prod_const,filter_mem_eq_inter]

theorem neg_profile_euler (hm:PublishedMertens) :
    ∃ C>0, ∀ {N y:ℕ},2≤y→y≤N→∀ bin:Finset ℕ,
    (∏p∈N.primesLE,(1+negProfileWeight y bin p/((p:ℝ)-1)))≤
      C*exp (∑p∈bin,(1:ℝ)/p)* (log (N:ℝ)/log (y:ℝ)) := by
  obtain ⟨B,hB,hM⟩:=hm.1
  refine ⟨exp (2*B+4),exp_pos _,?_⟩
  intro N y hy hyN bin
  let Q:=N.primesLE\y.primesLE
  let R:=Q∩bin
  have hsub:y.primesLE⊆N.primesLE:=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hyN,(Nat.mem_primesLE.mp hp).2⟩
  have hQ:∀p∈Q,2≤p ∧ p≤N:=fun p hp=>⟨(Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2.two_le,(Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1⟩
  have hR:∀p∈R,2≤p ∧ p≤N:=fun p hp=>hQ p (mem_inter.mp hp).1
  have hsumQ:∑p∈Q,(1:ℝ)/p=primeHarmonic N-primeHarmonic y:=by
    have H:=sum_sdiff hsub (f:=fun p:ℕ=>(1:ℝ)/p)
    change (∑p∈Q,(1:ℝ)/p)+primeHarmonic y=primeHarmonic N at H
    linarith
  have hsumR:∑p∈R,(1:ℝ)/p≤∑p∈bin,(1:ℝ)/p:=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _=>by positivity)
  have hsum:∑p∈N.primesLE,negProfileWeight y bin p/((p:ℝ)-1)=
      (∑p∈Q,1/((p:ℝ)-1))+(∑p∈R,1/((p:ℝ)-1)):=by
    have H:=sum_sdiff hsub (f:=fun p:ℕ=>negProfileWeight y bin p/((p:ℝ)-1))
    have hz:∑p∈y.primesLE,negProfileWeight y bin p/((p:ℝ)-1)=0:=by
      apply sum_eq_zero
      intro p hp
      simp [negProfileWeight,(Nat.mem_primesLE.mp hp).1]
    rw [hz,add_zero] at H
    rw [←H]
    have hsplit:∑p∈R,1/((p:ℝ)-1)=∑p∈Q,if p∈bin then 1/((p:ℝ)-1) else 0:=by
      rw [←sum_filter]
      rfl
    rw [hsplit,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hpP:=Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    have hpY:¬p≤y:=fun H=>(mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨H,hpP.2⟩)
    by_cases h:p∈bin <;> simp [negProfileWeight,hpY,h] ; ring
  have hQshift:=shifted_harmonic_le Q hQ
  have hRshift:=shifted_harmonic_le R hR
  rw [hsumQ] at hQshift
  have HN:=abs_le.mp (hM N (by omega))
  have Hy:=abs_le.mp (hM y hy)
  calc
    _≤∏p∈N.primesLE,exp (negProfileWeight y bin p/((p:ℝ)-1)):=by
      apply prod_le_prod₀
      · intro p hp
        have hp2:(2:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        exact add_nonneg one_pos.le (div_nonneg (negProfileWeight_bounds y bin p).1 (by linarith))
      · intro p hp
        simpa [add_comm] using add_one_le_exp (negProfileWeight y bin p/((p:ℝ)-1))
    _=exp (∑p∈N.primesLE,negProfileWeight y bin p/((p:ℝ)-1)):=(exp_sum _ _).symm
    _≤exp ((2*B+4)+(∑p∈bin,(1:ℝ)/p)+(ell N-ell y)):=by
      rw [hsum]
      exact exp_le_exp.mpr (by linarith [HN.2,Hy.1])
    _=_:=by rw [exp_add,exp_add,exp_sub,ell_exp_eq_log (show 1<N by omega),ell_exp_eq_log (show 1<y by omega)]

theorem neg_profile_mean (hm:PublishedMertens) :
    ∃ C>0, ∀ {N y:ℕ},2≤y→y≤N→∀ bin:Finset ℕ,
    (∑a∈Icc 1 N,negProfile y bin a)≤C*exp (∑p∈bin,(1:ℝ)/p)*(N:ℝ)/log (y:ℝ) := by
  obtain ⟨C,hC,hE⟩:=neg_profile_euler hm
  have hc:0<negMeanConstant:=by unfold negMeanConstant; linarith [log_nonneg (show (1:ℝ)≤4 by norm_num)]
  refine ⟨negMeanConstant*C,mul_pos hc hC,?_⟩
  intro N y hy hyN bin
  have hNlog:0<log (N:ℝ):=log_pos (by exact_mod_cast (show 1<N by omega))
  have hp:=weighted_harmonic_le N (negProfileWeight y bin) (fun p _=>(negProfileWeight_bounds y bin p).1)
  change (∑a∈Icc 1 N,negProfile y bin a/(a:ℝ))≤_ at hp
  calc
    _≤negMeanConstant*(N:ℝ)/log (N:ℝ)*(∑a∈Icc 1 N,negProfile y bin a/(a:ℝ)):=
      primepower_sum_le _ (by omega) (negProfile_nonneg y bin) (negProfile_mul_primepower y bin)
    _≤negMeanConstant*(N:ℝ)/log (N:ℝ)*(C*exp (∑p∈bin,(1:ℝ)/p)*(log (N:ℝ)/log (y:ℝ))):=
      mul_le_mul_of_nonneg_left (hp.trans (hE hy hyN bin)) (by positivity)
    _=_:=by field_simp [hNlog.ne']

theorem neg_profile_bad_mean (hm:PublishedMertens) :
    ∃ C>0, ∀ {N y:ℕ},2≤y→y≤N→∀ (bin:Finset ℕ) (B:ℕ),
    (((Icc 1 N).filter (fun a=>(∀p∈a.primeFactors,y<p)∧B≤(a.primeFactors∩bin).card)).card:ℝ)≤
      C*exp (∑p∈bin,(1:ℝ)/p)*(N:ℝ)/((2:ℝ)^B*log (y:ℝ)) := by
  obtain ⟨C,hC,hM⟩:=neg_profile_mean hm
  refine ⟨C,hC,?_⟩
  intro N y hy hyN bin B
  let F:=(Icc 1 N).filter (fun a=>(∀p∈a.primeFactors,y<p)∧B≤(a.primeFactors∩bin).card)
  have hp:0<(2:ℝ)^B:=by positivity
  have hylog:0<log (y:ℝ):=log_pos (by exact_mod_cast (show 1<y by omega))
  have hsum:(F.card:ℝ)*(2:ℝ)^B≤∑a∈Icc 1 N,negProfile y bin a:=by
    calc
      _=∑a∈F,(2:ℝ)^B:=by simp
      _≤∑a∈F,negProfile y bin a:=by
        apply sum_le_sum
        intro a ha
        obtain ⟨hr,hb⟩:=(mem_filter.mp ha).2
        rw [neg_profile_value bin hr]
        exact pow_le_pow_right₀ (by norm_num) hb
      _≤_:=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _=>negProfile_nonneg y bin a)
  have H:=(le_div_iff₀ hp).mpr (hsum.trans (hM hy hyN bin))
  change (F.card:ℝ)≤_
  exact H.trans_eq (by ring)
#print axioms neg_profile_bad_mean
end ErdosSarkozySharp
