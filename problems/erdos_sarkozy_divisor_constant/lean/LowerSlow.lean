module
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

noncomputable def prefixA (A:Set ℕ) (n:ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter (·∈A)

theorem prefix_mono (A:Set ℕ) : Monotone (prefixA A) := by
  classical
  intro m n h
  exact filter_subset_filter _ (Icc_subset_Icc_right h)

theorem prefix_rank_strict {A:Set ℕ} {a b:ℕ} (ha:a<b) (hb:1≤b) (hB:b∈A) :
    (prefixA A a).card<(prefixA A b).card := by
  classical
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨prefix_mono A ha.le,?_⟩
  intro h
  have H : b∈prefixA A b := by unfold prefixA; exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,le_rfl⟩,hB⟩
  rw [←h] at H
  unfold prefixA at H
  exact (not_le_of_gt ha) (mem_Icc.mp (mem_filter.mp H).1).2

theorem prefix_large_frequently {A:Set ℕ} (hA:Tendsto (H A) atTop atTop) :
    ∃ᶠ n in atTop,n≤(prefixA A n).card^2 := by
  classical
  by_contra! h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let C := ∑' j:ℕ,(1:ℝ)/(j:ℝ)^2
  have hs : Summable (fun j:ℕ=>(1:ℝ)/(j:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have hc : ∀ n:ℕ,H A n≤H A N+C := by
    intro n
    by_cases hn:n≤N
    · exact (H_mono A hn).trans (le_add_of_nonneg_right (tsum_nonneg (fun _=>by positivity)))
    have hn' : N≤n := by omega
    let T := prefixA A n\prefixA A N
    have Hs : prefixA A N⊆prefixA A n := prefix_mono A hn'
    have hT : ∀ a∈T,N<a ∧ a∈A ∧ 1≤a := by
      intro a ha
      obtain ⟨ha,hnA⟩ := mem_sdiff.mp ha
      unfold prefixA at ha hnA
      obtain ⟨haI,haA⟩ := mem_filter.mp ha
      obtain ⟨ha1,han⟩ := mem_Icc.mp haI
      refine ⟨?_,haA,ha1⟩
      by_contra! h
      exact hnA (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1,h⟩,haA⟩)
    let r : ℕ→ℕ := fun a=>(prefixA A a).card
    have hr : Set.InjOn r (↑T:Set ℕ) := by
      intro a ha b hb he
      rcases lt_trichotomy a b with h|h|h
      · exact False.elim (ne_of_lt (prefix_rank_strict h (hT b hb).2.2 (hT b hb).2.1) he)
      · exact h
      · exact False.elim (ne_of_lt (prefix_rank_strict h (hT a ha).2.2 (hT a ha).2.1) he.symm)
    have hpos : ∀ a∈T,0<r a := by
      intro a ha
      apply card_pos.mpr
      refine ⟨a,?_⟩
      unfold prefixA
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hT a ha).2.2,le_rfl⟩,(hT a ha).2.1⟩
    have hsum : ∑ a∈T,(1:ℝ)/a≤C := by
      calc
        _ ≤ ∑ a∈T,(1:ℝ)/(r a:ℝ)^2 := by
          apply sum_le_sum
          intro a ha
          have H : ((r a:ℕ):ℝ)^2≤(a:ℝ) := by exact_mod_cast (hN a (hT a ha).1.le).le
          have hp : (0:ℝ)<r a := by exact_mod_cast hpos a ha
          exact one_div_le_one_div_of_le (sq_pos_of_pos hp) H
        _ = ∑ j∈T.image r,(1:ℝ)/(j:ℝ)^2 := by rw [sum_image hr]
        _ ≤ _ := hs.sum_le_tsum _ (fun _ _=>by positivity)
    change ∑ a∈prefixA A n,(1:ℝ)/a≤(∑ a∈prefixA A N,(1:ℝ)/a)+C
    rw [←sum_sdiff Hs]
    linarith
  obtain ⟨n,hn⟩ := (hA.eventually_gt_atTop (H A N+C)).exists
  exact (not_le_of_gt hn) (hc n)

theorem prefix_product_carrier {A:Set ℕ} {n:ℕ} (_hn:1≤n) :
    (prefixA A n).card≤D A (n^(prefixA A n).card) := by
  classical
  let P:=prefixA A n
  let x:=∏ a∈P,a
  have hP : ∀ a∈P,1≤a ∧ a≤n ∧ a∈A := by
    intro a ha
    exact ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,(mem_Icc.mp (mem_filter.mp ha).1).2,(mem_filter.mp ha).2⟩
  have hx : 1≤x := by
    exact Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr (fun a ha=>by have := (hP a ha).1; omega))
  have hxN : x≤n^P.card := by
    rw [←prod_const]
    exact prod_le_prod (fun a ha=>(hP a ha).2.1)
  have hsub : P⊆x.divisors.filter (·∈A) := by
    intro a ha
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_prod_of_mem id ha,by omega⟩,(hP a ha).2.2⟩
  exact (card_le_card hsub).trans (d_le_D hx hxN)

noncomputable def slowLift (A:Set ℕ) (n:ℕ) : ℕ := n^(prefixA A n).card

theorem slowLift_top {A:Set ℕ} (hA:Tendsto (H A) atTop atTop) : Tendsto (slowLift A) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [hA.eventually_gt_atTop 0,eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hp : 0<(prefixA A n).card := by
    by_contra! H
    have H' : prefixA A n=∅ := card_eq_zero.mp (by omega)
    change 0<∑ a∈prefixA A n,(1:ℝ)/a at hn
    simp [H'] at hn
  exact (Nat.le_pow (by omega : 0<(prefixA A n).card))

theorem very_slow_lower {A:Set ℕ} (hA:Tendsto (H A) atTop atTop)
    (hslow:∀ᶠ n in atTop,log (H A n)≤sqrt (ell n))
    {b:ℝ} (hb:0<b) (hb1:b<1) : ∃ᶠ n in atTop,b<score A n := by
  have hratio : Tendsto (fun n:ℕ=>ell n/log (n:ℝ)) atTop (𝓝 0) := (Real.isLittleO_log_id_atTop.comp_tendsto (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
  have hcarrier : ∀ᶠ n in atTop,n≤(prefixA A n).card^2→b<score A (slowLift A n) := by
    filter_upwards [(slowLift_top hA).eventually hslow,(slowLift_top hA).eventually ((logH_top hA).eventually_gt_atTop 0),
      eventually_gt_atTop (2:ℕ),ell_top.eventually_gt_atTop 0,
      hratio.eventually_lt_const (show 0<(1-b)/(2*b) by positivity),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0] with n hs hH hn hell hscale hnlog
    change 0<log (n:ℝ) at hnlog
    intro hN
    let m:ℕ := (prefixA A n).card
    have hm : 1<m := by
      change n≤m^2 at hN
      by_contra! H
      have J : m^2≤1 := by nlinarith
      omega
    have hmR : 1<(m:ℝ) := by exact_mod_cast hm
    have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hM : log (n:ℝ)≤2*log (m:ℝ) := by
      have H := Real.log_le_log hnR (show (n:ℝ)≤(m:ℝ)^2 by exact_mod_cast hN)
      rw [Real.log_pow] at H
      norm_num at H
      exact H
    have hlogm : 0<log (m:ℝ) := Real.log_pos hmR
    have hl : ell (slowLift A n)=log (m:ℝ)+ell n := by
      unfold slowLift ell
      push_cast
      rw [Real.log_pow]
      change log ((m:ℝ)*log (n:ℝ))=log (m:ℝ)+log (log (n:ℝ))
      rw [Real.log_mul (by linarith : (m:ℝ)≠0) hnlog.ne']
    have hD : log (m:ℝ)≤log (D A (slowLift A n):ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast prefix_product_carrier (A:=A) (show 1≤n by omega))
    have hsq : (log (H A (slowLift A n)))^2≤ell (slowLift A n) := by
      have H := sq_le_sq' (by linarith [Real.sqrt_nonneg (ell (slowLift A n))]) hs
      rw [Real.sq_sqrt (by rw [hl]; positivity)] at H
      exact H
    have H := (div_lt_iff₀ hnlog).mp hscale
    have H' := mul_lt_mul_of_pos_left H (show 0<2*b by positivity)
    rw [←mul_assoc,mul_div_cancel₀ _ (show (2*b:ℝ)≠0 by positivity)] at H'
    have hJ : b*ell n<(1-b)*log (m:ℝ) := by
      have K := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hb1.le)
      linarith
    have hK : b*ell (slowLift A n)<log (m:ℝ) := by rw [hl]; nlinarith
    apply (lt_div_iff₀ (sq_pos_of_pos hH)).mpr
    exact (mul_le_mul_of_nonneg_left hsq hb.le).trans_lt (hK.trans_le hD)
  exact (slowLift_top hA).frequently ((prefix_large_frequently hA).and_eventually hcarrier |>.mono (fun _ H=>H.2 H.1))

end ErdosSarkozySharp
