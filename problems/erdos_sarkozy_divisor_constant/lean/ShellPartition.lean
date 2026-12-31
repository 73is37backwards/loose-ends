module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
public import Mathlib.Data.Nat.Log
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

noncomputable def shellGap (n a : ℕ) : ℝ := log (n:ℝ)-log (a:ℝ)
noncomputable def shellIndex (n a:ℕ) : ℕ := ⌊shellGap n a⌋₊
noncomputable def shellSet (n s:ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun a=>n<a^2 ∧ s≤shellIndex n a ∧ shellIndex n a<2*s)
noncomputable def shellTop (n i:ℕ) : ℕ := ⌊(n:ℝ)*exp (-(i:ℝ))⌋₊

theorem shell_index_bounds {n a:ℕ} (ha:1≤a) (han:a≤n) :
    0≤shellGap n a ∧ shellGap n a≤log (n:ℝ) := by
  have ha0:(0:ℝ)<a:=by exact_mod_cast (show 0<a by omega)
  have han':(a:ℝ)≤n:=by exact_mod_cast han
  unfold shellGap
  constructor
  · exact sub_nonneg.mpr (log_le_log ha0 han')
  · exact sub_le_self _ (log_nonneg (by exact_mod_cast ha))

theorem shell_bin_bounds {n a i:ℕ} (ha:1≤a) (han:a≤n)
    (hi:shellIndex n a=i) :
    a≤shellTop n i ∧ (shellTop n i:ℝ) < exp 1*(a:ℝ) ∧ shellTop n i≤n := by
  have hgap:=shell_index_bounds ha han
  have ha0:(0:ℝ)<a:=by exact_mod_cast (show 0<a by omega)
  have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hlo:(i:ℝ)≤shellGap n a:=by
    rw [←hi]
    exact Nat.floor_le hgap.1
  have hhi:shellGap n a < (i:ℝ)+1:=by
    rw [←hi]
    exact Nat.lt_floor_add_one _
  have hx:(0:ℝ)≤(n:ℝ)*exp (-(i:ℝ)):=by positivity
  have hexp : exp (shellGap n a) = (n:ℝ)/a := by
    unfold shellGap
    rw [exp_sub,exp_log hn0,exp_log ha0]
  have hle : (a:ℝ) ≤ (n:ℝ)*exp (-(i:ℝ)) := by
    have H:=exp_le_exp.mpr hlo
    rw [hexp] at H
    rw [exp_neg]
    apply (le_div_iff₀ (exp_pos _)).mpr
    have H' := (le_div_iff₀ ha0).mp H
    nlinarith
  have hlt : (n:ℝ)*exp (-(i:ℝ)) < exp 1*(a:ℝ) := by
    have H:=exp_lt_exp.mpr hhi
    rw [hexp,exp_add] at H
    rw [exp_neg]
    apply (div_lt_iff₀ (exp_pos _)).mpr
    have H':=(div_lt_iff₀ ha0).mp H
    nlinarith
  refine ⟨(Nat.le_floor_iff hx).mpr hle,(Nat.floor_le hx).trans_lt hlt,?_⟩
  unfold shellTop
  have H:exp (-(i:ℝ))≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have H':(n:ℝ)*exp (-(i:ℝ))≤n:=mul_le_of_le_one_right (by positivity) H
  simpa only [Nat.floor_natCast] using Nat.floor_mono H'

theorem shell_reciprocal_bound (f:ℕ→ℝ) {n s:ℕ} (hs:0<s) {C:ℝ}
    (hC:0≤C) (hf:∀ a,0≤f a)
    (hmean:∀ u:ℕ,u≤n→n<u^2→(∑a∈Icc 1 u,f a)≤C*(u:ℝ)/s) :
    (∑a∈shellSet n s,f a/(a:ℝ))≤exp 1*C := by
  classical
  have hmaps:∀ a∈shellSet n s,shellIndex n a∈Ico s (2*s):=by
    intro a ha
    exact mem_Ico.mpr (mem_filter.mp ha).2.2
  rw [←sum_fiberwise_of_maps_to hmaps (fun a=>f a/(a:ℝ))]
  calc
    _ ≤ ∑ _i∈Ico s (2*s),exp 1*C/s := by
      apply sum_le_sum
      intro i hi
      let F:=(shellSet n s).filter (fun a=>shellIndex n a=i)
      change (∑a∈F,f a/(a:ℝ))≤_
      by_cases hF:F.Nonempty
      · obtain ⟨a,ha⟩:=hF
        let u:=shellTop n i
        have ha':=mem_filter.mp (mem_filter.mp ha).1
        have hab:=mem_Icc.mp ha'.1
        obtain ⟨hau,_,hun⟩:=shell_bin_bounds hab.1 hab.2 (mem_filter.mp ha).2
        have hu:0<u:=by omega
        have hnu:n<u^2:=ha'.2.1.trans_le (Nat.pow_le_pow_left hau 2)
        have hsub:F⊆Icc 1 u:=by
          intro b hb
          have hb':=mem_Icc.mp (mem_filter.mp (mem_filter.mp hb).1).1
          exact mem_Icc.mpr ⟨hb'.1,(shell_bin_bounds hb'.1 hb'.2 (mem_filter.mp hb).2).1⟩
        calc
          _ ≤ ∑b∈F,(exp 1/(u:ℝ))*f b := by
            apply sum_le_sum
            intro b hb
            have hb':=mem_Icc.mp (hsub hb)
            have hb0:(0:ℝ)<b:=by exact_mod_cast (show 0<b by omega)
            have hu0:(0:ℝ)<u:=by exact_mod_cast hu
            have hbn: b≤n:=hb'.2.trans hun
            have hlt: (u:ℝ)<exp 1*b:=(shell_bin_bounds hb'.1 hbn (mem_filter.mp hb).2).2.1
            have hinv:(1:ℝ)/b≤exp 1/u:=by
              apply (div_le_div_iff₀ hb0 hu0).mpr
              simpa using hlt.le
            rw [←mul_one_div, mul_comm (f b)]
            exact mul_le_mul_of_nonneg_right hinv (hf b)
          _ ≤ ∑b∈Icc 1 u,(exp 1/(u:ℝ))*f b := sum_le_sum_of_subset_of_nonneg hsub
                (fun b _ _=>mul_nonneg (by positivity) (hf b))
          _ = exp 1/(u:ℝ)*(∑b∈Icc 1 u,f b) := by rw [mul_sum]
          _ ≤ exp 1/u*(C*(u:ℝ)/s) := mul_le_mul_of_nonneg_left (hmean u hun hnu) (by positivity)
          _ = _ := by
            have hu0:(u:ℝ)≠0:=by exact_mod_cast hu.ne'
            field_simp [hu0]
      · rw [not_nonempty_iff_eq_empty.mp hF,sum_empty]
        positivity
    _ = _ := by
      simp only [sum_const,Nat.card_Ico,nsmul_eq_mul]
      have h : 2*s-s=s:=by omega
      rw [h]
      have hs0:(s:ℝ)≠0:=by exact_mod_cast hs.ne'
      field_simp [hs0]

#print axioms shell_reciprocal_bound
end ErdosSarkozySharp
