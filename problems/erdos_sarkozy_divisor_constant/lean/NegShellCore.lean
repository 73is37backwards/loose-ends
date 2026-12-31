module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellPartition
public import problems.erdos_sarkozy_divisor_constant.lean.WeightUpper
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

noncomputable def negS (j:ℕ):ℝ := (2:ℝ)^j
noncomputable def negBin (C:ℝ)(p:ℕ):ℕ := ⌊ell p/log C⌋₊
noncomputable def negHigh (a j:ℕ):Finset ℕ :=
  a.primeFactors.filter (fun p:ℕ=>2*negS j<log (p:ℝ))
noncomputable def negLocal (a j:ℕ):Finset ℕ :=
  a.primeFactors.filter (fun p:ℕ=>log (p:ℝ)≤2*negS j)
def NegBand (X:ℕ)(C:ℝ)(B j a:ℕ):Prop :=
  Squarefree a ∧ (∀p∈a.primeFactors,3≤p) ∧ negS j≤shellGap X a ∧
  shellGap X a<2*negS j ∧ (negLocal a j).card=1 ∧
  (∀p∈negLocal a j,2*negS j/C<log (p:ℝ)) ∧
  ∀k:ℕ, ((negHigh a j).filter (fun p:ℕ=>negBin C p=k)).card≤B
noncomputable def negFamily (X:ℕ)(C:ℝ)(B:ℕ)(J:Finset ℕ):Finset ℕ :=
  (Icc 1 X).filter (fun a=>∃j∈J,NegBand X C B j a)

theorem negS_pos (j:ℕ):0<negS j:=by unfold negS; positivity
theorem negS_mono : Monotone negS := fun _ _ h=>pow_le_pow_right₀ (by norm_num) h

theorem ell_nonneg_of_three {p:ℕ}(hp:3≤p):0≤ell p:=by
  unfold ell
  apply log_nonneg
  have H:exp 1≤(3:ℝ):=Real.exp_one_lt_three.le
  have H':exp 1≤(p:ℝ):=H.trans (by exact_mod_cast hp)
  have := log_le_log (exp_pos _) H'
  rwa [log_exp] at this

theorem negBin_mono {C:ℝ}(hC:1<C) {p q:ℕ} (hp:2≤p) (hpq:p≤q) :
    negBin C p≤negBin C q:=Nat.floor_mono (div_le_div_of_nonneg_right (ell_mono_from_two hp hpq) (log_pos hC).le)

theorem neg_bin_window {C:ℝ}(hC:1<C) {p q:ℕ}(hp:3≤p)(hq:3≤q)
    (h1:log (q:ℝ)/C≤log (p:ℝ))(h2:log (p:ℝ)≤log (q:ℝ)):
    negBin C p≤negBin C q ∧ negBin C q≤negBin C p+1 := by
  have hC0:0<C:=by linarith
  have hlogC:0<log C:=log_pos hC
  have hp0:0<log (p:ℝ):=log_pos (by exact_mod_cast (show 1<p by omega))
  have hq0:0<log (q:ℝ):=log_pos (by exact_mod_cast (show 1<q by omega))
  have h1':ell q-ell p≤log C:=by
    have H:=log_le_log (by positivity : 0<log (q:ℝ)/C) h1
    rw [log_div hq0.ne' hC0.ne'] at H
    unfold ell
    linarith
  have h2':ell p≤ell q:=log_le_log hp0 h2
  refine ⟨Nat.floor_mono (div_le_div_of_nonneg_right h2' hlogC.le),?_⟩
  have hpL:0≤ell p/log C:=div_nonneg (ell_nonneg_of_three hp) hlogC.le
  have hqL:0≤ell q/log C:=div_nonneg (ell_nonneg_of_three hq) hlogC.le
  have H:(ell q/log C)≤ell p/log C+1:=by
    apply (div_le_iff₀ hlogC).mpr
    rw [add_mul,div_mul_cancel₀ _ hlogC.ne',one_mul]
    linarith
  have Hp:ell p/log C < (negBin C p:ℝ)+1:=Nat.lt_floor_add_one _
  have Hq:(negBin C q:ℝ)≤ell q/log C:=Nat.floor_le hqL
  have Hfin:(negBin C q:ℝ)<(negBin C p:ℝ)+2:=by linarith
  exact_mod_cast (show negBin C q≤negBin C p+1 by
    by_contra! h
    have Hbad:(negBin C p:ℝ)+2≤negBin C q:=by exact_mod_cast (show negBin C p+2≤negBin C q by omega)
    linarith)

theorem neg_window_card {C:ℝ}(hC:1<C) (Q:Finset ℕ)(B:ℕ)
    (hQ:∀p∈Q,3≤p)(hcap:∀k:ℕ,(Q.filter (fun p:ℕ=>negBin C p=k)).card≤B)
    {t:ℝ}(_ht:0<t):
    (Q.filter (fun p:ℕ=>t/C<log (p:ℝ)∧log (p:ℝ)≤t)).card≤2*B := by
  classical
  let R:=Q.filter (fun p:ℕ=>t/C<log (p:ℝ)∧log (p:ℝ)≤t)
  by_cases he:R.Nonempty
  · let q:=R.max' he
    have hq:=max'_mem R he
    have hqQ: q∈Q:=(mem_filter.mp hq).1
    let k:=negBin C q
    have hmap:∀p∈R,negBin C p∈Icc (k-1) k:=by
      intro p hp
      have hpQ: p∈Q:=(mem_filter.mp hp).1
      have hpq:p≤q:=le_max' R p hp
      have hlog:log (p:ℝ)≤log (q:ℝ):=log_le_log (by exact_mod_cast (show 0<p by linarith [hQ p hpQ])) (by exact_mod_cast hpq)
      have h1:log (q:ℝ)/C≤log (p:ℝ):=(div_le_div_of_nonneg_right (mem_filter.mp hq).2.2 (by linarith)).trans (mem_filter.mp hp).2.1.le
      have H:=neg_bin_window hC (hQ p hpQ) (hQ q hqQ) h1 hlog
      exact mem_Icc.mpr ⟨by omega,H.1⟩
    have hcard : R.card=∑i∈Icc (k-1) k,(R.filter (fun p:ℕ=>negBin C p=i)).card:=by
      simpa only [card_eq_sum_ones] using (sum_fiberwise_of_maps_to hmap (fun _=>(1:ℕ))).symm
    rw [hcard]
    calc
      _≤∑i∈Icc (k-1) k,B:=sum_le_sum (fun i _=> (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hcap i))
      _≤2*B:=by
        simp only [sum_const,Nat.card_Icc,nsmul_eq_mul]
        have H : k+1-(k-1)≤2:=by omega
        exact Nat.mul_le_mul_right B H
  · change R.card≤_
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    omega

#print axioms neg_window_card
end ErdosSarkozySharp
