module

public import problems.sullivan_watling_divisibility.lean.DivisorApproximation
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
open Filter Finset
open scoped Topology BigOperators
namespace SullivanMax
open SullivanMean SullivanFixed

theorem ratio_nonneg (N : ℕ) : 0≤ratio N := by unfold ratio; positivity

theorem ratio_bound (N : ℕ) : ratio N≤∑' i:ℕ,3/((i+2:ℕ):ℝ)^2 := by
  rw [ratio_eq]
  exact (atom_summable N).tsum_le_tsum (fun i=>atom_bound i N) (bound_summable 3)

theorem divisorSum_le (N : ℕ) : divisorSum N≤Cmax := by
  unfold divisorSum Cmax
  apply (divisorAtom_summable N).tsum_le_tsum _ fixedLimit_summable
  intro i
  unfold divisorAtom
  split_ifs
  · rfl
  · exact fixedLimit_nonneg i

theorem fixedLimit7_summable : Summable (fun i : ℕ => if 7∣i+2 then 0 else fixedLimit i) := by
  apply Summable.of_nonneg_of_le _ _ fixedLimit_summable
  · intro i
    split_ifs
    · norm_num
    · exact fixedLimit_nonneg i
  · intro i
    split_ifs
    · exact fixedLimit_nonneg i
    · rfl

theorem divisorSum_le7 (N : ℕ) (hN:¬7∣N) : divisorSum N≤Cmax7 := by
  unfold divisorSum Cmax7
  apply (divisorAtom_summable N).tsum_le_tsum _ fixedLimit7_summable
  intro i
  unfold divisorAtom
  by_cases hd:7∣i+2
  · have hnot : ¬(i+2)∣N := fun h=>hN (hd.trans h)
    simp [hd,hnot]
  · simp only [hd,ite_false]
    split_ifs
    · rfl
    · exact fixedLimit_nonneg i

theorem ratio_subsequence (Ns : ℕ→ℕ) (hN:Tendsto Ns atTop atTop)
    (P : ℕ→Prop) [DecidablePred P]
    (hd : ∀ i:ℕ, ∀ᶠ n in atTop, ((i+2)∣Ns n)↔P (i+2)) :
    Tendsto (fun n=>ratio (Ns n)) atTop (𝓝 (∑' i:ℕ,if P (i+2) then fixedLimit i else 0)) := by
  have H := tendsto_tsum_of_dominated_convergence (𝓕:=atTop)
    (f:=fun n i=>divisorAtom i (Ns n))
    (g:=fun i=>if P (i+2) then fixedLimit i else 0)
    (bound:=fun i=>2/((i+2:ℕ):ℝ)^2)
    (bound_summable 2) ?_ ?_
  · have HH := (divisor_approximation.comp hN).add H
    simpa only [Function.comp_apply,divisorSum,zero_add,sub_add_cancel] using HH
  · intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [hd i] with n hn
    simp [divisorAtom,hn]
  · exact Eventually.of_forall (fun n i=>by rw [Real.norm_eq_abs,abs_of_nonneg (divisorAtom_nonneg _ _)]; exact divisorAtom_bound _ _)

def NsAll (n : ℕ) : ℕ := (n+1).factorial

theorem NsAll_tendsto : Tendsto NsAll atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact (by omega : b≤n+1).trans (Nat.self_le_factorial _)

theorem ratio_NsAll : Tendsto (fun n=>ratio (NsAll n)) atTop (𝓝 Cmax) := by
  have H := ratio_subsequence NsAll NsAll_tendsto (fun _=>True) (fun i=>by
    filter_upwards [eventually_ge_atTop (i+2)] with n hn
    simp only [iff_true]
    exact Nat.dvd_factorial (by omega) (by omega))
  simpa [Cmax] using H

def prod7 : ℕ→ℕ
  | 0 => 1
  | n+1 => if 7∣n+1 then prod7 n else (n+1)*prod7 n

theorem prod7_pos (n : ℕ) : 0<prod7 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [prod7]
    split_ifs
    · exact ih
    · positivity

theorem prod7_notdvd (n : ℕ) : ¬7∣prod7 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [prod7]
    split_ifs with h
    · exact ih
    · intro hd
      exact ((show Nat.Prime 7 by decide).dvd_mul.mp hd).elim h ih

theorem dvd_prod7 (q n : ℕ) (hq:0<q) (hqn:q≤n) (hd:¬7∣q) : q∣prod7 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prod7]
    by_cases h:q=n+1
    · subst q
      simp [hd]
    · have hle : q≤n := by omega
      have hh := ih hle
      split_ifs
      · exact hh
      · exact dvd_mul_of_dvd_right hh _

def Ns7 (n : ℕ) : ℕ := (7*n+1)*prod7 n

theorem Ns7_notdvd (n : ℕ) : ¬7∣Ns7 n := by
  unfold Ns7
  intro h
  have H := (show Nat.Prime 7 by decide).dvd_mul.mp h
  rcases H with h|h
  · omega
  · exact prod7_notdvd n h

theorem Ns7_tendsto : Tendsto Ns7 atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  unfold Ns7
  have H := prod7_pos n
  nlinarith

theorem ratio_Ns7 : Tendsto (fun n=>ratio (Ns7 n)) atTop (𝓝 Cmax7) := by
  have H := ratio_subsequence Ns7 Ns7_tendsto (fun q=>¬7∣q) (fun i=>by
    filter_upwards [eventually_ge_atTop (i+2)] with n hn
    constructor
    · intro hd H
      exact Ns7_notdvd n (H.trans hd)
    · intro hd
      exact dvd_mul_of_dvd_right (dvd_prod7 (i+2) n (by omega) hn hd) _)
  convert H using 2
  unfold Cmax7
  congr 1
  ext i
  by_cases h:7∣i+2 <;> simp [h]

theorem ratio_prime (N : ℕ) (hN:Nat.Prime N) : ratio N=0 := by
  rw [ratio_eq]
  have Hzero : ∀ i, atom i N=0 := by
    intro i
    unfold atom
    split_ifs with hd
    · have H := (Nat.dvd_prime hN).mp hd
      have HN : i+2=N := by omega
      have H0 : fixedCount (i+2) N=0 := by
        unfold fixedCount fixedSet
        rw [card_eq_zero]
        apply filter_eq_empty_iff.mpr
        intro b hb h
        simp only [mem_range] at hb
        omega
      simp [H0]
    · rfl
  simp [Hzero]

noncomputable def NsPrime (n : ℕ) := Classical.choose (Nat.exists_infinite_primes n)

theorem NsPrime_tendsto : Tendsto NsPrime atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hn.trans (Classical.choose_spec (Nat.exists_infinite_primes n)).1

theorem ratio_NsPrime : Tendsto (fun n=>ratio (NsPrime n)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr
  intro n
  exact (ratio_prime _ (Classical.choose_spec (Nat.exists_infinite_primes n)).2).symm



theorem limsup_generic (F : Filter ℕ) [NeBot F] (hF:F≤atTop)
    (C : ℝ) (hu:∀ᶠ N in F,divisorSum N≤C)
    (Ns:ℕ→ℕ) (hNs:Tendsto Ns atTop F)
    (hseq:Tendsto (fun n=>ratio (Ns n)) atTop (𝓝 C)) :
    limsup ratio F=C := by
  have hb : F.IsBoundedUnder (·≤·) ratio := isBoundedUnder_of_eventually_le (Eventually.of_forall ratio_bound)
  have hc : F.IsCoboundedUnder (·≤·) ratio := isCoboundedUnder_le_of_le F ratio_nonneg
  apply le_antisymm
  · apply (limsup_le_iff hc hb).2
    intro y hy
    have H := (Metric.tendsto_nhds.1 (divisor_approximation.mono_left hF)) (y-C) (by linarith)
    filter_upwards [H,hu] with N hN hU
    rw [Real.dist_eq,sub_zero] at hN
    linarith [le_abs_self (ratio N-divisorSum N)]
  · apply le_limsup_of_le hb
    intro b hb'
    exact le_of_tendsto hseq (hNs.eventually hb')

theorem ratio_limsup : limsup ratio atTop=Cmax :=
  limsup_generic atTop le_rfl Cmax (Eventually.of_forall divisorSum_le) NsAll NsAll_tendsto ratio_NsAll

def F7 : Filter ℕ := atTop ⊓ 𝓟 {N:ℕ | ¬7∣N}

theorem Ns7_tendsto_F7 : Tendsto Ns7 atTop F7 := by
  unfold F7
  exact tendsto_inf.2 ⟨Ns7_tendsto,tendsto_principal.2 (Eventually.of_forall Ns7_notdvd)⟩

theorem ratio_limsup7 : limsup ratio F7=Cmax7 := by
  let _ : NeBot F7 := Ns7_tendsto_F7.neBot
  apply limsup_generic F7 (by exact inf_le_left) Cmax7 _ Ns7 Ns7_tendsto_F7 ratio_Ns7
  have H : ∀ᶠ N in F7,¬7∣N := by
    exact (show ∀ᶠ N in 𝓟 {N:ℕ | ¬7∣N},¬7∣N from by simp).filter_mono inf_le_right
  exact H.mono (fun N hN=>divisorSum_le7 N hN)

theorem ratio_liminf : liminf ratio atTop=0 := by
  have hb : (atTop : Filter ℕ).IsBoundedUnder (·≥·) ratio :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall ratio_nonneg)
  have hc : (atTop : Filter ℕ).IsCoboundedUnder (·≥·) ratio :=
    isCoboundedUnder_ge_of_le _ ratio_bound
  apply le_antisymm
  · apply liminf_le_of_le hb
    intro b hb'
    exact ge_of_tendsto ratio_NsPrime (NsPrime_tendsto.eventually hb')
  · exact le_liminf_of_le hc (Eventually.of_forall ratio_nonneg)

theorem sharp_extrema : limsup ratio atTop=Cmax ∧ liminf ratio atTop=0 ∧
    limsup ratio F7=Cmax7 := ⟨ratio_limsup,ratio_liminf,ratio_limsup7⟩

end SullivanMax
