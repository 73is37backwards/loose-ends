module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

@[expose] public section

namespace ErdosGPF

open Finset Filter Topology

noncomputable def apAverage (f : ℕ → ℝ) (M s N : ℕ) : ℝ :=
  (∑ i ∈ range N, f (M*i+s)) / (N : ℝ)

noncomputable def positiveIndicator (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  if a n = 0 then 0 else 1

noncomputable def nonunitIndicator (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  if a n = 1 then 0 else 1

private theorem average_mono {f g : ℕ → ℝ} {M s N : ℕ}
    (h : ∀ i < N, f (M*i+s) ≤ g (M*i+s)) :
    apAverage f M s N ≤ apAverage g M s N := by
  unfold apAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun i hi => h i (mem_range.mp hi))

private theorem average_const {M s N : ℕ} (hN : 0 < N) (c : ℝ) :
    apAverage (fun _ => c) M s N = c := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  simp [apAverage, nsmul_eq_mul, hn]

private theorem ap_sub_const {M s N : ℕ} (hN : 0 < N) (T : ℕ → ℝ) (c : ℝ) :
    apAverage (fun n => T n - c) M s N = apAverage T M s N - c := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  simp only [apAverage, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp

private theorem ap_sum_shift {s N : ℕ} (hN : 0 < N) (T : ℕ → ℝ) (c : ℝ) :
    apAverage (fun n => T n + T (n+1) - 2*c) 1 s N =
      apAverage T 1 s N + apAverage T 1 (s+1) N - 2*c := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  simp only [apAverage, one_mul, sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, Nat.add_assoc]
  field_simp

private theorem positive_nat_eventually : ∀ᶠ N : ℕ in atTop, 0 < N :=
  eventually_atTop.2 ⟨1, fun _ h => by omega⟩

private theorem nonunit_le_one (a : ℕ → ℕ) (n : ℕ) : nonunitIndicator a n ≤ 1 := by
  unfold nonunitIndicator
  split <;> norm_num

/-- A positive lower bound for the unshifted proportion of nonunit coefficients
survives deletion of any fixed initial segment. -/
private theorem nonunit_shift (a : ℕ → ℕ)
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop, ε ≤ apAverage (nonunitIndicator a) 1 0 N)
    (s : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop, ε ≤ apAverage (nonunitIndicator a) 1 s N := by
  obtain ⟨ε, he, hev⟩ := h
  obtain ⟨L, hL⟩ := eventually_atTop.1 hev
  obtain ⟨K : ℕ, hK⟩ := exists_nat_gt ((s:ℝ)/(ε/2))
  refine ⟨ε/2, by positivity, eventually_atTop.2 ⟨max L (max K 1), ?_⟩⟩
  intro N hN
  have hNL : L ≤ N := (le_max_left _ _).trans hN
  have hNK : K ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNpos : 0 < N := by
    have := (le_max_right K 1).trans ((le_max_right L _).trans hN)
    omega
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hNpos
  have hR : (s:ℝ) ≤ (N:ℝ)*(ε/2) :=
    (div_le_iff₀ (by positivity : 0 < ε/2)).mp (hK.le.trans (by exact_mod_cast hNK))
  have hg := hL (s+N) (by omega)
  have hsum : (∑ i ∈ range s, nonunitIndicator a i) ≤ s := by
    calc
      _ ≤ ∑ _i ∈ range s, (1:ℝ) := sum_le_sum (fun i _ => nonunit_le_one a i)
      _ = s := by simp
  simp only [apAverage, one_mul, add_zero, Nat.cast_add] at hg
  rw [sum_range_add] at hg
  have hmul := (le_div_iff₀ (by positivity : 0 < (s:ℝ)+(N:ℝ))).mp hg
  have hstrong : ε/2 * (N:ℝ) ≤ ∑ i ∈ range N, nonunitIndicator a (i+s) := by
    simp only [Nat.add_comm s] at hmul
    nlinarith [mul_nonneg he.le (show 0 ≤ (s:ℝ) by positivity)]
  simpa only [apAverage, one_mul] using (le_div_iff₀ hNR).2 hstrong

private theorem ap_const_lower {T : ℕ → ℝ} {M s : ℕ} {C h : ℝ}
    (hmean : Tendsto (apAverage T M s) atTop (𝓝 h))
    (hbound : ∀ i, C ≤ T (M*i+s)) : C ≤ h := by
  by_contra! hbad
  have hev := hmean.eventually_lt_const hbad
  have hgood : ∀ᶠ N in atTop, C ≤ apAverage T M s N :=
    positive_nat_eventually.mono (fun N hN => by
      rw [← average_const (M:=M) (s:=s) hN C]
      exact average_mono (fun i _ => hbound i))
  have := (hgood.and hev).exists
  obtain ⟨N, hN, hN'⟩ := this
  exact (not_lt_of_ge hN) hN'

/-- An arithmetic progression of positive coefficients of density strictly greater than
three quarters cannot be supported by tails after subtracting a constant whose mean is
at most three quarters. -/
private theorem support_impossible (a : ℕ → ℕ) (T : ℕ → ℝ) {M s : ℕ} {C h : ℝ}
    (hmean : Tendsto (apAverage T M s) atTop (𝓝 h))
    (hs : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop, 3/4+ε ≤ apAverage (positiveIndicator a) M (s+1) N)
    (hC : h-C ≤ 3/4)
    (hbound : ∀ i, positiveIndicator a (M*i+s+1) ≤ T (M*i+s)-C) : False := by
  obtain ⟨ε, he, hev⟩ := hs
  have hgood := hmean.eventually_lt_const (show h < h+ε by linarith)
  obtain ⟨N, hN, hlo, hhi⟩ := (positive_nat_eventually.and (hev.and hgood)).exists
  have hn : (N:ℝ) ≠ 0 := by positivity
  have hsum : (∑ i ∈ range N, positiveIndicator a (M*i+(s+1))) ≤
      ∑ i ∈ range N, (T (M*i+s)-C) :=
    sum_le_sum (fun i _ => by simpa only [Nat.add_assoc] using hbound i)
  have hdiv := div_le_div_of_nonneg_right hsum (show 0 ≤ (N:ℝ) by positivity)
  have hright : (∑ i ∈ range N, (T (M*i+s)-C)) / (N:ℝ) =
      apAverage T M s N-C := ap_sub_const hN T C
  rw [hright] at hdiv
  change apAverage (positiveIndicator a) M (s+1) N ≤ _ at hdiv
  linarith

private theorem nonunit_impossible (a : ℕ → ℕ) (T : ℕ → ℝ) {s : ℕ} {h : ℝ}
    (hmean : ∀ s, Tendsto (apAverage T 1 s) atTop (𝓝 h))
    (hnonunit : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop, ε ≤ apAverage (nonunitIndicator a) 1 0 N)
    (hbound : ∀ i, nonunitIndicator a (i+s+1) ≤ T (i+s)+T (i+s+1)-2*h) : False := by
  obtain ⟨ε, he, hev⟩ := nonunit_shift a hnonunit (s+1)
  have hgood := (hmean s).eventually_lt_const (show h < h+ε/2 by linarith)
  have hgood' := (hmean (s+1)).eventually_lt_const (show h < h+ε/2 by linarith)
  obtain ⟨N, hN, hlo, hhi, hhi'⟩ := (positive_nat_eventually.and (hev.and (hgood.and hgood'))).exists
  have hsum : (∑ i ∈ range N, nonunitIndicator a (1*i+(s+1))) ≤
      ∑ i ∈ range N, (T (1*i+s)+T (1*i+s+1)-2*h) :=
    sum_le_sum (fun i _ => by simpa only [one_mul, Nat.add_assoc] using hbound i)
  have hdiv := div_le_div_of_nonneg_right hsum (show 0 ≤ (N:ℝ) by positivity)
  change apAverage (nonunitIndicator a) 1 (s+1) N ≤
    apAverage (fun n => T n + T (n+1)-2*h) 1 s N at hdiv
  rw [ap_sum_shift hN] at hdiv
  linarith

/-- Actual natural remainders of scaled rational tails evolve deterministically,
hence eventually follow a nonempty finite cycle. -/
private theorem eventual_periodic_remainders (t q : ℕ) (hq : 0 < q)
    (u a : ℕ → ℕ) (hrec : ∀ m, t*u m = q*a (m+1)+u (m+1)) :
    ∃ s M : ℕ, 0 < M ∧ ∀ m ≥ s, u (m+M)%q = u m%q := by
  let r : ℕ → ℕ := fun m => u m % q
  have hstep : ∀ m, r (m+1) = (t*r m)%q := by
    intro m
    have h := congrArg (fun z : ℕ => z%q) (hrec m)
    simp only [Nat.mul_add_mod_self_left] at h
    change (t*u m)%q = r (m+1) at h
    rw [← h, Nat.mul_mod]
    simp [r]
  let f : ℕ → Fin q := fun m => ⟨r m, Nat.mod_lt _ hq⟩
  obtain ⟨i,j,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he : r i = r j := congrArg Fin.val heq
  let s := min i j
  let M := max i j - s
  have hM : 0 < M := by
    dsimp [M,s]
    rcases lt_or_gt_of_ne hne with hh | hh
    · simp [min_eq_left hh.le, max_eq_right hh.le, Nat.sub_pos_of_lt hh]
    · simp [min_eq_right hh.le, max_eq_left hh.le, Nat.sub_pos_of_lt hh]
  have hbase : r (s+M) = r s := by
    have heq' : s + M = max i j := by
      dsimp [M,s]
      omega
    rw [heq']
    dsimp [s]
    rcases le_total i j with hh|hh
    · simpa [min_eq_left hh, max_eq_right hh] using he.symm
    · simpa [min_eq_right hh, max_eq_left hh] using he
  have hall : ∀ k, r (s+k+M) = r (s+k) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have h := congrArg (fun v => (t*v)%q) ih
      rw [← hstep, ← hstep] at h
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  refine ⟨s,M,hM,?_⟩
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact hall k

/-- Periodic rational carries cannot coexist with coefficient mean tails, positive
coefficient density above three quarters in every progression, and positive lower
density of coefficients different from one. -/
private theorem no_rational_scaled_tails (a : ℕ → ℕ) (t q : ℕ) (T : ℕ → ℝ)
    (u : ℕ → ℕ) (ht : 2 ≤ t) (hq : 0 < q)
    (hpos : ∀ m, 0 < T m) (hscale : ∀ m, (u m:ℝ) = (q:ℝ)*T m)
    (hrec : ∀ m, t*u m = q*a (m+1)+u (m+1))
    (hmean : ∀ M : ℕ, 0 < M → ∀ s, Tendsto (apAverage T M s) atTop (𝓝 (1/((t:ℝ)-1))))
    (hsupport : ∀ M : ℕ, 0 < M → ∀ s, ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ N in atTop, 3/4+ε ≤ apAverage (positiveIndicator a) M s N)
    (hnonunit : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop, ε ≤ apAverage (nonunitIndicator a) 1 0 N) :
    False := by
  classical
  let b : ℕ → ℕ := fun m => u m / q
  let r : ℕ → ℕ := fun m => u m % q
  let d : ℕ → ℕ := fun m => t*r m / q
  let c : ℕ → ℝ := fun m => (r m:ℝ)/(q:ℝ)
  let H : ℝ := 1/((t:ℝ)-1)
  have htR : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have htm : (0:ℝ) < (t:ℝ)-1 := by linarith
  have hTH : ((t:ℝ)-1)*H = 1 := by
    dsimp [H]
    field_simp
  have hdecomp : ∀ m, T m = (b m:ℝ)+c m := by
    intro m
    have h : r m + q*b m = u m := Nat.mod_add_div _ _
    have hh : (r m:ℝ)+(q:ℝ)*(b m:ℝ) = (q:ℝ)*T m := by
      rw [← hscale]
      exact_mod_cast h
    dsimp [c]
    field_simp
    linarith
  have hmod : ∀ m, r (m+1) = (t*r m)%q := by
    intro m
    have h := congrArg (fun z : ℕ => z%q) (hrec m)
    simp only [Nat.mul_add_mod_self_left] at h
    change (t*u m)%q = r (m+1) at h
    rw [← h, Nat.mul_mod]
    simp [r]
  have hfrac : ∀ m, (t:ℝ)*c m = (d m:ℝ)+c (m+1) := by
    intro m
    have hh : r (m+1) + q*d m = t*r m := by
      rw [hmod]
      exact Nat.mod_add_div _ _
    have hhR : (r (m+1):ℝ)+(q:ℝ)*(d m:ℝ) = (t:ℝ)*(r m:ℝ) := by exact_mod_cast hh
    dsimp [c]
    field_simp
    linarith
  have hcarry : ∀ m, (t:ℝ)*(b m:ℝ)+(d m:ℝ) = (a (m+1):ℝ)+(b (m+1):ℝ) := by
    intro m
    have hrecR : (t:ℝ)*(u m:ℝ) = (q:ℝ)*(a (m+1):ℝ)+(u (m+1):ℝ) := by exact_mod_cast hrec m
    have hT : (t:ℝ)*T m = (a (m+1):ℝ)+T (m+1) := by
      apply mul_left_cancel₀ hqR.ne'
      calc
        _ = (t:ℝ)*((q:ℝ)*T m) := by ring
        _ = (q:ℝ)*(a (m+1):ℝ)+(q:ℝ)*T (m+1) := by rwa [← hscale, ← hscale]
        _ = _ := by ring
    rw [hdecomp m, hdecomp (m+1), mul_add, hfrac m] at hT
    linarith
  have hc0 : ∀ m, 0 ≤ c m := fun m => div_nonneg (by positivity) hqR.le
  have hc1 : ∀ m, c m < 1 := by
    intro m
    apply (div_lt_iff₀ hqR).2
    simpa using (show (r m:ℝ) < q by exact_mod_cast Nat.mod_lt (u m) hq)
  obtain ⟨s,M,hM,hper⟩ := eventual_periodic_remainders t q hq u a hrec
  have hp : ∀ m ≥ s, r (m+M) = r m := hper
  have hAP : ∀ m ≥ s, ∀ i, r (M*i+m) = r m := by
    intro m hm i
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hp (M*i+m) (by omega)
      have he : M*(i+1)+m = M*i+m+M := by rw [Nat.mul_succ]; omega
      rw [he, h, ih]
  have hAPc : ∀ m ≥ s, ∀ i, c (M*i+m) = c m := by
    intro m hm i
    simp only [c, hAP m hm i]
  have hupper : ∀ m ≥ s, c m ≤ H := by
    intro m hm
    apply ap_const_lower (hmean M hM m)
    intro i
    rw [hdecomp, hAPc m hm i]
    linarith [show (0:ℝ) ≤ b (M*i+m) by positivity]
  have hzero_bound : ∀ m ≥ s, d m = 0 → 3/4 < H-c m := by
    intro m hm hd
    by_contra! hbad
    apply support_impossible a T (hmean M hM m) (hsupport M hM (m+1)) hbad
    intro i
    let j := M*i+m
    have hdj : d j = 0 := by
      change t*r (M*i+m)/q = 0
      rw [hAP m hm i]
      exact hd
    have hcj : c j = c m := hAPc m hm i
    change positiveIndicator a (j+1) ≤ T j-c m
    rw [hdecomp j, hcj]
    unfold positiveIndicator
    split
    · linarith [show (0:ℝ) ≤ b j by positivity]
    · rename_i hne
      have hb : 1 ≤ b j := by
        by_contra! hbad'
        have hb0 : b j = 0 := by omega
        have hca := hcarry j
        rw [hb0, hdj] at hca
        have ha : (0:ℝ) < a (j+1) := by exact_mod_cast (show 0 < a (j+1) by omega)
        have hb' : (0:ℝ) ≤ b (j+1) := by positivity
        norm_num at hca
        linarith
      have hbR : (1:ℝ) ≤ b j := by exact_mod_cast hb
      linarith
  by_cases hall : ∀ m ≥ s, 1 ≤ d m
  · have hex : ∃ k : ℕ, ∃ m ≥ s, r m = k := ⟨r s,s,le_rfl,rfl⟩
    obtain ⟨m, hm, he⟩ := Nat.find_spec hex
    have hmin : ∀ n ≥ s, r m ≤ r n := by
      intro n hn
      rw [he]
      exact Nat.find_min' hex ⟨n,hn,rfl⟩
    have hminc : ∀ n ≥ s, c m ≤ c n := by
      intro n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmin n hn) hqR.le
    have hD : (1:ℝ) ≤ d m := by exact_mod_cast hall m hm
    have hlo := hminc (m+1) (by omega)
    have hprod : 1 ≤ ((t:ℝ)-1)*c m := by nlinarith [hfrac m]
    have hH : H ≤ c m := (div_le_iff₀ htm).2 (by nlinarith)
    have hconst : ∀ n ≥ s, c n = H := by
      intro n hn
      exact le_antisymm (hupper n hn) (hH.trans (hminc n hn))
    have hd1 : ∀ n ≥ s, d n = 1 := by
      intro n hn
      have heq := hfrac n
      rw [hconst n hn, hconst (n+1) (by omega)] at heq
      have : (d n:ℝ) = 1 := by nlinarith
      exact_mod_cast this
    apply nonunit_impossible a T (s:=s) (fun n => hmean 1 (by omega) n) hnonunit
    intro i
    let j := i+s
    have hj : s ≤ j := by dsimp [j]; omega
    change nonunitIndicator a (j+1) ≤ T j+T (j+1)-2*H
    rw [hdecomp j, hdecomp (j+1), hconst j hj, hconst (j+1) (by omega)]
    unfold nonunitIndicator
    split
    · linarith [show (0:ℝ) ≤ b j by positivity, show (0:ℝ) ≤ b (j+1) by positivity]
    · rename_i hne
      have hb : 1 ≤ b j+b (j+1) := by
        by_contra! hb
        have hb0 : b j = 0 := by omega
        have hb1 : b (j+1) = 0 := by omega
        have heq := hcarry j
        rw [hb0, hb1, hd1 j hj] at heq
        have : (a (j+1):ℝ) = 1 := by norm_num at heq; linarith
        exact hne (by exact_mod_cast this)
      have hbR : (1:ℝ) ≤ (b j:ℝ)+(b (j+1):ℝ) := by exact_mod_cast hb
      linarith
  · push Not at hall
    obtain ⟨m,hm,hdlt⟩ := hall
    have hdz : d m = 0 := by omega
    have htwo : t = 2 := by
      by_contra hne
      have ht3 : (3:ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      have hH : H ≤ 1/2 := (div_le_iff₀ htm).2 (by nlinarith)
      have hbad := hzero_bound m hm hdz
      linarith [hc0 m]
    have h2R : (t:ℝ) = 2 := by exact_mod_cast htwo
    have hHeq : H = 1 := by norm_num [H,htwo]
    have hsmall : ∀ n ≥ s, d n = 0 → c n < 1/4 := by
      intro n hn hd
      linarith [hzero_bound n hn hd]
    have hzd : ∀ k, d (m+k) = 0 := by
      intro k
      induction k with
      | zero => simpa using hdz
      | succ k ih =>
        have hsmall' := hsmall (m+k) (by omega) ih
        have hf := hfrac (m+k)
        rw [ih, h2R] at hf
        have hlt : c (m+k+1) < 1/2 := by norm_num at hf; linarith
        have hf' := hfrac (m+k+1)
        rw [h2R] at hf'
        have hd' : (d (m+k+1):ℝ) < 1 := by linarith [hc0 (m+k+1+1)]
        have hdN : d (m+k+1) < 1 := by exact_mod_cast hd'
        simpa [Nat.add_assoc] using (show d (m+k+1) = 0 by omega)
    have hmono : Monotone (fun k : ℕ => c (m+k)) :=
      monotone_nat_of_le_succ (fun k => by
        have hf := hfrac (m+k)
        rw [hzd k, h2R] at hf
        simp only [Nat.cast_zero, zero_add] at hf
        have hc := hc0 (m+k)
        change c (m+k) ≤ c (m+k+1)
        linarith)
    have hperC : c (m+M) = c m := by simp only [c, hp m hm]
    have hcfirst : c m = 0 := by
      have hle := hmono (show 1 ≤ M by omega)
      simp only [hperC] at hle
      have hf := hfrac m
      rw [hdz,h2R] at hf
      norm_num at hf
      linarith [hc0 m]
    have hcz : ∀ k, c (m+k) = 0 := by
      intro k
      induction k with
      | zero => simpa using hcfirst
      | succ k ih =>
        have hf := hfrac (m+k)
        rw [hzd k, ih, h2R] at hf
        norm_num at hf
        simpa [Nat.add_assoc] using hf.symm
    have hbpos : ∀ k, 1 ≤ b (m+k) := by
      intro k
      have hp' := hpos (m+k)
      rw [hdecomp, hcz k, add_zero] at hp'
      have : 0 < b (m+k) := by exact_mod_cast hp'
      omega
    apply nonunit_impossible a T (s:=m) (fun n => hmean 1 (by omega) n) hnonunit
    intro i
    let j := i+m
    have h1 : c j = 0 := by simpa [j, Nat.add_comm] using hcz i
    have h2 : c (j+1) = 0 := by
      have := hcz (i+1)
      simpa only [j, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
    have hb1 : 1 ≤ b j := by simpa [j, Nat.add_comm] using hbpos i
    have hb2 : 1 ≤ b (j+1) := by
      have := hbpos (i+1)
      simpa only [j,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using this
    have hdj : d j = 0 := by simpa [j,Nat.add_comm] using hzd i
    change nonunitIndicator a (j+1) ≤ T j+T (j+1)-2*H
    rw [hHeq, hdecomp j, hdecomp (j+1), h1,h2]
    have h1R : (1:ℝ) ≤ b j := by exact_mod_cast hb1
    have h2R' : (1:ℝ) ≤ b (j+1) := by exact_mod_cast hb2
    unfold nonunitIndicator
    split
    · linarith
    · rename_i hne
      have hb : 3 ≤ b j+b (j+1) := by
        by_contra! hbad
        have hb1' : b j = 1 := by omega
        have hb2' : b (j+1) = 1 := by omega
        have heq := hcarry j
        rw [hb1',hb2',hdj,h2R] at heq
        have : (a (j+1):ℝ) = 1 := by norm_num at heq; linarith
        exact hne (by exact_mod_cast this)
      have hbR : (3:ℝ) ≤ (b j:ℝ)+(b (j+1):ℝ) := by exact_mod_cast hb
      linarith

/-- A positive-tail series with the stated equidistribution and indicator
density conditions cannot be rational, in any integer base at least two. -/
theorem irrational_of_tail_carry (a : ℕ → ℕ) (t : ℕ) (S : ℝ) (T : ℕ → ℝ) (pref : ℕ → ℤ)
    (ht : 2 ≤ t) (hpos : ∀ m, 0<T m)
    (hrec : ∀ m, (t:ℝ)*T m = (a (m+1):ℝ)+T (m+1))
    (hprefix : ∀ m, T m = (t:ℝ)^m*S-(pref m:ℝ))
    (hmean : ∀ M : ℕ, 0 < M → ∀ s, Tendsto (apAverage T M s) atTop (𝓝 (1/((t:ℝ)-1))))
    (hsupport : ∀ M : ℕ, 0 < M → ∀ s, ∃ ε : ℝ, 0<ε ∧
      ∀ᶠ N in atTop, 3/4+ε ≤ apAverage (positiveIndicator a) M s N)
    (hnonunit : ∃ ε : ℝ, 0<ε ∧ ∀ᶠ N in atTop, ε ≤ apAverage (nonunitIndicator a) 1 0 N) :
    Irrational S := by
  by_contra hirr
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational hirr
  have hqR : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  let z : ℕ → ℤ := fun m => (t:ℤ)^m*x.num-(x.den:ℤ)*pref m
  have hz : ∀ m, (z m:ℝ) = (x.den:ℝ)*T m := by
    intro m
    dsimp [z]
    push_cast
    rw [hprefix, hx, Rat.cast_def]
    field_simp
  have hzpos : ∀ m, 0 < z m := by
    intro m
    have h : (0:ℝ) < (z m:ℝ) := by rw [hz]; exact mul_pos hqR (hpos m)
    exact_mod_cast h
  let u := fun m => (z m).toNat
  have hscale : ∀ m, (u m:ℝ) = (x.den:ℝ)*T m := by
    intro m
    have hu : (u m:ℤ) = z m := Int.toNat_of_nonneg (hzpos m).le
    rw [← hz]
    exact_mod_cast hu
  have hrec' : ∀ m, t*u m = x.den*a (m+1)+u (m+1) := by
    intro m
    have h : (t:ℝ)*(u m:ℝ) = (x.den:ℝ)*(a (m+1):ℝ)+(u (m+1):ℝ) := by
      rw [hscale, hscale, mul_comm (t:ℝ), mul_assoc, mul_comm (T m) (t:ℝ), hrec, mul_add]
    exact_mod_cast h
  exact no_rational_scaled_tails a t x.den T u ht x.den_pos hpos hscale hrec' hmean hsupport hnonunit

end ErdosGPF
