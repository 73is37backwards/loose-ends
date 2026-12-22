module

public import problems.sullivan_watling_divisibility.lean.MeanComplete

@[expose] public section
open Filter Finset
open scoped Topology BigOperators
namespace SullivanMax
open SullivanFixed SullivanMean

theorem slice_width (q N t : ℕ) (hq:2≤q) (ht:0<t) :
    sliceCount q N t ≤ N/(q*t)-N/(q*t+1) := by
  have hqt : 0<q*t := by positivity
  unfold sliceCount
  calc
    _ ≤ (Ico (N/(q*t+1)+1) (N/(q*t)+1)).card := by
      apply card_le_card
      intro s hs
      simp only [sliceSet,mem_filter,mem_range] at hs
      obtain ⟨hsN,hsq,hcop,hdiv⟩ := hs
      have hs0 : 0<s := by omega
      have h := (Nat.div_eq_iff hs0).mp hdiv
      have hlo : q*t*s≤N := h.1
      have hhi : N<(q*t+1)*s := by rw [Nat.add_mul,one_mul]; omega
      have hupper := (Nat.le_div_iff_mul_le hqt).mpr (by simpa [mul_comm] using hlo)
      have hlower := (Nat.div_lt_iff_lt_mul (by omega:0<q*t+1)).mpr (by simpa [mul_comm] using hhi)
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    _ = _ := by simp

theorem all_slices (q N : ℕ) (hq:0<q) :
    ∑ i∈range (N/(q*q)),sliceCount q N (i+1) = fixedCount q N := by
  rw [sum_slice q N _ hq]
  unfold fixedCount
  congr 1
  apply filter_eq_self.mpr
  intro s hs
  obtain ⟨hpos,heq⟩ := fixed_fiber q N s hq hs
  have hqs : q<s := (mem_filter.mp hs).2.1
  have hdiv : N/s≤N/q := Nat.div_le_div_left (by omega) hq
  have H := Nat.div_le_div_right (c:=q) hdiv
  have HH : N/s/q≤N/(q*q) := by simpa only [Nat.div_div_eq_div_mul] using H
  omega

theorem slice_real_bound (q N t : ℕ) (hq:2≤q) (ht:0<t) :
    (sliceCount q N t:ℝ) ≤ (N:ℝ)*term q t+1 := by
  let m := q*t
  have hm : 0<m := by unfold m; positivity
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hm1r : (0:ℝ)<(m+1:ℕ) := by positivity
  have hle : N/(m+1)≤N/m := Nat.div_le_div_left (by omega) hm
  have h := slice_width q N t hq ht
  change sliceCount q N t≤N/m-N/(m+1) at h
  have hcast : (sliceCount q N t:ℝ) ≤ (↑(N/m):ℝ)-↑(N/(m+1)) := by
    exact_mod_cast (show sliceCount q N t≤N/m-N/(m+1) from h)
  have L := Nat.mod_add_div N m
  have L' : (↑(N%m):ℝ)+(m:ℝ)*(↑(N/m):ℝ)=N := by exact_mod_cast L
  have R := Nat.mod_add_div N (m+1)
  have R' : (↑(N%(m+1)):ℝ)+((m+1:ℕ):ℝ)*(↑(N/(m+1)):ℝ)=N := by exact_mod_cast R
  have RL : (↑(N%(m+1)):ℝ)<(m+1:ℕ) := by exact_mod_cast Nat.mod_lt N (by omega : 0<m+1)
  have L0 : (0:ℝ)≤↑(N%m) := by positivity
  have HU : (↑(N/m):ℝ)≤(N:ℝ)/m := (le_div_iff₀ hmr).mpr (by nlinarith)
  have HL : (N:ℝ)/((m+1:ℕ):ℝ)-1≤(↑(N/(m+1)):ℝ) := by
    apply (sub_le_iff_le_add).2
    exact (div_le_iff₀ hm1r).mpr (by nlinarith)
  have HE : (N:ℝ)/m-(N:ℝ)/((m+1:ℕ):ℝ) = (N:ℝ)*term q t := by
    unfold term m
    push_cast
    field_simp
    ring
  linarith

theorem uniform_bound (q N : ℕ) (hq:2≤q) :
    (fixedCount q N:ℝ) ≤ 3*(N:ℝ)/(q:ℝ)^2 := by
  let T := N/(q*q)
  have hqr : (0:ℝ)<q := by positivity
  have hT : (T:ℝ)≤(N:ℝ)/(q:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H := Nat.div_mul_le_self N (q*q)
    unfold T
    rw [pow_two]
    exact_mod_cast H
  have hsum : ∑ i∈range T, term q (i+1) ≤ inner q :=
    (inner_summable q (by omega)).sum_le_tsum (range T) (fun i _=>term_nonneg _ _)
  have hmax := inner_coarse q (by omega)
  have hN0 : (0:ℝ)≤N := by positivity
  rw [←all_slices q N (by omega),Nat.cast_sum]
  calc
    _ ≤ ∑ i∈range T, ((N:ℝ)*term q (i+1)+1) :=
      sum_le_sum (fun i _=>slice_real_bound q N (i+1) hq (by omega))
    _ = (N:ℝ)*(∑ i∈range T,term q (i+1))+T := by
      rw [sum_add_distrib,←mul_sum]
      simp
    _ ≤ (N:ℝ)*(2/(q:ℝ)^2)+(N:ℝ)/(q:ℝ)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (hsum.trans hmax) hN0) hT
    _ = _ := by ring


noncomputable def ratio (N : ℕ) : ℝ := (DivPairs.v N:ℝ)/N
noncomputable def atom (i N : ℕ) : ℝ :=
    if (i+2)∣N then (fixedCount (i+2) N:ℝ)/N else 0
noncomputable def divisorAtom (i N : ℕ) : ℝ :=
    if (i+2)∣N then fixedLimit i else 0
noncomputable def divisorSum (N : ℕ) : ℝ := ∑' i, divisorAtom i N
noncomputable def Cmax : ℝ := ∑' i, fixedLimit i
noncomputable def Cmax7 : ℝ := ∑' i, if 7∣i+2 then 0 else fixedLimit i

theorem atom_nonneg (i N : ℕ) : 0≤atom i N := by unfold atom; split_ifs <;> positivity

theorem atom_bound (i N : ℕ) : atom i N≤3/((i+2:ℕ):ℝ)^2 := by
  unfold atom
  split_ifs with hd
  · by_cases hN:N=0
    · simp [hN]; positivity
    · have hNr : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hN
      apply (div_le_iff₀ hNr).2
      have H := uniform_bound (i+2) N (by omega)
      exact H.trans_eq (by ring)
  · positivity

theorem fixedLimit_nonneg (i : ℕ) : 0≤fixedLimit i := by
  unfold fixedLimit SullivanMean.inner
  exact mul_nonneg (by positivity) (tsum_nonneg (fun j=>term_nonneg _ _))

theorem fixedLimit_bound (i : ℕ) : fixedLimit i≤2/((i+2:ℕ):ℝ)^2 := by
  let q := i+2
  have hqr : (0:ℝ)<q := by positivity
  have hp : (q.totient:ℝ)/q≤1 := (div_le_one hqr).2 (by exact_mod_cast Nat.totient_le q)
  have hin : inner q≤2/(q:ℝ)^2 := inner_coarse q (by omega)
  have hin0 : 0 ≤ SullivanMean.inner q := tsum_nonneg (fun j=>term_nonneg _ _)
  unfold fixedLimit
  change (q.totient:ℝ)/q * SullivanMean.inner q ≤ 2/(q:ℝ)^2
  calc
    _ ≤ 1*SullivanMean.inner q := mul_le_mul_of_nonneg_right hp hin0
    _ ≤ _ := by simpa using hin

theorem divisorAtom_nonneg (i N : ℕ) : 0≤divisorAtom i N := by
  unfold divisorAtom
  split_ifs
  · exact fixedLimit_nonneg i
  · norm_num

theorem divisorAtom_bound (i N : ℕ) : divisorAtom i N≤2/((i+2:ℕ):ℝ)^2 := by
  unfold divisorAtom
  split_ifs
  · exact fixedLimit_bound i
  · positivity

theorem bound_summable (C : ℝ) : Summable (fun i:ℕ=>C/((i+2:ℕ):ℝ)^2) := by
  have H := (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2))
  simpa only [mul_one_div] using H.mul_left C

theorem atom_summable (N : ℕ) : Summable (fun i => atom i N) :=
  Summable.of_nonneg_of_le (fun i=>atom_nonneg i N) (fun i=>atom_bound i N) (bound_summable 3)

theorem divisorAtom_summable (N : ℕ) : Summable (fun i => divisorAtom i N) :=
  Summable.of_nonneg_of_le (fun i=>divisorAtom_nonneg i N) (fun i=>divisorAtom_bound i N) (bound_summable 2)

theorem fixedLimit_summable : Summable fixedLimit :=
  Summable.of_nonneg_of_le fixedLimit_nonneg fixedLimit_bound (bound_summable 2)

theorem ratio_eq (N : ℕ) : ratio N = ∑' i,atom i N := by
  have H := SullivanMeanLimit.count_decompose N N le_rfl
    (fun _q _b hq hb hN=>SullivanMeanLimit.independence_iff hq hb hN)
  change DivPairs.v N= _ at H
  unfold ratio
  rw [H,Nat.cast_sum,Finset.sum_div,tsum_eq_sum (s:=range N)]
  · apply sum_congr rfl
    intro i hi
    unfold atom SullivanMeanLimit.byFirst fixedCount fixedSet
    split_ifs <;> simp
  · intro i hi
    have HN : N ≤ i := by simpa [mem_range] using hi
    have H0 : fixedCount (i+2) N=0 := by
      unfold fixedCount fixedSet
      rw [card_eq_zero]
      apply filter_eq_empty_iff.mpr
      intro b hb
      simp only [mem_range] at hb
      intro h
      omega
    simp [atom,H0]

theorem atom_pointwise (i : ℕ) :
    Tendsto (fun N => atom i N-divisorAtom i N) atTop (𝓝 0) := by
  let q := i+2
  have hq : 0<q := by dsimp [q]; omega
  have hdiv : Tendsto (fun N : ℕ=>N/q-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop ((b+1)*q)] with N hN
    have H := (Nat.le_div_iff_mul_le hq).mpr hN
    omega
  have H := ((fixedLimit_tendsto i).comp hdiv).sub
    (tendsto_const_nhds : Tendsto (fun _ : ℕ=>fixedLimit i) atTop (𝓝 (fixedLimit i)))
  rw [sub_self] at H
  rw [Metric.tendsto_nhds] at H ⊢
  intro ε hε
  filter_upwards [H ε hε,eventually_ge_atTop (1:ℕ)] with N hN hpos
  have Hs := SullivanMeanLimit.sparse_count i N (by omega)
  change (if q∣N then SullivanMeanLimit.countFunction i (N/q-1) else 0)=atom i N at Hs
  unfold divisorAtom
  rw [←Hs]
  by_cases hd:q∣N
  · simpa only [q,hd,ite_true,Function.comp_apply] using hN
  · simp [q,hd,hε]

theorem atom_diff_bound (i N : ℕ) : ‖atom i N-divisorAtom i N‖≤5/((i+2:ℕ):ℝ)^2 := by
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |atom i N|+|divisorAtom i N| := abs_sub _ _
    _ = atom i N+divisorAtom i N := by rw [abs_of_nonneg (atom_nonneg _ _),abs_of_nonneg (divisorAtom_nonneg _ _)]
    _ ≤ 3/((i+2:ℕ):ℝ)^2+2/((i+2:ℕ):ℝ)^2 :=
      add_le_add (atom_bound _ _) (divisorAtom_bound _ _)
    _ = _ := by ring

theorem divisor_approximation : Tendsto (fun N=>ratio N-divisorSum N) atTop (𝓝 0) := by
  have H := tendsto_tsum_of_dominated_convergence
    (bound:=fun i:ℕ=>5/((i+2:ℕ):ℝ)^2)
    (f:=fun N i=>atom i N-divisorAtom i N) (g:=fun _=>0)
    (bound_summable 5) atom_pointwise
    (Eventually.of_forall (fun N i=>atom_diff_bound i N))
  simp only [tsum_zero] at H
  apply H.congr
  intro N
  rw [(atom_summable N).tsum_sub (divisorAtom_summable N),←ratio_eq,divisorSum]


end SullivanMax
