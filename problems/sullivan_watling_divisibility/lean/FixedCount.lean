module

public import problems.sullivan_watling_divisibility.lean.MeanLimit
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Tactic

@[expose] public section
open Filter Finset
open scoped Topology BigOperators
namespace SullivanFixed

def copCount (q l u : ℕ) : ℕ := ((Ico l u).filter (fun x => q.Coprime x)).card

theorem copCount_blocks (q l k : ℕ) :
    copCount q l (l+q*k) = q.totient*k := by
  induction k with
  | zero => simp [copCount]
  | succ k ih =>
    have h₁ : l≤l+q*k := by omega
    have h₂ : l+q*k≤l+q*k+q := by omega
    unfold copCount at ih ⊢
    rw [Nat.mul_succ,←add_assoc,←Ico_union_Ico_eq_Ico h₁ h₂,filter_union,
        card_union_of_disjoint]
    · rw [ih,Nat.filter_coprime_Ico_eq_totient,Nat.mul_succ]
    · exact (Ico_disjoint_Ico_consecutive l (l+q*k) (l+q*k+q)).mono
        (filter_subset _ _) (filter_subset _ _)

theorem copCount_bounds (q l u : ℕ) (hq:0<q) (hlu:l≤u) :
    q.totient*((u-l)/q) ≤ copCount q l u ∧
    copCount q l u ≤ q.totient*((u-l)/q+1) := by
  constructor
  · rw [←copCount_blocks q l ((u-l)/q)]
    unfold copCount
    apply card_le_card
    apply filter_subset_filter
    intro x hx
    simp only [mem_Ico] at hx ⊢
    have H := Nat.mul_div_le (u-l) q
    exact ⟨hx.1,by omega⟩
  · unfold copCount
    simpa [Nat.add_sub_of_le hlu] using Nat.Ico_filter_coprime_le (a:=q) l (u-l) (by omega)


def fixedSet (q N : ℕ) : Finset ℕ :=
  (range N).filter (fun s => q < s ∧ q.Coprime s ∧ q∣N/s)
def fixedCount (q N : ℕ) := (fixedSet q N).card
def sliceSet (q N t : ℕ) : Finset ℕ :=
  (range N).filter (fun s => q<s ∧ q.Coprime s ∧ N/s=q*t)
def sliceCount (q N t : ℕ) := (sliceSet q N t).card
noncomputable def f (q k : ℕ) : ℝ := (fixedCount q (q*(k+1)) : ℝ)/(q*(k+1):ℕ)
noncomputable def g (q k i : ℕ) : ℝ := (sliceCount q (q*(k+1)) (i+1) : ℝ)/(q*(k+1):ℕ)

theorem slice_eq_interval (q N t : ℕ) (hq:2≤q) (ht:0<t)
    (_hN:0<N) (hlarge:q≤N/(q*t+1)) :
    sliceCount q N t = copCount q (N/(q*t+1)+1) (N/(q*t)+1) := by
  unfold sliceCount sliceSet copCount
  congr 1
  ext s
  simp only [mem_filter,mem_range,mem_Ico]
  have hqt : 0<q*t := by positivity
  have hqt1 : 0<q*t+1 := by omega
  constructor
  · rintro ⟨hsN,hsq,hcop,hdiv⟩
    have hs0 : 0<s := by omega
    have h := (Nat.div_eq_iff hs0).mp hdiv
    have hlo : q*t*s≤N := h.1
    have hhi : N<(q*t+1)*s := by rw [Nat.add_mul,one_mul]; omega
    exact ⟨⟨by have := (Nat.div_lt_iff_lt_mul hqt1).mpr (by simpa [mul_comm] using hhi); omega,
            by have := (Nat.le_div_iff_mul_le hqt).mpr (by simpa [mul_comm] using hlo); omega⟩,hcop⟩
  · rintro ⟨⟨hlo,hhi⟩,hcop⟩
    have hsq : q<s := by omega
    have hupper : s≤N/(q*t) := by omega
    have hmul : q*t*s≤N := by simpa [mul_comm] using (Nat.le_div_iff_mul_le hqt).mp hupper
    have hlower : N/(q*t+1)<s := by omega
    have hmul' : N<(q*t+1)*s := by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hqt1).mp hlower
    have hsN : s<N := by
      have hh : 2≤q*t := by nlinarith
      nlinarith
    exact ⟨hsN,hsq,hcop,Nat.div_eq_of_lt_le hmul hmul'⟩

theorem fixed_fiber (q N s : ℕ) (hq:0<q) (hs:s∈fixedSet q N) :
    0 < N/s/q ∧ N/s=q*(N/s/q) := by
  simp only [fixedSet,mem_filter,mem_range] at hs
  have hpos : 0<N/s := Nat.div_pos (by omega) (by omega)
  have heq : N/s=q*(N/s/q) := by rw [mul_comm,Nat.div_mul_cancel hs.2.2.2]
  refine ⟨Nat.pos_of_ne_zero (fun h => ?_),heq⟩
  rw [h,mul_zero] at heq
  exact (Nat.ne_of_gt hpos) heq

theorem slice_fiber_eq (q N i : ℕ) (hq:0<q) :
    sliceSet q N (i+1) = (fixedSet q N).filter (fun s => N/s/q-1=i) := by
  ext s
  simp only [mem_filter,sliceSet,fixedSet,mem_range]
  constructor
  · rintro ⟨hsN,hsq,hcop,hdiv⟩
    refine ⟨⟨hsN,hsq,hcop,⟨i+1,hdiv⟩⟩,?_⟩
    rw [hdiv,Nat.mul_div_cancel_left _ hq]
    omega
  · rintro ⟨⟨hsN,hsq,hcop,hqd⟩,hidx⟩
    have hmem : s∈fixedSet q N := by exact mem_filter.mpr ⟨mem_range.mpr hsN,hsq,hcop,hqd⟩
    obtain ⟨hpos,heq⟩ := fixed_fiber q N s hq hmem
    exact ⟨hsN,hsq,hcop,by rw [heq,show N/s/q=i+1 by omega]⟩

theorem sum_slice (q N T : ℕ) (hq:0<q) :
    ∑ i∈range T,sliceCount q N (i+1) =
      ((fixedSet q N).filter (fun s => N/s/q-1<T)).card := by
  unfold sliceCount
  simp_rw [slice_fiber_eq q N _ hq]
  simpa only [mem_range] using
    sum_card_fiberwise_eq_card_filter (fixedSet q N) (range T) (fun s=>N/s/q-1)

theorem tail_count (q N T : ℕ) (hq:0<q) :
    ((fixedSet q N).filter (fun s => T≤N/s/q-1)).card ≤ N/(q*(T+1)) := by
  have hpos : 0<q*(T+1) := by positivity
  calc
    _ ≤ (Icc 1 (N/(q*(T+1)))).card := by
      apply card_le_card
      intro s hs
      simp only [mem_filter] at hs
      obtain ⟨hpos',heq⟩ := fixed_fiber q N s hq hs.1
      have hq' : q<s := by exact (mem_filter.mp hs.1).2.1
      have hle : T+1≤N/s/q := by omega
      have hmul : q*(T+1)≤N/s := by rw [heq]; exact Nat.mul_le_mul_left q hle
      have hmul' := (Nat.le_div_iff_mul_le (by omega : 0<s)).mp hmul
      have hs' := (Nat.le_div_iff_mul_le hpos).mpr (by simpa [mul_comm] using hmul')
      exact mem_Icc.mpr ⟨by omega,hs'⟩
    _ = _ := by simp

theorem count_split (q N T : ℕ) (hq:0<q) :
    fixedCount q N = (∑ i∈range T,sliceCount q N (i+1)) +
      ((fixedSet q N).filter (fun s => T≤N/s/q-1)).card := by
  rw [sum_slice q N T hq]
  unfold fixedCount
  simpa only [not_lt] using
    (Finset.card_filter_add_card_filter_not (s:=fixedSet q N)
      (fun s => N/s/q-1<T)).symm

theorem fixed_bound (q N : ℕ) (hq:0<q) :
    fixedCount q N ≤ N/q := by
  unfold fixedCount
  calc
    _ ≤ (Icc 1 (N/q)).card := by
      apply card_le_card
      intro s hs
      obtain ⟨hpos,heq⟩ := fixed_fiber q N s hq hs
      have hqs : q<s := (mem_filter.mp hs).2.1
      have hqle : q≤N/s := by rw [heq]; nlinarith
      have hmul := (Nat.le_div_iff_mul_le (by omega : 0<s)).mp hqle
      exact mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm] using hmul)⟩
    _ = _ := by simp

theorem f_bound (q k : ℕ) (hq:0<q) : 0≤f q k ∧ f q k≤1/(q:ℝ) := by
  have hN : 0<q*(k+1) := by positivity
  have hNr : (0:ℝ)<(q*(k+1):ℕ) := by exact_mod_cast hN
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  unfold f
  refine ⟨by positivity,?_⟩
  apply (div_le_div_iff₀ hNr hqr).2
  rw [one_mul]
  exact_mod_cast (show fixedCount q (q*(k+1))*q ≤ q*(k+1) from
    (Nat.mul_le_mul_right q (fixed_bound q _ hq)).trans (Nat.div_mul_le_self _ _))

theorem tail_dist (q k T : ℕ) (hq:0<q) :
    dist (f q k) (∑ i∈range T,g q k i) ≤ 1/((q:ℝ)*(T+1)) := by
  let N := q*(k+1)
  have hN : 0<N := by unfold N; positivity
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hd : 0<q*(T+1) := by positivity
  have hdr : (0:ℝ)<(q:ℝ)*(T+1) := by positivity
  have h := count_split q N T hq
  change dist ((fixedCount q N:ℝ)/N) (∑ i∈range T,(sliceCount q N (i+1):ℝ)/N)≤_
  rw [←sum_div]
  have hcast : (fixedCount q N:ℝ)=(∑ i∈range T,(sliceCount q N (i+1):ℝ))+
      (((fixedSet q N).filter (fun s => T≤N/s/q-1)).card:ℝ) := by exact_mod_cast h
  rw [Real.dist_eq,hcast,add_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ hNr hdr).2
  rw [one_mul]
  exact_mod_cast (show ((fixedSet q N).filter (fun s => T≤N/s/q-1)).card*(q*(T+1))≤N from
    (Nat.mul_le_mul_right _ (tail_count q N T hq)).trans (Nat.div_mul_le_self _ _))


theorem copCount_ratio_bounds (q l u N : ℕ) (hq:0<q) (hlu:l≤u) (hN:0<N) :
    (q.totient:ℝ)/q * ((u:ℝ)-l)/N - (q.totient:ℝ)/N ≤ (copCount q l u:ℝ)/N ∧
    (copCount q l u:ℝ)/N ≤ (q.totient:ℝ)/q * ((u:ℝ)-l)/N + (q.totient:ℝ)/N := by
  let d := u-l
  have hd : (d:ℝ) = (u:ℝ)-l := by dsimp [d]; exact Nat.cast_sub hlu
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  obtain ⟨hl,hu⟩ := copCount_bounds q l u hq hlu
  have hlr : (q.totient:ℝ)*(↑(d/q):ℝ) ≤ copCount q l u := by exact_mod_cast hl
  have hur : (copCount q l u:ℝ) ≤ (q.totient:ℝ)*((↑(d/q):ℝ)+1) := by exact_mod_cast hu
  have hdiv : (↑(d%q):ℝ)+(q:ℝ)*(↑(d/q):ℝ)=d := by exact_mod_cast Nat.mod_add_div d q
  have hrem : (↑(d%q):ℝ)≤q := by exact_mod_cast (Nat.mod_lt d hq).le
  have hrem0 : 0≤(↑(d%q):ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hrem (show 0≤(q.totient:ℝ) by positivity)
  have hlo := mul_le_mul_of_nonneg_right hlr hqr.le
  have hhi := mul_le_mul_of_nonneg_right hur hqr.le
  have Hdiv := congrArg (fun x:ℝ => (q.totient:ℝ)*x) hdiv
  have Hrem0 := mul_nonneg (show 0≤(q.totient:ℝ) by positivity) hrem0
  have hsub : (q.totient:ℝ)*(d:ℝ)-(q.totient:ℝ)*q ≤ (copCount q l u:ℝ)*q := by nlinarith
  have hadd : (copCount q l u:ℝ)*q ≤ (q.totient:ℝ)*(d:ℝ)+(q.totient:ℝ)*q := by nlinarith
  rw [←hd]
  constructor
  · calc
      _ = ((q.totient:ℝ)*(d:ℝ)-(q.totient:ℝ)*q)/((q:ℝ)*N) := by field_simp
      _ ≤ ((copCount q l u:ℝ)*q)/((q:ℝ)*N) := div_le_div_of_nonneg_right hsub (by positivity)
      _ = _ := by field_simp
  · calc
      _ = ((copCount q l u:ℝ)*q)/((q:ℝ)*N) := by field_simp
      _ ≤ ((q.totient:ℝ)*(d:ℝ)+(q.totient:ℝ)*q)/((q:ℝ)*N) := div_le_div_of_nonneg_right hadd (by positivity)
      _ = _ := by field_simp

theorem N_tendsto (q : ℕ) (hq:0<q) : Tendsto (fun k:ℕ=>q*(k+1)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with k hk
  nlinarith

theorem g_tendsto (q i : ℕ) (hq:2≤q) :
    Tendsto (fun k=>g q k i) atTop
      (𝓝 ((q.totient:ℝ)/q * (1/((q:ℝ)*(i+1)*((q:ℝ)*(i+1)+1))))) := by
  let M := q*(i+1)
  let N := fun k:ℕ=>q*(k+1)
  have hM : 0<M := by unfold M; positivity
  have hN := N_tendsto q (by omega)
  have hratio1 := (SullivanMeanLimit.div_ratio M hM).comp hN
  have hratio2 := (SullivanMeanLimit.div_ratio (M+1) (by omega)).comp hN
  have hlength := hratio1.sub hratio2
  have herr : Tendsto (fun k => (q.totient:ℝ)/(N k:ℝ)) atTop (𝓝 0) := by
    have H := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN)
    have H' : Tendsto (fun k:ℕ => (↑(N k):ℝ)⁻¹) atTop (𝓝 0) := H
    simpa only [div_eq_mul_inv,mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (q.totient:ℝ)) atTop (𝓝 (q.totient:ℝ))).mul H')
  have htarget : (q.totient:ℝ)/q*(1/(M:ℝ)-1/((M+1:ℕ):ℝ)) =
      (q.totient:ℝ)/q*(1/((q:ℝ)*(i+1)*((q:ℝ)*(i+1)+1))) := by
    unfold M
    push_cast
    field_simp
    ring
  rw [←htarget]
  let main : ℕ→ℝ := fun k => (q.totient:ℝ)/q *
      ((↑(N k / M):ℝ)/(N k:ℝ) - (↑(N k / (M+1)):ℝ)/(N k:ℝ))
  have hmain : Tendsto main atTop (𝓝 ((q.totient:ℝ)/q*(1/(M:ℝ)-1/((M+1:ℕ):ℝ)))) := by
    exact (tendsto_const_nhds.mul hlength)
  have hb₁ := hmain.sub herr
  have hb₂ := hmain.add herr
  simp only [sub_zero] at hb₁
  simp only [add_zero] at hb₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb₁ hb₂
  all_goals
    filter_upwards [eventually_ge_atTop M] with k hk
    have HN : 0<N k := by unfold N; positivity
    have hlarge : q≤N k/(M+1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      unfold N
      exact Nat.mul_le_mul_left q (by omega)
    have hle : N k/(M+1)≤N k/M := Nat.div_le_div_left (by omega) hM
    have heq := slice_eq_interval q (N k) (i+1) hq (by omega) HN hlarge
    have HB := copCount_ratio_bounds q (N k/(M+1)+1) (N k/M+1) (N k) (by omega) (by omega) HN
    have hs : g q k i = (copCount q (N k/(M+1)+1) (N k/M+1):ℝ)/(N k:ℝ) := by
      unfold g
      change (sliceCount q (N k) (i+1):ℝ)/(N k:ℝ)=_
      rw [heq]
    have Hmain : (q.totient:ℝ)/q *
      (((↑(N k/M+1):ℝ))-(↑(N k/(M+1)+1):ℝ))/(N k:ℝ) = main k := by
      unfold main
      push_cast
      ring
    rw [Hmain] at HB
    rw [hs]
    first | exact HB.1 | exact HB.2

noncomputable def cterm (q i : ℕ) : ℝ :=
  (q.totient:ℝ)/q * (1/((q:ℝ)*(i+1)*((q:ℝ)*(i+1)+1)))

theorem f_tendsto (q : ℕ) (hq:2≤q) (hc:Summable (cterm q)) :
    Tendsto (f q) atTop (𝓝 (∑' i,cterm q i)) := by
  apply SullivanMeanLimit.inner_limit (f q) (g q) (cterm q) hc
      (fun i=>g_tendsto q i hq) (fun T=>1/((q:ℝ)*(T+1)))
  · have H := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (N_tendsto q (by omega)))
    simpa [one_div,Function.comp_def,Nat.cast_mul,Nat.cast_add] using H
  · intro T
    exact Eventually.of_forall (fun n=>tail_dist q n T (by omega))

end SullivanFixed
