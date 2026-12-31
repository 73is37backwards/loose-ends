module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellPartition
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

noncomputable def shellCount (n:ℕ) : ℕ := Nat.log 2 ⌊log (n:ℝ)⌋₊+3
noncomputable def shellLabel (n a:ℕ) : ℕ :=
  if a≤n.sqrt then 0 else if shellIndex n a<2 then 1 else Nat.log 2 (shellIndex n a)+2

theorem shell_label_bound {n a:ℕ} (ha:1≤a) (han:a≤n) :
    shellLabel n a ∈ range (shellCount n) := by
  have H:shellIndex n a≤⌊log (n:ℝ)⌋₊:=Nat.floor_mono (shell_index_bounds ha han).2
  have Hl:=Nat.log_mono_right (b:=2) H
  simp only [mem_range,shellLabel,shellCount]
  split <;> try omega
  split <;> omega

theorem shell_label_dyadic {n a i:ℕ} (ha:1≤a) (han:a≤n)
    (hi:2≤ i) (he:shellLabel n a=i) :
    1≤ i-2 ∧ a∈shellSet n (2^(i-2)) := by
  unfold shellLabel at he
  split at he
  · omega
  split at he
  · omega
  rename_i hfar hnear
  have hidx:0<shellIndex n a:=by omega
  have hj: i-2=Nat.log 2 (shellIndex n a):=by omega
  have h1:1≤Nat.log 2 (shellIndex n a):=Nat.le_log_of_pow_le (by norm_num) (by simpa using show 2≤shellIndex n a by omega)
  refine ⟨by omega, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,han⟩,?_⟩⟩
  rw [hj]
  refine ⟨Nat.sqrt_lt'.mp (by omega),Nat.pow_log_le_self _ hidx.ne',?_⟩
  simpa [pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1<(2:ℕ)) (shellIndex n a)

theorem shell_near_mass {n:ℕ} (hn:0<n) (B:Finset ℕ)
    (hB:∀a∈B,1≤a∧a≤n∧shellIndex n a<2) :
    (∑a∈B,(1:ℝ)/a)≤exp 2 := by
  have hn0:(0:ℝ)<n:=by exact_mod_cast hn
  calc
    _ ≤ ∑ _a∈B,exp 2/(n:ℝ) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ha1,han,hi⟩:=hB a ha
      have hh:shellGap n a<(shellIndex n a:ℝ)+1:=Nat.lt_floor_add_one _
      have hh':shellGap n a<2:=by
        have hcast:(shellIndex n a:ℝ)≤1:=by exact_mod_cast (show shellIndex n a≤1 by omega)
        linarith
      have ha0:(0:ℝ)<a:=by exact_mod_cast (show 0<a by omega)
      have he:=exp_lt_exp.mpr hh'
      rw [shellGap,exp_sub,exp_log hn0,exp_log ha0] at he
      apply (div_le_div_iff₀ ha0 hn0).mpr
      simpa using ((div_lt_iff₀ ha0).mp he).le
    _ ≤ ∑ _a∈Icc 1 n,exp 2/(n:ℝ) := sum_le_sum_of_subset_of_nonneg
      (fun a ha=>mem_Icc.mpr ⟨(hB a ha).1,(hB a ha).2.1⟩) (fun _ _ _=>by positivity)
    _ = _ := by
      simp only [sum_const,Nat.card_Icc,nsmul_eq_mul]
      simp only [add_tsub_cancel_right]
      have hne:(n:ℝ)≠0:=hn0.ne'
      field_simp [hne]

theorem shell_harmonic_pigeonhole (A:Set ℕ) {n:ℕ} (hn:0<n) {M:ℝ}
    (hM:0≤M)
    (hbig:exp 2+(shellCount n:ℝ)*M<H A n) :
    M<H A n.sqrt ∨ ∃ j:ℕ,1≤j ∧ M<H (A∩↑(shellSet n (2^j))) n := by
  classical
  by_contra! h
  let B:=(Icc 1 n).filter (·∈A)
  have hmap:∀a∈B,shellLabel n a∈range (shellCount n):=by
    intro a ha
    exact shell_label_bound (mem_Icc.mp (mem_filter.mp ha).1).1 (mem_Icc.mp (mem_filter.mp ha).1).2
  have hdecomp : H A n=∑i∈range (shellCount n),∑a∈B.filter (fun a=>shellLabel n a=i),(1:ℝ)/a :=
    (sum_fiberwise_of_maps_to hmap (fun a=>(1:ℝ)/a)).symm
  have hbound:∀i∈range (shellCount n),
      (∑a∈B.filter (fun a=>shellLabel n a=i),(1:ℝ)/a)≤ if i=1 then exp 2 else M := by
    intro i hi
    by_cases h0:i=0
    · subst i
      simp only [Nat.zero_ne_one,ite_false]
      apply le_trans _ h.1
      unfold H
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨hB,hl⟩:=mem_filter.mp ha
        obtain ⟨har,haA⟩:=mem_filter.mp hB
        have has:a≤n.sqrt:=by
          unfold shellLabel at hl
          split at hl
          · assumption
          · split at hl <;> omega
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp har).1,has⟩,haA⟩
      · intro a _ _; positivity
    by_cases h1:i=1
    · subst i
      simp only [ite_true]
      apply shell_near_mass hn
      intro a ha
      obtain ⟨hB,hl⟩:=mem_filter.mp ha
      obtain ⟨ha1,han⟩:=mem_Icc.mp (mem_filter.mp hB).1
      refine ⟨ha1,han,?_⟩
      unfold shellLabel at hl
      split at hl
      · omega
      · split at hl
        · assumption
        · omega
    · simp only [h1,ite_false]
      have hi2:2≤ i:=by omega
      by_cases he:(B.filter (fun a=>shellLabel n a=i)).Nonempty
      · obtain ⟨a,ha⟩:=he
        obtain ⟨ha1,han⟩:=mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1
        have hj := (shell_label_dyadic ha1 han hi2 (mem_filter.mp ha).2).1
        apply le_trans _ (h.2 (i-2) hj)
        unfold H
        apply sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨hB,hl⟩:=mem_filter.mp ha
          obtain ⟨haI,haA⟩:=mem_filter.mp hB
          simp only [mem_filter,Set.mem_inter_iff,Finset.mem_coe]
          exact ⟨haI,⟨haA,(shell_label_dyadic (mem_Icc.mp haI).1 (mem_Icc.mp haI).2 hi2 hl).2⟩⟩
        · intro a _ _; positivity
      · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
        exact hM
  have htotal : H A n≤exp 2+(shellCount n:ℝ)*M := by
    rw [hdecomp]
    calc
      _≤∑i∈range (shellCount n),if i=1 then exp 2 else M := sum_le_sum hbound
      _≤∑i∈range (shellCount n),((if i=1 then exp 2 else 0)+M) := by
        apply sum_le_sum
        intro i hi
        split <;> linarith
      _≤_ := by
        rw [sum_add_distrib]
        simp only [sum_const,card_range,nsmul_eq_mul]
        have hI:1∈range (shellCount n):=by simp [shellCount]
        rw [sum_ite_eq' _ _ _]
        simp [hI]
  linarith

#print axioms shell_harmonic_pigeonhole
end ErdosSarkozySharp
