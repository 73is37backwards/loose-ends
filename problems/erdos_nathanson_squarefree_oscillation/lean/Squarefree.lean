module
public import problems.erdos_nathanson_squarefree_oscillation.lean.Defs
@[expose] public section

namespace SquarefreeOscillation
open scoped BigOperators

private theorem odd_recip_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (2*(k+1)+1 : ℝ)^2 ≤ 17/72 - 1/(4*(n+1)) + (if n=0 then (1:ℝ)/72 else 0) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hn : n=0
    · subst n; norm_num
    · simp only [ite_eq_right hn, add_zero] at ih
      simp only [Nat.succ_ne_zero, ite_false, add_zero, Nat.cast_succ]
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
      have step : (1 : ℝ) / (2*(n+1)+1)^2 ≤ 1/(4*(n+1))-1/(4*(n+2)) := by
        have a : (0:ℝ) < 4*((n:ℝ)+1) := by positivity
        have b : (0:ℝ) < 4*((n:ℝ)+2) := by positivity
        have c : (0:ℝ) < (2*((n:ℝ)+1)+1)^2 := by positivity
        field_simp
        nlinarith
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      linarith

private theorem odd_recip_bound (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (2*(k+1)+1 : ℝ)^2 ≤ 17/72 := by
  by_cases hn : n=0
  · subst n; norm_num
  · have H := odd_recip_sum n
    simp only [ite_eq_right hn, add_zero] at H
    have Hpos : 0 ≤ (1:ℝ)/(4*((n:ℝ)+1)) := by positivity
    linarith

/-- An elementary finite sieve: at least 37/72 of the first n positive integers are squarefree. -/
theorem squarefree_dense : Dense {n : ℕ | 0 < n ∧ Squarefree n} := by
  classical
  refine ⟨37/72, by norm_num, 0, ?_⟩
  intro n hn
  let E := {m : ℕ | 0 < m ∧ Squarefree m}
  let bad := (Finset.range (n+1)).filter (fun m => m ≠ 0 ∧ ¬Squarefree m)
  let muls (d : ℕ) := (Finset.range (n+1)).filter (fun m => m ≠ 0 ∧ d ∣ m)
  let oddbad := (Finset.range n).biUnion (fun k => muls ((2*(k+1)+1)^2))
  have bad_sub : bad ⊆ muls 4 ∪ oddbad := by
    intro m hm
    simp only [bad, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmn, hm0, hnsq⟩ := hm
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨p,hp,hpdvd⟩ := hnsq
    rw [Finset.mem_union]
    by_cases hp2 : p=2
    · left; simp only [muls, Finset.mem_filter, Finset.mem_range]
      exact ⟨hmn, hm0, by simpa [hp2] using hpdvd⟩
    · right
      obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
      have hpge := hp.two_le
      have hkpos : 1 ≤ k := by omega
      have hple : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (dvd_trans (dvd_mul_right p p) hpdvd)
      simp only [oddbad, Finset.mem_biUnion, Finset.mem_range, muls, Finset.mem_filter]
      refine ⟨k-1, by omega, hmn, hm0, ?_⟩
      have eq : 2*(k-1+1)+1=p := by omega
      simpa [eq, pow_two] using hpdvd
  have mulscard (d : ℕ) : (muls d).card = n/d := by
    exact Nat.card_multiples' n d
  have oddcard : oddbad.card ≤ ∑ k ∈ Finset.range n, (muls ((2*(k+1)+1)^2)).card := by
    exact Finset.card_biUnion_le
  have badbound : (bad.card : ℝ) ≤ (35/72 : ℝ)*n := by
    calc
      (bad.card : ℝ) ≤ ((muls 4).card : ℝ) + oddbad.card := by
        exact_mod_cast (Finset.card_le_card bad_sub).trans (Finset.card_union_le _ _)
      _ ≤ (n:ℝ)/4 + ∑ k ∈ Finset.range n, (n:ℝ) / ((2*(k+1)+1 : ℝ)^2) := by
        apply add_le_add
        · rw [mulscard]; exact Nat.cast_div_le
        · have ho : (oddbad.card : ℝ) ≤ ∑ k ∈ Finset.range n, ((muls ((2*(k+1)+1)^2)).card : ℝ) := by exact_mod_cast oddcard
          apply ho.trans
          apply Finset.sum_le_sum
          intro k hk
          rw [mulscard]
          exact_mod_cast (Nat.cast_div_le (α:=ℝ) (m:=n) (n:=(2*(k+1)+1)^2))
      _ = (n:ℝ)/4 + (n:ℝ) * ∑ k ∈ Finset.range n, (1:ℝ)/((2*(k+1)+1:ℝ)^2) := by
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ (35/72:ℝ)*n := by
        have H := mul_le_mul_of_nonneg_left (odd_recip_bound n) (Nat.cast_nonneg n)
        linarith
  have partition : (initialSegment E n).card + bad.card = n := by
    have hdis : Disjoint (initialSegment E n) bad := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      simp [initialSegment, E, bad] at hx hy
      exact hy.2.2 hx.2.2
    have hu : initialSegment E n ∪ bad = (Finset.range (n+1)).erase 0 := by
      ext x
      by_cases hx : x=0
      · subst x; simp [initialSegment, E, bad]
      · by_cases hs : Squarefree x <;> simp [initialSegment, E, bad, hx, Nat.pos_of_ne_zero hx, hs]
    rw [← Finset.card_union_of_disjoint hdis, hu]
    simp
  change (37/72:ℝ)*n ≤ (initialSegment E n).card
  have eq : ((initialSegment E n).card : ℝ) + bad.card = n := by exact_mod_cast partition
  linarith

/-- The order-two obstruction is the original Erdős–Nathanson Theorem 3. -/
theorem no_absolute_maximal_order_two (A : Set ℕ)
    (hA : A ⊆ {n : ℕ | 0 < n ∧ Squarefree n})
    (hnon : ¬ IsBasis 2 A) :
    ¬ (∀ b ∉ A, IsBasis 2 (A ∪ {b})) := by
  classical
  intro hmax
  have nonsq (j : Fin 4) : ¬ Squarefree (14752-j.val) := by
    fin_cases j
    · intro hs; exact Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide) (by decide)
    · intro hs; exact Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide) (by decide)
    · intro hs; exact Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by decide)
    · intro hs; exact Nat.squarefree_iff_prime_squarefree.mp hs 7 (by decide) (by decide)
  have hout (j : Fin 4) : 14752-j.val ∉ A := by
    intro H; exact nonsq j (hA H).2
  have hN (j : Fin 4) : ∃ N : ℕ, ∀ n ≥ N, Represents 2 (A ∪ {14752-j.val}) n :=
    hmax _ (hout j)
  choose N hN using hN
  have hmiss : ∃ n ≥ (∑ j, N j) + 29505, ¬ Represents 2 A n := by
    by_contra H
    apply hnon
    refine ⟨(∑ j, N j) + 29505, ?_⟩
    intro n hn
    by_contra hh
    exact H ⟨n, hn, hh⟩
  obtain ⟨n, hn, hmiss⟩ := hmiss
  have hconsecutive (j : Fin 4) : n-14752+j.val ∈ A := by
    have HNj : N j ≤ ∑ j, N j := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    obtain ⟨a, ha, hsum⟩ := hN j n (by omega)
    have heq : a 0 + a 1 = n := by simpa [Fin.sum_univ_two] using hsum
    have ha0 := ha 0
    have ha1 := ha 1
    simp only [Set.mem_union, Set.mem_singleton_iff] at ha0 ha1
    have hnotBoth : ¬ (a 0 ∈ A ∧ a 1 ∈ A) := by
      intro H; apply hmiss
      refine ⟨a, ?_, hsum⟩
      intro i; fin_cases i
      · exact H.1
      · exact H.2
    rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1
    · exact (hnotBoth ⟨h0,h1⟩).elim
    · convert h0 using 1; omega
    · convert h1 using 1; omega
    · omega
  let j : Fin 4 := ⟨(4-(n-14752)%4)%4, by omega⟩
  have hbad : 2*2 ∣ n-14752+j.val := by
    change 4 ∣ n-14752+(4-(n-14752)%4)%4
    omega
  exact Nat.squarefree_iff_prime_squarefree.mp (hA (hconsecutive j)).2 2 (by decide) hbad

/-- The strict lower-density boundary cannot be relaxed to ≥1/2 for absolute maximality. -/
theorem even_host_no_absolute_maximal (h : ℕ) (A : Set ℕ)
    (hA : A ⊆ {n : ℕ | 2 ∣ n ∧ n ≠ 2}) :
    ¬ (∀ b ∉ A, IsBasis h (A ∪ {b})) := by
  intro H
  have h2 : (2:ℕ) ∉ A := fun ha => (hA ha).2 rfl
  obtain ⟨N,hN⟩ := H 2 h2
  obtain ⟨a,ha,hs⟩ := hN (2*N+1) (by omega)
  have hev (i : Fin h) : 2 ∣ a i := by
    rcases ha i with hx | hx
    · exact (hA hx).1
    · simpa only [Set.mem_singleton_iff.mp hx] using (dvd_refl (2:ℕ))
  have := Finset.dvd_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin h))) => hev i)
  rw [hs] at this
  omega

/-- The excluded-even host has density exactly one half. -/
theorem even_host_prefix (n : ℕ) (hn : 2 ≤ n) :
    (initialSegment {m : ℕ | 2 ∣ m ∧ m ≠ 2} n).card = n/2 := by
  classical
  let P := (Finset.range (n+1)).filter (fun m => m ≠ 0 ∧ 2 ∣ m)
  have hp : P.card = n/2 := Nat.card_multiples' n 2
  have h2 : (2:ℕ) ∈ P := by
    simp [P, Nat.lt_succ_of_le hn]
  have h0 : (0:ℕ) ∉ P.erase 2 := by simp [P]
  have heq : initialSegment {m : ℕ | 2 ∣ m ∧ m ≠ 2} n = insert 0 (P.erase 2) := by
    ext x
    by_cases hx : x=0
    · subst x; simp [initialSegment]
    · simp [initialSegment,P,hx,and_comm,and_left_comm]
  rw [heq,Finset.card_insert_of_notMem h0,Finset.card_erase_of_mem h2,hp]
  omega

end SquarefreeOscillation
