module
public import problems.erdos_nathanson_squarefree_oscillation.lean.Defs
@[expose] public section

namespace SquarefreeOscillation
open scoped BigOperators
noncomputable section

private def balancedSet (E : Set ℕ) (h : ℕ) (eta : ℝ) (n : ℕ) :
    Finset (Fin h → Fin (n+1)) := by
  classical
  exact Finset.univ.filter (fun a =>
    Function.Injective a ∧ (∀ i, (a i : ℕ) ∈ E ∧ eta * n ≤ (a i : ℕ)) ∧
      ∑ i, (a i : ℕ) = n)

private lemma mem_balanced (E : Set ℕ) (h : ℕ) (eta : ℝ) (n : ℕ)
    (a : Fin h → Fin (n+1)) :
    a ∈ balancedSet E h eta n ↔ Function.Injective a ∧
      (∀ i, (a i : ℕ) ∈ E ∧ eta * n ≤ (a i : ℕ)) ∧
      ∑ i, (a i : ℕ) = n := by
  classical
  simp [balancedSet]

private lemma card_fin_filter_eq (E : Set ℕ) (n : ℕ) :
    letI := Classical.decPred fun a : Fin (n+1) => (a : ℕ) ∈ E
    (Finset.univ.filter (fun a : Fin (n+1) => (a : ℕ) ∈ E)).card =
      (initialSegment E n).card := by
  classical
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn Fin.val
    · intro a ha
      change (a : ℕ) ∈ initialSegment E n
      simp only [initialSegment, Finset.mem_filter, Finset.mem_range]
      exact ⟨a.isLt, (Finset.mem_filter.mp ha).2⟩
    · exact Fin.val_injective.injOn
  · have hm : ∀ a ∈ initialSegment E n, a < n+1 ∧ a ∈ E := by
      intro a ha
      simpa [initialSegment] using ha
    apply Finset.card_le_card_of_injOn (fun a => if ha : a < n+1 then (⟨a, ha⟩ : Fin (n+1)) else 0)
    · intro a ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rw [dite_eq_left (hm a ha).1]
      exact (hm a ha).2
    · intro a ha b hb hab
      simpa only [dite_eq_left (hm a ha).1, dite_eq_left (hm b hb).1] using congrArg Fin.val hab

private lemma card_low_le (n : ℕ) (t : ℝ) :
    (Finset.univ.filter (fun a : Fin (n+1) => (a : ℕ) < t)).card ≤ ⌈t⌉₊ := by
  classical
  rw [← Finset.card_range ⌈t⌉₊]
  apply Finset.card_le_card_of_injOn Fin.val
  · intro a ha
    refine Finset.mem_range.mpr ?_
    exact_mod_cast lt_of_lt_of_le (Finset.mem_filter.mp ha).2 (Nat.le_ceil t)
  · exact Fin.val_injective.injOn

private lemma dense_balanced_two (E : Set ℕ) (hd : Dense E) : BalancedRich 2 E := by
  classical
  obtain ⟨δ, hδ, N, hN⟩ := hd
  let d : ℝ := δ - 1/2
  have hdpos : 0 < d := by dsimp [d]; linarith
  let eta : ℝ := d / 4
  have hepos : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / d)
  refine ⟨eta, d, hepos, hdpos, max N M, ?_⟩
  intro n hn
  change d * (n : ℝ)^(2-1) ≤ (balancedSet E 2 eta n).card
  simp only [Nat.reduceSub, pow_one]
  let S : Finset (Fin (n+1)) := Finset.univ.filter (fun a => (a : ℕ) ∈ E)
  let R : Finset (Fin (n+1)) := S.map Fin.revPerm.toEmbedding
  let L : Finset (Fin (n+1)) := Finset.univ.filter (fun a => (a : ℕ) < eta*n)
  let Lr : Finset (Fin (n+1)) := L.map Fin.revPerm.toEmbedding
  let D : Finset (Fin (n+1)) := Finset.univ.filter (fun a => a.rev = a)
  let B : Finset (Fin (n+1)) := (((S ∩ R) \ L) \ Lr) \ D
  have hS : δ*n ≤ (S.card : ℝ) := by
    rw [show S.card = (initialSegment E n).card from card_fin_filter_eq E n]
    exact hN n (le_trans (le_max_left _ _) hn)
  have hR : R.card = S.card := Finset.card_map _
  have hSR : (S ∪ R).card ≤ n+1 := by simpa using Finset.card_le_univ (S∪R)
  have hI : (2 * δ - 1)*n - 1 ≤ ((S ∩ R).card : ℝ) := by
    have H := Finset.card_inter_add_card_union S R
    rw [hR] at H
    have hSR' : ((S ∪ R).card : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hSR
    have H' : ((S ∩ R).card : ℝ) + ((S ∪ R).card : ℝ) = (S.card : ℝ) + (S.card : ℝ) := by exact_mod_cast H
    linarith
  have hL : (L.card : ℝ) ≤ eta*n+1 := by
    have h1 := card_low_le n (eta*n)
    have h2 : (L.card : ℝ) ≤ ⌈eta*n⌉₊ := by exact_mod_cast h1
    have h3 := Nat.ceil_lt_add_one (mul_nonneg hepos.le (Nat.cast_nonneg n))
    linarith
  have hLr : Lr.card = L.card := Finset.card_map _
  have hD : D.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha' : a.rev = a := (Finset.mem_filter.mp ha).2
    have hb' : b.rev = b := (Finset.mem_filter.mp hb).2
    have aa := congrArg Fin.val ha'
    have bb := congrArg Fin.val hb'
    simp only [Fin.val_rev] at aa bb
    apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega
  have hB : d*n ≤ (B.card : ℝ) := by
    have H1 : (S∩R).card ≤ ((S∩R)\L).card+L.card := Finset.card_le_card_sdiff_add_card
    have H2 : ((S∩R)\L).card ≤ (((S∩R)\L)\Lr).card+Lr.card := Finset.card_le_card_sdiff_add_card
    have H3 : (((S∩R)\L)\Lr).card ≤ B.card+D.card := Finset.card_le_card_sdiff_add_card
    rw [hLr] at H2
    have H4 : (S∩R).card ≤ B.card + L.card + L.card + 1 := by omega
    have H5 : ((S∩R).card : ℝ) ≤ B.card + L.card + L.card + 1 := by exact_mod_cast H4
    have H6 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N M) hn
    have H7 : 8/d < (n : ℝ) := lt_of_lt_of_le hM H6
    have H8 : 8 < (n : ℝ)*d := (div_lt_iff₀ hdpos).mp H7
    dsimp [eta] at hL
    dsimp [d] at hL H8 ⊢
    linarith
  have hmaps : Set.MapsTo
      (fun a : Fin (n+1) => Fin.cons a (fun _ : Fin 1 => a.rev))
      (B : Set (Fin (n+1))) (balancedSet E 2 eta n : Set (Fin 2 → Fin (n+1))) := by
    intro a ha
    have hmem : a ∈ S ∧ a ∈ R ∧ a ∉ L ∧ a ∉ Lr ∧ a ∉ D := by
      simpa only [B, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_inter, and_assoc] using ha
    obtain ⟨haS,haR,haL,haLr,haD⟩ := hmem
    have haRevR : a.rev ∈ S := by
      obtain ⟨b,hb,hba⟩ := Finset.mem_map.mp haR
      change b.rev = a at hba
      simpa [← hba] using hb
    have haRevL : a.rev ∉ L := by
      intro H
      apply haLr
      refine Finset.mem_map.mpr ⟨a.rev,H,?_⟩
      exact Fin.rev_rev _
    have haE : (a : ℕ) ∈ E := (Finset.mem_filter.mp haS).2
    have hbE : (a.rev : ℕ) ∈ E := (Finset.mem_filter.mp haRevR).2
    have haLow : eta*n ≤ (a : ℕ) := by
      by_contra! hh
      exact haL (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    have hbLow : eta*n ≤ (a.rev : ℕ) := by
      by_contra! hh
      exact haRevL (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    have hne : a.rev ≠ a := by
      intro hh
      exact haD (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    change Fin.cons a (fun _ : Fin 1 => a.rev) ∈ balancedSet E 2 eta n
    apply (mem_balanced E 2 eta n _).2
    refine ⟨Fin.cons_injective_iff.mpr ⟨?_,fun i j _ => Subsingleton.elim i j⟩, ?_, ?_⟩
    · rintro ⟨i,hi⟩
      exact hne hi
    · intro i
      refine Fin.cases ?_ (fun _ => ?_) i
      · simpa only [Fin.cons_zero] using ⟨haE,haLow⟩
      · simpa only [Fin.cons_succ] using ⟨hbE,hbLow⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul, Fin.val_rev]
      have := a.isLt
      omega
  have hcard : B.card ≤ (balancedSet E 2 eta n).card := by
    apply Finset.card_le_card_of_injOn _ hmaps
    intro a _ b _ hab
    exact (Fin.cons_inj.mp hab).1
  have hcard' : (B.card : ℝ) ≤ (balancedSet E 2 eta n).card := by exact_mod_cast hcard
  linarith

private lemma dense_balanced_succ (E : Set ℕ) (h : ℕ) (hh : 1 ≤ h)
    (hd : Dense E) (hr : BalancedRich h E) : BalancedRich (h+1) E := by
  classical
  obtain ⟨δ, hδ, NE, hNE⟩ := hd
  obtain ⟨eta,c,heta,hc,N,hN⟩ := hr
  let β : ℝ := min (eta/4) (1/2)
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  have hβeta : β ≤ eta/4 := min_le_left _ _
  have hβhalf : β ≤ 1/2 := min_le_right _ _
  let e : ℝ := β/8
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt ((NE+10 : ℝ)/β + 2*(N+1))
  let C : ℝ := e*(c*(1/2)^(h-1))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨e,C,he,hC,M,?_⟩
  intro n hn
  change C * (n : ℝ)^((h+1)-1) ≤ (balancedSet E (h+1) e n).card
  rw [Nat.add_sub_cancel]
  have hnm : (M : ℝ) ≤ n := by exact_mod_cast hn
  have hbig := lt_of_lt_of_le hM hnm
  have hne10 : 0 < (NE+10 : ℝ)/β := by positivity
  have hnN : 2 * (N+1 : ℝ) ≤ n := by linarith
  have hnβ : (NE+10 : ℝ) ≤ β*n := by
    have H : (NE+10 : ℝ)/β < n := by linarith
    have H' := (div_lt_iff₀ hβ).mp H
    linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  let k := ⌊β*n⌋₊
  let L := ⌈e*n⌉₊
  let A := initialSegment E k \ Finset.range L
  have hfloor1 : (k : ℝ) ≤ β*n := Nat.floor_le (mul_nonneg hβ.le hnpos.le)
  have hfloor2 : β*n < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hk : NE ≤ k := by
    have H : (NE : ℝ) ≤ k := by linarith
    exact_mod_cast H
  have hAcard : e*n ≤ (A.card : ℝ) := by
    have Hd := hNE k hk
    have Hδ : (1/2 : ℝ)*k ≤ δ*k :=
      mul_le_mul_of_nonneg_right hδ.le (Nat.cast_nonneg k)
    have Hcard : (initialSegment E k).card ≤ A.card + L := by
      simpa only [Finset.card_range] using
        (Finset.card_le_card_sdiff_add_card (s:=initialSegment E k) (t:=Finset.range L))
    have Hcard' : ((initialSegment E k).card : ℝ) ≤ A.card + L := by exact_mod_cast Hcard
    have HL : (L : ℝ) < e*n+1 := Nat.ceil_lt_add_one (mul_nonneg he.le hnpos.le)
    dsimp [e] at HL ⊢
    linarith
  have haProps (a : ℕ) (ha : a ∈ A) :
      a ∈ E ∧ e*n ≤ (a : ℝ) ∧ (a : ℝ) ≤ β*n := by
    have ha1 : a ∈ initialSegment E k := (Finset.mem_sdiff.mp ha).1
    have ha2 : L ≤ a := by
      exact Nat.le_of_not_gt (fun hl => (Finset.mem_sdiff.mp ha).2 (Finset.mem_range.mpr hl))
    have ha3 : a < k+1 ∧ a ∈ E := by simpa [initialSegment] using ha1
    have ha4 : (a : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ ha3.1)
    have ha5 : (L : ℝ) ≤ a := by exact_mod_cast ha2
    have ha6 : e*n ≤ (L : ℝ) := Nat.le_ceil _
    exact ⟨ha3.2,ha6.trans ha5,ha4.trans hfloor1⟩
  let V := balancedSet E (h+1) e n
  let f : (Fin (h+1) → Fin (n+1)) → ℕ := fun x => x 0
  let K : ℝ := c*(1/2)^(h-1)*(n : ℝ)^(h-1)
  have fiber_bound (a : ℕ) (ha : a ∈ A) : K ≤ ((V.filter (fun x => f x = a)).card : ℝ) := by
    obtain ⟨haE, haLow, haHi⟩ := haProps a ha
    have haf : (a : ℝ) ≤ (n : ℝ)/2 := haHi.trans (by
      have := mul_le_mul_of_nonneg_right hβhalf hnpos.le
      linarith)
    have han : a ≤ n := by
      have : (a : ℝ) ≤ n := by linarith
      exact_mod_cast this
    let m := n-a
    have hmn : m ≤ n := Nat.sub_le _ _
    have hmcast : (m : ℝ) = (n : ℝ)-a := Nat.cast_sub han
    have hmhalf : (n : ℝ)/2 ≤ m := by linarith
    have hmN : N ≤ m := by
      have : (N : ℝ) ≤ m := by linarith
      exact_mod_cast this
    have hmEta : (a : ℝ) < eta*m := by
      have H1 := mul_le_mul_of_nonneg_left hmhalf heta.le
      have H2 := mul_le_mul_of_nonneg_right hβeta hnpos.le
      have H3 : 0 < eta*(n : ℝ) := mul_pos heta hnpos
      linarith
    let inj : (Fin h → Fin (m+1)) → (Fin (h+1) → Fin (n+1)) :=
      fun x => Fin.cons ⟨a,Nat.lt_succ_of_le han⟩ (fun i => Fin.castLE (Nat.succ_le_succ hmn) (x i))
    have hinj : Function.Injective inj := by
      intro x y heq
      have H := (Fin.cons_inj.mp heq).2
      funext i
      exact Fin.castLE_injective (Nat.succ_le_succ hmn) (congrFun H i)
    have hmem : Set.MapsTo inj (balancedSet E h eta m : Set _) (V.filter (fun x => f x = a) : Set _) := by
      intro x hx
      obtain ⟨hxInj, hxE, hxSum⟩ := (mem_balanced E h eta m x).mp hx
      apply Finset.mem_filter.mpr
      refine ⟨?_,rfl⟩
      apply (mem_balanced E (h+1) e n _).2
      refine ⟨?_,?_,?_⟩
      · apply Fin.cons_injective_iff.mpr
        refine ⟨?_,?_⟩
        · rintro ⟨i,hi⟩
          have H : (x i : ℕ) = a := congrArg Fin.val hi
          have H2 := (hxE i).2
          rw [H] at H2
          linarith
        · exact (Fin.castLE_injective _).comp hxInj
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨haE,haLow⟩
        · have H := hxE j
          exact ⟨H.1,le_trans haLow (le_of_lt (lt_of_lt_of_le hmEta H.2))⟩
      · rw [show (∑ i, (inj x i : ℕ)) = a + ∑ j, (x j : ℕ) by
          simp only [inj, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_castLE]]
        rw [hxSum]
        exact Nat.add_sub_of_le han
    have hCard := Finset.card_le_card_of_injOn inj hmem hinj.injOn
    have hCard' : ((balancedSet E h eta m).card : ℝ) ≤ (V.filter (fun x => f x = a)).card := by exact_mod_cast hCard
    have hRich : c*(m : ℝ)^(h-1) ≤ (balancedSet E h eta m).card := hN m hmN
    have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)/2) hmhalf (h-1)
    have hK : K ≤ c*(m : ℝ)^(h-1) := by
      unfold K
      rw [mul_assoc]
      rw [show ((1/2 : ℝ)^(h-1))*(n : ℝ)^(h-1) = ((n : ℝ)/2)^(h-1) by
        rw [← mul_pow]; congr 1; ring]
      exact mul_le_mul_of_nonneg_left hPow hc.le
    exact hK.trans (hRich.trans hCard')
  have hFib : ∑ a ∈ A, (V.filter (fun x => f x = a)).card ≤ V.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_filter_le _ _
  have hFib' : ∑ a ∈ A, ((V.filter (fun x => f x = a)).card : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast hFib
  have hSum : ∑ a ∈ A, K ≤ ∑ a ∈ A, ((V.filter (fun x => f x = a)).card : ℝ) :=
    Finset.sum_le_sum fiber_bound
  rw [Finset.sum_const, nsmul_eq_mul] at hSum
  have hKnon : 0 ≤ K := by dsimp [K]; positivity
  have hProd := mul_le_mul_of_nonneg_right hAcard hKnon
  calc
    C * (n : ℝ)^h = (e*n)*K := by
      unfold C K
      rw [show h = (h-1)+1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
    _ ≤ (A.card : ℝ)*K := hProd
    _ ≤ (V.card : ℝ) := hSum.trans hFib'

/-- Every set of lower density strictly greater than one half has a fixed
positive proportion of balanced, pairwise distinct ordered representations. -/
theorem dense_balanced (E : Set ℕ) (h : ℕ) (hh : 2 ≤ h) (hd : Dense E) :
    BalancedRich h E := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, h = k+2 := ⟨h-2, by omega⟩
  induction k with
  | zero => exact dense_balanced_two E hd
  | succ k ih =>
    apply dense_balanced_succ E (k+2) (by omega) hd
    exact ih (by omega)


end
end SquarefreeOscillation
