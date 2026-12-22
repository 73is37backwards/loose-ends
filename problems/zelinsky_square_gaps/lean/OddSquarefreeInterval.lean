module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace OddSquarefreeInterval

private theorem spaced_card (S : Finset ℕ) (x h s : ℕ) (hs : 0 < s)
    (bounds : ∀ a ∈ S, x < a ∧ a ≤ x+h)
    (spacing : ∀ a ∈ S, ∀ b ∈ S, a < b → a+s ≤ b) :
    S.card ≤ h/s+1 := by
  let f := fun a : ℕ => (a-x)/s
  have hm : ∀ a ∈ S, f a ∈ range (h/s+1) := by
    intro a ha
    simp only [f, mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by have := (bounds a ha).2; omega))
  have hi : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := by
    intro a ha b hb hab
    have H (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hlt : a < b)
        (he : f a = f b) : False := by
      have hh := spacing a ha b hb hlt
      have hax := (bounds a ha).1
      have hq := Nat.div_add_mod (a-x) s
      have hq' := Nat.div_add_mod (b-x) s
      change (a-x)/s = (b-x)/s at he
      rw [← he] at hq'
      have hr := Nat.mod_lt (b-x) hs
      omega
    rcases lt_trichotomy a b with hl | he | hg
    · exact (H a b ha hb hl hab).elim
    · exact he
    · exact (H b a hb ha hg hab.symm).elim
  simpa using card_le_card_of_injOn f hm hi

private theorem spaced_rat (S : Finset ℕ) (x h s : ℕ) (hs : 0 < s)
    (bounds : ∀ a ∈ S, x < a ∧ a ≤ x+h)
    (spacing : ∀ a ∈ S, ∀ b ∈ S, a < b → a+s ≤ b) :
    (S.card : ℚ) ≤ (h : ℚ)/s+1 := by
  have hc := spaced_card S x h s hs bounds spacing
  have hd := Nat.div_mul_le_self h s
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hd' : ((h/s : ℕ) : ℚ) * s ≤ h := by exact_mod_cast hd
  have hc' : (S.card : ℚ) ≤ (↑(h/s : ℕ) : ℚ)+1 := by exact_mod_cast hc
  linarith [(le_div_iff₀ hs').2 hd']

private def odds (x h : ℕ) : Finset ℕ := (Ioc x (x+h)).filter Odd

private theorem odds_lower (x h : ℕ) : h/2 ≤ (odds x h).card := by
  let f := fun j : ℕ => x+1+x%2+2*j
  have hm : ∀ a ∈ range (h/2), f a ∈ odds x h := by
    intro a ha
    simp only [mem_range] at ha
    simp only [odds, mem_filter, mem_Ioc, f, Nat.odd_iff]
    omega
  have hi : ∀ a ∈ range (h/2), ∀ b ∈ range (h/2), f a = f b → a = b := by
    intro a ha b hb hh
    dsimp [f] at hh
    omega
  simpa using card_le_card_of_injOn f hm hi

private def small (x h d : ℕ) : Finset ℕ := (odds x h).filter (fun t => d^2 ∣ t)

private theorem small_bound (x h d : ℕ) (hd : 0<d) :
    ((small x h d).card : ℚ) ≤ (h:ℚ)/(2*(d:ℚ)^2)+1 := by
  have hh := spaced_rat (small x h d) x h (2*d^2) (by positivity)
    (by intro a ha; exact mem_Ioc.mp (mem_filter.mp (mem_filter.mp ha).1).1)
    (by
      intro a ha b hb hab
      obtain ⟨ka, hka⟩ := (mem_filter.mp ha).2
      obtain ⟨kb, hkb⟩ := (mem_filter.mp hb).2
      have hoa := (mem_filter.mp (mem_filter.mp ha).1).2
      have hob := (mem_filter.mp (mem_filter.mp hb).1).2
      have hk : ka < kb := by
        by_contra! hle
        have := Nat.mul_le_mul_left (d^2) hle
        omega
      have hka' : Odd ka := by
        rw [hka, Nat.odd_mul] at hoa
        exact hoa.2
      have hkb' : Odd kb := by
        rw [hkb, Nat.odd_mul] at hob
        exact hob.2
      have hkk : ka+2 ≤ kb := by
        rw [Nat.odd_iff] at hka' hkb'
        omega
      have := Nat.mul_le_mul_left (d^2) hkk
      rw [Nat.mul_add] at this
      omega)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hh

private noncomputable def large (x h D k : ℕ) : Finset ℕ := by
  classical
  exact (Ioc x (x+h)).filter (fun t => ∃ d ∈ range (x+h+1), D<d ∧ t=d^2*k)

private theorem mem_large {x h D k t : ℕ} :
    t ∈ large x h D k ↔ t ∈ Ioc x (x+h) ∧ ∃ d ∈ range (x+h+1), D<d ∧ t=d^2*k := by
  simp only [large, mem_filter]

private theorem large_bound (x h D k : ℕ) (hD : 0<D) (hk : 0<k) :
    ((large x h D k).card : ℚ) ≤ (h:ℚ)/(2*(D:ℚ))+1 := by
  have hh := spaced_rat (large x h D k) x h (2*D) (by positivity)
    (by intro a ha; exact mem_Ioc.mp (mem_large.mp ha).1)
    (by
      intro a ha b hb hab
      obtain ⟨da, _, hda, ea⟩ := (mem_large.mp ha).2
      obtain ⟨db, _, hdb, eb⟩ := (mem_large.mp hb).2
      have hdab : da < db := by
        by_contra! hle
        have hh := Nat.mul_le_mul_right k (Nat.pow_le_pow_left hle 2)
        omega
      have hp := Nat.pow_le_pow_left (show da+1 ≤ db by omega) 2
      have hp' : da^2+2*D ≤ db^2 := by nlinarith
      have hm := Nat.mul_le_mul_right k hp'
      rw [Nat.add_mul] at hm
      have hkk := Nat.mul_le_mul_left (2*D) (show 1≤k by omega)
      simp only [Nat.mul_one] at hkk
      omega)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh


private theorem reciprocal_sum (m : ℕ) :
    (∑ i ∈ range m, (1:ℚ)/((i:ℚ)+3)^2) ≤ 1/2 - 1/((m:ℚ)+2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hm : (0:ℚ) ≤ m := by positivity
    have hh : (1:ℚ)/((m:ℚ)+3)^2 ≤ 1/((m:ℚ)+2)-1/((m:ℚ)+3) := by
      have h2 : (0:ℚ) < (m:ℚ)+2 := by positivity
      have h3 : (0:ℚ) < (m:ℚ)+3 := by positivity
      field_simp
      nlinarith
    rw [show (m:ℚ)+1+2=(m:ℚ)+3 by ring]
    linarith

theorem odd_squarefree_interval (x h D : ℕ) (hD : 2≤D)
    (hsize : 16*(x+h)≤D^3) (hH : 16*D≤h) :
    ∃ t, x<t ∧ t≤x+h ∧ Odd t ∧ Squarefree t := by
  classical
  by_contra! hno
  let S := (range (D-2)).biUnion (fun i => small x h (i+3))
  let L := (range (D/16)).biUnion (fun i => large x h D (i+1))
  have hsub : odds x h ⊆ S ∪ L := by
    intro t ht
    obtain ⟨hb, ho⟩ := mem_filter.mp ht
    obtain ⟨htx,hth⟩ := mem_Ioc.mp hb
    have hns := hno t htx hth ho
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨d,hd,hdvd⟩ := hns
    have hd2 : 2≤d := hd.two_le
    obtain ⟨k,hk⟩ := hdvd
    have hd3 : 3≤d := by
      rcases hd.eq_two_or_odd with h | h
      · subst d
        rw [hk,Nat.odd_iff] at ho
        omega
      · omega
    by_cases hle : d≤D
    · apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨d-3, mem_range.mpr (by omega), ?_⟩
      have he : d-3+3=d := by omega
      rw [he]
      exact mem_filter.mpr ⟨ht,by simpa only [pow_two] using (show d*d∣t from ⟨k,hk⟩)⟩
    · have hkp : 0<k := by
        by_contra! h
        have : k=0 := by omega
        subst k
        simp at hk
        omega
      have hp : D^2≤d^2 := Nat.pow_le_pow_left (by omega) _
      have hmul := Nat.mul_le_mul_right (16*k) hp
      have hbound : D^2*(16*k) ≤ D^2*D := by
        calc
          _ ≤ d^2*(16*k) := hmul
          _ = 16*t := by rw [hk]; ring
          _ ≤ 16*(x+h) := Nat.mul_le_mul_left _ hth
          _ ≤ D^3 := hsize
          _ = _ := by ring
      have hh : 16*k≤D := Nat.le_of_mul_le_mul_left hbound (by positivity)
      have hkD : k ≤ D/16 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
      have hd_t : d≤t := by
        apply Nat.le_of_dvd (by omega)
        exact ⟨d*k,by rw [hk]; ring⟩
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨k-1,mem_range.mpr (by omega),?_⟩
      have he : k-1+1=k := by omega
      rw [he]
      exact mem_large.mpr ⟨hb,d,mem_range.mpr (by omega),by omega,by simpa [pow_two] using hk⟩
  have hS : (S.card:ℚ) ≤ (h:ℚ)/4+D := by
    calc
      _ ≤ ∑ i ∈ range (D-2), ((small x h (i+3)).card:ℚ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ i ∈ range (D-2), ((h:ℚ)/2*(1/((i:ℚ)+3)^2)+1) := by
        apply sum_le_sum
        intro i hi
        have hh := small_bound x h (i+3) (by omega)
        push_cast at hh
        have he : (h:ℚ)/2*(1/((i:ℚ)+3)^2) = (h:ℚ)/(2*((i:ℚ)+3)^2) := by
          have hn : (i:ℚ)+3 ≠ 0 := by positivity
          field_simp
        rw [he]
        exact hh
      _ = (h:ℚ)/2*(∑ i ∈ range (D-2),1/((i:ℚ)+3)^2)+(↑(D-2:ℕ):ℚ) := by
        rw [sum_add_distrib, ← mul_sum]
        simp
      _ ≤ _ := by
        have hh := reciprocal_sum (D-2)
        have hp : (0:ℚ) ≤ 1/((↑(D-2:ℕ):ℚ)+2) := by positivity
        have hh' : (∑ i ∈ range (D-2),1/((i:ℚ)+3)^2) ≤ 1/2 := by linarith
        have hm := mul_le_mul_of_nonneg_left hh' (show (0:ℚ)≤(h:ℚ)/2 by positivity)
        have hd : (↑(D-2:ℕ):ℚ) ≤ (D:ℚ) := by exact_mod_cast Nat.sub_le D 2
        linarith
  have hL : (L.card:ℚ) ≤ (h:ℚ)/32+(D:ℚ)/16 := by
    calc
      _ ≤ ∑ i ∈ range (D/16), ((large x h D (i+1)).card:ℚ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ i ∈ range (D/16), ((h:ℚ)/(2*(D:ℚ))+1) := by
        apply sum_le_sum
        intro i hi
        exact large_bound x h D (i+1) (by omega) (by omega)
      _ = (↑(D/16:ℕ):ℚ)*((h:ℚ)/(2*(D:ℚ))+1) := by simp; ring
      _ ≤ (D:ℚ)/16*((h:ℚ)/(2*(D:ℚ))+1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hd := Nat.div_mul_le_self D 16
        have hd' : (↑(D/16:ℕ):ℚ)*16≤(D:ℚ) := by exact_mod_cast hd
        linarith
      _ = _ := by
        have hd : (D:ℚ)≠0 := by positivity
        field_simp; ring
  have hcard := card_le_card hsub
  have hcard' := card_union_le S L
  have hlo := odds_lower x h
  have hlo' : (↑(h/2:ℕ):ℚ) ≤ ((odds x h).card:ℚ) := by exact_mod_cast hlo
  have hlow : (h:ℚ)/2-1 ≤ (↑(h/2:ℕ):ℚ) := by
    have hd : h≤2*(h/2)+1 := by omega
    have hd' : (h:ℚ)≤2*(↑(h/2:ℕ):ℚ)+1 := by exact_mod_cast hd
    linarith
  have hc : ((odds x h).card:ℚ) ≤ (S.card:ℚ)+(L.card:ℚ) := by
    exact_mod_cast le_trans hcard hcard'
  have hH' : 16*(D:ℚ)≤h := by exact_mod_cast hH
  have hD' : (2:ℚ)≤D := by exact_mod_cast hD
  linarith

end OddSquarefreeInterval
