module

public import problems.zarankiewicz_rl_14x4.lean.arrow
public import problems.zarankiewicz_rl_14x4.lean.vertical_anchor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rank-one terminal vectors are zero
The two-column anchor obstruction applies to any nonzero rank-one system
of row vectors satisfying the wedge constraints.
-/

@[expose] public section

namespace ZarankiewiczRL

open Finset

def SafeAxis (q : Fin 4 → ℚ) (a : Fin 4) : Prop :=
  q a = 0 ∨ ∀ b : Fin 4, b ≠ a → ∃ k : Fin 4, k ≠ a ∧ k ≠ b ∧ q k ≠ 0

private theorem safeAxes (q : Fin 4 → ℚ) : ∃ a b, a ≠ b ∧ SafeAxis q a ∧ SafeAxis q b := by
  classical
  by_cases zero : ∃ a b, a ≠ b ∧ q a = 0 ∧ q b = 0
  · obtain ⟨a,b,ab,ha,hb⟩ := zero
    exact ⟨a,b,ab,.inl ha,.inl hb⟩
  · have all (a : Fin 4) : SafeAxis q a := by
      right
      intro b ab
      obtain ⟨i,j,hi,hj,ij⟩ : ∃ i j : Fin 4,
          (i ≠ a ∧ i ≠ b) ∧ (j ≠ a ∧ j ≠ b) ∧ i ≠ j := by
        exact (by decide +kernel : ∀ a b : Fin 4, b ≠ a → ∃ i j : Fin 4,
          (i ≠ a ∧ i ≠ b) ∧ (j ≠ a ∧ j ≠ b) ∧ i ≠ j) a b ab
      by_cases qi : q i = 0
      · exact ⟨j,hj.1,hj.2,fun qj => zero ⟨i,j,ij,qi,qj⟩⟩
      · exact ⟨i,hi.1,hi.2,qi⟩
    exact ⟨0,1,by decide +kernel,all 0,all 1⟩

private theorem factor_along {m : ℕ} {F : Arrow m} (co : Collinear F)
    {r : Fin m} {k : Fin 4} (nz : F (r,k) ≠ 0) :
    ∀ i c, F (i,c) = (F (i,k) / F (r,k)) * F (r,c) := by
  intro i c
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff nz).2 (co i r c k)

private theorem safe_pair {m : ℕ} {F : Arrow m} {q : Fin 4 → ℚ} {u : Fin m → ℚ}
    {x y : Cell m} (factor : ∀ i c, F (i,c) = u i * q c)
    (sa : SafeAxis q x.2) (hq : ∃ k, q k ≠ 0) (hu : u x.1 ≠ 0) (ag : Agree F x y) :
    y.2 = x.2 ∧ u y.1 ≠ 0 := by
  have sup : ∃ k, k ≠ x.2 ∧ q k ≠ 0 := by
    rcases sa with qa | all
    · obtain ⟨k,hk⟩ := hq
      exact ⟨k,fun eq => hk (eq.symm ▸ qa),hk⟩
    · obtain ⟨b,ba⟩ := (by decide +kernel : ∀ a : Fin 4, ∃ b : Fin 4, b ≠ a) x.2
      obtain ⟨k,ka,_,hk⟩ := all b ba
      exact ⟨k,ka,hk⟩
  have same : y.2 = x.2 := by
    by_contra ba
    have ab : x.2 ≠ y.2 := Ne.symm ba
    rcases sa with qa | all
    · obtain ⟨k,ka,hk⟩ := sup
      by_cases kb : k = y.2
      · subst k
        have z := ag.exchange ab
        simp only [factor,qa,mul_zero] at z
        exact (mul_ne_zero hu hk) z
      · have z := ag.left ab k ka kb
        rw [factor] at z
        exact (mul_ne_zero hu hk) z
    · obtain ⟨k,ka,kb,hk⟩ := all y.2 ba
      have z := ag.left ab k ka kb
      rw [factor] at z
      exact (mul_ne_zero hu hk) z
  refine ⟨same,?_⟩
  intro hv
  obtain ⟨k,ka,hk⟩ := sup
  have z := ag.vertical same.symm k ka
  simp only [factor,hv,zero_mul] at z
  exact (mul_ne_zero hu hk) z

theorem arrow_hasLoop {m : ℕ} {d : Board m} (h : Packed d) (hg : Grounded d)
    {F : Arrow m} (co : Collinear F)
    (ag : ∀ ⦃x y⦄, Pair d x y → Agree F x y) (nef : F ≠ 0) :
    ∃ r a b, r ∈ P d ∧ Pair d (r,a) (r,b) ∧
      (∀ i c, i ≠ r → F (i,c) = 0) ∧ ∃ c, F (r,c) ≠ 0 := by
  have point : ∃ x : Cell m, F x ≠ 0 := by
    by_contra! no
    apply nef
    exact funext no
  obtain ⟨⟨l,k⟩,nz⟩ := point
  let q (j : Fin 4) := F (l,j)
  let u (i : Fin m) := F (i,k) / F (l,k)
  have factor : ∀ i c, F (i,c) = u i * q c := factor_along co nz
  have hq : ∃ k, q k ≠ 0 := ⟨k,nz⟩
  have hu : ∃ i, u i ≠ 0 := ⟨l,div_ne_zero nz nz⟩
  obtain ⟨a,b,ab,sa,sb⟩ := safeAxes q
  have anchor : ∃ r, d (r,a) = 1 ∧ d (r,b) = 1 := by
    rcases lt_or_gt_of_ne ab with order | order
    · exact ((skeleton h.free h.dots).2 a b order).exists
    · obtain ⟨r,ha,hb⟩ := ((skeleton h.free h.dots).2 b a order).exists
      exact ⟨r,hb,ha⟩
  obtain ⟨r,ra,rb⟩ := anchor
  let A : Set (Fin m) := {i | u i ≠ 0}
  by_cases other : ∃ t ∈ A, t ≠ r
  · exfalso
    apply verticalAnchor ab h.full hg ra rb _ other
    intro x y xA axes p
    have sx : SafeAxis q x.2 := by
      rcases axes with aa | bb
      · simpa only [aa] using sa
      · simpa only [bb] using sb
    have K := safe_pair factor sx hq xA (ag p)
    exact ⟨K.2,K.1⟩
  · have unique : ∀ i, u i ≠ 0 → i = r := by
      intro i hi
      by_contra e
      exact other ⟨i,hi,e⟩
    obtain ⟨i,hi⟩ := hu
    have ur : u r ≠ 0 := unique i hi ▸ hi
    have rP : r ∈ P d := by
      rcases h.roles r with one | two
      · have c := card_le_card (show ({a,b} : Finset (Fin 4)) ⊆
            univ.filter (fun j => d (r,j) = 1) by
          intro j jmem
          simp only [mem_insert,mem_singleton] at jmem
          rcases jmem with rfl | rfl <;> simp [ra,rb])
        have cardTwo : ({a,b} : Finset (Fin 4)).card = 2 := by simp [ab]
        rw [cardTwo] at c
        change 2 ≤ rowDots d r at c
        rw [one] at c
        omega
      · exact mem_filter.mpr ⟨mem_univ _,two⟩
    let B : Finset (Fin 4) := univ.filter (fun j => 1 < d (r,j))
    have cover : (univ.filter (fun j : Fin 4 => d (r,j) = 1)) ∪ B = univ := by
      ext j
      have nonzero := h.full (r,j)
      simp only [mem_union,B,mem_filter,mem_univ,true_and,iff_true]
      omega
    have countB : 2 ≤ B.card := by
      have cb := card_union_le (univ.filter (fun j : Fin 4 => d (r,j) = 1)) B
      have Psize : (univ.filter fun j : Fin 4 => d (r,j) = 1).card = 2 := (mem_filter.mp rP).2
      rw [cover, Psize] at cb
      have U : (univ : Finset (Fin 4)).card = 4 := by decide +kernel
      rw [U] at cb
      omega
    obtain ⟨k,hk⟩ := hq
    have existsC : ∃ c ∈ B, c ≠ k := by
      by_contra! no
      have cb := card_le_card (show B ⊆ {k} from fun i hi => mem_singleton.mpr (no i hi))
      simp at cb
      omega
    obtain ⟨c,hc,ck⟩ := existsC
    have e : 1 < d (r,c) := (mem_filter.mp hc).2
    obtain ⟨y,p,_⟩ := h.simple.mate (x := (r,c)) e
    have uy : u y.1 ≠ 0 := by
      intro z
      have H := ag p
      by_cases same : c = y.2
      · have w := H.vertical same k ck.symm
        simp only [factor,z,zero_mul] at w
        exact (mul_ne_zero ur hk) w
      · by_cases atK : y.2 = k
        · have w := H.exchange same
          change F (r,y.2) = F (y.1,c) at w
          simp only [atK,factor,z,zero_mul] at w
          exact (mul_ne_zero ur hk) w
        · have w := H.left same k ck.symm (Ne.symm atK)
          change F (r,k) = 0 at w
          rw [factor] at w
          exact (mul_ne_zero ur hk) w
    have yR := unique y.1 uy
    have yEq : y = (r,y.2) := Prod.ext yR rfl
    have p' : Pair d (r,c) (r,y.2) := yEq ▸ p
    refine ⟨r,c,y.2,rP,p',?_,k,?_⟩
    · intro i j ir
      have z : u i = 0 := by by_contra nz; exact ir (unique i nz)
      rw [factor,z,zero_mul]
    · rw [factor]
      exact mul_ne_zero ur hk

theorem arrow_terminal_sum {m : ℕ} {d : Board m} (h : Packed d) (hg : Grounded d)
    {F : Arrow m} (co : Collinear F) (ag : ∀ ⦃x y⦄, Pair d x y → Agree F x y)
    (zero : ∑ x : Cell m, F x = 0) : F = 0 := by
  by_contra nef
  obtain ⟨r,a,b,_,p,rows,k,hk⟩ := arrow_hasLoop h hg co ag nef
  have ab : a ≠ b := fun e => p.2.2 (Prod.ext rfl e)
  have ex := ag p
  have same : F (r,b) = F (r,a) := ex.exchange ab
  have isZero (c : Fin 4) (ha : c ≠ a) (hb : c ≠ b) : F (r,c) = 0 := ex.left ab c ha hb
  have nonzero : F (r,a) ≠ 0 := by
    intro z
    apply hk
    by_cases ka : k = a
    · simpa only [ka] using z
    · by_cases kb : k = b
      · simpa only [kb,same] using z
      · exact isZero k ka kb
  rw [Fintype.sum_prod_type] at zero
  have d0 : ∑ i : Fin m, ∑ j : Fin 4, F (i,j) = ∑ j : Fin 4, F (r,j) := by
    apply sum_eq_single r
    · intro i _ ir
      exact sum_eq_zero fun j _ => rows i j ir
    · simp
  rw [d0] at zero
  have spl : ∑ j : Fin 4, F (r,j) = ∑ j ∈ ({a,b} : Finset (Fin 4)), F (r,j) := by
    symm
    apply sum_subset (subset_univ _)
    intro c _ n
    exact isZero c (fun e => n (by simp [e])) (fun e => n (by simp [e]))
  rw [spl, sum_insert (show a ∉ ({b} : Finset (Fin 4)) by simp [ab]), sum_singleton, same] at zero
  exact nonzero (add_self_eq_zero.mp zero)

#print axioms arrow_terminal_sum

end ZarankiewiczRL
