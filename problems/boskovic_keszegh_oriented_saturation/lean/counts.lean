module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! Exact finite counting, simultaneous labelled-box coverage and small-incidence pruning for oriented saturation. -/

@[expose] public section

namespace OriCount
open Finset
open scoped BigOperators

noncomputable def cylinder {α β : Type*} [Fintype α] [Fintype β]
    (S : Finset α) (v : α → β) : Finset (α → β) := by
  classical
  exact Fintype.piFinset (fun a => if a ∈ S then {v a} else Finset.univ)

@[simp] theorem mem_cylinder {α β : Type*} [Fintype α] [Fintype β]
    {S : Finset α} {v f : α → β} : f ∈ cylinder S v ↔ ∀ a ∈ S, f a = v a := by
  classical
  unfold cylinder
  simp only [Fintype.mem_piFinset]
  constructor
  · intro h a ha
    simpa [ha] using h a
  · intro h a
    by_cases ha : a ∈ S <;> simp [ha, h]

theorem card_cylinder {α β : Type*} [Fintype α] [Fintype β]
    (S : Finset α) (v : α → β) :
    (cylinder S v).card = Fintype.card β ^ (Fintype.card α - S.card) := by
  classical
  let T : Finset α := Finset.univ.filter fun a => a ∉ S
  let g (a : α) : ℕ := (if a ∈ S then ({v a} : Finset β) else Finset.univ).card
  have hp : (Finset.univ.filter fun a => a ∈ S) = S := by ext a; simp
  have hT : T = (Finset.univ : Finset α) \ S := by ext a; simp [T]
  have hcard : T.card = Fintype.card α - S.card := by
    rw [hT, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have h₁ : ∏ a ∈ S, g a = 1 := by
    calc
      _ = ∏ a ∈ S, (1 : ℕ) := Finset.prod_congr rfl fun a ha => by simp [g,ha]
      _ = _ := by simp
  have h₂ : ∏ a ∈ T, g a = Fintype.card β ^ T.card := by
    calc
      _ = ∏ _a ∈ T, Fintype.card β := Finset.prod_congr rfl fun a ha => by
        have hn : a ∉ S := (Finset.mem_filter.mp ha).2
        simp [g,hn]
      _ = _ := by simp
  unfold cylinder
  rw [Fintype.card_piFinset]
  change ∏ a : α, g a = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a => a ∈ S), hp]
  change (∏ a ∈ S, g a) * (∏ a ∈ T, g a) = _
  rw [h₁,h₂,hcard,one_mul]

theorem finite_product_moment {ι β R : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [CommSemiring R]
    (w : ι → β → R) :
    (∑ T : ι → β, ∏ i : ι, w i (T i)) = ∏ i : ι, ∑ b : β, w i b := by
  classical
  simpa using (Finset.sum_prod_piFinset (Finset.univ : Finset β) w)

theorem integer_product_moment {β : Type*} [Fintype β] [DecidableEq β]
    (B : Finset β) (m : ℕ) :
    (∑ T : Fin m → β, ∏ i : Fin m, (if T i ∈ B then 1 else 2 : ℕ)) =
    (2 * Fintype.card β - B.card) ^ m := by
  classical
  have hW : (∑ b : β, (if b ∈ B then 1 else 2 : ℕ)) = 2 * Fintype.card β - B.card := by
    let T : Finset β := Finset.univ.filter fun b => b ∉ B
    let g (b : β) : ℕ := if b ∈ B then 1 else 2
    have hp : (Finset.univ.filter fun b => b ∈ B) = B := by ext b; simp
    have hT : T = (Finset.univ : Finset β) \ B := by ext b; simp [T]
    have hcard : T.card = Fintype.card β - B.card := by
      rw [hT, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
    have h₁ : ∑ b ∈ B, g b = B.card := by
      calc
        _ = ∑ b ∈ B, (1 : ℕ) := Finset.sum_congr rfl fun b hb => by simp [g,hb]
        _ = _ := by simp
    have h₂ : ∑ b ∈ T, g b = T.card * 2 := by
      calc
        _ = ∑ _b ∈ T, (2 : ℕ) := Finset.sum_congr rfl fun b hb => by
          have hn : b ∉ B := (Finset.mem_filter.mp hb).2
          simp [g,hn]
        _ = _ := by simp
    have hB := Finset.card_le_univ B
    change (∑ b : β, g b) = _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ B), hp]
    change (∑ b ∈ B, g b) + (∑ b ∈ T, g b) = _
    rw [h₁,h₂,hcard]
    omega
  rw [finite_product_moment (fun (_i : Fin m) (b : β) => (if b ∈ B then 1 else 2 : ℕ))]
  simp [hW]

theorem twice_card_le_of_fibres {α β : Type*} [DecidableEq β]
    (E : Finset α) (W : Finset β) (f : α → β)
    (hmap : ∀ a ∈ E, f a ∈ W)
    (hf : ∀ b ∈ W, 2 ≤ (E.filter fun a => f a = b).card) :
    2 * W.card ≤ E.card := by
  calc
    2 * W.card = ∑ _b ∈ W, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ b ∈ W, (E.filter fun a => f a = b).card := Finset.sum_le_sum hf
    _ = E.card := (Finset.card_eq_sum_card_fiberwise hmap).symm

theorem certificate_slot_bound {n m k : ℕ}
    (rows : Fin m → Fin k → Fin n) (P : Finset (Fin n)) (Q : Finset (Fin m))
    (hP : ∀ v ∈ P, 2 ≤ (Q.filter fun i => ∃ j, rows i j = v).card)
    (hQ : ∀ i ∈ Q, 2 ≤ (P.filter fun v => ∃ j, rows i j = v).card) :
    P.card + Q.card ≤
      (Finset.univ.filter fun ij : Fin m × Fin k => ij.1 ∈ Q ∧ rows ij.1 ij.2 ∈ P).card := by
  classical
  let S := Finset.univ.filter fun ij : Fin m × Fin k => ij.1 ∈ Q ∧ rows ij.1 ij.2 ∈ P
  let E := Finset.univ.filter fun iv : Fin m × Fin n =>
    iv.1 ∈ Q ∧ iv.2 ∈ P ∧ ∃ j, rows iv.1 j = iv.2
  have hE (i : Fin m) (v : Fin n) :
      (i,v) ∈ E ↔ i ∈ Q ∧ v ∈ P ∧ ∃ j, rows i j = v := by simp [E]
  have hEneq : E = S.image (fun ij => (ij.1, rows ij.1 ij.2)) := by
    ext ⟨i,v⟩
    rw [hE]
    constructor
    · rintro ⟨hi,hv,j,rfl⟩
      exact Finset.mem_image.mpr ⟨(i,j),by simp [S,hi,hv],rfl⟩
    · intro he
      obtain ⟨⟨a,j⟩,haj,hpr⟩ := Finset.mem_image.mp he
      obtain ⟨ha,hv⟩ : a ∈ Q ∧ rows a j ∈ P := by simpa [S] using haj
      obtain rfl : a = i := congrArg Prod.fst hpr
      obtain rfl : rows a j = v := congrArg Prod.snd hpr
      exact ⟨ha,hv,j,rfl⟩
  have hrow : 2 * Q.card ≤ E.card := by
    apply twice_card_le_of_fibres E Q Prod.fst
    · rintro ⟨i,v⟩ hiv
      exact (hE i v).mp hiv |>.1
    · intro i hi
      let F := P.filter fun v => ∃ j, rows i j = v
      let f : Fin n ↪ (Fin m × Fin n) := ⟨fun v => (i,v),fun _ _ h => congrArg Prod.snd h⟩
      have hs : F.map f ⊆ E.filter (fun iv => iv.1 = i) := by
        intro iv hiv
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hiv
        obtain ⟨hvp,hvw⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨(hE i v).mpr ⟨hi,hvp,hvw⟩,rfl⟩
      exact (hQ i hi).trans (by simpa using Finset.card_le_card hs)
  have hvert : 2 * P.card ≤ E.card := by
    apply twice_card_le_of_fibres E P Prod.snd
    · rintro ⟨i,v⟩ hiv
      exact ((hE i v).mp hiv).2.1
    · intro v hv
      let F := Q.filter fun i => ∃ j, rows i j = v
      let f : Fin m ↪ (Fin m × Fin n) := ⟨fun i => (i,v),fun _ _ h => congrArg Prod.fst h⟩
      have hs : F.map f ⊆ E.filter (fun iv => iv.2 = v) := by
        intro iv hiv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hiv
        obtain ⟨hiq,hiw⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨(hE i v).mpr ⟨hiq,hv,hiw⟩,rfl⟩
      exact (hP v hv).trans (by simpa using Finset.card_le_card hs)
  have hSE : E.card ≤ S.card := by rw [hEneq]; exact Finset.card_image_le
  change _ ≤ S.card
  omega

theorem disjoint_boxes {α : Type*} [DecidableEq α] (k b : ℕ)
    (A : Fin k → Finset α) (hA : ∀ i, k*b ≤ (A i).card) :
    ∃ B : Fin k → Finset α, (∀ i, B i ⊆ A i) ∧ (∀ i, (B i).card = b) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  induction k with
  | zero =>
    exact ⟨A, fun _ => le_rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hb : b ≤ (A 0).card := by
      have hh := hA 0
      rw [Nat.succ_mul] at hh
      omega
    obtain ⟨B0,hB0,hB0c⟩ := Finset.exists_subset_card_eq hb
    let A' (i : Fin k) := A i.succ \ B0
    have hA' (i : Fin k) : k*b ≤ (A' i).card := by
      have hh := hA i.succ
      rw [Nat.succ_mul] at hh
      have h := Finset.card_le_card_sdiff_add_card (s:=A i.succ) (t:=B0)
      change k*b ≤ (A i.succ \ B0).card
      omega
    obtain ⟨B,hBA,hBc,hBd⟩ := ih A' hA'
    refine ⟨Fin.cases B0 B, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hB0 (fun j => ?_) i
      exact (hBA j).trans Finset.sdiff_subset
    · intro i
      exact Fin.cases hB0c hBc i
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun u => ?_) i
      · refine Fin.cases (fun hh => False.elim (hh rfl)) (fun v _ => ?_) j
        exact Finset.disjoint_sdiff.mono_right (hBA v)
      · refine Fin.cases (fun _ => ?_) (fun v hv => ?_) j
        · exact (Finset.disjoint_sdiff.mono_right (hBA u)).symm
        · exact hBd u v (fun he => hv (congrArg Fin.succ he))

theorem average_explicit_halving (L : ℕ) (hL : 0 < L) :
    2 * (L-1)^L ≤ L^L := by
  have hn := pow_add_mul_le_add_pow (R:=ℕ) (a:=L-1) (b:=1)
    (Nat.zero_le _) (Nat.zero_le _) L
  have he : L-1+1=L := by omega
  have ha : (L-1)^(L-1)*(L-1) = (L-1)^L := by
    calc
      _ = (L-1)^(L-1+1) := (pow_succ _ _).symm
      _ = _ := congrArg (fun e : ℕ => (L-1)^e) he
  rw [he] at hn
  have hp := Nat.mul_le_mul_right ((L-1)^(L-1)) (show L-1 ≤ L by omega)
  nlinarith

theorem halving_moment_block (L R b : ℕ) (hL : 0 < L) (hb : b ≤ R)
    (h : 2*R ≤ L*b) :
    2 * (2*R-b)^L ≤ (2*R)^L := by
  have hlin : L*(2*R-b) ≤ (L-1)*(2*R) := by
    have hl : L-1+1=L := by omega
    have hu : 2*R-b+b=2*R := by omega
    have he := congrArg (L * ·) hu
    have he' := congrArg (· * (2*R)) hl
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at he he'
    omega
  have hp := Nat.pow_le_pow_left hlin L
  rw [mul_pow,mul_pow] at hp
  have hq := Nat.mul_le_mul_left 2 hp
  have hr := Nat.mul_le_mul_right ((2*R)^L) (average_explicit_halving L hL)
  have hc : L^L * (2*(2*R-b)^L) ≤ L^L * (2*R)^L := by
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hq.trans (by
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hr)
  exact Nat.le_of_mul_le_mul_left hc (pow_pos hL _)

theorem moment_bad_le {β : Type*} [Fintype β] [DecidableEq β]
    (B : Finset β) (m n : ℕ) :
    2^(m-n) * (Finset.univ.filter fun T : Fin m → β =>
      (Finset.univ.filter fun i => T i ∈ B).card ≤ n).card ≤
    (2 * Fintype.card β - B.card) ^ m := by
  classical
  let G := Finset.univ.filter fun T : Fin m → β =>
    (Finset.univ.filter fun i => T i ∈ B).card ≤ n
  let w (T : Fin m → β) (i : Fin m) : ℕ := if T i ∈ B then 1 else 2
  have hw (T : Fin m → β) (hT : T ∈ G) : 2^(m-n) ≤ ∏ i : Fin m, w T i := by
    let P : Finset (Fin m) := Finset.univ.filter fun i => T i ∈ B
    let N : Finset (Fin m) := Finset.univ.filter fun i => T i ∉ B
    have hc : P.card ≤ n := (Finset.mem_filter.mp hT).2
    have hcount : N.card = m-P.card := by
      have hh : N = (Finset.univ : Finset (Fin m)) \ P := by ext i; simp [N,P]
      rw [hh, Finset.card_sdiff_of_subset (Finset.subset_univ P)]
      simp
    have hp : ∏ i ∈ P, w T i = 1 := by
      calc
        _ = ∏ _i ∈ P, (1 : ℕ) := Finset.prod_congr rfl fun i hi => by
          have hh : T i ∈ B := (Finset.mem_filter.mp hi).2
          simp [w,hh]
        _ = _ := by simp
    have hn : ∏ i ∈ N, w T i = 2^N.card := by
      calc
        _ = ∏ _i ∈ N, (2 : ℕ) := Finset.prod_congr rfl fun i hi => by
          have hh : T i ∉ B := (Finset.mem_filter.mp hi).2
          simp [w,hh]
        _ = _ := by simp
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => T i ∈ B)]
    change _ ≤ (∏ i ∈ P, w T i) * (∏ i ∈ N, w T i)
    rw [hp,hn,hcount,one_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = ∑ _T ∈ G, 2^(m-n) := by simp [G,Nat.mul_comm]
    _ ≤ ∑ T ∈ G, ∏ i : Fin m, w T i := Finset.sum_le_sum hw
    _ ≤ ∑ T : Fin m → β, ∏ i : Fin m, w T i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := integer_product_moment B m

theorem amplified_box_bound {β : Type*} [Fintype β] [DecidableEq β]
    (B : Finset β) (L r n : ℕ) (hL : 0 < L) (hr : n ≤ r)
    (h : 2*Fintype.card β ≤ L*B.card) :
    2^(r-n) * (Finset.univ.filter fun T : Fin (L*r) → β =>
      (Finset.univ.filter fun i => T i ∈ B).card ≤ n).card ≤
    Fintype.card (Fin (L*r) → β) := by
  let m := L*r
  let R := Fintype.card β
  let S := (Finset.univ.filter fun T : Fin m → β =>
      (Finset.univ.filter fun i => T i ∈ B).card ≤ n)
  have hn : n ≤ m := hr.trans (by
    dsimp [m]
    simpa using Nat.mul_le_mul_right r (show 1 ≤ L by omega))
  have hc : 2^(m-n)*S.card ≤ (2*R-B.card)^m := moment_bad_le B m n
  have hp := Nat.pow_le_pow_left (halving_moment_block L R B.card hL (Finset.card_le_univ B) h) r
  have hq : 2^r*(2*R-B.card)^m ≤ 2^m*R^m := by
    simpa only [mul_pow,← pow_mul,m] using hp
  have he : (2:ℕ)^r*2^(m-n)=2^m*2^(r-n) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hz := (Nat.mul_le_mul_left (2^r) hc).trans hq
  rw [← Nat.mul_assoc,he,Nat.mul_assoc] at hz
  have hf := Nat.le_of_mul_le_mul_left hz (pow_pos (by decide : 0 < (2:ℕ)) m)
  change 2^(r-n) * S.card ≤ _
  simpa [Fintype.card_fun,R,m] using hf

abbrev Box (n k : ℕ) := Fin k → Finset (Fin n)
abbrev Lab (k : ℕ) := Fin k → Fin k → Bool
abbrev Row (n k : ℕ) := (Fin k → Fin n) × Lab k

noncomputable def hitRows {n k : ℕ} (A : Box n k) (v : Lab k) : Finset (Row n k) := by
  classical
  exact Finset.univ.filter fun r => Function.Injective r.1 ∧ r.2 = v ∧ ∀ i, r.1 i ∈ A i

@[simp] theorem mem_hitRows {n k : ℕ} {A : Box n k} {v : Lab k} {r : Row n k} :
    r ∈ hitRows A v ↔ Function.Injective r.1 ∧ r.2 = v ∧ ∀ i, r.1 i ∈ A i := by
  classical simp [hitRows]

theorem card_hitRows_lower {n k b : ℕ} (A : Box n k) (v : Lab k)
    (hA : ∀ i, k*b ≤ (A i).card) : b^k ≤ (hitRows A v).card := by
  classical
  obtain ⟨B,hBA,hBc,hBd⟩ := disjoint_boxes k b A hA
  let f : (Fin k → Fin n) ↪ Row n k := ⟨fun a => (a,v), fun _ _ h => congrArg Prod.fst h⟩
  have hs : (Fintype.piFinset B).map f ⊆ hitRows A v := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hr
    have hh := Fintype.mem_piFinset.mp ha
    refine mem_hitRows.mpr ⟨?_,rfl,fun i => hBA i (hh i)⟩
    intro i j he
    change a i = a j at he
    by_contra hij
    exact Finset.disjoint_left.mp (hBd i j hij) (hh i) (by rw [he]; exact hh j)
  have hcard := Finset.card_le_card hs
  simpa [Fintype.card_piFinset,hBc] using hcard

theorem row_card (n k : ℕ) : Fintype.card (Row n k) = n^k * 2^(k*k) := by
  simp [← pow_mul]

theorem boxlab_card (n k : ℕ) : Fintype.card (Box n k × Lab k) = 2^(k*n+k*k) := by
  simp [← pow_mul, pow_add, Nat.mul_comm]

theorem adequate_hitRows {n k K : ℕ} (hK : 0 < K) (hk : 0 < k)
    (hn : 4*K*k ≤ n) (A : Box n k) (v : Lab k)
    (hA : ∀ i, n/K ≤ (A i).card) :
    2 * Fintype.card (Row n k) ≤ (2 * (2^(k*k)*(4*K*k)^k)) * (hitRows A v).card := by
  let D := 2*K*k
  let b := n/D
  have hD : 0 < D := by dsimp [D]; exact Nat.mul_pos (Nat.mul_pos (by decide) hK) hk
  have hdiv := Nat.div_mul_le_self n D
  have hsmall : k*b ≤ n/K := by
    apply (Nat.le_div_iff_mul_le hK).mpr
    have h₁ : k*b*K ≤ b*D := by
      calc
        k*b*K = b*(K*k) := by ac_rfl
        _ ≤ b*(2*(K*k)) := Nat.mul_le_mul_left _ (by omega)
        _ = b*D := by dsimp [D]; ac_rfl
    exact h₁.trans hdiv
  have hb : 1 ≤ b := (Nat.le_div_iff_mul_le hD).mpr (by dsimp [D]; nlinarith)
  have he : n < (b+1)*D := by
    exact (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have hl : n ≤ (4*K*k)*b := by
    have hh := Nat.mul_le_mul_right D (show b+1 ≤ 2*b by omega)
    calc
      n ≤ (b+1)*D := he.le
      _ ≤ 2*b*D := hh
      _ = (4*K*k)*b := by
        change 2*b*(2*K*k) = ((2*2)*K*k)*b
        ac_rfl
  have hpow := Nat.pow_le_pow_left hl k
  rw [mul_pow] at hpow
  have hcount := card_hitRows_lower (b:=b) A v (fun i => hsmall.trans (hA i))
  rw [row_card]
  calc
    _ ≤ 2 * (((4*K*k)^k * b^k) * 2^(k*k)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpow)
    _ = (2 * (2^(k*k)*(4*K*k)^k)) * b^k := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hcount

def LSize (k K : ℕ) := 2 * (2^(k*k)*(4*K*k)^k)
def RSize (k n : ℕ) := (k+3)*n

noncomputable def badBox {n k m : ℕ} (d : ℕ) (A : Box n k) (v : Lab k) :
    Finset (Fin m → Row n k) := by
  classical
  exact if ∀ i, d ≤ (A i).card then
    Finset.univ.filter fun T =>
      (Finset.univ.filter fun i => T i ∈ hitRows A v).card ≤ n
    else ∅

noncomputable def badBoxes (n k m d : ℕ) : Finset (Fin m → Row n k) := by
  classical
  exact Finset.univ.biUnion fun A : Box n k × Lab k => badBox d A.1 A.2

theorem badBoxes_bound {n k K : ℕ} (hK : 0 < K) (hk : 0 < k)
    (hn : 4*K*k ≤ n) (hn' : k*k+2 ≤ n) :
    4 * (badBoxes n k (LSize k K * RSize k n) (n/K)).card ≤
      Fintype.card (Fin (LSize k K * RSize k n) → Row n k) := by
  classical
  let L := LSize k K
  let r := RSize k n
  let W := Fintype.card (Fin (L*r) → Row n k)
  let c := (badBoxes n k (L*r) (n/K)).card
  let p := k*n+k*k
  have hr : n ≤ r := by
    dsimp [r,RSize]
    rw [Nat.add_mul]
    omega
  have hL : 0 < L := by
    unfold L LSize
    exact Nat.mul_pos (by decide)
      (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK) hk) _))
  have hb (A : Box n k × Lab k) : 2^(r-n) *
      (badBox (m:=L*r) (n/K) A.1 A.2).card ≤ W := by
    by_cases hA : ∀ i, n/K ≤ (A.1 i).card
    · simpa only [badBox,ite_eq_left hA] using
        amplified_box_bound (hitRows A.1 A.2) L r n hL hr (adequate_hitRows hK hk hn A.1 A.2 hA)
    · simp [badBox,hA]
  have hc : c ≤ ∑ A : Box n k × Lab k, (badBox (m:=L*r) (n/K) A.1 A.2).card :=
    Finset.card_biUnion_le
  have htot : 2^(r-n)*c ≤ 2^p*W := by
    calc
      _ ≤ 2^(r-n) * ∑ A : Box n k × Lab k, (badBox (m:=L*r) (n/K) A.1 A.2).card :=
        Nat.mul_le_mul_left _ hc
      _ ≤ ∑ _A : Box n k × Lab k, W := by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun A _ => hb A)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,boxlab_card]; simp [p]
  have hh : p+2 ≤ r-n := by
    dsimp [p,r,RSize]
    rw [Nat.add_mul]
    omega
  have hp : (2:ℕ)^p * 4 ≤ 2^(r-n) := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hh
  have hx := (Nat.mul_le_mul_right c hp).trans htot
  rw [Nat.mul_assoc] at hx
  exact Nat.le_of_mul_le_mul_left hx (pow_pos (by decide : 0 < (2:ℕ)) p)

theorem good_boxes_of_not_bad {n k m d : ℕ} {T : Fin m → Row n k} (hT : T ∉ badBoxes n k m d) :
    ∀ A : Box n k, (∀ i, d ≤ (A i).card) → ∀ v : Lab k,
      n < (Finset.univ.filter fun i => T i ∈ hitRows A v).card := by
  classical
  intro A hA v
  by_contra! h
  apply hT
  exact Finset.mem_biUnion.mpr ⟨(A,v),Finset.mem_univ _,by
    simp only [badBox,ite_eq_left hA,Finset.mem_filter,Finset.mem_univ,true_and]
    exact h⟩

abbrev Certificate (n m k p q : ℕ) :=
  {S : Finset (Fin q × Fin k) // S.card = p+q} ×
  (Fin q × Fin k → Fin p) × (Fin p → Fin n) × (Fin q ↪ Fin m)

def slotEmb {m k q : ℕ} (a : Fin q ↪ Fin m) : (Fin q × Fin k) ↪ (Fin m × Fin k) :=
  ⟨fun ij => (a ij.1,ij.2), fun x y h => by
    change (a x.1,x.2) = (a y.1,y.2) at h
    exact Prod.ext (a.injective (congrArg Prod.fst h))
      (congrArg (fun z : Fin m × Fin k => z.2) h)⟩

def Occurs {n m k p q : ℕ} (c : Certificate n m k p q) (T : Fin m → Row n k) : Prop :=
  ∀ ij ∈ c.1.1, (T (c.2.2.2 ij.1)).1 ij.2 = c.2.2.1 (c.2.1 ij)

noncomputable def certTables {n m k p q : ℕ} (c : Certificate n m k p q) :
    Finset (Fin m → Row n k) := by
  classical
  exact Finset.univ.filter (Occurs c)

@[simp] theorem mem_certTables {n m k p q : ℕ} {c : Certificate n m k p q} {T : Fin m → Row n k} :
    T ∈ certTables c ↔ Occurs c T := by classical simp [certTables]

theorem card_certTables {n m k p q : ℕ} (c : Certificate n m k p q) (hk : 0 < k) (hq : 0 < q) :
    (certTables c).card = n^(m*k-(p+q)) * 2^(k*k*m) := by
  classical
  let : Nonempty (Fin q × Fin k) := ⟨⟨⟨0,hq⟩,⟨0,hk⟩⟩⟩
  let e := slotEmb (k:=k) c.2.2.2
  let S := c.1.1.map e
  let v : Fin m × Fin k → Fin n := fun i =>
    c.2.2.1 (c.2.1 (Function.invFun e i))
  have hv (ij : Fin q × Fin k) : v (e ij) = c.2.2.1 (c.2.1 ij) := by
    exact congrArg (fun x => c.2.2.1 (c.2.1 x)) (Function.leftInverse_invFun e.injective ij)
  let f : ((Fin m × Fin k → Fin n) × (Fin m → Lab k)) ↪ (Fin m → Row n k) :=
    ⟨fun T i => (fun j => T.1 (i,j), T.2 i), fun U V h => by
      apply Prod.ext
      · funext ij
        exact congrFun (congrArg Prod.fst (congrFun h ij.1)) ij.2
      · funext i
        exact congrArg Prod.snd (congrFun h i)⟩
  have he : certTables c = ((cylinder S v).product Finset.univ).map f := by
    ext T
    rw [mem_certTables]
    constructor
    · intro h
      let U : (Fin m × Fin k → Fin n) × (Fin m → Lab k) :=
        (fun ij => (T ij.1).1 ij.2, fun i => (T i).2)
      refine Finset.mem_map.mpr ⟨U,Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
      · apply mem_cylinder.mpr
        intro ij hij
        obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hij
        rw [hv]
        exact h z hz
      · funext i
        change ((T i).1, (T i).2) = T i
        exact Prod.eta _
    · intro h
      obtain ⟨U,hU,rfl⟩ := Finset.mem_map.mp h
      intro ij hij
      have hh := mem_cylinder.mp (Finset.mem_product.mp hU).1 (e ij)
        (Finset.mem_map.mpr ⟨ij,hij,rfl⟩)
      change U.1 (e ij) = _
      rwa [hv] at hh
  rw [he,Finset.card_map]
  change #((cylinder S v) ×ˢ (Finset.univ : Finset (Fin m → Lab k))) = _
  rw [Finset.card_product,card_cylinder,Finset.card_univ]
  simp [S,c.1.2, ← pow_mul]

theorem card_certificates (n m k p q : ℕ) :
    Fintype.card (Certificate n m k p q) ≤ 2^(q*k)*p^(q*k)*n^p*m^q := by
  classical
  let f : Certificate n m k p q → Finset (Fin q × Fin k) ×
      (Fin q × Fin k → Fin p) × (Fin p → Fin n) × (Fin q → Fin m) :=
    fun c => (c.1.1,c.2.1,c.2.2.1,c.2.2.2)
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨aS,av,au,ai⟩ := a
    obtain ⟨bS,bv,bu,bi⟩ := b
    change (aS.1,av,au,(ai : Fin q → Fin m)) = (bS.1,bv,bu,(bi : Fin q → Fin m)) at hab
    congr 1
    · exact Subtype.ext (congrArg Prod.fst hab)
    · apply Prod.ext
      · exact congrArg (fun x => x.2.1) hab
      · apply Prod.ext
        · exact congrArg (fun x => x.2.2.1) hab
        · exact Function.Embedding.coe_injective (congrArg (fun x => x.2.2.2) hab)
  have h := Fintype.card_le_of_injective f hf
  simpa [Nat.mul_assoc] using h

theorem witness_of_bad {n m k : ℕ} (T : Fin m → Row n k) (P : Finset (Fin n)) (Q : Finset (Fin m))
    (hP : ∀ v ∈ P, 2 ≤ (Q.filter fun i => ∃ j, (T i).1 j = v).card)
    (hQ : ∀ i ∈ Q, 2 ≤ (P.filter fun v => ∃ j, (T i).1 j = v).card)
    (hp : 0 < P.card) :
    ∃ c : Certificate n m k P.card Q.card, Occurs c T ∧ ∀ j, c.2.2.2 j ∈ Q := by
  classical
  let ea : (P : Type) ≃ Fin P.card := (Fintype.equivFin P).trans (finCongr (by simp))
  let eb : (Q : Type) ≃ Fin Q.card := (Fintype.equivFin Q).trans (finCongr (by simp))
  let qemb : Fin Q.card ↪ Fin m :=
    ⟨fun i => (eb.symm i).1,fun _ _ h => eb.symm.injective (Subtype.ext h)⟩
  let E := slotEmb (k:=k) qemb
  let X := Finset.univ.filter fun ij : Fin Q.card × Fin k => (T (qemb ij.1)).1 ij.2 ∈ P
  let Y := Finset.univ.filter fun ij : Fin m × Fin k => ij.1 ∈ Q ∧ (T ij.1).1 ij.2 ∈ P
  have he : Y = X.map E := by
    ext ⟨i,j⟩
    constructor
    · intro hy
      obtain ⟨hi,hj⟩ : i ∈ Q ∧ (T i).1 j ∈ P := by simpa [Y] using hy
      let i' := eb ⟨i,hi⟩
      have hh : qemb i' = i := congrArg Subtype.val (eb.symm_apply_apply ⟨i,hi⟩)
      exact Finset.mem_map.mpr ⟨(i',j),by simp [X,hh,hj],Prod.ext hh rfl⟩
    · intro hy
      obtain ⟨⟨u,v⟩,hx,hh⟩ := Finset.mem_map.mp hy
      have hu : qemb u = i := congrArg Prod.fst hh
      have hv : v = j := congrArg (fun z : Fin m × Fin k => z.2) hh
      have hm : (T (qemb u)).1 v ∈ P := by simpa [X] using hx
      have hq : qemb u ∈ Q := (eb.symm u).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hq, by simpa only [hu,hv] using hm⟩
  have hX : P.card + Q.card ≤ X.card := by
    have hh := certificate_slot_bound (fun i => (T i).1) P Q hP hQ
    change _ ≤ Y.card at hh
    rwa [he,Finset.card_map] at hh
  obtain ⟨S,hS,hSc⟩ := Finset.exists_subset_card_eq hX
  let u := fun a : Fin P.card => (ea.symm a).1
  let v : Fin Q.card × Fin k → Fin P.card := fun ij =>
    if h : (T (qemb ij.1)).1 ij.2 ∈ P then ea ⟨_,h⟩ else ⟨0,hp⟩
  let c : Certificate n m k P.card Q.card := (⟨S,hSc⟩,v,u,qemb)
  refine ⟨c, ?_,fun j => (eb.symm j).2⟩
  intro ij hij
  have hm : (T (qemb ij.1)).1 ij.2 ∈ P := (Finset.mem_filter.mp (hS hij)).2
  change (T (qemb ij.1)).1 ij.2 = u (v ij)
  simp [u,v,hm]

abbrev Family (h k n m : ℕ) :=
  Σ p : Fin (h+1), Σ q : Fin (h*h+1), Certificate n m k p.1 (q.1+2)

def fOccurs {h k n m : ℕ} (a : Family h k n m) (T : Fin m → Row n k) : Prop :=
  Occurs a.2.2 T

def firstRow {h k n m : ℕ} (a : Family h k n m) : Fin m :=
  a.2.2.2.2.2 ⟨0,by omega⟩

noncomputable def certsOf (h : ℕ) {n m k : ℕ} (T : Fin m → Row n k) : Finset (Family h k n m) := by
  classical
  exact Finset.univ.filter fun a => fOccurs a T

@[simp] theorem mem_certsOf {h n m k : ℕ} {T : Fin m → Row n k} {a : Family h k n m} :
    a ∈ certsOf h T ↔ fOccurs a T := by classical simp [certsOf]

noncomputable def certBad (h k n m : ℕ) : Finset (Fin m → Row n k) := by
  classical
  exact Finset.univ.filter fun T => n < (certsOf h T).card

def Budget (h k C : ℕ) : ℕ :=
  ∑ p : Fin (h+1), ∑ q : Fin (h*h+1), 2^((q.1+2)*k)*p.1^((q.1+2)*k)*C^(q.1+2)

theorem cert_count_mass {n m k p q C : ℕ} (hm : m = C*n)
    (hk : 0 < k) (hq : 0 < q) (hpq : p+q ≤ m*k) :
    (∑ a : Certificate n m k p q, (certTables a).card) ≤
      (2^(q*k)*p^(q*k)*C^q) * Fintype.card (Fin m → Row n k) := by
  classical
  have ht : Fintype.card (Fin m → Row n k) = n^(m*k)*2^(k*k*m) := by
    rw [Fintype.card_fun, Fintype.card_fin, row_card, mul_pow, ← pow_mul, ← pow_mul]
    rw [Nat.mul_comm k m]
  calc
    _ = ∑ _a : Certificate n m k p q, n^(m*k-(p+q))*2^(k*k*m) :=
      Finset.sum_congr rfl fun a _ => card_certTables a hk hq
    _ ≤ (2^(q*k)*p^(q*k)*n^p*m^q) * (n^(m*k-(p+q))*2^(k*k*m)) := by
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using
        Nat.mul_le_mul_right (n^(m*k-(p+q))*2^(k*k*m)) (card_certificates n m k p q)
    _ = _ := by
      rw [ht]
      have hpow : m^q=C^q*n^q := by rw [hm,mul_pow]
      rw [hpow]
      have hpows : n^p*n^q*n^(m*k-(p+q)) = n^(m*k) := by
        rw [← pow_add,← pow_add,Nat.add_sub_of_le hpq]
      rw [← hpows]
      ac_rfl

theorem finite_double_count (h : ℕ) {n m k : ℕ} :
    (∑ T : Fin m → Row n k, (certsOf h T).card) =
      ∑ a : Family h k n m, (certTables a.2.2).card := by
  classical
  calc
    _ = ∑ T : Fin m → Row n k, ∑ a : Family h k n m, (if fOccurs a T then 1 else 0 : ℕ) := by
      refine Finset.sum_congr rfl fun T _ => ?_
      simp [certsOf]
    _ = ∑ a : Family h k n m, ∑ T : Fin m → Row n k, (if fOccurs a T then 1 else 0 : ℕ) :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact (Finset.card_filter (Occurs a.2.2) Finset.univ).symm

theorem badCerts_bound {h k n m C : ℕ} (hm : m = C*n) (hk : 0 < k)
    (hn : h+(h*h+2) ≤ m*k) (hn0 : 0 < n) (hbudget : 4*(Budget h k C) ≤ n) :
    4*(certBad h k n m).card ≤ Fintype.card (Fin m → Row n k) := by
  classical
  let W := Fintype.card (Fin m → Row n k)
  let B := Budget h k C
  have htot : (∑ a : Family h k n m, (certTables a.2.2).card) ≤ B*W := by
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_sigma]
    unfold B Budget
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    apply cert_count_mass hm hk (by omega)
    have hp := p.2
    have hq := q.2
    omega
  have hlow : n*(certBad h k n m).card ≤ ∑ T : Fin m → Row n k, (certsOf h T).card := by
    calc
      _ = ∑ _T ∈ certBad h k n m, n := by simp [Nat.mul_comm]
      _ ≤ ∑ T ∈ certBad h k n m, (certsOf h T).card := Finset.sum_le_sum fun T hT =>
        ((Finset.mem_filter.mp hT).2 : n < _).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [finite_double_count] at hlow
  have hfinal := (Nat.mul_le_mul_left 4 hlow).trans (Nat.mul_le_mul_left 4 htot)
  have h₁ : n*(4*(certBad h k n m).card) ≤ n*W := by
    calc
      _ = 4*(n*(certBad h k n m).card) := by ac_rfl
      _ ≤ 4*(B*W) := hfinal
      _ = (4*B)*W := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hbudget
  exact Nat.le_of_mul_le_mul_left h₁ hn0

theorem pack_witness {h n m k : ℕ} (T : Fin m → Row n k) (P : Finset (Fin n)) (Q : Finset (Fin m))
    (hP : ∀ v ∈ P, 2 ≤ (Q.filter fun i => ∃ j, (T i).1 j = v).card)
    (hQ : ∀ i ∈ Q, 2 ≤ (P.filter fun v => ∃ j, (T i).1 j = v).card)
    (hp : P.card ≤ h) (hq2 : 2 ≤ Q.card) (hq : Q.card ≤ h*h+2) :
    ∃ a : Family h k n m, fOccurs a T ∧ firstRow a ∈ Q := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  have hc := (hQ i hi).trans (Finset.card_filter_le _ _)
  obtain ⟨c,hc1,hc2⟩ := witness_of_bad T P Q hP hQ (by omega)
  let p : Fin (h+1) := ⟨P.card,by omega⟩
  let q : Fin (h*h+1) := ⟨Q.card-2,by omega⟩
  have he : q.1+2 = Q.card := by dsimp [q]; omega
  have hx : ∃ c : Certificate n m k p.1 q.1.succ.succ, Occurs c T ∧ ∀ j, c.2.2.2 j ∈ Q := by
    change ∃ c : Certificate n m k p.1 (q.1+2), Occurs c T ∧ ∀ j, c.2.2.2 j ∈ Q
    rw [he]
    exact ⟨c,hc1,hc2⟩
  obtain ⟨a,ha,ha'⟩ := hx
  exact ⟨⟨p,q,a⟩,ha,ha' _⟩

noncomputable def removed (h : ℕ) {n m k : ℕ} (T : Fin m → Row n k) : Finset (Fin m) := by
  classical
  exact (certsOf h T).image firstRow

noncomputable def kept (h : ℕ) {n m k : ℕ} (T : Fin m → Row n k) : Finset (Fin m) := by
  classical
  exact (Finset.univ.filter fun i => Function.Injective (T i).1) \ removed h T

theorem kept_injective {h n m k : ℕ} {T : Fin m → Row n k} {i : Fin m}
    (hi : i ∈ kept h T) : Function.Injective (T i).1 := by
  classical exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2

theorem kept_after_hits {h n m k : ℕ} {T : Fin m → Row n k} (hT : T ∉ certBad h k n m)
    {A : Box n k} {v : Lab k}
    (hh : n < (Finset.univ.filter fun i => T i ∈ hitRows A v).card) :
    ∃ i ∈ kept h T, (T i).2 = v ∧ ∀ j, (T i).1 j ∈ A j := by
  classical
  let X := Finset.univ.filter fun i => T i ∈ hitRows A v
  have hc : (certsOf h T).card ≤ n := by
    by_contra! h
    exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hr : (removed h T).card ≤ n := Finset.card_image_le.trans hc
  obtain ⟨i,hi,hir⟩ := Finset.exists_mem_notMem_of_card_lt_card (hr.trans_lt hh)
  have hz := mem_hitRows.mp ((Finset.mem_filter.mp hi).2)
  exact ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.1⟩,hir⟩,hz.2⟩

theorem kept_no_bad {h n m k : ℕ} (T : Fin m → Row n k)
    (P : Finset (Fin n)) (Q : Finset (Fin m))
    (hP : ∀ v ∈ P, 2 ≤ (Q.filter fun i => ∃ j, (T i).1 j = v).card)
    (hQ : ∀ i ∈ Q, 2 ≤ (P.filter fun v => ∃ j, (T i).1 j = v).card)
    (hp : P.card ≤ h) (hq2 : 2 ≤ Q.card) (hq : Q.card ≤ h*h+2)
    (hsub : Q ⊆ kept h T) : False := by
  classical
  obtain ⟨a,ha,ha'⟩ := pack_witness T P Q hP hQ hp hq2 hq
  have hi := (Finset.mem_sdiff.mp (hsub ha')).2
  exact hi (Finset.mem_image.mpr ⟨a,mem_certsOf.mpr ha,rfl⟩)

theorem table_exists {h k K n : ℕ} (hK : 0 < K) (hk : 0 < k)
    (hn₁ : 4*K*k ≤ n) (hn₂ : k*k+2 ≤ n) (hn₃ : h+h*h+2 ≤ n)
    (hn₄ : 4*Budget h k (LSize k K*(k+3)) ≤ n) :
    ∃ T : Fin (LSize k K * RSize k n) → Row n k,
      T ∉ badBoxes n k (LSize k K*RSize k n) (n/K) ∧
      T ∉ certBad h k n (LSize k K*RSize k n) := by
  classical
  let m := LSize k K * RSize k n
  let C := LSize k K * (k+3)
  let W := Fintype.card (Fin m → Row n k)
  let A := badBoxes n k m (n/K)
  let B := certBad h k n m
  have hm : m = C*n := by simp only [m,C,RSize,Nat.mul_assoc]
  have hC : 0 < C := by
    unfold C LSize
    have hu : 0 < 4*K*k := Nat.mul_pos (Nat.mul_pos (by decide) hK) hk
    exact Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hu _))) (by omega)
  have hm' : n ≤ m*k := by
    rw [hm]
    have h₁ : n ≤ C*n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ C by omega)
    have h₂ : C*n ≤ (C*n)*k := by
      simpa using Nat.mul_le_mul_left (C*n) (show 1 ≤ k by omega)
    exact h₁.trans h₂
  have hA : 4*A.card ≤ W := badBoxes_bound hK hk hn₁ hn₂
  have hB : 4*B.card ≤ W := badCerts_bound hm hk (by omega) (by omega) hn₄
  have hAB : (A ∪ B).card ≤ A.card+B.card := Finset.card_union_le _ _
  have hn : 0 < n := by omega
  let : Nonempty (Fin m → Row n k) := ⟨fun _ => (fun _ => ⟨0,hn⟩,fun _ _ => false)⟩
  have hW : 0 < W := Fintype.card_pos
  have hc : (A ∪ B).card < (Finset.univ : Finset (Fin m → Row n k)).card := by
    rw [Finset.card_univ]
    change _ < W
    omega
  obtain ⟨T,_,hT⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨T,fun h => hT (Finset.mem_union_left _ h),fun h => hT (Finset.mem_union_right _ h)⟩

end OriCount
