module

public import problems.reduced_body_max_area.lean.PackSound

@[expose] public section

/-! From bits of the packed numbers to Bernstein coefficients. -/

namespace ReducedBody.Pack
open Finset

theorem getD_map (f : P2 → ℤ) (hf : f [] = 0) (p : P3) (k : ℕ) :
    (p.map f).getD k 0 = f (p.getD k []) := by
  induction p generalizing k with
  | nil => simp [hf]
  | cons c s ih => cases k with
    | zero => rfl
    | succ k => simpa using ih k

/-- Coefficients of `a ^ k`, packed. -/
noncomputable def oms (L : Lay) (B : Box) (q : T) (k s t : ℕ) : ℤ :=
  ∑ m ∈ range (q.db + 1), ∑ n ∈ range (q.dz + 1),
    cf q.p k m n * bs B.Db B.v q.db m L.eb s * bs B.Dz B.t q.dz n L.ez t

noncomputable def dls (L : Lay) (B : Box) (q : T) (u i s t : ℕ) : ℤ :=
  ∑ k ∈ range (q.da + 1), oms L B q k s t * bc B.Da u q.da k i

theorem T.OK.pack_getD {L : Lay} {B : Box} {q : T} (h : q.OK L B) (k : ℕ) :
    (q.pack L B).getD k 0 = ∑ s ∈ range (B.nb * L.eb), ∑ t ∈ range (B.nz * L.ez),
      oms L B q k s t * (((2 : ℤ) ^ (L.w * L.sz B)) ^ s * (2 ^ L.w) ^ t) := by
  unfold T.pack
  rw [forceLN, forceLN, getD_map _ (by simp [dot2])]
  rw [dot2_tab _ _ _ _ _ (h.row k).1]
  simp only [oms]
  rw [swap2 (range (B.nb * L.eb)) (range (B.nz * L.ez)) (range (q.db + 1)) (range (q.dz + 1))
      (fun m n => cf q.p k m n) (fun m j => (bs B.Db B.v q.db m L.eb j : ℤ))
      (fun n l => (bs B.Dz B.t q.dz n L.ez l : ℤ))]
  refine sum_congr rfl fun m hm => ?_
  have hm : m ≤ q.db := by simp at hm; omega
  rw [dot_tab _ _ _ _ ((h.row k).2 m), sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have hn : n ≤ q.dz := by simp at hn; omega
  rw [zero_add, zero_add, show 2 ^ (L.w * (L.sz B * L.eb)) = (2 ^ (L.w * L.sz B)) ^ L.eb by
      rw [← pow_mul]; congr 1; ring, pow_mul 2 L.w L.ez,
    strip_eq _ _ _ _ _ _ _ hm h.eb, strip_eq _ _ _ _ _ _ _ hn h.ez]
  push_cast
  unfold cf
  ring

theorem T.OK.idot_eq {L : Lay} {B : Box} {q : T} (h : q.OK L B) (u : ℕ) (hu : u < B.u + B.na)
    (i : ℕ) (hi : i ≤ q.da) :
    idot (tab (fun k => mono B.Da u q.da k (2 ^ L.wa)) (q.da + 1) 0) L.wa i (q.pack L B) =
      ∑ s ∈ range (B.nb * L.eb), ∑ t ∈ range (B.nz * L.ez),
        dls L B q u i s t * (((2 : ℤ) ^ (L.w * L.sz B)) ^ s * (2 ^ L.w) ^ t) := by
  have hl : (q.pack L B).length ≤ q.da + 1 := by
    unfold T.pack; rw [forceLN, forceLN, List.length_map]; exact h.la
  rw [idot_tab _ _ _ _ _ _ hl]
  simp only [dls]
  rw [pull (range (B.nb * L.eb)) (range (B.nz * L.ez)) (range (q.da + 1)) (oms L B q)]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ q.da := by simp at hk; omega
  rw [h.pack_getD, zero_add, mono_eq _ _ _ _ _ hk, pow_mul 2 L.wa i, digit _ _ _ _ i (by omega)]
  intro j hj
  exact ((bc_le _ _ _ _ _ hk (by omega)).trans (mono_top _ _ _ _ _ _ hk hu)).trans_lt h.wa

theorem T.OK.dls_lt {L : Lay} {B : Box} {q : T} (h : q.OK L B) (u : ℕ) (hu : u < B.u + B.na)
    (i : ℕ) (hi : i ≤ q.da) (s t : ℕ) (hs : s < B.nb * L.eb) (ht : t < B.nz * L.ez) :
    |dls L B q u i s t| < 2 ^ (L.w - 1) := by
  refine lt_of_le_of_lt ?_ (by exact_mod_cast h.w :
    ((sz3 q.p * (top B.Da B.u B.na q.da * (top B.Db B.v B.nb q.db * top B.Dz B.t B.nz q.dz)) : ℕ) : ℤ)
      < 2 ^ (L.w - 1))
  rw [← h.sz]
  push_cast
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have hk : k ≤ q.da := by simp at hk; omega
  have h1 : (bc B.Da u q.da k i : ℤ) ≤ top B.Da B.u B.na q.da := by
    exact_mod_cast (bc_le _ _ _ _ _ hk hi).trans (mono_top _ _ _ _ _ _ hk hu)
  have h2 : |oms L B q k s t| ≤ (∑ m ∈ range (q.db + 1), ∑ n ∈ range (q.dz + 1),
      |cf q.p k m n|) * ((top B.Db B.v B.nb q.db : ℤ) * top B.Dz B.t B.nz q.dz) := by
    unfold oms
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    have h3 : (bs B.Db B.v q.db m L.eb s : ℤ) ≤ top B.Db B.v B.nb q.db := by
      exact_mod_cast bs_top _ _ _ _ _ _ _ (by simp at hm; omega) hs
    have h4 : (bs B.Dz B.t q.dz n L.ez t : ℤ) ≤ top B.Dz B.t B.nz q.dz := by
      exact_mod_cast bs_top _ _ _ _ _ _ _ (by simp at hn; omega) ht
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, mul_assoc]
    gcongr
  rw [abs_mul, Nat.abs_cast]
  calc _ ≤ _ := mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = _ := by ring

theorem ones_eq (L : Lay) (B : Box) (hw : 0 < L.w) :
    L.ones B = ∑ r ∈ range (B.nb * L.eb * (B.nz * L.ez)), (2 ^ L.w) ^ r := by
  rw [Nat.geomSum_eq (by calc 2 = 2 ^ 1 := rfl
                          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hw)]
  unfold Lay.ones Lay.sz
  rw [show Nat.div = HDiv.hDiv from rfl, ← pow_mul]
  congr 4
  ring

theorem T.OK.flag {L : Lay} {B : Box} {q : T} (h : q.OK L B) (hw : 0 < L.w) (u : ℕ)
    (hu : u < B.u + B.na) (i : ℕ) (hi : i ≤ q.da) (s t : ℕ) (hs : s < B.nb * L.eb)
    (ht : t < B.nz * L.ez)
    (hb : (Int.toNat (Int.add (idot (tab (fun k => mono B.Da u q.da k (2 ^ L.wa)) (q.da + 1) 0)
      L.wa i (q.pack L B)) (.ofNat ((2 ^ (L.w - 1) - q.e) * L.ones B)))).testBit
        (L.w * (s * (B.nz * L.ez) + t) + (L.w - 1)) = true) :
    (q.e : ℤ) ≤ dls L B q u i s t := by
  set N := B.nz * L.ez
  set M := B.nb * L.eb
  have hN : 0 < N := by omega
  have hH : 2 ^ L.w = 2 ^ (L.w - 1) + 2 ^ (L.w - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  have hp : 0 < 2 ^ (L.w - 1) := by positivity
  have he := h.e
  set c : ℕ → ℕ := fun r => (dls L B q u i (r / N) (r % N) + ((2 ^ (L.w - 1) - q.e : ℕ) : ℤ)).toNat
  have hc0 : ∀ r < M * N, 0 ≤ dls L B q u i (r / N) (r % N) + ((2 ^ (L.w - 1) - q.e : ℕ) : ℤ) ∧
      dls L B q u i (r / N) (r % N) < 2 ^ (L.w - 1) := by
    intro r hr
    have := abs_lt.1 (h.dls_lt u hu i hi (r / N) (r % N)
      (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hr)) (Nat.mod_lt _ hN))
    refine ⟨?_, this.2⟩
    push_cast [Nat.cast_sub (by omega : q.e ≤ 2 ^ (L.w - 1))]
    have : (q.e : ℤ) ≤ 1 := by exact_mod_cast he
    omega
  have hc : ∀ r < M * N, c r < 2 ^ L.w := by
    intro r hr
    have := hc0 r hr
    have h2 : ((2 ^ (L.w - 1) - q.e : ℕ) : ℤ) ≤ 2 ^ (L.w - 1) := by
      exact_mod_cast Nat.sub_le _ _
    have h3 : ((c r : ℕ) : ℤ) < ((2 ^ L.w : ℕ) : ℤ) := by
      rw [hH]
      simp only [c]
      rw [Int.toNat_of_nonneg this.1]
      push_cast
      omega
    exact_mod_cast h3
  have e : Int.toNat (Int.add (idot (tab (fun k => mono B.Da u q.da k (2 ^ L.wa)) (q.da + 1) 0)
      L.wa i (q.pack L B)) (.ofNat ((2 ^ (L.w - 1) - q.e) * L.ones B))) =
      ∑ r ∈ range (M * N), c r * (2 ^ L.w) ^ r := by
    rw [h.idot_eq u hu i hi, ones_eq L B hw]
    have : ∑ s ∈ range (B.nb * L.eb), ∑ t ∈ range (B.nz * L.ez),
        dls L B q u i s t * (((2 : ℤ) ^ (L.w * L.sz B)) ^ s * (2 ^ L.w) ^ t) =
        ∑ r ∈ range (M * N), dls L B q u i (r / N) (r % N) * (2 ^ L.w) ^ r := by
      rw [sum_range_mul (fun r => dls L B q u i (r / N) (r % N) * (2 ^ L.w) ^ r) M N]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t ht => ?_
      have ht : t < N := by simpa using ht
      rw [Nat.mul_comm s, Nat.mul_add_div hN, Nat.mul_add_mod, Nat.div_eq_of_lt ht,
        Nat.mod_eq_of_lt ht, add_zero, pow_add, pow_mul 2 L.w, ← pow_mul (2 ^ L.w)]
      rfl
    rw [this]
    have e2 : (Int.add (∑ r ∈ range (M * N), dls L B q u i (r / N) (r % N) * (2 ^ L.w) ^ r)
        (.ofNat ((2 ^ (L.w - 1) - q.e) * ∑ r ∈ range (M * N), (2 ^ L.w) ^ r))) =
        ((∑ r ∈ range (M * N), c r * (2 ^ L.w) ^ r : ℕ) : ℤ) := by
      show _ + ((_ : ℕ) : ℤ) = _
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r hr => ?_
      have := hc0 r (by simpa using hr)
      simp only [c]
      rw [Int.toNat_of_nonneg this.1]
      ring
    rw [e2, Int.toNat_natCast]
  have hr : s * N + t < M * N := by
    calc s * N + t < s * N + N := by omega
      _ = (s + 1) * N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  rw [e, testBit_digit _ hw _ _ hc _ hr, decide_eq_true_eq] at hb
  have h1 := (hc0 _ hr).1
  have h2 : ((2 ^ (L.w - 1) : ℕ) : ℤ) ≤ (c (s * N + t) : ℤ) := by exact_mod_cast hb
  simp only [c] at h2
  rw [Int.toNat_of_nonneg h1, Nat.mul_comm s, Nat.mul_add_div hN, Nat.mul_add_mod,
    Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, add_zero,
    Nat.cast_sub (by omega : q.e ≤ 2 ^ (L.w - 1))] at h2
  linarith

end ReducedBody.Pack
