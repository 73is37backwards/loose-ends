module

public import problems.dense_cyclic_sums.lean.TemplateBudget
public import problems.dense_cyclic_sums.lean.MarkedThreshold
public import problems.dense_cyclic_sums.lean.CoreLocalRoomBudget
public import problems.dense_cyclic_sums.lean.CoreLocalForms
public import problems.dense_cyclic_sums.lean.LocalFormCount
public import problems.dense_cyclic_sums.lean.UniformTemplateInputs

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

/-- A fixed bound above every signed local form's entire helper and old-pair
vertex count (15 per class, plus at most six old-pair vertices). -/
def nearfullLocalSize : ℕ := 128

/-- Choose all fixed real and integer constants in their noncircular order.
The large partner parameter precedes the small marking density. -/
structure NearfullConstants (ε α : ℝ) (ellMin : ℕ) where
  κ : ℝ
  κ_pos : 0<κ
  κ_eps : κ≤ε/100000
  κ_alpha : κ≤α/2
  ell : ℕ
  ell_ge : ellMin≤ell
  ell_pos : 0<ell
  ell_bad : 3≤κ^2*(ell:ℝ)
  ell_good : 3*(nearfullLocalSize:ℝ)<ε*(ell:ℝ)/4
  β : ℝ
  β_pos : 0<β
  β_small : β≤1/100
  β_mark : 6*(ell:ℝ)*β≤1/2
  β_extend : 168*(ell:ℝ)*β<ε
  β_template : 2*β*templateCoeff ell nearfullLocalSize≤κ
  β_family : 8*(nearfullLocalSize:ℝ)*(1+((ell:ℝ)+1)*(2*(nearfullLocalSize:ℝ)))*β≤κ
  ξ : ℝ
  ξ_pos : 0<ξ
  ξ_le : ξ≤β
  ξ_budget : 14*(nearfullLocalSize:ℝ)*ξ<β^(2*nearfullLocalSize+1)/2

theorem choose_nearfull_constants (ε α : ℝ) (hε : 0<ε) (hα : 0<α) (ellMin : ℕ) :
    Nonempty (NearfullConstants ε α ellMin) := by
  let κ := min (ε/100000) (α/2)
  have hκ : 0<κ := lt_min (by positivity) (by positivity)
  obtain ⟨ell,hell⟩ := exists_nat_gt (max (ellMin:ℝ)
    (max (3/κ^2) (12*(nearfullLocalSize:ℝ)/ε)))
  have h₁ : (ellMin:ℝ)<ell := (le_max_left _ _).trans_lt hell
  have h₂ : 3/κ^2 < (ell:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hell
  have h₃ : 12*(nearfullLocalSize:ℝ)/ε<(ell:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hell
  have he : ellMin≤ell := by exact_mod_cast h₁.le
  have hep : 0<ell := by exact_mod_cast (lt_of_le_of_lt (Nat.cast_nonneg ellMin) h₁)
  have heb : 3≤κ^2*(ell:ℝ) := by linarith [(div_lt_iff₀ (sq_pos_of_pos hκ)).mp h₂]
  have heg : 3*(nearfullLocalSize:ℝ)<ε*(ell:ℝ)/4 := by linarith [(div_lt_iff₀ hε).mp h₃]
  obtain ⟨β₀,hβ₀,hsmall,hmark,hext,hbudget⟩ := template_choose_beta ε κ hε hκ ell nearfullLocalSize
  let K : ℝ := 8*(nearfullLocalSize:ℝ)*(1+((ell:ℝ)+1)*(2*(nearfullLocalSize:ℝ)))
  have hK : 0<K := by dsimp [K,nearfullLocalSize]; positivity
  let β := min β₀ (κ/(K+1))
  have hβ : 0<β := lt_min hβ₀ (by positivity)
  have hβle : β≤β₀ := min_le_left _ _
  have hβk : β≤κ/(K+1) := min_le_right _ _
  have hβK : K*β≤κ := by
    have hh := (le_div_iff₀ (by positivity : 0<K+1)).mp hβk
    linarith
  obtain ⟨ξ,hξ,hξle,hξb⟩ := template_choose_xi β hβ nearfullLocalSize
  refine ⟨⟨κ,hκ,min_le_left _ _,min_le_right _ _,ell,he,hep,heb,heg,β,hβ,
    hβle.trans hsmall,?_,?_,?_,hβK,ξ,hξ,hξle,hξb⟩⟩
  · exact (mul_le_mul_of_nonneg_left hβle (by positivity)).trans hmark
  · exact (mul_le_mul_of_nonneg_left hβle (by positivity)).trans_lt hext
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβle (by norm_num))
      (templateCoeff_nonneg ell nearfullLocalSize)).trans hbudget

/-- Integer parameters obtained after n is sufficiently large, and every
numeric room needed by the local, enlargement, marking and template steps. -/
structure NearfullSizes {ε α : ℝ} {ellMin : ℕ} (T : NearfullConstants ε α ellMin) (n mMin : ℕ) where
  n_pos : 0<n
  εn : 100≤ε*(n:ℝ)
  D : ℕ
  D_le : (D:ℝ)≤T.κ*(n:ℝ)
  D_next : T.κ*(n:ℝ)<(D:ℝ)+1
  L : ℕ
  L_room : (L:ℝ)+12≤ε*(n:ℝ)/100
  L_bans : 2*T.κ*(n:ℝ)+2*(nearfullLocalSize:ℝ)≤L
  q : ℕ
  q_upper : (q:ℝ)*nearfullLocalSize≤T.κ*(n:ℝ)
  q_lower : T.κ*(n:ℝ)/(2*(nearfullLocalSize:ℝ))≤q
  m : ℕ
  m_min : mMin≤m
  m_lo : T.β*(n:ℝ)≤m
  m_hi : (m:ℝ)≤2*T.β*(n:ℝ)
  m_enlarge : m+(T.ell+1)*(2*nearfullLocalSize*m)<q
  m_extend : (84*T.ell*m:ℕ)<ε*(n:ℝ)
  m_template : ((42*T.ell*m+70*nearfullLocalSize*T.ell*m*256^2:ℕ):ℝ)≤T.κ*(n:ℝ)
  mark_budget : 3*(T.ell:ℝ)*T.β+128*(n:ℝ)^10*Real.exp (-(T.β^(2*nearfullLocalSize+1)*(n:ℝ))/8)<1

set_option maxHeartbeats 800000 in
theorem choose_nearfull_sizes {ε α : ℝ} {ellMin : ℕ} (hε : 0<ε)
    (T : NearfullConstants ε α ellMin) (mMin : ℕ) : ∃ nMin : ℕ, ∀ n≥nMin,
    Nonempty (NearfullSizes T n mMin) := by
  let S : ℝ := nearfullLocalSize
  have hS : 0<S := by dsimp [S,nearfullLocalSize]; norm_num
  obtain ⟨nmark,hnmark⟩ := marking_budget_threshold T.β T.β_pos nearfullLocalSize 10 128
  -- All terms are fixed before n is quantified.
  obtain ⟨n0,hn0⟩ := exists_nat_gt (max (1000000*S/ε)
    (max (4*S/T.κ) (max (((mMin:ℝ)+1)/T.β) (1/T.β))))
  refine ⟨max n0 nmark,?_⟩
  intro n hn
  have hnR : (n0:ℝ)≤n := by exact_mod_cast (le_max_left n0 nmark).trans hn
  have hN1 : 1000000*S/ε<(n:ℝ) := ((le_max_left _ _).trans_lt hn0).trans_le hnR
  have hN2 : 4*S/T.κ<(n:ℝ) := (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn0).trans_le hnR
  have hN3 : ((mMin:ℝ)+1)/T.β<(n:ℝ) := ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans_lt hn0).trans_le hnR
  have hnpos : 0<(n:ℝ) := (div_pos (by positivity) hε).trans hN1
  have hnpos' : 0<n := by exact_mod_cast hnpos
  have hεn : 1000000*S<ε*(n:ℝ) := by linarith [(div_lt_iff₀ hε).mp hN1]
  have hκn : 4*S<T.κ*(n:ℝ) := by linarith [(div_lt_iff₀ T.κ_pos).mp hN2]
  have hβn : (mMin:ℝ)+1<T.β*(n:ℝ) := by linarith [(div_lt_iff₀ T.β_pos).mp hN3]
  let D := ⌊T.κ*(n:ℝ)⌋₊
  have hDle : (D:ℝ)≤T.κ*(n:ℝ) := Nat.floor_le (mul_nonneg T.κ_pos.le hnpos.le)
  have hDnext : T.κ*(n:ℝ)<(D:ℝ)+1 := Nat.lt_floor_add_one _
  let L := ⌊ε*(n:ℝ)/1000⌋₊
  have hLle : (L:ℝ)≤ε*(n:ℝ)/1000 := Nat.floor_le (by positivity)
  have hLnext : ε*(n:ℝ)/1000<(L:ℝ)+1 := Nat.lt_floor_add_one _
  have hLroom : (L:ℝ)+12≤ε*(n:ℝ)/100 := by dsimp [S,nearfullLocalSize] at hεn; linarith
  have hLban : 2*T.κ*(n:ℝ)+2*S≤L := by
    have h := mul_le_mul_of_nonneg_right T.κ_eps hnpos.le
    dsimp [S,nearfullLocalSize] at hεn ⊢
    linarith
  let q := ⌊T.κ*(n:ℝ)/S⌋₊
  have hqle : (q:ℝ)≤T.κ*(n:ℝ)/S := Nat.floor_le (div_nonneg (mul_nonneg T.κ_pos.le hnpos.le) hS.le)
  have hqnext : T.κ*(n:ℝ)/S<(q:ℝ)+1 := Nat.lt_floor_add_one _
  have hqhi : (q:ℝ)*S≤T.κ*(n:ℝ) := (le_div_iff₀ hS).mp hqle
  have hqlo : T.κ*(n:ℝ)/(2*S)≤q := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_lt_iff₀ hS).mp hqnext
    nlinarith
  obtain ⟨m,hmlo,hmhi⟩ := template_choose_m T.β n (by linarith)
  have hmmin : mMin≤m := by exact_mod_cast (show (mMin:ℝ)≤m by linarith)
  have hmenlarge : m+(T.ell+1)*(2*nearfullLocalSize*m)<q := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    change (m:ℝ)+((T.ell:ℝ)+1)*(2*S*m)<(q:ℝ)
    have hb := mul_le_mul_of_nonneg_right T.β_family hnpos.le
    have hupper := mul_le_mul_of_nonneg_left hmhi (show 0≤1+((T.ell:ℝ)+1)*(2*S) by positivity)
    have hq' := (div_le_iff₀ (by positivity : 0<2*S)).mp hqlo
    have hmq : (1+((T.ell:ℝ)+1)*(2*S))*(m:ℝ)*S≤T.κ*n/4 := by
      nlinarith [mul_le_mul_of_nonneg_right hupper hS.le]
    have hstrict : T.κ*(n:ℝ)/4<T.κ*(n:ℝ)/2 := by linarith [mul_pos T.κ_pos hnpos]
    nlinarith
  obtain ⟨hmext,hmbudget⟩ := template_budget_of_m T.β_pos hmhi T.β_extend T.β_template hnpos'
  have hmark : 3*(T.ell:ℝ)*T.β+128*(n:ℝ)^10*Real.exp (-(T.β^(2*nearfullLocalSize+1)*(n:ℝ))/8)<1 :=
    by
      have hf : ((128*n^10:ℕ):ℝ)≤128*(n:ℝ)^10 := by push_cast; rfl
      have ha : 3*(T.ell:ℝ)*T.β≤1/2 := by have hh:=T.β_mark; linarith
      simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
        hnmark n ((le_max_right _ _).trans hn) (128*n^10) hf _ ha
  refine ⟨⟨hnpos',?_,D,hDle,hDnext,L,hLroom,hLban,q,hqhi,hqlo,m,hmmin,hmlo,hmhi,
    hmenlarge,hmext,hmbudget,hmark⟩⟩
  dsimp [S,nearfullLocalSize] at hεn
  linarith

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

omit [DecidableEq G] [AddCommGroup G] in
lemma NearfullSizes.core_all_room {ε α : ℝ} {ellMin mMin : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T (Fintype.card G) mMin)
    (hε : 0<ε) (hεsmall : ε≤1/100) {X Y Z : Finset G}
    (h : NearfullCoreCards ε X Y Z) : CoreAllLocalRoom X Y Z U.D U.L := by
  have hD : (U.D:ℝ)≤ε*(Fintype.card G:ℝ)/100 := by
    have hh := mul_le_mul_of_nonneg_right T.κ_eps (Nat.cast_nonneg (Fintype.card G))
    linarith [U.D_le]
  exact ⟨nearfull_core_local_room hε hεsmall U.εn h hD U.L_room,
    nearfull_core_local_room hε hεsmall U.εn (nearfullCoreCards_rotate h) hD U.L_room,
    nearfull_core_local_room hε hεsmall U.εn (nearfullCoreCards_rotate (nearfullCoreCards_rotate h)) hD U.L_room⟩

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
lemma NearfullSizes.threshold_floor {ε α : ℝ} {ellMin mMin n : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T n mMin) :
    U.D=⌊T.κ*(n:ℝ)⌋₊ := by
  apply le_antisymm
  · exact (Nat.le_floor_iff (mul_nonneg T.κ_pos.le (Nat.cast_nonneg n))).mpr U.D_le
  · have hh := Nat.floor_le (mul_nonneg T.κ_pos.le (Nat.cast_nonneg n))
    have hlt : ((⌊T.κ*(n:ℝ)⌋₊ : ℕ):ℝ)<(U.D:ℝ)+1 := hh.trans_lt U.D_next
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
/-- The selected candidate family and a fixed prescribed set fit in the
local ban budget, including the exceptional high-degree vertices. -/
lemma NearfullSizes.family_ban {ε α : ℝ} {ellMin mMin n : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T n mMin)
    (b k : ℕ) (hb : (b:ℝ)≤T.κ*n) (hk : k≤U.q) :
    b+k*nearfullLocalSize+2*nearfullLocalSize≤U.L := by
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  have h : (k:ℝ)*nearfullLocalSize≤T.κ*n :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Nat.cast_nonneg _)).trans U.q_upper
  linarith [U.L_bans]

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
/-- Every intermediate template absorber remains in the same local room, even
when all previously occupied vertices are forbidden. -/
lemma NearfullSizes.template_ban {ε α : ℝ} {ellMin mMin n : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T n mMin)
    (b : ℕ) (hb : (b:ℝ)≤T.κ*n) :
    b+42*T.ell*U.m+70*nearfullLocalSize*T.ell*U.m*256^2+2*nearfullLocalSize≤U.L := by
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  have hh := U.m_template
  push_cast at hh
  linarith [U.L_bans]

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
/-- The independent unmarked local family for a template edge is much larger
than the marked family: it can lose every vertex in an arbitrary previous
physical ban of size at most D, plus all local pieces of a size-two triple. -/
lemma NearfullSizes.raw_prebuild_room {ε α : ℝ} {ellMin mMin n : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T n mMin)
    (hlarge : 1000000*(nearfullLocalSize:ℝ)≤ε*(n:ℝ)) :
    18*((U.D+2000:ℕ):ℝ)+16≤ε*(n:ℝ)/100 := by
  have hD := U.D_le
  have he := mul_le_mul_of_nonneg_right T.κ_eps (Nat.cast_nonneg n)
  norm_num [nearfullLocalSize] at hlarge
  push_cast
  linarith

omit [Fintype G] [DecidableEq G] [AddCommGroup G] in
lemma NearfullSizes.raw_prebuild_count {ε α : ℝ} {ellMin mMin n : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T n mMin) {b : ℕ}
    (hb : b≤U.D) : 6+10*nearfullLocalSize+b<U.D+2000 := by
  norm_num [nearfullLocalSize]
  omega

end DenseCyclicSums
