module
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
/-! Finite pinning over a binary observation tree. A branch of probability zero may
have arbitrary conditional moments; none of the identities divide by its mass. -/
namespace Lew.Pinning
open Finset
noncomputable section

def v (x : ℝ) : ℝ := x * (1-x)
def mix (p a b : ℝ) : ℝ := p * a + (1-p)*b
def kernel (p q z : ℝ) : ℝ := (z-p*q)^2 / v q

/-- Law of total variance for one binary test; valid also at probability 0 or 1. -/
theorem binary_drop (p a b : ℝ) :
    v (mix p a b) - mix p (v a) (v b) =
      kernel (mix p a b) p (p*a) := by
  by_cases h : p = 0
  · simp [h,v,mix,kernel]
  by_cases h' : 1-p = 0
  · have hp : p = 1 := by linarith
    simp [hp,v,mix,kernel]
  simp only [kernel, v, mix]
  field_simp [h,h']
  ring

/-- The state consists of the information acquired so far. `tower` and `joint`
are the two finite-disintegration identities, not independence hypotheses. -/
structure Law (σ ι : Type*) where
  p : σ → ι → ℝ
  q : σ → ι → ι → ℝ
  child : σ → ι → Bool → σ
  p0 : ∀ s j, 0 ≤ p s j
  p1 : ∀ s j, p s j ≤ 1
  tower : ∀ s j i, p s i = mix (p s j) (p (child s j true) i) (p (child s j false) i)
  joint : ∀ s j i, q s i j = p s j * p (child s j true) i

variable {σ ι : Type*} [DecidableEq ι] (L : Law σ ι)

def V (s : σ) (u : Finset ι) := ∑ i ∈ u, v (L.p s i)
def D (s : σ) (u : Finset ι) :=
  ∑ j ∈ u, ∑ i ∈ u.erase j, kernel (L.p s i) (L.p s j) (L.q s i j)
def choice (F : σ → Finset ι → ℝ) (s : σ) (u : Finset ι) (j : ι) :=
  mix (L.p s j) (F (L.child s j true) (u.erase j)) (F (L.child s j false) (u.erase j))
def next (F : σ → Finset ι → ℝ) (s : σ) (u : Finset ι) :=
  (∑ j ∈ u, choice L F s u j) / u.card
def iter (r : ℕ) (F : σ → Finset ι → ℝ) : σ → Finset ι → ℝ :=
  match r with
  | 0 => F
  | r+1 => next L (iter r F)

omit [DecidableEq ι] in
theorem v_nonneg (s : σ) (u : Finset ι) : 0 ≤ V L s u :=
  sum_nonneg fun i _ => mul_nonneg (L.p0 s i) (sub_nonneg.mpr (L.p1 s i))

omit [DecidableEq ι] in
theorem V_le_electrons (s : σ) (u : Finset ι) :
    V L s u ≤ ∑ i ∈ u, (1-L.p s i) := by
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_left (sub_nonneg.mpr (L.p1 s i)) (L.p1 s i)

theorem d_nonneg (s : σ) (u : Finset ι) : 0 ≤ D L s u :=
  sum_nonneg fun j _ => sum_nonneg fun _i _ =>
    div_nonneg (sq_nonneg _) (mul_nonneg (L.p0 s j) (sub_nonneg.mpr (L.p1 s j)))

theorem fixed_drop (s : σ) (u : Finset ι) (j : ι) (hj : j ∈ u) :
    V L s u - choice L (V L) s u j =
      v (L.p s j) + ∑ i ∈ u.erase j, kernel (L.p s i) (L.p s j) (L.q s i j) := by
  have H (i : ι) : v (L.p s i) - mix (L.p s j) (v (L.p (L.child s j true) i))
      (v (L.p (L.child s j false) i)) = kernel (L.p s i) (L.p s j) (L.q s i j) := by
    conv_lhs => lhs; rw [L.tower s j i]
    conv_rhs => arg 1; rw [L.tower s j i]
    rw [L.joint s j i]
    apply binary_drop
  unfold V choice
  rw [← sum_erase_add _ (fun i => v (L.p s i)) hj, ← sum_congr rfl (fun i _ => H i)]
  simp only [mix, sum_sub_distrib, sum_add_distrib, mul_sum]
  ring

/-- Exact one-step identity, without any convention about conditioning on a null fiber. -/
theorem one_step (s : σ) (u : Finset ι) (hu : u.Nonempty) :
    (u.card:ℝ) * (V L s u - next L (V L) s u) = V L s u + D L s u := by
  have hcard : (u.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hu)
  have H := sum_congr (s₁:=u) (s₂:=u) rfl (fun j hj => fixed_drop L s u j hj)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at H
  unfold next
  unfold V D at *
  field_simp [hcard] at *; linarith

theorem choice_mono {F G : σ → Finset ι → ℝ} (s : σ) (u : Finset ι) (j : ι)
    (h : ∀ b, F (L.child s j b) (u.erase j) ≤ G (L.child s j b) (u.erase j)) :
    choice L F s u j ≤ choice L G s u j :=
  add_le_add (mul_le_mul_of_nonneg_left (h true) (L.p0 s j))
    (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr (L.p1 s j)))

theorem next_mono {F G : σ → Finset ι → ℝ} (s : σ) (u : Finset ι)
    (h : ∀ j ∈ u, ∀ b, F (L.child s j b) (u.erase j) ≤ G (L.child s j b) (u.erase j)) :
    next L F s u ≤ next L G s u :=
  div_le_div_of_nonneg_right (sum_le_sum fun j hj => choice_mono L s u j (h j hj)) (by positivity)

theorem next_smul (t : ℝ) (F : σ → Finset ι → ℝ) (s : σ) (u : Finset ι) :
    next L (fun x z => t * F x z) s u = t * next L F s u := by
  unfold next choice mix
  simp_rw [show ∀(a b c d : ℝ), a*(t*b)+c*(t*d)=t*(a*b+c*d) by intros; ring]
  rw [← mul_sum]; ring

theorem next_sum {α : Type*} (T : Finset α) (F : α → σ → Finset ι → ℝ) (s : σ) (u : Finset ι) :
    next L (fun x z => ∑ i ∈ T, F i x z) s u = ∑ i ∈ T, next L (F i) s u := by
  unfold next choice mix
  simp_rw [mul_sum, ← sum_add_distrib]
  rw [sum_comm, sum_div]

/-- At every finite depth t, the expected accumulated excess is at most N times
the *initial* variance; the proof constructs expectations on the actual binary,
without-replacement branching process, rather than assuming a telescoping inequality. -/
theorem sum_iter_D_le (N t : ℕ) (s : σ) (u : Finset ι) (ht : t ≤ u.card) (hu : u.card ≤ N) :
    (∑ r ∈ range t, iter L r (D L) s u) ≤ N * V L s u := by
  induction t generalizing s u with
  | zero => simp [mul_nonneg (Nat.cast_nonneg N) (v_nonneg L s u)]
  | succ t ih =>
    have hn : u.Nonempty := card_pos.mp (by omega)
    have hcard : (0:ℝ) < u.card := by exact_mod_cast card_pos.mpr hn
    have H := one_step L s u hn
    have hdec : 0 ≤ V L s u - next L (V L) s u := by
      exact nonneg_of_mul_nonneg_right (H ▸ add_nonneg (v_nonneg L s u) (d_nonneg L s u)) hcard
    have H' : D L s u + N * next L (V L) s u ≤ N * V L s u := by
      have hN : (u.card:ℝ) ≤ N := by exact_mod_cast hu
      have hmul := mul_le_mul_of_nonneg_right hN hdec
      nlinarith [v_nonneg L s u]
    rw [sum_range_succ']
    change (∑ r ∈ range t, next L (iter L r (D L)) s u) + D L s u ≤ _
    rw [← next_sum]
    have hchild : next L (fun x z => ∑ r ∈ range t, iter L r (D L) x z) s u
        ≤ next L (fun x z => (N:ℝ)* V L x z) s u := by
      apply next_mono
      intro j hj b
      apply ih <;> rw [card_erase_of_mem hj] <;> omega
    rw [next_smul] at hchild
    linarith

theorem uniform_depth_D (n : ℕ) (hn : 2 ≤ n) (s : σ) (u : Finset ι) (hc : u.card = n)
    (k : ℝ) (hk : V L s u ≤ k) :
    (∑ r ∈ range (n/2+1), iter L r (D L) s u) / (n/2+1:ℕ) ≤ 2*k := by
  have h := sum_iter_D_le L n (n/2+1) s u (by rw [hc]; omega) (by omega)
  have hv := v_nonneg L s u
  have hk0 : 0 ≤ k := hv.trans hk
  have hh : n ≤ 2*(n/2+1) := by omega
  have hc' : (n:ℝ) ≤ 2*((n/2+1:ℕ):ℝ) := by exact_mod_cast hh
  have hpos : (0:ℝ) < (n/2+1:ℕ) := by positivity
  apply (div_le_iff₀ hpos).mpr
  calc _ ≤ (n:ℝ) * V L s u := h
       _ ≤ (n:ℝ) * k := mul_le_mul_of_nonneg_left hk (by positivity)
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hc' hk0]


/-- Signed edge energy retained only while both endpoints are unmeasured. -/
def masked (a b : ι) (E : σ → ℝ) (s : σ) (u : Finset ι) : ℝ :=
  if a ∈ u ∧ b ∈ u then E s else 0

def factor (n : ℕ) : ℝ := ((n-2:ℕ):ℝ)/n
def survival (n : ℕ) (r : ℕ) : ℝ :=
  match r with
  | 0 => 1
  | r+1 => factor n * survival (n-1) r

theorem next_masked (s : σ) (u : Finset ι) (a b : ι) (hab : a ≠ b) (E : σ → ℝ)
    (hE : ∀ s j, j ≠ a → j ≠ b →
      mix (L.p s j) (E (L.child s j true)) (E (L.child s j false)) = E s) :
    next L (masked a b E) s u = factor u.card * masked a b E s u := by
  by_cases hu : a ∈ u ∧ b ∈ u
  · have H (j : ι) (hj : j ∈ u) :
        choice L (masked a b E) s u j = if j ∈ (u.erase a).erase b then E s else 0 := by
      by_cases hja : j = a
      · subst j; simp [choice, masked, mix]
      by_cases hjb : j = b
      · subst j; simp [choice, masked, mix]
      simp only [choice, masked, mem_erase, hu.1, hu.2, hj, hja, hjb, Ne.symm hja, Ne.symm hjb,
        ne_eq, not_false_eq_true, and_self, ite_true]
      exact hE s j hja hjb
    have hu' : u.filter (fun j => j ∈ (u.erase a).erase b) = (u.erase a).erase b := by
      ext j; simp only [mem_filter, mem_erase]; tauto
    unfold next
    rw [sum_congr rfl H, ← sum_filter, hu', sum_const, nsmul_eq_mul, masked, ite_eq_left hu]
    rw [card_erase_of_mem (by simpa [mem_erase, hab.symm] using hu.2), card_erase_of_mem hu.1]
    simp only [factor, Nat.sub_sub]; norm_num; ring
  · have H (j : ι) (hj : j ∈ u) : choice L (masked a b E) s u j = 0 := by
      have hh : ¬ (a ∈ u.erase j ∧ b ∈ u.erase j) :=
        fun h => hu ⟨mem_of_mem_erase h.1, mem_of_mem_erase h.2⟩
      simp only [choice, masked, hh, ite_false, mix, mul_zero, add_zero]
    simp [next, masked, hu, sum_eq_zero H]

/-- Survival is uniform *before summing* energies, not just for nonnegative energies. -/
theorem iter_masked (r : ℕ) (s : σ) (u : Finset ι) (a b : ι) (hab : a ≠ b) (E : σ → ℝ)
    (hE : ∀ s j, j ≠ a → j ≠ b →
      mix (L.p s j) (E (L.child s j true)) (E (L.child s j false)) = E s) :
    iter L r (masked a b E) s u = survival u.card r * masked a b E s u := by
  induction r generalizing s u with
  | zero => simp [iter, survival]
  | succ r ih =>
    change next L (iter L r (masked a b E)) s u = _
    have H : next L (iter L r (masked a b E)) s u =
        next L (fun x z => survival (u.card-1) r * masked a b E x z) s u := by
      unfold next; congr 1; apply sum_congr rfl; intro j hj
      simp only [choice, ih, card_erase_of_mem hj]
    rw [H, next_smul, next_masked L s u a b hab E hE]
    simp only [survival]; ring

theorem iter_sum {α : Type*} (r : ℕ) (T : Finset α) (F : α → σ → Finset ι → ℝ) (s : σ) (u : Finset ι) :
    iter L r (fun x z => ∑ i ∈ T, F i x z) s u = ∑ i ∈ T, iter L r (F i) s u := by
  induction r generalizing s u with
  | zero => rfl
  | succ r ih =>
    change next L (iter L r (fun x z => ∑ i ∈ T, F i x z)) s u = _
    have H : iter L r (fun x z => ∑ i ∈ T, F i x z) =
        (fun x z => ∑ i ∈ T, iter L r (F i) x z) := funext fun x => funext (ih x)
    rw [H, next_sum]; rfl

theorem expected_retained_energy {α : Type*} (r : ℕ) (T : Finset α) (a b : α → ι)
    (E : α → σ → ℝ) (s : σ) (u : Finset ι)
    (hab : ∀ i ∈ T, a i ≠ b i)
    (hE : ∀ i ∈ T, ∀ s j, j ≠ a i → j ≠ b i →
      mix (L.p s j) (E i (L.child s j true)) (E i (L.child s j false)) = E i s) :
    iter L r (fun x z => ∑ i ∈ T, masked (a i) (b i) (E i) x z) s u =
      survival u.card r * (∑ i ∈ T, masked (a i) (b i) (E i) s u) := by
  rw [iter_sum, mul_sum]; apply sum_congr rfl; intro i hi
  exact iter_masked L r s u _ _ (hab i hi) _ (hE i hi)

theorem survival_nonneg (n r : ℕ) : 0 ≤ survival n r := by
  induction r generalizing n with
  | zero => simp [survival]
  | succ r ih => exact mul_nonneg (by unfold factor; positivity) (ih _)

/-- Pair union bound in every round, proved from the without-replacement recursion. -/
theorem survival_lower (n r : ℕ) (hn : 2 ≤ n) :
    1 - 2*(r:ℝ)/n ≤ survival n r := by
  induction r generalizing n with
  | zero => simp [survival]
  | succ r ih =>
    by_cases h2 : n = 2
    · subst n; simp only [survival,factor]; norm_num
    have h3 : 3 ≤ n := by omega
    have hn' : 2 ≤ n-1 := by omega
    have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hpos' : (0:ℝ) < (n:ℝ)-1 := by
      have hh : (1:ℝ) < n := by exact_mod_cast (by omega : 1<n)
      linarith
    have H := mul_le_mul_of_nonneg_left (ih (n-1) hn')
      (show 0 ≤ factor n by unfold factor; positivity)
    have h1 : 1 ≤ n := by omega
    rw [factor, Nat.cast_sub hn, Nat.cast_sub h1] at H
    rw [survival, factor, Nat.cast_sub hn]
    apply le_trans _ H
    push_cast
    field_simp [ne_of_gt hpos, ne_of_gt hpos']
    nlinarith [Nat.cast_nonneg (α:=ℝ) r]

/-- Uniform stopping time up to floor(n/2) retains at least half the signed total
in the exact multiplicative sense. For negative total one uses equality, not any
inequality obtained by multiplying without a sign check. -/
theorem uniform_survival (n : ℕ) (hn : 2 ≤ n) :
    (1:ℝ)/2 ≤ (∑ r ∈ range (n/2+1), survival n r)/(n/2+1:ℕ) := by
  let m := n / 2
  have H := sum_le_sum (s:=range (m+1)) (fun r _ => survival_lower n r hn)
  have hsum : 2*(∑ r ∈ range (m+1), (r:ℝ)) = ((m+1:ℕ):ℝ)*(m:ℝ) := by
    have h := Finset.sum_range_id_mul_two (m+1)
    rw [Nat.add_sub_cancel] at h
    have hh := congrArg (fun z : ℕ => (z:ℝ)) h
    push_cast at hh ⊢
    linarith
  simp_rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_div, ← mul_sum, hsum] at H
  have hm : 2*m ≤ n := by dsimp [m]; omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hm0 : (0:ℝ) < (m+1:ℕ) := by positivity
  apply (le_div_iff₀ hm0).mpr
  apply le_trans _ H
  have hm' : (m:ℝ)*2 ≤ n := by exact_mod_cast (by omega : m*2 ≤ n)
  have hh := mul_le_mul_of_nonneg_left hm' (le_of_lt hm0)
  field_simp [ne_of_gt hn0]
  nlinarith

/-- Raw projection identity: deleting cross-branch coordinates leaves the
quadratic form unchanged whenever the edge operator commutes with the test.
No sign condition, no positivity assumption and no normalisation needed. -/
theorem projection_partition {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (tag : Ω → β) (F : Ω → Ω → ℝ)
    (hF : ∀ x y, tag x ≠ tag y → F x y = 0) :
    (∑ z : β, ∑ x : Ω, ∑ y : Ω, if tag x = z ∧ tag y = z then F x y else 0) =
      ∑ x : Ω, ∑ y : Ω, F x y := by
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  by_cases h : tag x = tag y
  · simp [← h]
  · have hnot (z : β) : ¬(tag x=z ∧ tag y=z) := fun a => h (a.1.trans a.2.symm)
    simp [hnot,hF x y h]


/-! Concrete weights. These definitions deliberately permit zero total mass:
both daughters then have zero mass and all occupation probabilities are zero. -/
@[ext] structure Weight (Ω : Type*) where
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x

namespace Weight
variable {Ω : Type*} [Fintype Ω] (X : Ω → ι → Bool)
def mass (w : Weight Ω) := ∑ x, w.w x
def cut (w : Weight Ω) (j : ι) (b : Bool) : Weight Ω where
  w x := if X x j = b then w.w x else 0
  nonneg x := by split <;> first | exact w.nonneg x | rfl
def occ (w : Weight Ω) (i : ι) : ℝ := (cut X w i true).mass / w.mass
def pair (w : Weight Ω) (i j : ι) : ℝ := (cut X (cut X w j true) i true).mass / w.mass

theorem mass_nonneg (w : Weight Ω) : 0 ≤ w.mass := sum_nonneg fun x _ => w.nonneg x
omit [DecidableEq ι] in
theorem mass_partition (w : Weight Ω) (j : ι) :
    (cut X w j true).mass + (cut X w j false).mass = w.mass := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro x _
  cases h : X x j <;> simp [cut,h]

omit [DecidableEq ι] in
theorem cut_le (w : Weight Ω) (j : ι) (b : Bool) : (cut X w j b).mass ≤ w.mass := by
  have H := mass_partition X w j
  cases b <;> linarith [mass_nonneg (cut X w j true), mass_nonneg (cut X w j false)]

omit [DecidableEq ι] in
theorem nested_partition (w : Weight Ω) (j i : ι) :
    (cut X (cut X w j true) i true).mass + (cut X (cut X w j false) i true).mass =
      (cut X w i true).mass := by
  unfold mass; rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
  cases h : X x j <;> cases h' : X x i <;> simp [cut,h,h']

omit [DecidableEq ι] in
theorem occ_nonneg (w : Weight Ω) (i : ι) : 0 ≤ occ X w i :=
  div_nonneg (mass_nonneg _) (mass_nonneg _)
theorem occ_le_one (w : Weight Ω) (i : ι) : occ X w i ≤ 1 := by
  unfold occ
  exact div_le_one_of_le₀ (cut_le X w i true) (mass_nonneg w)

theorem chain (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y/z)*(x/y)=x/z := by
  by_cases hy : y=0
  · have h : x=0 := by linarith
    simp [hy,h]
  field_simp [hy]

theorem weighted_child (w : Weight Ω) (j i : ι) (b : Bool) :
    ((cut X w j b).mass/w.mass)*occ X (cut X w j b) i =
      (cut X (cut X w j b) i true).mass/w.mass :=
  chain _ _ _ (mass_nonneg _) (cut_le X _ _ _)

theorem occ_tower (w : Weight Ω) (j i : ι) :
    occ X w i = mix (occ X w j) (occ X (cut X w j true) i) (occ X (cut X w j false) i) := by
  by_cases hw : w.mass = 0
  · have hf : (cut X w j false).mass = 0 := by linarith [cut_le X w j false, mass_nonneg (cut X w j false)]
    simp [occ,mix,hw,hf]
  have hpart : 1-occ X w j = (cut X w j false).mass/w.mass := by
    unfold occ
    field_simp [hw]
    linarith [mass_partition X w j]
  unfold mix
  rw [hpart]
  change _ = (cut X w j true).mass / w.mass * _ + _
  rw [weighted_child, weighted_child, ← add_div, nested_partition]
  rfl

/-- Instantiates the entire reveal tree from an arbitrary finite weighted law of
Boolean occupancies, with no side assumptions beyond nonnegative weights. -/
def law : Law (Weight Ω) ι where
  p := occ X
  q := pair X
  child := cut X
  p0 := occ_nonneg X
  p1 := occ_le_one X
  tower := occ_tower X
  joint w j i := (weighted_child X w j i true).symm

end Weight

#print axioms Lew.Pinning.binary_drop
#print axioms Lew.Pinning.one_step
#print axioms Lew.Pinning.sum_iter_D_le
#print axioms Lew.Pinning.uniform_depth_D
#print axioms Lew.Pinning.expected_retained_energy
#print axioms Lew.Pinning.uniform_survival
#print axioms Lew.Pinning.projection_partition
#print axioms Lew.Pinning.Weight.law



namespace Wave
variable {Ω : Type*} [Fintype Ω] (X : Ω → ι → Bool)
/-- A real wavefunction is allowed to be unnormalised (or zero). -/
def wgt (f : Ω → ℝ) : Weight Ω where
  w x := (f x)^2
  nonneg _x := sq_nonneg _
def restrict (f : Ω → ℝ) (j : ι) (b : Bool) : Ω → ℝ :=
  fun x => if X x j=b then f x else 0
omit [DecidableEq ι] [Fintype Ω] in
theorem wgt_restrict (f : Ω → ℝ) (j : ι) (b : Bool) :
    wgt (restrict X f j b) = Weight.cut X (wgt f) j b := by
  ext x
  by_cases hb : X x j=b <;> simp [wgt,restrict,Weight.cut,hb]

def law : Law (Ω → ℝ) ι where
  p f i := Weight.occ X (wgt f) i
  q f i j := Weight.pair X (wgt f) i j
  child := restrict X
  p0 f i := Weight.occ_nonneg _ _ _
  p1 f i := Weight.occ_le_one _ _ _
  tower f j i := by simp only [wgt_restrict]; exact Weight.occ_tower X (wgt f) j i
  joint f j i := by
    simp only [wgt_restrict]
    exact (Weight.weighted_child X (wgt f) j i true).symm

def num (A : Ω → Ω → ℝ) (f : Ω → ℝ) := ∑ x, ∑ y, f x * A x y * f y
def energy (A : Ω → Ω → ℝ) (f : Ω → ℝ) := num A f / (wgt f).mass

theorem num_zero_of_mass_zero (A : Ω → Ω → ℝ) (f : Ω → ℝ)
    (h : (wgt f).mass = 0) : num A f = 0 := by
  have hf (x : Ω) : f x = 0 := by
    have H := Finset.single_le_sum (f:=fun a => (f a)^2) (fun a _ => sq_nonneg (f a)) (mem_univ x)
    change (f x)^2 ≤ (wgt f).mass at H
    rw [h] at H
    nlinarith
  simp [num,hf]

/-- Divide by branch mass only after proving that a zero-mass branch has zero energy. -/
theorem weighted_energy (A : Ω → Ω → ℝ) (f g : Ω → ℝ) :
    ((wgt g).mass/(wgt f).mass)* energy A g = num A g/(wgt f).mass := by
  by_cases hg : (wgt g).mass=0
  · simp [hg,num_zero_of_mass_zero A g hg]
  unfold energy
  field_simp [hg]

omit [DecidableEq ι] in
theorem num_partition (f : Ω → ℝ) (A : Ω → Ω → ℝ) (j : ι)
    (hA : ∀ x y, X x j ≠ X y j → A x y=0) :
    num A (restrict X f j true) + num A (restrict X f j false) = num A f := by
  unfold num
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro y _
  cases hx : X x j <;> cases hy : X y j <;>
    simp [restrict, hx, hy] <;> exact Or.inl (Or.inr (hA x y (by simp [hx,hy])))

/-- Disjoint-test projection preserves the signed normalized energy *in expectation*.
The matrix can have negative entries and its expectation can be negative. -/
theorem energy_tower (f : Ω → ℝ) (A : Ω → Ω → ℝ) (j : ι)
    (hA : ∀ x y, X x j ≠ X y j → A x y=0) :
    mix ((law X).p f j)
      (energy A ((law X).child f j true)) (energy A ((law X).child f j false)) = energy A f := by
  change mix (Weight.occ X (wgt f) j)
      (energy A (restrict X f j true)) (energy A (restrict X f j false)) = _
  by_cases hw : (wgt f).mass=0
  · have hf : (wgt (restrict X f j false)).mass=0 := by
      rw [wgt_restrict]
      linarith [Weight.cut_le X (wgt f) j false, Weight.mass_nonneg (Weight.cut X (wgt f) j false)]
    simp [Weight.occ,mix,hw,energy,hf]
  have hpart : 1-Weight.occ X (wgt f) j = (wgt (restrict X f j false)).mass/(wgt f).mass := by
    rw [wgt_restrict]
    unfold Weight.occ
    field_simp [hw]
    linarith [Weight.mass_partition X (wgt f) j]
  unfold mix
  rw [hpart]
  unfold Weight.occ
  rw [← wgt_restrict, weighted_energy, weighted_energy, ← add_div, num_partition X f A j hA]
  rfl

/-- Full finite-matrix edge-retention conclusion with no abstract energy premise:
off-block entries vanish on every coordinate away from each edge's endpoints. -/
theorem expected_energy {α : Type*} (r : ℕ) (T : Finset α) (a b : α → ι)
    (A : α → Ω → Ω → ℝ) (f : Ω → ℝ) (u : Finset ι)
    (hab : ∀ i ∈ T, a i ≠ b i)
    (hA : ∀ i ∈ T, ∀ j, j ≠ a i → j ≠ b i → ∀ x y, X x j ≠ X y j → A i x y=0) :
    iter (law X) r (fun x z => ∑ i ∈ T, masked (a i) (b i) (energy (A i)) x z) f u =
      survival u.card r * (∑ i ∈ T, masked (a i) (b i) (energy (A i)) f u) := by
  apply expected_retained_energy _ _ _ _ _ _ _ _ hab
  intro i hi s j hja hjb
  exact energy_tower X s (A i) j (hA i hi j hja hjb)

end Wave
#print axioms Lew.Pinning.Wave.expected_energy



theorem iter_affine_dom (r : ℕ) (s : σ) (u : Finset ι) (hr : r ≤ u.card)
    (F G : σ → Finset ι → ℝ) (A B : ℝ)
    (hd : ∀ x z, F x z ≤ A+B*G x z) :
    iter L r F s u ≤ A+B*iter L r G s u := by
  induction r generalizing s u with
  | zero => exact hd s u
  | succ r ih =>
    have hu : u.Nonempty := card_pos.mp (by omega)
    have hc : (u.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hu
    change next L (iter L r F) s u ≤ A+B*next L (iter L r G) s u
    calc _ ≤ next L (fun x z => A+B*iter L r G x z) s u := by
          apply next_mono
          intro j hj b
          exact ih _ _ (by rw [card_erase_of_mem hj]; omega)
         _ = _ := by
          have H (j : ι) : choice L (fun x z => A+B*iter L r G x z) s u j =
              A+B*choice L (iter L r G) s u j := by unfold choice mix; ring
          unfold next
          simp_rw [H]
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          field_simp [hc]

/-- End-to-end rounding inequality on the actual branching tree. The only
application-specific estimate is the pathwise affine majorant. The test contains
no assumed sum over leaves, law of large numbers or independence hypothesis. -/
theorem uniform_objective (n : ℕ) (hn : 2 ≤ n) (s : σ) (u : Finset ι) (hu : u.card=n)
    (k A B : ℝ) (hk : V L s u ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (F : σ → Finset ι → ℝ)
    (hpath : ∀ x z, F x z ≤ A+B*D L x z)
    (hret : ∀ r, iter L r F s u = survival u.card r * F s u) :
    F s u ≤ 2*(A+2*B*k) := by
  let t := n/2+1
  let c : ℝ := (∑ r ∈ range t, survival n r)/t
  have ht : 0 < t := by dsimp [t]; omega
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hc : 1/2 ≤ c := uniform_survival n hn
  have hD := uniform_depth_D L n hn s u hu k hk
  change (∑ r ∈ range t, iter L r (D L) s u)/(t:ℝ) ≤ 2*k at hD
  have hk0 := (v_nonneg L s u).trans hk
  by_cases h : F s u ≤ 0
  · exact h.trans (by positivity)
  have he : c*F s u ≤ A+B*((∑ r ∈ range t, iter L r (D L) s u)/(t:ℝ)) := by
    have H := sum_le_sum (s:=range t) (fun r hr =>
      iter_affine_dom L r s u (by have := mem_range.mp hr; dsimp [t] at this; omega)
        F (D L) A B hpath)
    simp_rw [hret,hu] at H
    rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at H
    dsimp [c]
    calc _ = ((∑ r ∈ range t, survival n r) * F s u)/(t:ℝ) := by ring
         _ ≤ (t*A+B*(∑ r ∈ range t, iter L r (D L) s u))/(t:ℝ) :=
           div_le_div_of_nonneg_right H htR.le
         _ = _ := by field_simp [ne_of_gt htR]
  have hF := mul_le_mul_of_nonneg_right hc (le_of_lt (lt_of_not_ge h))
  have hB' := mul_le_mul_of_nonneg_left hD hB
  nlinarith
#print axioms Lew.Pinning.uniform_objective



namespace Weight
variable {Ω : Type*} [Fintype Ω] (X : Ω → ι → Bool)
/-- A pointwise bound on unmeasured electrons gives the same bound on their
expected number at every positive-mass state; no probabilistic independence. -/
theorem electron_budget (w : Weight Ω) (u : Finset ι) (k : ℝ) (hw : 0 < w.mass)
    (hcount : ∀ x, ∑ i ∈ u, (if X x i=false then (1:ℝ) else 0) ≤ k) :
    (∑ i ∈ u, (1-occ X w i)) ≤ k := by
  apply (le_of_mul_le_mul_right · hw)
  have H (i : ι) : (1-occ X w i)*w.mass=(cut X w i false).mass := by
    unfold occ
    field_simp [ne_of_gt hw]
    linarith [mass_partition X w i]
  rw [sum_mul]
  simp_rw [H]
  calc _ = ∑ x, w.w x * (∑ i ∈ u, if X x i=false then (1:ℝ) else 0) := by
          unfold mass
          rw [sum_comm]
          apply sum_congr rfl; intro x _
          rw [mul_sum]
          apply sum_congr rfl; intro i _
          by_cases h : X x i=false <;> simp [cut,h]
       _ ≤ ∑ x, w.w x*k := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcount x) (w.nonneg x)
       _ = _ := by unfold mass; rw [← sum_mul, mul_comm]

theorem variance_budget (w : Weight Ω) (u : Finset ι) (k : ℝ) (hk : 0≤k)
    (hcount : ∀ x, ∑ i ∈ u, (if X x i=false then (1:ℝ) else 0) ≤ k) :
    V (law X) w u ≤ k := by
  by_cases hw : 0 < w.mass
  · exact (V_le_electrons (law X) w u).trans (electron_budget X w u k hw hcount)
  · have h0 := le_antisymm (le_of_not_gt hw) (mass_nonneg w)
    simpa [V,law,occ,h0,v] using hk
end Weight

/-- Entire rounding layer specialized to finite wavefunctions and concrete edge
matrices. No formal hypotheses about variance, probability, projectors or means
remain: only support on the specified electron budget, off-block matrix support,
and the pathwise objective estimate supplied by the energy lemma. -/
theorem wave_objective {Ω α : Type*} [Fintype Ω] (X : Ω → ι → Bool)
    (n : ℕ) (hn : 2 ≤ n) (f : Ω → ℝ) (u : Finset ι) (hu : u.card=n)
    (k A B : ℝ) (hk : 0≤k) (hA : 0≤A) (hB : 0≤B)
    (hcount : ∀ x, ∑ i ∈ u, (if X x i=false then (1:ℝ) else 0) ≤ k)
    (T : Finset α) (a b : α → ι) (M : α → Ω → Ω → ℝ)
    (hab : ∀ i ∈ T, a i ≠ b i)
    (hM : ∀ i ∈ T, ∀ j, j ≠ a i → j ≠ b i → ∀ x y, X x j ≠ X y j → M i x y=0)
    (hpath : ∀ g z, (∑ i ∈ T, masked (a i) (b i) (Wave.energy (M i)) g z)
        ≤ A+B*D (Wave.law X) g z) :
    (∑ i ∈ T, masked (a i) (b i) (Wave.energy (M i)) f u) ≤ 2*(A+2*B*k) :=
  uniform_objective (Wave.law X) n hn f u hu k A B
    (Weight.variance_budget X (Wave.wgt f) u k hk hcount) hA hB _ hpath
    (fun r => Wave.expected_energy X r T a b M f u hab hM)

#print axioms Lew.Pinning.wave_objective


end
end Lew.Pinning
