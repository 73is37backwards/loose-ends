module

public import problems.tenenbaum_occupancy_full_support.lean.Submultiplicative
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrefixStrict
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

open Set Finset Filter MeasureTheory Occupancy
open scoped BigOperators Topology
namespace OccupancySupport
noncomputable section

def primeProduct (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (P:Finset ℕ) : ℕ :=
  ∏ p∈P,p^exponentAt e v p

theorem primeProduct_pos (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (P:Finset ℕ) (hp:∀ p∈P,p.Prime) :
    0<primeProduct e v P :=
  Finset.prod_pos (fun p h=>pow_pos (hp p h).pos _)

theorem primeProduct_split (e:ℕ≃Nat.Primes) (v:ℕ→ℕ)
    (P Q:Finset ℕ) (hPQ:P⊆Q) (hp:∀ p∈Q,p.Prime) :
    primeProduct e v Q=primeProduct e v P*primeProduct e v (Q\P) ∧
      (primeProduct e v P).Coprime (primeProduct e v (Q\P)) := by
  constructor
  · unfold primeProduct
    rw [mul_comm,Finset.prod_sdiff hPQ]
  · unfold primeProduct
    apply Nat.Coprime.prod_left
    intro p hp'
    apply Nat.Coprime.prod_right
    intro q hq
    exact Nat.coprime_pow_primes _ _ (hp p (hPQ hp')) (hp q (Finset.mem_sdiff.mp hq).1)
      (fun he=>(Finset.mem_sdiff.mp hq).2 (he ▸ hp'))

theorem primeProduct_anti (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (v:ℕ→ℕ)
    (P Q:Finset ℕ) (hPQ:P⊆Q) (hp:∀ p∈Q,p.Prime) :
    wideOccupancy s (primeProduct e v Q)≤wideOccupancy s (primeProduct e v P) := by
  obtain ⟨he,hc⟩:=primeProduct_split e v P Q hPQ hp
  rw [he]
  refine (wideOccupancy_mul_le s hs _ _
    (primeProduct_pos e v P (fun p h=>hp p (hPQ h)))
    (primeProduct_pos e v (Q\P) (fun p h=>hp p (Finset.mem_sdiff.mp h).1)) hc).trans ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (wideOccupancy_le_one s hs _) (wideOccupancy_nonneg s hs.le _)

theorem primesLE_mono_support : Monotone Nat.primesLE := by
  intro a b hab p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hab,Nat.prime_of_mem_primesLE hp⟩

def wideCutoff (s:ℝ) (e:ℕ≃Nat.Primes) (y:ℕ) (v:ℕ→ℕ) : ℝ :=
  wideOccupancy s (cutoffModel e y v)

def wideTail (s:ℝ) (e:ℕ≃Nat.Primes) (H y:ℕ) (v:ℕ→ℕ) : ℝ :=
  wideOccupancy s (prefixRemainder e H y v)

def wideLimit (s:ℝ) (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) : ℝ :=
  ⨅ y:ℕ,wideCutoff s e y v

def wideTailLimit (s:ℝ) (e:ℕ≃Nat.Primes) (H:ℕ) (v:ℕ→ℕ) : ℝ :=
  ⨅ y:ℕ,wideTail s e H y v

theorem wideCutoff_one (e:ℕ≃Nat.Primes) (y:ℕ) (v:ℕ→ℕ) :
    wideCutoff 1 e y v=cutoffOccupancy e y v := by
  unfold wideCutoff cutoffOccupancy
  rw [wideOccupancy_one]

theorem wideLimit_one (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) :
    wideLimit 1 e v=limitOccupancy e v := by
  unfold wideLimit limitOccupancy
  simp_rw [wideCutoff_one]

theorem wideCutoff_anti (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) :
    Antitone (fun y=>wideCutoff s e y v) := by
  intro a b h
  exact primeProduct_anti s hs e v a.primesLE b.primesLE (primesLE_mono_support h)
    (fun p hp=>Nat.prime_of_mem_primesLE hp)

theorem wideTail_anti (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (H:ℕ) (v:ℕ→ℕ) :
    Antitone (fun y=>wideTail s e H y v) := by
  intro a b h
  exact primeProduct_anti s hs e v (a.primesLE\H.primesLE) (b.primesLE\H.primesLE)
    (Finset.sdiff_subset_sdiff (primesLE_mono_support h) (by rfl))
    (fun p hp=>Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1)

theorem wideCutoff_tendsto (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) :
    Tendsto (fun y=>wideCutoff s e y v) atTop (𝓝 (wideLimit s e v)) :=
  tendsto_atTop_ciInf (wideCutoff_anti s hs e v) ⟨0,fun _ ⟨_,hy⟩=>hy ▸ wideOccupancy_nonneg s hs.le _⟩

theorem wideTail_tendsto (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (H:ℕ) (v:ℕ→ℕ) :
    Tendsto (fun y=>wideTail s e H y v) atTop (𝓝 (wideTailLimit s e H v)) :=
  tendsto_atTop_ciInf (wideTail_anti s hs e H v) ⟨0,fun _ ⟨_,hy⟩=>hy ▸ wideOccupancy_nonneg s hs.le _⟩

theorem wideCutoff_lower (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) :
    min 1 (1/s)*limitOccupancy e v≤wideLimit s e v :=
  le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (cutoffOccupancy_tendsto e v))
    (wideCutoff_tendsto s hs e v)
    (Eventually.of_forall (fun _=>wideOccupancy_lower s hs _))

theorem wideTailLimit_le_one (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (H:ℕ) (v:ℕ→ℕ) :
    wideTailLimit s e H v≤1 :=
  le_of_tendsto' (wideTail_tendsto s hs e H v) (fun _=>wideOccupancy_le_one s hs _)

theorem wideTailLimit_nonneg (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (H:ℕ) (v:ℕ→ℕ) :
    0≤wideTailLimit s e H v :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (wideTail_tendsto s hs e H v)
    (Eventually.of_forall (fun _=>wideOccupancy_nonneg s hs.le _))

theorem wideLimit_submultiplicative (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (H:ℕ) (v:ℕ→ℕ) :
    wideLimit s e v ≤ wideCutoff s e H v * wideTailLimit s e H v := by
  apply le_of_tendsto_of_tendsto (wideCutoff_tendsto s hs e v)
    (tendsto_const_nhds.mul (wideTail_tendsto s hs e H v))
  filter_upwards [eventually_ge_atTop H] with y hy
  obtain ⟨he,hr,hc⟩:=cutoff_prefix_split e H y v hy
  unfold wideCutoff wideTail
  rw [he]
  exact wideOccupancy_mul_le s hs _ _ (cutoffModel_pos e H v) hr hc

/-- Removing the finitely many prime factors up to H asymptotically removes all
normalized overlap, provided the full limiting occupancy is positive. -/
theorem wideTailLimit_tendsto_one (s:ℝ) (hs:0<s) (e:ℕ≃Nat.Primes) (v:ℕ→ℕ)
    (hZ:0<limitOccupancy e v) :
    Tendsto (fun H=>wideTailLimit s e H v) atTop (𝓝 1) := by
  have hz : 0<wideLimit s e v := lt_of_lt_of_le (by positivity) (wideCutoff_lower s hs e v)
  have hc : ∀ H,0<wideCutoff s e H v := by
    intro H
    have H1:=wideLimit_submultiplicative s hs e H v
    have H2:=wideTailLimit_le_one s hs e H v
    have H3:0≤wideCutoff s e H v:=wideOccupancy_nonneg s hs.le _
    nlinarith
  have hlim : Tendsto (fun H=>wideLimit s e v /wideCutoff s e H v) atTop (𝓝 1) := by
    have H:=(tendsto_const_nhds (x:=wideLimit s e v)).div (wideCutoff_tendsto s hs e v) hz.ne'
    change Tendsto (fun H:ℕ=>wideLimit s e v /wideCutoff s e H v) atTop (𝓝 (wideLimit s e v /wideLimit s e v)) at H
    simpa only [div_self hz.ne'] using H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun H=>(div_le_iff₀ (hc H)).mpr (by rw [mul_comm];exact wideLimit_submultiplicative s hs e H v))
    (fun H=>wideTailLimit_le_one s hs e H v)

theorem primeProduct_measurable (e:ℕ≃Nat.Primes) (P:Finset ℕ) (hp:∀p∈P,p.Prime) :
    Measurable (fun v=>primeProduct e v P) := by
  unfold primeProduct
  apply Finset.measurable_prod
  intro p h
  simp only [exponentAt,dite_eq_left (hp p h)]
  exact (measurable_of_countable (fun k:ℕ=>p^k)).comp (measurable_pi_apply _)

theorem wideTail_measurable (s:ℝ) (e:ℕ≃Nat.Primes) (H y:ℕ) :
    Measurable (wideTail s e H y) :=
  (measurable_of_countable (wideOccupancy s)).comp
    (primeProduct_measurable e (y.primesLE\H.primesLE)
      (fun _ hp=>Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1))

theorem wideTailLimit_measurable (s:ℝ) (e:ℕ≃Nat.Primes) (H:ℕ) :
    Measurable (wideTailLimit s e H) :=
  Measurable.iInf (wideTail_measurable s e H)

theorem wideTailLimit_ignores_prefix (s:ℝ) (e:ℕ≃Nat.Primes) (H:ℕ) (v w:ℕ→ℕ)
    (h:∀ i,H<(e i).val→v i=w i) :
    wideTailLimit s e H v=wideTailLimit s e H w := by
  unfold wideTailLimit
  congr 1
  funext y
  unfold wideTail prefixRemainder
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hP := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  have hH : H<p := by
    by_contra! hh
    exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hh,hP⟩)
  rw [exponentAt_prime e v p hP,exponentAt_prime e w p hP]
  let q : Nat.Primes := ⟨p,hP⟩
  have he : (e (e.symm q)).val=p := congrArg Subtype.val (e.apply_symm_apply q)
  have hi : v (e.symm q)=w (e.symm q) := h _ (he.symm ▸ hH)
  exact congrArg (fun k:ℕ=>p^k) hi

#print axioms wideTailLimit_tendsto_one
#print axioms wideTailLimit_measurable
#print axioms wideTailLimit_ignores_prefix
end
end OccupancySupport
