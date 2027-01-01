module
public import problems.erdos_nathanson_minimal_representations.lean.Defs
@[expose] public section

namespace MinimalBasis

/-- Leave arbitrarily wide margins on both sides of an intermediate height.
    `H` is beyond all sums of `h-1` old terms, but an `h`-fold interval still
    extends strictly beyond it.  Choosing `L` even removes any floor issues. -/
theorem gap_scale {h : ℕ} (hh : 1 ≤ h) (lower width : ℕ) :
    ∃ L H : ℕ, lower < L ∧ width < L ∧ (h - 1) * L + width < H ∧ H + width < h * L := by
  let q := lower + width + 1
  let L := 2 * q
  refine ⟨L, (h - 1) * L + q, ?_, ?_, ?_, ?_⟩
  · dsimp [L, q]; omega
  · dsimp [L, q]; omega
  · dsimp [q]; omega
  · have e : (h-1) * L + L = h*L := by
      calc (h-1) * L + L = ((h-1)+1) * L := by rw [Nat.add_mul, Nat.one_mul]
           _ = h * L := by congr 1; omega
    rw [← e]
    dsimp [L,q]; omega

/-- Safe bulk endpoints for the `h`-fold centered tuple count with `K` holes. -/
def centerLoss (h k K : ℕ) := h * ((h-1) * (2*K+k) + h)

/-- A clean interval of this length past its start already supports the
    small-anchor representations up to the start of the centered construction. -/
def cleanThreshold (h k K U Z : ℕ) := h*(U + (2*K+k) + 2) + Z

/-- Pick the new witness buffer before selecting tags. -/
def nextBuffer (h k P : ℕ) := (P+1) + centerLoss h k 0 + 1

theorem prior_lt_nextBuffer (h k P : ℕ) : P < nextBuffer h k P := by
  dsimp [nextBuffer]; omega

theorem centerLoss_lt_nextBuffer (h k P : ℕ) : centerLoss h k 0 < nextBuffer h k P := by
  dsimp [nextBuffer]; omega

/-- Distinct middle tags cannot collide after perturbing by [0,U]. -/
theorem separated_tags {D U B i j pi pj : ℕ} (hg : U < D)
    (hi : pi ≤ U) (hj : pj ≤ U)
    (he : B + i*D + pi = B + j*D + pj) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have hz := Nat.mul_le_mul_right D (show i + 1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul] at hz
    omega
  · exact h
  · have hz := Nat.mul_le_mul_right D (show j + 1 ≤ i by omega)
    rw [Nat.add_mul, Nat.one_mul] at hz
    omega

end MinimalBasis
