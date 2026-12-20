module

public import problems.edge_ordered_diamond_d0.lean.asymptotic
public import problems.edge_ordered_diamond_d0.lean.bridge

/-! Sharp asymptotics for the four ordered-diamond saturation variants. -/

@[expose] public section


open Filter Real
open scoped Sym2 Topology

namespace EdgeOrderedDiamond

/-- Which insertion positions are quantified over by the saturation condition. -/
inductive InsertionMode
  | minimum
  | every

/-- Every new edge in every fresh position must occur in a new ordered copy. -/
def EverySemisaturated {V : Type*} [DecidableEq V] (G : Graph V) : Prop :=
  Valid G ∧ ∀ a b : V, a ≠ b → G s(a,b) = none →
    ∀ z : ℚ, (∀ e, G e ≠ some z) →
      ∃ C : Copy (insertEdge G s(a,b) z), C.uses s(a,b)

/-- The extra freeness condition distinguishes saturation from semisaturation. -/
def Admissible {V : Type*} [DecidableEq V] (mode : InsertionMode) (avoid : Bool)
    (G : Graph V) : Prop :=
  (avoid = true → Free G) ∧
  match mode with
  | .minimum => MinSemisaturated G
  | .every => EverySemisaturated G

private theorem to_minSemi {V : Type*} [DecidableEq V]
    {mode : InsertionMode} {avoid : Bool} {G : Graph V} (h : Admissible mode avoid G) :
    MinSemisaturated G := by
  cases mode with
  | minimum => exact h.2
  | every =>
    refine ⟨h.2.1, ?_⟩
    intro a b hab hm z hz
    exact h.2.2 a b hab hm z (fun e he => lt_irrefl _ (hz e z he))

private theorem from_saturated {V : Type*} [DecidableEq V]
    {G : Graph V} (h : Saturated G) (mode : InsertionMode) (avoid : Bool) :
    Admissible mode avoid G := by
  refine ⟨fun _ => h.2.1,?_⟩
  cases mode with
  | minimum => exact minSemi_of_saturated h
  | every =>
    refine ⟨h.1,?_⟩
    intro a b hab hm z hz
    obtain ⟨C⟩ := h.2.2 a b hab hm z hz
    exact ⟨C, uses_of_free h.2.1 C⟩

/-- A canonical vertex type with separate hubs and leaves. Its cardinal is n
as soon as inverseFactorial n + 2 ≤ n (proved below for all large n). -/
abbrev HostVertex (n : ℕ) := Vertex (inverseFactorial n) (n - (inverseFactorial n + 2))

noncomputable def extremalOn (V : Type) [Fintype V] [DecidableEq V]
    (mode : InsertionMode) (avoid : Bool) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, ∃ G : Graph V,
    Admissible mode avoid G ∧ (edgeFinset G).card = m
  then Nat.find h else 0

/-- The least edge count over n-vertex hosts in the chosen variant.
At small orders not fitting the canonical hub/leaf split, use Fin n directly.
The default for an empty feasible set does not affect the asymptotic result. -/
noncomputable def extremalCount (mode : InsertionMode) (avoid : Bool) (n : ℕ) : ℕ :=
  if inverseFactorial n + 2 ≤ n then extremalOn (HostVertex n) mode avoid
  else extremalOn (Fin n) mode avoid

/-- The four usual functions for the single pattern D₀. -/
noncomputable abbrev sat_m := extremalCount .minimum true
noncomputable abbrev ssat_m := extremalCount .minimum false
noncomputable abbrev sat_e := extremalCount .every true
noncomputable abbrev ssat_e := extremalCount .every false

private theorem enough_vertices {n : ℕ} (hn : 2 ≤ n) (hk : 16 ≤ inverseFactorial n) :
    inverseFactorial n + 2 ≤ n := by
  let k := inverseFactorial n
  have hlo : (k-1).factorial < n := inverseFactorial_lower hn
  have hk' : 16 ≤ k := hk
  have hfact : (k-1).factorial = (k-1)*(k-2).factorial := by
    have h : k-1 = (k-2)+1 := by omega
    calc
      (k-1).factorial = ((k-2)+1).factorial := congrArg Nat.factorial h
      _ = (k-1)*(k-2).factorial := by rw [Nat.factorial_succ,← h]
  have h2 : 2 ≤ (k-2).factorial := (show 2 ≤ k-2 by omega).trans
    (Nat.self_le_factorial _)
  have he : k+2 ≤ (k-1).factorial := by
    rw [hfact]
    exact (show k+2 ≤ (k-1)*2 by omega).trans (Nat.mul_le_mul_left _ h2)
  exact he.trans hlo.le

/-- The formal n-vertex edge-count estimate, covering both insertion modes
and both choices about whether to require the host to be D₀-free. -/
theorem extremalCount_bracket (mode : InsertionMode) (avoid : Bool) :
    ∀ᶠ n : ℕ in atTop,
      n * (inverseFactorial n - 12) ≤ extremalCount mode avoid n ∧
        extremalCount mode avoid n ≤ n * (inverseFactorial n + 2) := by
  classical
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_atTop.1 inverseFactorial_tendsto 16]
    with n hn hk
  let k := inverseFactorial n
  let t := n - (k+2)
  have hcard : k+2+t = n := by
    dsimp [t]
    have h := enough_vertices hn hk
    omega
  have hlo : (k-1).factorial < k+2+t := by
    rw [hcard]
    exact inverseFactorial_lower hn
  have hu : t ≤ k.factorial := (Nat.sub_le n _).trans (inverseFactorial_upper n)
  obtain ⟨hl, H,hH,hbound⟩ := factorial_bounds k t hk hlo hu
  have hgood : Admissible mode avoid H := from_saturated hH mode avoid
  have hE : ∃ m : ℕ, ∃ G : Graph (HostVertex n),
      Admissible mode avoid G ∧ (edgeFinset G).card = m :=
    ⟨_,H,hgood,rfl⟩
  unfold extremalCount
  rw [ite_eq_left (enough_vertices hn hk)]
  unfold extremalOn
  rw [dite_eq_left hE]
  obtain ⟨G,hG,hg⟩ := Nat.find_spec hE
  have hLower := hl G (to_minSemi hG)
  rw [hcard] at hLower hbound
  refine ⟨by simpa [hg] using hLower,?_⟩
  rw [Nat.mul_comm n]
  exact (Nat.find_min' hE ⟨H,hgood,rfl⟩).trans hbound

/-- Leading constant one, for each of the four standard minimum/every-position
saturation and semisaturation functions of the ordered diamond D₀. -/
theorem ordered_diamond_asymptotic (mode : InsertionMode) (avoid : Bool) :
    Tendsto (fun n : ℕ => (extremalCount mode avoid n : ℝ) /
      ((n : ℝ) * (log n / log (log n)))) atTop (𝓝 1) :=
  sharp_of_factorial_bracket (extremalCount mode avoid) (extremalCount_bracket mode avoid)

end EdgeOrderedDiamond

