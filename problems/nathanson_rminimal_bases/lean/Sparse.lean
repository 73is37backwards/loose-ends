module


public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section
open Filter
open scoped BigOperators
namespace NathansonRMinimal
noncomputable section
def countUpTo (D : Set ℕ) (X : ℕ) : ℕ :=
  by classical exact ((Finset.range (X+1)).filter (fun x => x ∈ D)).card
def densityAt (D : Set ℕ) (X : ℕ) : ℝ := (countUpTo D X:ℝ)/(X+1:ℕ)
theorem cutoff_cover (L : ℕ → ℕ) (hL : StrictMono L) (J X : ℕ) (hX : L J ≤ X) :
    ∃ j ≥ J, L j ≤ X ∧ X < L (j+1) := by
  induction X, hX using Nat.le_induction with
  | base => exact ⟨J,le_rfl,le_rfl,hL (by omega)⟩
  | succ X hX ih =>
    obtain ⟨j,hj,h1,h2⟩ := ih
    by_cases h : X+1 < L (j+1)
    · exact ⟨j,hj,by omega,h⟩
    · exact ⟨j+1,by omega,by omega,by have hh := hL (show j+1 < j+1+1 by omega); omega⟩
theorem sparse_union_count (F : ℕ → Finset ℕ) (L : ℕ → ℕ)
    (hL : StrictMono L) (hmin : ∀ i x, x ∈ F i → L i ≤ x)
    (j X : ℕ) (hX : X < L (j+1)) :
    countUpTo {x | ∃i, x ∈ F i} X ≤ ∑ i ∈ Finset.range (j+1), (F i).card := by
  classical
  unfold countUpTo
  apply le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro x hx
  obtain ⟨hx0, i, hi⟩ := Finset.mem_filter.mp hx
  have hx1 := Finset.mem_range.mp hx0
  have hii : i < j+1 := by
    by_contra! h
    have hh := hL.monotone h
    have hm := hmin i x hi
    omega
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hii,hi⟩
theorem sparse_union_density (F : ℕ → Finset ℕ) (L : ℕ → ℕ)
    (hL : StrictMono L) (hmin : ∀ i x, x ∈ F i → L i ≤ x)
    (hbudget : ∀ j, j^2 * (∑ i ∈ Finset.range (j+1), (F i).card) ≤ L j) :
    Tendsto (densityAt {x | ∃i, x ∈ F i}) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Filter.Eventually.of_forall (fun X => lt_of_lt_of_le hl (by unfold densityAt; positivity))
  · intro ε hε
    obtain ⟨J,hJ⟩ := exists_nat_gt (max (1:ℝ) (1/ε))
    have hJ1 : 1 < (J:ℝ) := lt_of_le_of_lt (le_max_left _ _) hJ
    have hJε : 1/ε < (J:ℝ) := lt_of_le_of_lt (le_max_right _ _) hJ
    filter_upwards [eventually_ge_atTop (L J)] with X hX
    obtain ⟨j,hj,h1,h2⟩ := cutoff_cover L hL J X hX
    have hjR : (J:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    have hj1 : 1 < (j:ℝ) := hJ1.trans_le hjR
    have hεj : 1 < ε * (j:ℝ) := by
      have hh := (div_lt_iff₀ hε).mp (hJε.trans_le hjR)
      linarith
    have hεj2 : 1 < ε * (j:ℝ)^2 := by nlinarith [mul_pos (show 0<(j:ℝ) by linarith) (show 0 < ε*(j:ℝ)-1 by linarith)]
    have hc := sparse_union_count F L hL hmin j X h2
    have hb : j^2 * countUpTo {x | ∃i,x ∈ F i} X ≤ X :=
      (Nat.mul_le_mul_left _ hc).trans ((hbudget j).trans h1)
    have hbR : (j:ℝ)^2 * (countUpTo {x | ∃i,x ∈ F i} X:ℝ) ≤ X := by exact_mod_cast hb
    unfold densityAt
    apply (div_lt_iff₀ (by positivity)).mpr
    push_cast
    by_contra! hn
    have hmul := mul_le_mul_of_nonneg_left hn (sq_nonneg (j:ℝ))
    have hpos := mul_pos (show 0 < (X:ℝ)+1 by positivity) (show 0 < ε*(j:ℝ)^2-1 by linarith)
    nlinarith
theorem separated_intervals (L U : ℕ → ℕ) (hLU : ∀j, L j ≤ U j)
    (hgap : ∀j, U j + j < L (j+1)) (W : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ i j x y : ℕ, L i≤x → x≤U i → L j≤y → y≤U j →
      X≤x → x≤X+W → X≤y → y≤X+W → i=j := by
  have hL : StrictMono L := strictMono_nat_of_lt_succ (fun j => by have h1:=hLU j; have h2:=hgap j; omega)
  have hU : StrictMono U := strictMono_nat_of_lt_succ (fun j => by have h1:=hLU (j+1); have h2:=hgap j; omega)
  refine ⟨U W+1,?_⟩
  intro X hX i j x y hix hxU hjy hyU hXx hxX hXy hyX
  have hi : W < i := by
    by_contra! hi
    have hh := hU.monotone hi
    omega
  have hj : W < j := by
    by_contra! hj
    have hh := hU.monotone hj
    omega
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh := hL.monotone (show i + 1 ≤ j by omega)
    have hp := hgap i
    omega
  · have hh := hL.monotone (show j + 1 ≤ i by omega)
    have hp := hgap j
    omega
end
end NathansonRMinimal

