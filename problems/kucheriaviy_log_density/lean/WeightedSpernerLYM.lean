module
public import problems.kucheriaviy_log_density.lean.WeightedSpernerProduct
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset
namespace Normal
variable {α : Type*} [DecidableEq α] [Preorder α] (P : Normal α)

def normMass (n : ℕ) (B : Finset α) : ℝ := (∑ x∈B,P.weight x)/P.mass n

def shadow (n : ℕ) (B : Finset α) : Finset α := by
  classical
  exact (P.layer (n+1)).filter (fun y => ∃ x∈B,x≤y)

theorem mem_shadow {n : ℕ} {B : Finset α} {y : α} :
    y∈P.shadow n B ↔ y∈P.layer (n+1) ∧ ∃ x∈B,x≤y := by
  classical
  simp [shadow]

theorem shadow_bound (n : ℕ) (B : Finset α) (hB : B⊆P.layer n) :
    P.normMass n B≤P.normMass (n+1) (P.shadow n B) := by
  classical
  have hs : P.shadow n B⊆P.layer (n+1) := fun y hy => ((P.mem_shadow).1 hy).1
  unfold normMass
  calc
    (∑ x∈B,P.weight x)/P.mass n =
        ∑ x∈B,∑ y∈P.layer (n+1),P.flow n x y := by
      rw [sum_div]
      apply sum_congr rfl
      intro x hx
      symm
      exact P.flow_row n x (hB hx)
    _ = ∑ x∈B,∑ y∈P.shadow n B,P.flow n x y := by
      apply sum_congr rfl
      intro x hx
      symm
      apply sum_subset hs
      intro y hy hyn
      apply P.flow_support n x y (hB hx) hy
      intro hxy
      exact hyn ((P.mem_shadow).2 ⟨hy,x,hx,hxy⟩)
    _ = ∑ y∈P.shadow n B,∑ x∈B,P.flow n x y := sum_comm
    _ ≤ ∑ y∈P.shadow n B,∑ x∈P.layer n,P.flow n x y := by
      apply sum_le_sum
      intro y hy
      exact sum_le_sum_of_subset_of_nonneg hB
        (fun x hx _ => P.flow_nonneg n x y hx (hs hy))
    _ = (∑ y∈P.shadow n B,P.weight y)/P.mass (n+1) := by
      rw [sum_div]
      apply sum_congr rfl
      intro y hy
      exact P.flow_col n y (hs hy)

def slice (A : Finset α) (n : ℕ) : Finset α := A ∩ P.layer n

def reached (A : Finset α) : ℕ → Finset α
  | 0 => P.slice A 0
  | n+1 => P.slice A (n+1) ∪ P.shadow n (reached A n)

theorem reached_sub (A : Finset α) (n : ℕ) : P.reached A n⊆P.layer n := by
  cases n with
  | zero =>
    intro x hx
    exact (mem_inter.mp hx).2
  | succ n =>
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (mem_inter.mp hx).2
    · exact ((P.mem_shadow).1 hx).1

theorem reached_origin (A : Finset α) (n : ℕ) :
    ∀ x∈P.reached A n, ∃ a∈A, P.rank a≤n ∧ a≤x := by
  induction n with
  | zero =>
    intro x hx
    have hh := mem_inter.mp hx
    exact ⟨x,hh.1,by simp [(P.mem_layer _ _).1 hh.2],le_rfl⟩
  | succ n ih =>
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · have hh := mem_inter.mp hx
      exact ⟨x,hh.1,by simp [(P.mem_layer _ _).1 hh.2],le_rfl⟩
    · obtain ⟨_,y,hy,hyx⟩ := (P.mem_shadow).1 hx
      obtain ⟨a,ha,har,hay⟩ := ih y hy
      exact ⟨a,ha,har.trans (Nat.le_succ n),hay.trans hyx⟩

theorem slice_disjoint_shadow (A : Finset α)
    (hA : ∀ a∈A,∀ b∈A,a≤b→a=b) (n : ℕ) :
    Disjoint (P.slice A (n+1)) (P.shadow n (P.reached A n)) := by
  apply disjoint_left.2
  intro x hx hy
  have hh := mem_inter.mp hx
  obtain ⟨_,y,hy',hyx⟩ := (P.mem_shadow).1 hy
  obtain ⟨a,ha,har,hay⟩ := P.reached_origin A n y hy'
  have he := hA a ha x hh.1 (hay.trans hyx)
  have hr := (P.mem_layer _ _).1 hh.2
  rw [he,hr] at har
  omega

theorem slice_mass_bound (A : Finset α) (H : ℝ) (hH : ∀ n,P.mass n≤H) (n : ℕ) :
    (∑ x∈P.slice A n,P.weight x)/H≤P.normMass n (P.slice A n) := by
  unfold normMass
  exact div_le_div_of_nonneg_left (sum_nonneg fun x _ => (P.weight_pos x).le)
    (P.mass_positive n) (hH n)

theorem reached_mass_lower (A : Finset α) (hA : ∀ a∈A,∀ b∈A,a≤b→a=b)
    (H : ℝ) (hH : ∀ n,P.mass n≤H) (n : ℕ) :
    (∑ x∈A.filter (fun x=>P.rank x≤n),P.weight x)/H≤P.normMass n (P.reached A n) := by
  have hh : 0<H := (P.mass_positive 0).trans_le (hH 0)
  induction n with
  | zero =>
    have he : A.filter (fun x=>P.rank x≤0)=P.slice A 0 := by
      ext x
      simp [slice,P.mem_layer]
    rw [he]
    exact P.slice_mass_bound A H hH 0
  | succ n ih =>
    have he : A.filter (fun x=>P.rank x≤n+1) =
        P.slice A (n+1) ∪ A.filter (fun x=>P.rank x≤n) := by
      ext x
      by_cases hx : x∈A <;> simp [mem_filter,mem_union,slice,mem_inter,P.mem_layer,hx]; omega
    have hd : Disjoint (P.slice A (n+1)) (A.filter (fun x=>P.rank x≤n)) := by
      apply disjoint_left.2
      intro x hx hy
      have hh := (P.mem_layer _ _).1 (mem_inter.mp hx).2
      have hh' := (mem_filter.mp hy).2
      omega
    rw [he,sum_union hd,add_div]
    calc
      _ ≤ P.normMass (n+1) (P.slice A (n+1)) + P.normMass n (P.reached A n) :=
        add_le_add (P.slice_mass_bound A H hH (n+1)) ih
      _ ≤ P.normMass (n+1) (P.slice A (n+1)) +
          P.normMass (n+1) (P.shadow n (P.reached A n)) :=
        add_le_add le_rfl (P.shadow_bound n _ (P.reached_sub A n))
      _ = P.normMass (n+1) (P.reached A (n+1)) := by
        rw [reached,normMass,normMass,normMass,
          sum_union (P.slice_disjoint_shadow A hA n),add_div]

theorem antichain_mass_le (A : Finset α) (hA : ∀ a∈A,∀ b∈A,a≤b→a=b)
    (H : ℝ) (hH : ∀ n,P.mass n≤H) : (∑ x∈A,P.weight x)≤H := by
  have hpos : 0<H := (P.mass_positive 0).trans_le (hH 0)
  let n := A.sup P.rank
  have he : A.filter (fun x=>P.rank x≤n)=A :=
    filter_true_of_mem (fun x hx => le_sup hx)
  have h := P.reached_mass_lower A hA H hH n
  rw [he] at h
  have hh : P.normMass n (P.reached A n)≤1 := by
    unfold normMass
    apply (div_le_iff₀ (P.mass_positive n)).2
    rw [one_mul]
    exact sum_le_sum_of_subset_of_nonneg (P.reached_sub A n)
      (fun x _ _ => (P.weight_pos x).le)
  exact (div_le_iff₀ hpos).1 (h.trans hh) |>.trans_eq (one_mul H)

end Normal
end
end Kucheriaviy.WeightedSperner
