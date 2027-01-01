module
public import problems.erdos_nathanson_minimal_representations.lean.Parameters
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section
namespace MinimalBasis.Tags

abbrev count (R k : ℕ) := (2*R+1)*k

noncomputable def enc (R k : ℕ) : (Fin (2*R+1) × Fin k) ≃ Fin (count R k) :=
  Fintype.equivFinOfCardEq (by simp [count])

noncomputable def row {R k : ℕ} (i : Fin (count R k)) : ℕ := ((enc R k).symm i).1.val

theorem row_le {R k : ℕ} (i : Fin (count R k)) : row i ≤ 2*R :=
  Nat.le_of_lt_succ ((enc R k).symm i).1.isLt

theorem row_enc {R k : ℕ} (d : Fin (2*R+1)) (l : Fin k) :
    row (enc R k (d,l)) = d.val := by simp [row]

noncomputable def smallTerm (a c R k : ℕ) (i : Fin (count R k)) : ℕ :=
  if row i = R then a else c

noncomputable def v (a c R k : ℕ) (i : Fin (count R k)) : ℕ :=
  if row i = R then a else c+R-row i

theorem v_eq {a c R k : ℕ} (i : Fin (count R k)) (hc : R ≤ c) :
    v a c R k i + row i = smallTerm a c R k i + R := by
  have := row_le i
  unfold v smallTerm; split <;> omega

theorem v_le {a c R k : ℕ} (i : Fin (count R k)) (ha : a ≤ c) :
    v a c R k i ≤ c+R := by unfold v; split <;> omega

noncomputable def holes (a c R k D : ℕ) : Finset ℕ :=
  (((Finset.range (2*R+1)).erase R).image (fun u => c+R-u)) ∪
  (((Finset.univ : Finset (Fin (count R k))).product (Finset.Icc 1 (count R k))).image
    (fun p => v a c R k p.1 + p.2*D))

theorem earlier {a c R k D : ℕ} (i j : Fin (count R k)) (hji : j < i) :
    v a c R k i + (i.val-j.val)*D ∈ holes a c R k D := by
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨(i,i.val-j.val), ?_, rfl⟩
  have := i.isLt
  have : j.val < i.val := hji
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩

theorem slot {a c R k D : ℕ} (i : Fin (count R k)) :
    v a c R k i = a ∨ v a c R k i ∈ holes a c R k D := by
  by_cases he : row i = R
  · exact Or.inl (by simp [v,he])
  · apply Or.inr; apply Finset.mem_union_left; apply Finset.mem_image.mpr
    exact ⟨row i, Finset.mem_erase.mpr ⟨he, Finset.mem_range.mpr (by have := row_le i; omega)⟩,
      by simp [v,he]⟩

theorem bounds {a c R k D x : ℕ} (hx : x ∈ holes a c R k D)
    (ha : a ≤ c) (hc : R ≤ c) (hD : c + R < D) :
    c-R ≤ x ∧ x ≤ c+R+count R k * D ∧ x ≠ c := by
  rcases Finset.mem_union.mp hx with hx|hx
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hu
    have := Finset.mem_range.mp hr
    omega
  · obtain ⟨⟨i,m⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
    change 1 ≤ m at hm1
    change m ≤ count R k at hm2
    dsimp only at *
    have hlo := Nat.mul_le_mul_right D hm1
    have hhi := Nat.mul_le_mul_right D hm2
    simp only [Nat.one_mul] at hlo
    have := v_le i (a:=a) (c:=c) ha
    omega

theorem card_bound (a c R k D : ℕ) :
    (holes a c R k D).card ≤ (2*R+1) + count R k * count R k := by
  unfold holes
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add
  · apply Finset.card_image_le.trans
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)
  · apply Finset.card_image_le.trans
    simp [Nat.card_Icc]

end MinimalBasis.Tags
