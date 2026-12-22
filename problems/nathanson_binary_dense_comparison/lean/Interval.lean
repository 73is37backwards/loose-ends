module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.DivMod
public import Mathlib.Tactic

@[expose] public section

open Finset Function
namespace DenseBinary
noncomputable section

/-- A coprime positive form has an arithmetic progression of bounded solutions.
The width of its scaled feasible interval is the minimum of the two end
distances and the two weighted side lengths. -/
theorem bounded_solutions (u v : ℕ) (hu : 0<u) (hv : 0<v) (hc : Nat.Coprime u v)
    (H t : ℤ) (m : ℕ)
    (ht : (m:ℤ)*u*v≤t) (ht' : (m:ℤ)*u*v≤((u:ℤ)+v)*H-t)
    (hmU : (m:ℤ)*u*v≤(u:ℤ)*H) (hmV : (m:ℤ)*u*v≤(v:ℤ)*H) :
    ∃ a b : Fin m→ℤ, Injective a ∧ Injective b ∧
      ∀ i, 0≤a i ∧ a i≤H ∧ 0≤b i ∧ b i≤H ∧ (u:ℤ)*a i+v*b i=t := by
  have hu' : (0:ℤ)<u := by exact_mod_cast hu
  have hv' : (0:ℤ)<v := by exact_mod_cast hv
  let p : ℤ := (u:ℤ)*v
  have hp : 0<p := mul_pos hu' hv'
  let L : ℤ := max 0 (t-v*H)
  let U : ℤ := min (u*H) t
  have hwidth : L+(m:ℤ)*p≤U := by
    dsimp [L,U,p]
    rw [le_min_iff]
    constructor
    · rw [←max_add_add_right, max_le_iff]
      constructor <;> nlinarith
    · rw [←max_add_add_right,max_le_iff]
      constructor <;> nlinarith
  let x₀ : ℤ := t * Nat.gcdA u v
  let y₀ : ℤ := t * Nat.gcdB u v
  have hbez : (u:ℤ)*x₀+(v:ℤ)*y₀=t := by
    have H := Nat.gcd_eq_gcd_ab u v
    rw [hc.gcd_eq_one] at H
    push_cast at H
    dsimp [x₀,y₀]
    linear_combination -t*H
  let k := ((u:ℤ)*x₀-L)/p
  let x₁ := x₀-v*k
  let y₁ := y₀+u*k
  have hxz : (u:ℤ)*x₁=L+((u:ℤ)*x₀-L)%p := by
    have h := Int.emod_add_ediv_mul ((u:ℤ)*x₀-L) p
    change ((u:ℤ)*x₀-L)%p+k*p=(u:ℤ)*x₀-L at h
    dsimp [x₁,p] at *
    nlinarith
  let a : Fin m→ℤ := fun i=>x₁+v*(i.val:ℤ)
  let b : Fin m→ℤ := fun i=>y₁-u*(i.val:ℤ)
  have ha : Injective a := by
    intro i j h
    change x₁+v*(i.val:ℤ)=x₁+v*(j.val:ℤ) at h
    apply Fin.ext
    have H : (i.val:ℤ)=(j.val:ℤ) := mul_left_cancel₀ (ne_of_gt hv') (add_left_cancel h)
    exact_mod_cast H
  have hb : Injective b := by
    intro i j h
    change y₁-u*(i.val:ℤ)=y₁-u*(j.val:ℤ) at h
    apply Fin.ext
    have H : (i.val:ℤ)=(j.val:ℤ) := mul_left_cancel₀ (ne_of_gt hu') (sub_right_inj.mp h)
    exact_mod_cast H
  refine ⟨a,b,ha,hb,?_⟩
  intro i
  have hi : (i.val:ℤ)+1≤m := by exact_mod_cast i.isLt
  have hmul := mul_le_mul_of_nonneg_right hi hp.le
  have hr₀ := Int.emod_nonneg ((u:ℤ)*x₀-L) (ne_of_gt hp)
  have hr₁ := Int.emod_lt_of_pos ((u:ℤ)*x₀-L) hp
  have hz : (u:ℤ)*a i=L+((u:ℤ)*x₀-L)%p+p*(i.val:ℤ) := by
    dsimp [a,p] at *
    nlinarith
  have hz₀ : L≤(u:ℤ)*a i := by
    rw [hz]
    have hmul : 0≤p*(i.val:ℤ) := by positivity
    omega
  have hz₁ : (u:ℤ)*a i≤U := by
    rw [hz]
    nlinarith
  have heq : (u:ℤ)*a i+v*b i=t := by
    dsimp [a,b,x₁,y₁]
    linear_combination hbez
  have hL₀ : 0≤L := le_max_left _ _
  have hL₁ : t-v*H≤L := le_max_right _ _
  have hU₀ : U≤u*H := min_le_left _ _
  have hU₁ : U≤t := min_le_right _ _
  refine ⟨?_,?_,?_,?_,heq⟩
  · exact nonneg_of_mul_nonneg_right (hL₀.trans hz₀) hu'
  · exact le_of_mul_le_mul_left (hz₁.trans hU₀) hu'
  · apply nonneg_of_mul_nonneg_right _ hv'
    nlinarith [hz₁.trans hU₁]
  · apply le_of_mul_le_mul_left _ hv'
    nlinarith [hL₁.trans hz₀]

/-- The box has at least floor(width/(uv)) solutions, with no repeated
first coordinate and no repeated second coordinate. -/
theorem bounded_solutions_floor (u v : ℕ) (hu : 0<u) (hv : 0<v) (hc : Nat.Coprime u v)
    (H t : ℤ) (hH : 0≤H) (ht : 0≤t) (ht' : t≤((u:ℤ)+v)*H) :
    let W := min (min t (((u:ℤ)+v)*H-t)) (min ((u:ℤ)*H) ((v:ℤ)*H))
    let m := (W / ((u:ℤ)*v)).toNat
    ∃ a b : Fin m→ℤ, Injective a ∧ Injective b ∧
      ∀ i, 0≤a i ∧ a i≤H ∧ 0≤b i ∧ b i≤H ∧ (u:ℤ)*a i+v*b i=t := by
  let W := min (min t (((u:ℤ)+v)*H-t)) (min ((u:ℤ)*H) ((v:ℤ)*H))
  let p := (u:ℤ)*v
  let m := (W/p).toNat
  have hu' : (0:ℤ)<u := by exact_mod_cast hu
  have hv' : (0:ℤ)<v := by exact_mod_cast hv
  have hp : 0<p := mul_pos hu' hv'
  have hW : 0≤W := by dsimp [W]; exact le_min (le_min ht (sub_nonneg.mpr ht')) (le_min (mul_nonneg hu'.le hH) (mul_nonneg hv'.le hH))
  have hm : (m:ℤ)=W/p := Int.toNat_of_nonneg (Int.ediv_nonneg hW hp.le)
  have hmp : (m:ℤ)*u*v≤W := by
    rw [mul_assoc,hm]
    exact Int.ediv_mul_le W (ne_of_gt hp)
  exact bounded_solutions u v hu hv hc H t m
    (hmp.trans (min_le_left _ _ |>.trans (min_le_left _ _)))
    (hmp.trans (min_le_left _ _ |>.trans (min_le_right _ _)))
    (hmp.trans (min_le_right _ _ |>.trans (min_le_left _ _)))
    (hmp.trans (min_le_right _ _ |>.trans (min_le_right _ _)))


/-- Every integer away from the fringes by uv is represented in the box. -/
theorem interval_full (u v : ℕ) (hu : 0<u) (hv : 0<v) (hc : Nat.Coprime u v)
    (H t : ℤ) (ht : (u:ℤ)*v≤t) (ht' : t≤((u:ℤ)+v)*H-u*v)
    (hH : (u:ℤ)≤H ∧ (v:ℤ)≤H) :
    ∃ a b : ℤ, 0≤a ∧ a≤H ∧ 0≤b ∧ b≤H ∧ u*a+v*b=t := by
  have hu' : (0:ℤ)<u := by exact_mod_cast hu
  have hv' : (0:ℤ)<v := by exact_mod_cast hv
  obtain ⟨a,b,_,_,hab⟩ := bounded_solutions u v hu hv hc H t 1
    (by simpa using ht) (by push_cast; nlinarith) (by push_cast; nlinarith) (by push_cast; nlinarith)
  exact ⟨a 0,b 0,hab 0⟩

/-- Complete residue patterns lift to a full weighted interval in repeated blocks.
A matching residue pair i,j is enough for the integer target t. -/
theorem residue_block_lift (u v : ℕ) (hu : 0<u) (hv : 0<v) (hc : Nat.Coprime u v)
    (q M i j t : ℤ) (hq : 0<q) (hM : (u:ℤ)≤M-1 ∧ (v:ℤ)≤M-1)
    (hi : 0 ≤ i ∧ i < q) (hj : 0 ≤ j ∧ j < q)
    (hdiv : q ∣ t-((u:ℤ)*i+v*j))
    (ht : q*((u:ℤ)*v+u+v)≤t)
    (ht' : t≤((u:ℤ)+v)*(q*M-1)-q*((u:ℤ)*v+u+v)) :
    ∃ x y : ℤ, 0≤x ∧ x≤q*M-1 ∧ 0≤y ∧ y≤q*M-1 ∧
      q ∣ x-i ∧ q ∣ y-j ∧ (u:ℤ)*x+v*y=t := by
  have hu' : (0:ℤ)<u := by exact_mod_cast hu
  have hv' : (0:ℤ)<v := by exact_mod_cast hv
  obtain ⟨T,hT⟩ := hdiv
  have hlo : (u:ℤ)*v≤T := by
    apply le_of_mul_le_mul_left _ hq
    have hi' := mul_le_mul_of_nonneg_left (show i≤q-1 by omega) hu'.le
    have hj' := mul_le_mul_of_nonneg_left (show j≤q-1 by omega) hv'.le
    nlinarith
  have hup : T≤((u:ℤ)+v)*(M-1)-u*v := by
    apply le_of_mul_le_mul_left _ hq
    have hi' : 0≤(u:ℤ)*i := mul_nonneg hu'.le hi.1
    have hj' : 0≤(v:ℤ)*j := mul_nonneg hv'.le hj.1
    nlinarith
  obtain ⟨a,b,ha₀,ha₁,hb₀,hb₁,heq⟩ := interval_full u v hu hv hc (M-1) T hlo hup hM
  refine ⟨i+q*a,j+q*b,?_,?_,?_,?_,?_,?_,?_⟩
  · exact add_nonneg hi.1 (mul_nonneg hq.le ha₀)
  · have H := mul_le_mul_of_nonneg_left ha₁ hq.le
    nlinarith
  · exact add_nonneg hj.1 (mul_nonneg hq.le hb₀)
  · have H := mul_le_mul_of_nonneg_left hb₁ hq.le
    nlinarith
  · exact ⟨a,by ring⟩
  · exact ⟨b,by ring⟩
  · linear_combination -hT+q*heq


#print axioms bounded_solutions
#print axioms bounded_solutions_floor
#print axioms interval_full
#print axioms residue_block_lift
end
end DenseBinary
