module
public import problems.balanced_beta_designs.lean.QuotientBound

@[expose] public section

namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators

private theorem qb_shifted_subsolution {k R : ℕ} (hk : R≤k) (hR : 0<R)
    {θ : ℚ} (hθ : θ<(k:ℚ)^2) {f : Fin (R+1)→ℚ} (hf : f≠0)
    (he : ∀ i, (Q k R *ᵥ f) i=θ*f i) :
    ∃ g : Fin (R+1)→ℚ, g (qbLast R)=0 ∧ (∃ i, 0<g i) ∧
      ∀ i, θ*g i≤(Q k R *ᵥ g) i := by
  let L : Fin (R+1) := qbLast R
  have build (v : Fin (R+1)→ℚ)
      (hev : ∀ i, (Q k R *ᵥ v) i=θ*v i) (hL : 0≤v L)
      (hp : ∃ i, v i<v L) :
      ∃ g : Fin (R+1)→ℚ, g L=0 ∧ (∃ i,0<g i) ∧
        ∀ i, θ*g i≤(Q k R *ᵥ g) i := by
    let g : Fin (R+1) → ℚ := fun i => v L-v i
    refine ⟨g,by simp [g],?_,?_⟩
    · obtain ⟨i,hi⟩ := hp
      exact ⟨i,sub_pos.mpr hi⟩
    · intro i
      have hh := hev i
      rw [qb_mulVec_row] at hh ⊢
      have hs := qb_row_sum hk hR i
      simp only [g]
      have hnon := mul_nonneg (sub_nonneg.mpr (le_of_lt hθ)) hL
      nlinarith [congrArg (fun z : ℚ => z*v L) hs]
  have pos_build (v : Fin (R+1)→ℚ)
      (hev : ∀ i, (Q k R *ᵥ v) i=θ*v i) (hvL : 0<v L) :
      ∃ g : Fin (R+1)→ℚ, g L=0 ∧ (∃ i,0<g i) ∧
        ∀ i, θ*g i≤(Q k R *ᵥ g) i := by
    apply build v hev (le_of_lt hvL)
    refine ⟨qbPrev L,?_⟩
    have hh := hev L
    rw [qb_mulVec_row] at hh
    simp only [qbLower,qbDiag,qbUpper,L,qbLast,show R≠0 by omega,ite_false,ite_true,
      zero_mul,add_zero] at hh
    change (k:ℚ)*R * v (qbPrev L) + ((k:ℚ)^2-(k:ℚ)*R)*v L=θ*v L at hh
    have hneg : ((k:ℚ)*R)*(v (qbPrev L)-v L)<0 := by
      have hhneg := mul_neg_of_neg_of_pos (sub_neg.mpr hθ) hvL
      nlinarith
    have hpos : 0<(k:ℚ)*R := by
      have hk' : (0:ℚ)<k := by exact_mod_cast (show 0<k by omega)
      have hR' : (0:ℚ)<R := by exact_mod_cast hR
      positivity
    exact sub_neg.mp (neg_of_mul_neg_right hneg (le_of_lt hpos))
  have neg_eigen : ∀ i, (Q k R *ᵥ (-f)) i=θ*(-f) i := by
    intro i
    have hh := he i
    rw [qb_mulVec_row] at hh ⊢
    simp only [Pi.neg_apply]
    linarith
  rcases lt_trichotomy 0 (f L) with hpos | hz | hneg
  · exact pos_build f he hpos
  · have hnz : ∃ i, f i≠0 := by
      by_contra! h
      exact hf (funext h)
    obtain ⟨i,hi⟩ := hnz
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact build f he (le_of_eq hz) ⟨i,by rw [←hz]; exact hi⟩
    · apply build (-f) neg_eigen
      · change 0≤ -f L
        rw [←hz]; norm_num
      · refine ⟨i,?_⟩
        change -f i < -f L
        rw [←hz]
        linarith
  · exact pos_build (-f) neg_eigen (by change 0< -f L; linarith)

private def qbBoundRow (k R j : ℕ) : ℚ :=
  (j:ℚ)*((k:ℚ)-j+1)+2*(j:ℚ)*((k:ℚ)-j)+
    (if j+1<R then ((k:ℚ)-j)*((j:ℚ)+1) else 0)

private theorem qb_nonprincipal_row {k R : ℕ} (hk : R≤k) (hR : 0<R)
    {θ : ℚ} (hθ : θ<(k:ℚ)^2) (hroot : (Q k R).charpoly.IsRoot θ) :
    ∃ j : ℕ, j<R ∧ θ≤qbBoundRow k R j := by
  obtain ⟨f,hf,he⟩ := q_eigenvector_of_root (show 0<k by omega) hroot
  have he' (i : Fin (R+1)) : (Q k R *ᵥ f) i = θ*f i := by
    simpa [Pi.smul_apply,smul_eq_mul] using congrFun he i
  obtain ⟨g,hgL,hgp,hg⟩ := qb_shifted_subsolution hk hR hθ hf he'
  let w : Fin (R+1)→ℚ := fun i=>qbWeight k i.val
  classical
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (R+1)))
    (fun j => g j/w j) Finset.univ_nonempty
  let z : ℚ := g i/w i
  have hw (j : Fin (R+1)) : 0<w j := qb_weight_pos k j.val
  have hz : 0<z := by
    obtain ⟨j,hj⟩ := hgp
    exact lt_of_lt_of_le (div_pos hj (hw j)) (hmax j (Finset.mem_univ _))
  have hm (j : Fin (R+1)) : g j≤z*w j :=
    (div_le_iff₀ (hw j)).mp (hmax j (Finset.mem_univ _))
  have hieq : z*w i = g i := (div_mul_cancel₀ _ (ne_of_gt (hw i)))
  have hiR : i.val<R := by
    have h := i.isLt
    by_contra! h'
    have hil : i=qbLast R := Fin.ext (by simp [qbLast]; omega)
    have hzero : z=0 := by simp [z,hil,hgL]
    linarith
  refine ⟨i.val,hiR,?_⟩
  have hiq : (i:ℚ)<(k:ℚ) := by exact_mod_cast (show i.val<k by omega)
  have hc := qb_coeff_nonneg hk i
  have hleft : qbLower k R i *g (qbPrev i) ≤
      ((i:ℚ)*((k:ℚ)-i+1))*(z*w i) := by
    by_cases h0 : i.val=0
    · have hq : (i:ℚ)=0 := by exact_mod_cast h0
      simp [qbLower,h0]
    · have hcast : ((i.val-1:ℕ):ℚ)=(i:ℚ)-1 :=
        Nat.cast_sub (by omega : (1:ℕ) ≤ i.val)
      have hs := qb_weight_succ (k:=k) (j:=i.val-1) (by omega)
      rw [show i.val-1+1=i.val by omega,hcast] at hs
      have hwp : ((k:ℚ)-i+1)*w i = (i:ℚ)*w (qbPrev i) := by
        change ((k:ℚ)-i+1)*qbWeight k i.val=(i:ℚ)*qbWeight k (i.val-1)
        linarith
      calc
        _ ≤ qbLower k R i*(z*w (qbPrev i)) := mul_le_mul_of_nonneg_left (hm _) hc.1
        _ = _ := by
          simp [qbLower,h0,show i.val≠R by omega]
          calc
            _ = z*(i:ℚ)*((i:ℚ)*w (qbPrev i)) := by ring
            _ = _ := by rw [←hwp]; ring
  have hmid : qbDiag k R i *g i =
      (2*(i:ℚ)*((k:ℚ)-i))*(z*w i) := by
    rw [←hieq]
    simp [qbDiag,show i.val≠R by omega]
  have hright : qbUpper k R i *g (qbNext i) ≤
      (if i.val+1<R then ((k:ℚ)-i)*((i:ℚ)+1) else 0)*(z*w i) := by
    by_cases hni : i.val+1<R
    · have hn : (qbNext i).val=i.val+1 := by simp [qbNext,show i.val+1≤R by omega]
      have hs := qb_weight_succ (k:=k) (j:=i.val) (by omega)
      have hws : ((k:ℚ)-i)*w (qbNext i) = ((i:ℚ)+1)*w i := by simpa [w,hn] using hs
      calc
        _ ≤ qbUpper k R i*(z*w (qbNext i)) := mul_le_mul_of_nonneg_left (hm _) hc.2.2
        _ = _ := by
          simp [qbUpper,show i.val≠R by omega,hni]
          calc
            _ = z*((k:ℚ)-i)*(((k:ℚ)-i)*w (qbNext i)) := by ring
            _ = _ := by rw [hws]; ring
    · have hn : qbNext i=qbLast R := Fin.ext (by simp [qbNext,qbLast]; omega)
      simp [hn,hgL,hni]
  have hsub := hg i
  rw [qb_mulVec_row,←hieq] at hsub
  have hmul : θ*(z*w i)≤qbBoundRow k R i.val*(z*w i) := by
    unfold qbBoundRow
    rw [←hieq] at hmid
    nlinarith only [hleft,hmid,hright,hsub]
  exact le_of_mul_le_mul_right hmul (mul_pos hz (hw i))

theorem q_nonprincipal_bound {k R : ℕ} (hk : R≤k) (hR : 2≤R)
    {θ : ℚ} (hθ : θ<(k:ℚ)^2) (hroot : (Q k R).charpoly.IsRoot θ) :
    θ+(k:ℚ)≤4*((R:ℚ)-1)*k := by
  obtain ⟨j,hj,hb⟩ := qb_nonprincipal_row hk (by omega) hθ hroot
  unfold qbBoundRow at hb
  by_cases h : j+1<R
  · rw [ite_eq_left h] at hb
    have hq : (j:ℚ)+2≤R := by exact_mod_cast (show j+2≤R by omega)
    have hm := mul_nonneg (show 0≤(k:ℚ) by positivity) (show 0≤(R:ℚ)-j-2 by linarith)
    nlinarith [sq_nonneg (j:ℚ)]
  · rw [ite_eq_right h] at hb
    have hh : j+1=R := by omega
    have hq : (R:ℚ)=(j:ℚ)+1 := by exact_mod_cast hh.symm
    rw [hq]
    have hj' : (1:ℚ)≤j := by exact_mod_cast (show 1≤j by omega)
    nlinarith [mul_nonneg (show 0≤(k:ℚ) by positivity) (sub_nonneg.mpr hj'),
      mul_nonneg (show 0≤(j:ℚ) by positivity) (sub_nonneg.mpr hj')]

theorem q_nonprincipal_three_bound {k : ℕ} (hk : 3≤k)
    {θ : ℚ} (hθ : θ<(k:ℚ)^2) (hroot : (Q k 3).charpoly.IsRoot θ) :
    θ+(k:ℚ)≤7*k := by
  obtain ⟨j,hj,hb⟩ := qb_nonprincipal_row hk (by omega) hθ hroot
  interval_cases j <;> norm_num [qbBoundRow] at hb <;>
    nlinarith [(show (0:ℚ)≤k by positivity)]

end BalancedBeta
