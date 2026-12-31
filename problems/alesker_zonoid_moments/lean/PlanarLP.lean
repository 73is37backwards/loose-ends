module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import problems.alesker_zonoid_moments.lean.PlanarTiles
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
open Finset MvPolynomial
open scoped BigOperators
namespace AleskerMoment
noncomputable section

def planarU {m:ℕ} (x s:Fin m→ℝ) (i:Fin m) : Vec 2 :=
  fun j=>if j=0 then x i else x i*s i

def planarEta {m:ℕ} (s:Fin m→ℝ) (I:Finset (Fin m)) : Vec 2 :=
  if h:I.card=2 then
    fun j=>if j=0 then -s (I.orderIsoOfFin h 0).val*s (I.orderIsoOfFin h 1).val
      else s (I.orderIsoOfFin h 0).val+s (I.orderIsoOfFin h 1).val
  else 0

def firstDirection : Vec 2 := fun j=>if j=0 then 1 else 0

theorem planar_pair_order {m:ℕ} (I:Finset (Fin m)) (h:I.card=2) :
    (I.orderIsoOfFin h 0).val<(I.orderIsoOfFin h 1).val :=
  (I.orderIsoOfFin h).strictMono (by decide)

theorem planar_pair_eq {m:ℕ} (I:Finset (Fin m)) (h:I.card=2) :
    I={(I.orderIsoOfFin h 0).val,(I.orderIsoOfFin h 1).val} := by
  apply eq_of_superset_of_card_ge
  · intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl <;> exact Subtype.property _
  · rw [card_pair (planar_pair_order I h).ne,h]

theorem planar_pair_order_pair {m:ℕ} {a b:Fin m} (hab:a<b) :
    ∀ (h:({a,b}:Finset (Fin m)).card=2),
    (({a,b}:Finset (Fin m)).orderIsoOfFin h 0).val=a ∧
    (({a,b}:Finset (Fin m)).orderIsoOfFin h 1).val=b := by
  intro h
  let I:Finset (Fin m):={a,b}
  let l:Fin m:=(I.orderIsoOfFin h 0).val
  let r:Fin m:=(I.orderIsoOfFin h 1).val
  have hl:l∈I:=Subtype.property _
  have hr:r∈I:=Subtype.property _
  have hlr:l<r:=planar_pair_order I h
  change l=a ∧ r=b
  simp only [I,mem_insert,mem_singleton] at hl hr
  rcases hl with h1|h1
  · rcases hr with h2|h2
    · exact (lt_irrefl _ (h1 ▸ h2 ▸ hlr)).elim
    · exact ⟨h1,h2⟩
  · rcases hr with h2|h2
    · rw [h1,h2] at hlr
      exact (not_lt_of_ge hab.le hlr).elim
    · exact (lt_irrefl _ (h1 ▸ h2 ▸ hlr)).elim

theorem planar_basis_det {m:ℕ} (x s:Fin m→ℝ) {I:Finset (Fin m)} (h:I.card=2) :
    basisDet (planarU x s) I =
      x (I.orderIsoOfFin h 0).val*x (I.orderIsoOfFin h 1).val*
        (s (I.orderIsoOfFin h 1).val-s (I.orderIsoOfFin h 0).val) := by
  rw [basisDet,dite_eq_left h]
  change Matrix.det (Matrix.of (fun i j:Fin 2=>planarU x s (I.orderIsoOfFin h j).val i))=_
  rw [Matrix.det_fin_two]
  simp [planarU,Matrix.of_apply]
  ring

theorem planar_lp_bases {m:ℕ} {x s:Fin m→ℝ} (hx:∀ i,0<x i) (hs:StrictMono s) :
    lpBases (planarU x s)=univ.powersetCard 2 := by
  ext I
  simp only [lpBases,mem_filter,mem_powersetCard,subset_univ,true_and]
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    rw [planar_basis_det x s h]
    exact (mul_pos (mul_pos (hx _) (hx _)) (sub_pos.mpr (hs (planar_pair_order I h)))).ne'

theorem planar_full_minors {m:ℕ} {x s:Fin m→ℝ} (hx:∀ i,0<x i) (hs:StrictMono s) :
    ∀ I∈(univ:Finset (Fin m)).powersetCard 2, basisDet (planarU x s) I≠0 := by
  intro I hI
  have H:=hI
  rw [←planar_lp_bases hx hs] at H
  exact (mem_filter.mp H).2

theorem planar_lp_nonempty {m:ℕ} (hm:2≤m) {x s:Fin m→ℝ} (hx:∀ i,0<x i) (hs:StrictMono s) :
    (lpBases (planarU x s)).Nonempty := by
  rw [planar_lp_bases hx hs]
  let a:Fin m:=⟨0,by omega⟩
  let b:Fin m:=⟨1,by omega⟩
  exact ⟨{a,b},mem_powersetCard.mpr ⟨subset_univ _,card_pair (by intro h; have :=congrArg Fin.val h; simp [a,b] at this)⟩⟩

theorem planar_dual_residual {m:ℕ} (x s:Fin m→ℝ) {I:Finset (Fin m)} (h:I.card=2)
    (j:Fin m) :
    dualResidual (planarU x s) (fun i=>x i*(s i)^2) (planarEta s) I j =
      x j*(s j-s (I.orderIsoOfFin h 0).val)*(s j-s (I.orderIsoOfFin h 1).val) := by
  unfold dualResidual dotV planarEta
  rw [dite_eq_left h,Fin.sum_univ_two]
  simp [planarU]
  ring

theorem planar_generic_lp {m:ℕ} {x s:Fin m→ℝ} (hx:∀ i,0<x i) (hs:StrictMono s) :
    genericLPHeights (planarU x s) (fun i=>x i*(s i)^2) (planarEta s) := by
  intro I hI
  rw [planar_lp_bases hx hs] at hI
  have h:= (mem_powersetCard.mp hI).2
  have hpair:=planar_pair_eq I h
  constructor
  · intro i hi
    have H:=planar_dual_residual x s h i
    rw [hpair] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with he|he
    · rw [he,sub_self,mul_zero,zero_mul] at H
      unfold dualResidual at H
      rw [he]
      exact (sub_eq_zero.mp H).symm
    · rw [he,sub_self,mul_zero] at H
      unfold dualResidual at H
      rw [he]
      exact (sub_eq_zero.mp H).symm
  · intro j hj
    have hn0:j≠(I.orderIsoOfFin h 0).val:=fun he=>hj (by rw [he]; exact Subtype.property _)
    have hn1:j≠(I.orderIsoOfFin h 1).val:=fun he=>hj (by rw [he]; exact Subtype.property _)
    rw [planar_dual_residual x s h]
    exact mul_ne_zero (mul_ne_zero (hx j).ne' (sub_ne_zero.mpr (fun he=>hn0 (hs.injective he))))
      (sub_ne_zero.mpr (fun he=>hn1 (hs.injective he)))

theorem planar_lp_sign {m:ℕ} {x s:Fin m→ℝ} (hx:∀ i,0<x i) (hs:StrictMono s)
    {I:Finset (Fin m)} (h:I.card=2) {k:Fin m} (hk:k∉I) :
    realSign (dualResidual (planarU x s) (fun i=>x i*(s i)^2) (planarEta s) I k)=
      if (I.orderIsoOfFin h 0).val<k ∧ k<(I.orderIsoOfFin h 1).val then -1 else 1 := by
  let a:Fin m:=(I.orderIsoOfFin h 0).val
  let b:Fin m:=(I.orderIsoOfFin h 1).val
  have hab:a<b:=planar_pair_order I h
  have hka:k≠a:=fun he=>hk (by rw [he]; exact Subtype.property _)
  have hkb:k≠b:=fun he=>hk (by rw [he]; exact Subtype.property _)
  rw [planar_dual_residual x s h]
  change realSign (x k*(s k-s a)*(s k-s b))=(if a<k ∧ k<b then -1 else 1)
  by_cases H:a<k ∧ k<b
  · have hn:=planar_residual_neg (hx k) (hs H.1) (hs H.2)
    rw [realSign,ite_eq_left hn,ite_eq_left H]
  · have hp:0<x k*(s k-s a)*(s k-s b):=by
      rcases lt_or_gt_of_ne hka with h|h
      · exact planar_residual_pos_left (hx k) (hs h) (hs hab)
      · have hb:b<k:=lt_of_le_of_ne (le_of_not_gt (fun hl=>H ⟨h,hl⟩)) (Ne.symm hkb)
        exact planar_residual_pos_right (hx k) (hs hab) (hs hb)
    rw [realSign,ite_eq_right hp.not_gt,ite_eq_right hp.ne',ite_eq_right H]

theorem planar_first_dot {m:ℕ} (x s:Fin m→ℝ) (i:Fin m) :
    dotV firstDirection (planarU x s i)=x i := by
  simp [dotV,firstDirection,planarU,Fin.sum_univ_two]

theorem planar_lp_sign_product {m:ℕ} {x s:Fin m→ℝ} (hx:∀ i,0<x i) (hs:StrictMono s)
    {I:Finset (Fin m)} (h:I.card=2) :
    (∏ k∈univ\I,realSign (dualResidual (planarU x s) (fun i=>x i*(s i)^2) (planarEta s) I k)) =
    (-1:ℝ)^((I.orderIsoOfFin h 1).val.val-(I.orderIsoOfFin h 0).val.val-1) := by
  let a:Fin m:=(I.orderIsoOfFin h 0).val
  let b:Fin m:=(I.orderIsoOfFin h 1).val
  calc
    _=∏ k∈univ\I,(if a<k ∧ k<b then (-1:ℝ) else 1):=prod_congr rfl fun k hk=>planar_lp_sign hx hs h (mem_sdiff.mp hk).2
    _=∏ k∈Ioo a b,(-1:ℝ):=by
      rw [←prod_filter]
      congr 1
      ext k
      simp only [mem_filter,mem_sdiff,mem_univ,true_and,mem_Ioo]
      rw [planar_pair_eq I h]
      simp only [mem_insert,mem_singleton,not_or]
      constructor
      · exact And.right
      · intro H
        exact ⟨⟨H.1.ne',H.2.ne⟩,H⟩
    _=_:=by simp [Fin.card_Ioo,a,b]

theorem planar_lp_term {m:ℕ} {x s:Fin m→ℝ} (hx:∀ i,0<x i) (hs:StrictMono s)
    {I:Finset (Fin m)} (h:I.card=2) :
    |basisDet (planarU x s) I| *
      (∏ k∈univ\I,realSign (dualResidual (planarU x s) (fun i=>x i*(s i)^2) (planarEta s) I k)*
        dotV firstDirection (planarU x s k)) =
    (∏k:Fin m,x k)*
    ((-1:ℝ)^((I.orderIsoOfFin h 1).val.val-(I.orderIsoOfFin h 0).val.val-1)*
      (s (I.orderIsoOfFin h 1).val-s (I.orderIsoOfFin h 0).val)) := by
  have H:=planar_basis_det x s h
  rw [H,abs_of_pos (mul_pos (mul_pos (hx _) (hx _)) (sub_pos.mpr (hs (planar_pair_order I h))))]
  rw [prod_mul_distrib,planar_lp_sign_product hx hs h]
  simp_rw [planar_first_dot]
  have hpair:∏k∈I,x k=x (I.orderIsoOfFin h 0).val*x (I.orderIsoOfFin h 1).val:=by
    exact (congrArg (fun J:Finset (Fin m)=>∏k∈J,x k) (planar_pair_eq I h)).trans
      (prod_pair (planar_pair_order I h).ne)
  have hprod:=prod_sdiff (f:=x) (subset_univ I)
  rw [hpair] at hprod
  rw [←hprod]
  ring

def planarSlopeScore {m:ℕ} (s:Fin m→ℝ) (I:Finset (Fin m)) : ℝ :=
  if h:I.card=2 then
    (-1:ℝ)^((I.orderIsoOfFin h 1).val.val-(I.orderIsoOfFin h 0).val.val-1)*
      (s (I.orderIsoOfFin h 1).val-s (I.orderIsoOfFin h 0).val)
  else 0

def extendSlope {m:ℕ} (s:Fin m→ℝ) (n:ℕ) : ℝ :=
  if h:n<m then s ⟨n,h⟩ else 0

theorem planar_slope_sum {m:ℕ} (s:Fin m→ℝ) :
    (∑ I∈(univ:Finset (Fin m)).powersetCard 2,planarSlopeScore s I)=
    planarSignedSum (extendSlope s) m := by
  unfold planarSignedSum
  rw [←Finset.sum_sigma (range m) (fun j=>range j) (fun z:Sigma (fun _:ℕ=>ℕ)=> (-1:ℝ)^(z.1-z.2-1)*(extendSlope s z.1-extendSlope s z.2))]
  refine Finset.sum_bij (fun I hI=>
    let h: I.card=2 := (mem_powersetCard.mp hI).2
    (⟨(I.orderIsoOfFin h 1).val.val,(I.orderIsoOfFin h 0).val.val⟩:Sigma (fun _ : ℕ=>ℕ))) ?_ ?_ ?_ ?_
  · intro I hI
    have h: I.card=2:=(mem_powersetCard.mp hI).2
    rw [mem_sigma]
    exact ⟨mem_range.mpr (I.orderIsoOfFin h 1).val.isLt,mem_range.mpr (planar_pair_order I h)⟩
  · intro I hI J hJ he
    have h:I.card=2:=(mem_powersetCard.mp hI).2
    have h':J.card=2:=(mem_powersetCard.mp hJ).2
    have H:=congrArg Sigma.fst he
    have K:=congrArg (fun z:Sigma (fun _:ℕ=>ℕ)=>z.2) he
    change (I.orderIsoOfFin h 1).val.val=(J.orderIsoOfFin h' 1).val.val at H
    change (I.orderIsoOfFin h 0).val.val=(J.orderIsoOfFin h' 0).val.val at K
    rw [planar_pair_eq I h,planar_pair_eq J h',Fin.ext K,Fin.ext H]
  · rintro ⟨j,i⟩ hj
    rw [mem_sigma] at hj
    have hjm:j<m:=mem_range.mp hj.1
    have hij:i<j:=mem_range.mp hj.2
    let a:Fin m:=⟨i,hij.trans hjm⟩
    let b:Fin m:=⟨j,hjm⟩
    have hab:a<b:=hij
    let I:Finset (Fin m):={a,b}
    have h:I.card=2:=card_pair hab.ne
    have hI:I∈(univ:Finset (Fin m)).powersetCard 2:=mem_powersetCard.mpr ⟨subset_univ _,h⟩
    refine ⟨I,hI,?_⟩
    have H:=planar_pair_order_pair hab h
    change (⟨(I.orderIsoOfFin h 1).val.val,(I.orderIsoOfFin h 0).val.val⟩:Sigma (fun _ : ℕ=>ℕ))=⟨j,i⟩
    rw [H.1,H.2]
  · intro I hI
    have h:I.card=2:=(mem_powersetCard.mp hI).2
    unfold planarSlopeScore
    rw [dite_eq_left h]
    simp [extendSlope]

theorem planar_lp_sum_nonneg (r:ℕ) {x s:Fin (2*r)→ℝ} (hx:∀ i,0<x i) (hs:StrictMono s) :
    0≤∑ I∈lpBases (planarU x s), |basisDet (planarU x s) I| *
      (∏ k∈univ\I,realSign (dualResidual (planarU x s) (fun i=>x i*(s i)^2) (planarEta s) I k)*
        dotV firstDirection (planarU x s k)) := by
  rw [planar_lp_bases hx hs]
  have H:
      (∑ I∈(univ:Finset (Fin (2*r))).powersetCard 2, |basisDet (planarU x s) I| *
        (∏ k∈univ\I,realSign (dualResidual (planarU x s) (fun i=>x i*(s i)^2) (planarEta s) I k)*
          dotV firstDirection (planarU x s k))) =
      (∏k:Fin (2*r),x k)*(∑ I∈(univ:Finset (Fin (2*r))).powersetCard 2,planarSlopeScore s I) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro I hI
    have h:I.card=2:=(mem_powersetCard.mp hI).2
    rw [planar_lp_term hx hs h,planarSlopeScore,dite_eq_left h]
  rw [H,planar_slope_sum,planarSignedSum_gaps]
  apply mul_nonneg (prod_nonneg fun i _=>(hx i).le)
  apply sum_nonneg
  intro k hk
  have hk0:2*k<2*r:=by have :=mem_range.mp hk; omega
  have hk1:2*k+1<2*r:=by have :=mem_range.mp hk; omega
  unfold extendSlope
  rw [dite_eq_left hk0,dite_eq_left hk1]
  exact sub_nonneg.mpr (hs.monotone (show (⟨2*k,hk0⟩:Fin (2*r))≤⟨2*k+1,hk1⟩ by change 2*k≤2*k+1; omega))

#print axioms planar_lp_sum_nonneg
#print axioms planar_generic_lp

end
end AleskerMoment
