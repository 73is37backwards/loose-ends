module
public import problems.calbet_zero_link_turan.lean.OrderedDet
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

namespace SignedDaisies
open Finset Filter
open scoped BigOperators Topology Classical

noncomputable def fullRankFraction (r : ℕ) : ℝ :=
  ∏ i ∈ range r, (1 - (1/3:ℝ)^(i+1))

private theorem tail_product_bound (k : ℕ) :
    5/6 + (1/3:ℝ)^k / 6 ≤ ∏ i ∈ range k, (1 - (1/3:ℝ)^(i+2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [prod_range_succ]
    have hp : 0 ≤ (1/3:ℝ)^k := by positivity
    have hp' : (1/3:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hfactor : 0 ≤ 1-(1/3:ℝ)^(k+2) := by
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have hmul := mul_le_mul_of_nonneg_right ih hfactor
    have hsq := mul_le_mul_of_nonneg_right hp' hp
    rw [pow_succ (1/3:ℝ) k]
    rw [pow_add] at hmul ⊢
    norm_num at hmul ⊢
    nlinarith

theorem fullRankFraction_ge (r : ℕ) (hr : 1≤r) :
    5/9 ≤ fullRankFraction r := by
  cases r with
  | zero => omega
  | succ k =>
    rw [fullRankFraction,prod_range_succ']
    have htail := tail_product_bound k
    have hp : 0 ≤ (1/3:ℝ)^k := by positivity
    simp only [Nat.zero_add,pow_one]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right htail (show (0:ℝ)≤2/3 by norm_num)]

private theorem zmod3_cases : ∀ z:ZMod 3,z≠0 → z=1 ∨ z=2 := by decide

def NonzeroEdges {n:ℕ} (r:ℕ) (D:Finset (Fin n)→ZMod 3) : Finset (Finset (Fin n)) :=
  (univ.powersetCard r).filter (fun S=>D S≠0)

/-- At least half of all nonzero minors have one fixed nonzero sign. -/
theorem signed_density_pigeonhole {n r:ℕ} (D:Finset (Fin n)→ZMod 3) :
    ∃ c:ZMod 3,c≠0 ∧ ((NonzeroEdges r D).card:ℝ)/2 ≤ (SignedEdges r D c).card := by
  classical
  have he : NonzeroEdges r D = SignedEdges r D 1 ∪ SignedEdges r D 2 := by
    ext S
    simp only [NonzeroEdges,SignedEdges,mem_filter,mem_union]
    constructor
    · rintro ⟨hS,hD⟩
      rcases zmod3_cases (D S) hD with h|h
      · exact Or.inl ⟨hS,h⟩
      · exact Or.inr ⟨hS,h⟩
    · rintro (⟨hS,hD⟩|⟨hS,hD⟩)
      · exact ⟨hS,by rw [hD]; decide⟩
      · exact ⟨hS,by rw [hD]; decide⟩
  have hd : Disjoint (SignedEdges r D 1) (SignedEdges r D 2) := by
    apply disjoint_left.mpr
    intro S h1 h2
    have H1: D S=1 := (mem_filter.mp h1).2
    have H2: D S=2 := (mem_filter.mp h2).2
    exact (by decide : (1:ZMod 3)≠2) (H1.symm.trans H2)
  have hc : (NonzeroEdges r D).card = (SignedEdges r D 1).card+(SignedEdges r D 2).card := by
    rw [he,card_union_of_disjoint hd]
  have hc' : ((NonzeroEdges r D).card:ℝ) = (SignedEdges r D 1).card+(SignedEdges r D 2).card := by
    exact_mod_cast hc
  by_cases h:((NonzeroEdges r D).card:ℝ)/2 ≤ (SignedEdges r D 1).card
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,by linarith⟩

/-- Abstract finite average. The input is a bound for the fraction of all
labelings on which a single prescribed r-set has nonzero determinant. -/
theorem average_nonzero_density {n r:ℕ} {A:Type*} [Fintype A] [Nonempty A]
    (D:A→Finset (Fin n)→ZMod 3)
    (hcount : ∀ S∈(univ : Finset (Fin n)).powersetCard r,
      (5/9:ℝ)*Fintype.card A ≤
        ((univ : Finset A).filter (fun v=>D v S≠0)).card) :
    ∃ v:A, (5/9:ℝ)*n.choose r ≤ (NonzeroEdges r (D v)).card := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard r
  let W := (univ : Finset A)
  have hsum : ∑ v∈W, ((NonzeroEdges r (D v)).card:ℝ) =
      ∑ S∈T, (((W.filter (fun v=>D v S≠0)).card):ℝ) := by
    simp only [NonzeroEdges]
    simp_rw [←Finset.sum_boole]
    exact Finset.sum_comm
  have hT : T.card = n.choose r := by simp [T,card_powersetCard]
  have hlower : (W.card:ℝ)*((5/9:ℝ)*n.choose r) ≤
      ∑ v∈W, ((NonzeroEdges r (D v)).card:ℝ) := by
    rw [hsum]
    calc
      _ = ∑ S∈T, ((5/9:ℝ)*Fintype.card A) := by
        simp [W,hT]
        ring
      _ ≤ _ := sum_le_sum (fun S hS=>hcount S hS)
  by_contra! h
  have hlt : ∑ v∈W, ((NonzeroEdges r (D v)).card:ℝ) <
      ∑ _v∈W, (5/9:ℝ)*n.choose r :=
    sum_lt_sum_of_nonempty (by simp [W]) (fun v _=>h v)
  simp only [sum_const,nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hlower) hlt


/-- Restrict to the sorted r vertices of S and then to its complement.
The first component is written as a matrix with the vertex indexing columns. -/
noncomputable def splitLabels {n r:ℕ} (S:Finset (Fin n)) (h:S.card=r) :
    (Fin n→Fin r→ZMod 3) ≃
      Matrix (Fin r) (Fin r) (ZMod 3) × ({i:Fin n // i∉S}→Fin r→ZMod 3) where
  toFun V := (fun i j=>V (S.orderEmbOfFin h j) i,fun i=>V i)
  invFun W v i := if hv:v∈S then W.1 i ((S.orderIsoOfFin h).symm ⟨v,hv⟩) else W.2 ⟨v,hv⟩ i
  left_inv V := by
    funext v i
    by_cases hv:v∈S
    · simp [hv,←coe_orderIsoOfFin_apply]
    · simp [hv]
  right_inv W := by
    apply Prod.ext
    · funext i j
      change (if hv : S.orderEmbOfFin h j ∈ S then W.1 i
        ((S.orderIsoOfFin h).symm ⟨S.orderEmbOfFin h j,hv⟩)
          else W.2 ⟨S.orderEmbOfFin h j,hv⟩ i) = W.1 i j
      rw [dite_eq_left (S.orderEmbOfFin_mem h j)]
      have hs : (⟨S.orderEmbOfFin h j,S.orderEmbOfFin_mem h j⟩ : S) =
          S.orderIsoOfFin h j := Subtype.ext rfl
      rw [hs]
      simp
    · funext v i
      change (if hv : (v:Fin n)∈S then W.1 i
        ((S.orderIsoOfFin h).symm ⟨v,hv⟩) else W.2 ⟨v,hv⟩ i) = W.2 v i
      rw [dite_eq_right v.property]

/-- Fixed published counting formula for nonsingular r×r matrices over F3:
the fraction is the product over j=1,...,r of 1−3^(-j).
This is only the ordinary finite-field enumeration, not a density or
forbidden-subgraph premise. -/
def FullRankCountInput : Prop :=
  ∀ r:ℕ,
    (Fintype.card {M:Matrix (Fin r) (Fin r) (ZMod 3) // Matrix.det M≠0}:ℝ) =
      (Fintype.card (Matrix (Fin r) (Fin r) (ZMod 3)):ℝ)*fullRankFraction r

theorem fixed_minor_count (hcount:FullRankCountInput) {n r:ℕ}
    (S:Finset (Fin n)) (h:S.card=r) :
    (((univ : Finset (Fin n→Fin r→ZMod 3)).filter (fun V=>orderedDet V S≠0)).card:ℝ) =
      (Fintype.card (Fin n→Fin r→ZMod 3):ℝ)*fullRankFraction r := by
  classical
  let e:=splitLabels S h
  let M:=Matrix (Fin r) (Fin r) (ZMod 3)
  let R:Type:= {i:Fin n // i∉S}→Fin r→ZMod 3
  have he (V:Fin n→Fin r→ZMod 3) : orderedDet V S = Matrix.det (e V).1 :=
    orderedDet_card V S h
  let es : {V:Fin n→Fin r→ZMod 3 // orderedDet V S≠0} ≃
      {W:M // Matrix.det W≠0} × R :=
    { toFun := fun V=> (⟨(e V).1,by rw [←he V]; exact V.property⟩,(e V).2)
      invFun := fun W=>⟨e.symm (W.1,W.2),by rw [he,e.apply_symm_apply]; exact W.1.property⟩
      left_inv := by
        intro V
        apply Subtype.ext
        exact e.symm_apply_apply V
      right_inv := by
        intro W
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Prod.fst (e.apply_symm_apply (W.1,W.2))
        · change (e (e.symm (W.1,W.2))).2 = W.2
          exact congrArg Prod.snd (e.apply_symm_apply (W.1,W.2)) }
  have hc:=Fintype.card_congr es
  have hec:=Fintype.card_congr e
  rw [Fintype.card_prod] at hc hec
  rw [←Fintype.card_subtype]
  calc
    _ = (Fintype.card {W:M // Matrix.det W≠0}:ℝ)*Fintype.card R := by exact_mod_cast hc
    _ = _ := by
      rw [hcount r]
      rw [hec,Nat.cast_mul]
      ring

theorem signed_minor_dense (hcount:FullRankCountInput) (n r:ℕ) (hr:1≤r) :
    ∃ (V:Fin n→Fin r→ZMod 3) (c:ZMod 3),
      c≠0 ∧ (5/18:ℝ)*n.choose r ≤ (SignedEdges r (orderedDet V) c).card := by
  obtain ⟨V,hV⟩ := average_nonzero_density (fun (V:Fin n→Fin r→ZMod 3) S=>orderedDet V S)
    (fun S hS=>by
      rw [fixed_minor_count hcount S (mem_powersetCard.mp hS).2]
      have H := mul_le_mul_of_nonneg_left (fullRankFraction_ge r hr)
        (show 0≤(Fintype.card (Fin n→Fin r→ZMod 3):ℝ) by positivity)
      linarith)
  obtain ⟨c,hc,hd⟩ := signed_density_pigeonhole (r:=r) (orderedDet V)
  exact ⟨V,c,hc,by linarith⟩

/-- Literal maximum admissible density on n vertices. -/
noncomputable def extremalDensity (n r:ℕ) : ℝ :=
  ((univ : Finset (Finset (Fin n))).powerset.filter
    (fun E=> E ⊆ (univ : Finset (Fin n)).powersetCard r ∧ ¬ B3Copy r E)).sup
      (fun E=>E.card) / (n.choose r:ℝ)

theorem extremalDensity_lower {n r:ℕ} (h:n≥r)
    (D: Finset (Fin n)→ZMod 3) (c:ZMod 3)
    (hfree:¬ B3Copy r (SignedEdges r D c))
    (hd:(5/18:ℝ)*n.choose r ≤ (SignedEdges r D c).card) :
    5/18 ≤ extremalDensity n r := by
  classical
  have hp : 0 < (n.choose r:ℝ) := by exact_mod_cast Nat.choose_pos h
  rw [extremalDensity,le_div_iff₀ hp]
  exact hd.trans (by
    exact_mod_cast
      (le_sup (s:=(univ : Finset (Finset (Fin n))).powerset.filter
        (fun E=> E ⊆ (univ : Finset (Fin n)).powersetCard r ∧ ¬ B3Copy r E))
        (f:=fun E=>E.card)
        (b:=SignedEdges r D c)
        (by
          apply mem_filter.mpr
          refine ⟨by simp,?_,hfree⟩
          exact filter_subset _ _)))

theorem limit_density_lower (r:ℕ) (p:ℝ)
    (hbound : ∀ n≥r, (5/18:ℝ)≤extremalDensity n r)
    (hlim : Tendsto (fun n=>extremalDensity n r) atTop (𝓝 p)) :
    5/18 ≤ p :=
  ge_of_tendsto hlim ((eventually_ge_atTop r).mono (fun n hn=>hbound n hn))

#print axioms fullRankFraction_ge
#print axioms signed_density_pigeonhole
#print axioms average_nonzero_density
#print axioms fixed_minor_count
#print axioms signed_minor_dense
#print axioms extremalDensity_lower
#print axioms limit_density_lower

end SignedDaisies
