module
public import problems.hollom_portier_souza_near_critical.lean.FiniteCounting
public import problems.hollom_portier_souza_near_critical.lean.Rectangle
public import problems.hollom_portier_souza_near_critical.lean.RectangleCollision
public import problems.hollom_portier_souza_near_critical.lean.LiHereditary
@[expose] public section

namespace RLONearCritical
open Finset RLOCount RLOCollision
open scoped BigOperators Classical
noncomputable section

abbrev Bits (m:ℕ) := Fin m → Bool

theorem liSum_eq_signedSum {m:ℕ} (u:Fin m→ℝ) (s:Bits m) :
    liSum u s=signedSum u s := rfl

theorem bitSign_li (s:Bool) : bitSign s=liSign s := rfl

theorem signed_sum_negate {m:ℕ} (u:Fin m→ℝ) (s:Bits m) :
    signedSum u (fun i=> !(s i)) = -signedSum u s := by
  unfold signedSum
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  cases h:s i <;> simp [h,bitSign]

def residualX {m:ℕ} (a:Fin m→ℝ) (D:Finset (Fin m)) (p:Bits m×Bool) : ℝ :=
  bitSign p.2-signedSum (liMask D a) p.1

def residualY {m:ℕ} (b:Fin m→ℝ) (D:Finset (Fin m)) (p:Bits m×Bool) : ℝ :=
  signedSum (liMask D b) p.1

def residualGood {m:ℕ} (a b:Fin m→ℝ) (D:Finset (Fin m)) (p:Bits m×Bool) : Prop :=
  residualX a D p ^2+residualY b D p ^2≤1 ∧ |residualY b D p|≤19/20

def perturbGood {m:ℕ} (a b:Fin m→ℝ) (D:Finset (Fin m)) (x y δ:ℝ) (p:Bits m×Bool) : Prop :=
  (x+residualX a D p)^2+(y+residualY b D p)^2≤(1+δ)^2

def negResidualBits (m:ℕ) : (Bits m×Bool)≃(Bits m×Bool) where
  toFun p := (fun i=> !(p.1 i),!p.2)
  invFun p := (fun i=> !(p.1 i),!p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem residual_negX {m:ℕ} (a:Fin m→ℝ) (D:Finset (Fin m)) (p:Bits m×Bool) :
    residualX a D (negResidualBits m p) = -residualX a D p := by
  unfold residualX negResidualBits
  simp only [Equiv.coe_fn_mk]
  rw [signed_sum_negate]
  cases p.2 <;> simp [bitSign] <;> ring

theorem residual_negY {m:ℕ} (b:Fin m→ℝ) (D:Finset (Fin m)) (p:Bits m×Bool) :
    residualY b D (negResidualBits m p) = -residualY b D p := by
  exact signed_sum_negate _ _

theorem mask_sq_bound {m:ℕ} (b:Fin m→ℝ) (D:Finset (Fin m))
    (hmax:∀ i,|b i|≤2/5) (hsum:∑ i,|b i|≤1) :
    ∑ i,(liMask D b i)^2≤2/5 := by
  calc
    _ ≤ ∑ i,(2/5:ℝ)*|b i| := by
      apply sum_le_sum
      intro i _
      by_cases hi:i∈D
      · simp only [liMask,ite_eq_left hi]
        have H:=mul_le_mul_of_nonneg_right (hmax i) (abs_nonneg (b i))
        nlinarith [sq_abs (b i)]
      · simp [liMask,hi]
    _ = (2/5:ℝ)*∑ i,|b i| := by rw [mul_sum]
    _ ≤ _ := by linarith

theorem vertical_bad_count {m:ℕ} (b:Fin m→ℝ) (D:Finset (Fin m))
    (hmax:∀ i,|b i|≤2/5) (hsum:∑ i,|b i|≤1) :
    cnt (fun s:Bits m=>¬ |signedSum (liMask D b) s|≤19/20) ≤
      (160/361:ℝ)*size (Bits m) := by
  have hm:∑ s:Bits m,(signedSum (liMask D b) s)^2
      ≤(2/5:ℝ)*size (Bits m) := by
    rw [signedSum_second_moment]
    unfold size
    have H:=mul_le_mul_of_nonneg_left (mask_sq_bound b D hmax hsum)
      (by positivity:0≤(Fintype.card (Bits m):ℝ))
    linarith
  have hC:cnt (fun s:Bits m=>¬ |signedSum (liMask D b) s|≤19/20)*(19/20:ℝ)^2
      ≤∑ s:Bits m,(signedSum (liMask D b) s)^2 := by
    unfold cnt
    rw [sum_mul]
    apply sum_le_sum
    intro s _
    by_cases h:|signedSum (liMask D b) s|≤19/20
    · simp [h]
      positivity
    · simp only [h,not_false_eq_true,ite_true,one_mul]
      have ht : (19/20:ℝ) < |signedSum (liMask D b) s| := lt_of_not_ge h
      nlinarith [sq_abs (signedSum (liMask D b) s),abs_nonneg (signedSum (liMask D b) s)]
  linarith

theorem residual_good_count {m:ℕ} (a b:Fin m→ℝ) (D:Finset (Fin m))
    (hCount:LiCountingPremise) (hLi:LiConditions a b)
    (hmax:∀ i,|b i|≤2/5) (hsum:∑ i,|b i|≤1) :
    (41/1444:ℝ)*size (Bits m×Bool)≤cnt (residualGood a b D) := by
  let P:Bits m→Prop:=LiAdmissible (liMask D a) (liMask D b)
  let V:Bits m→Prop:=fun s=>|signedSum (liMask D b) s|≤19/20
  have hA:size (Bits m)≤2*cnt P := by
    have H:=li_counting_mask hCount a b D hLi
    unfold liAdmissibleCount at H
    rw [cnt_eq_card]
    unfold size
    exact_mod_cast H
  have hBad:=vertical_bad_count b D hmax hsum
  have hI:=cnt_inter_lower P V
  change cnt (fun s:Bits m=>¬V s)≤(160/361:ℝ)*size (Bits m) at hBad
  have hgood:(41/722:ℝ)*size (Bits m)≤cnt (fun s=>P s∧V s) := by linarith
  have hExists (s:Bits m) (hs:P s∧V s):
      (1/2:ℝ)*size Bool ≤cnt (fun t:Bool=>residualGood a b D (s,t)) := by
    have hP:∃ t:Bool,(liSum (liMask D a) s-liSign t)^2+
         (liSum (liMask D b) s)^2≤1 := hs.1
    obtain ⟨t,ht⟩:=hP
    have hSucc:residualGood a b D (s,t) := by
      refine ⟨?_,hs.2⟩
      simp only [residualX,residualY]
      rw [←liSum_eq_signedSum,←liSum_eq_signedSum,bitSign_li]
      nlinarith
    have h1:1≤cnt (fun t:Bool=>residualGood a b D (s,t)) := by
      unfold cnt
      have hh := single_le_sum (f:=fun t:Bool=>if residualGood a b D (s,t) then (1:ℝ) else 0)
        (s:=univ) (a:=t) (by intro i hi; positivity) (mem_univ t)
      simpa [hSucc] using hh
    simpa [size] using h1
  have hc:=cnt_prod_lower (fun s=>P s∧V s) (residualGood a b D) (1/2) hExists
  have hsize:size (Bits m×Bool)=2*size (Bits m) := by simp [size,Fintype.card_prod,mul_comm]
  rw [hsize]
  have hbool:size Bool=2:=by simp [size]
  rw [hbool] at hc
  linarith

theorem residual_perturb_prob {m:ℕ} (a b:Fin m→ℝ) (D:Finset (Fin m))
    (hCount:LiCountingPremise) (hLi:LiConditions a b)
    (hmax:∀ i,|b i|≤2/5) (hsum:∑ i,|b i|≤1)
    (x y δ:ℝ) (hδ:0<δ) (hd:δ≤1/4) (hx:|x|≤1/1000)
    (hy:|y|≤(1/1000:ℝ)*Real.sqrt δ) :
    (1/100:ℝ)≤prob (perturbGood a b D x y δ) := by
  have hysq:y^2≤(1/1000:ℝ)^2*δ := by
    have H:=mul_le_mul hy hy (abs_nonneg y) (by positivity)
    have hsq:=Real.sq_sqrt hδ.le
    nlinarith [sq_abs y]
  have hG:=residual_good_count a b D hCount hLi hmax hsum
  have hsym:=cnt_symmetry_lower (negResidualBits m) (residualGood a b D)
      (perturbGood a b D x y δ) (by
        intro p hp
        obtain ⟨hNorm,hB⟩:=hp
        have H:=inward_rectangle (residualX a D p) (residualY b D p) x y δ hδ hd hNorm hB hx hysq
        rcases H with H|H
        · exact Or.inl H
        · right
          unfold perturbGood
          rw [residual_negX,residual_negY]
          simpa only [sub_eq_add_neg] using H)
  unfold prob
  apply (le_div_iff₀ (size_pos _)).mpr
  linarith [size_pos (Bits m×Bool)]

#print axioms residual_perturb_prob
end
end RLONearCritical
