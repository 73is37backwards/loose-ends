module
public import problems.hollom_portier_souza_near_critical.lean.ChordGeometry
@[expose] public section

namespace RLONearCritical
open Finset
open scoped BigOperators Classical
noncomputable section

/-- The subfamily hypothesis in the original geometric statement, before
any stadium or signing probability is supplied. -/
def LiDisplacement {ι:Type*}[Fintype ι](a b:ι→ℝ):Prop :=
  ∀ J:Finset ι, ((∀ i∈J,0≤b i)∨(∀ i∈J,b i≤0)) →
    0≤(∑ i∈J,|b i|) ∧ (∑ i∈J,|b i|)≤1/2 ∧
    2*(∑ i∈J,a i)≥1-Real.sqrt (1-(2*(∑ i∈J,|b i|))^2)

private theorem li_displacement_neg {ι:Type*}[Fintype ι](a b:ι→ℝ)
    (H:LiDisplacement a b):LiDisplacement a (fun i=>-b i) := by
  intro J hJ
  have K:((∀ i∈J,0≤b i)∨(∀ i∈J,b i≤0)) := by
    rcases hJ with hp|hn
    · right; intro i hi; exact neg_nonneg.mp (hp i hi)
    · left; intro i hi; exact neg_nonpos.mp (hn i hi)
  simpa only [abs_neg] using H J K

private theorem li_sum_abs_total {ι:Type*}[Fintype ι](a b:ι→ℝ)
    (H:LiDisplacement a b) : ∑ i,|b i|≤1 := by
  let P:Finset ι := univ.filter (fun i=>0≤b i)
  let N:Finset ι := univ.filter (fun i=>¬0≤b i)
  have HP:=H P (Or.inl (by intro i hi; exact (mem_filter.mp hi).2))
  have HN:=H N (Or.inr (by intro i hi; exact le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)))
  have HS:(∑ i∈P,|b i|)+(∑ i∈N,|b i|)=∑ i,|b i| :=
    sum_filter_add_sum_filter_not _ _ (fun i=>|b i|)
  linarith [HP.2.1,HN.2.1]

private theorem li_signed_abs_bound {ι:Type*}[Fintype ι](w:ι→ℝ)(σ:ι→Bool):
    |liSum w σ|≤∑ i,|w i| := by
  unfold liSum
  calc
    _ ≤ ∑ i,|liSign (σ i)*w i| := abs_sum_le_sum_abs _ _
    _ = _ := by
      apply sum_congr rfl
      intro i _
      cases hs:σ i <;> simp [liSign]

private theorem li_sum_neg_weight {ι:Type*}[Fintype ι](w:ι→ℝ)(σ:ι→Bool):
    liSum (fun i=>-w i) σ = -liSum w σ := by
  simp [liSum,mul_neg,sum_neg_distrib]

private theorem li_sum_neg_sign {ι:Type*}[Fintype ι](w:ι→ℝ)(σ:ι→Bool):
    liSum w (fun i=> !(σ i)) = -liSum w σ := by
  unfold liSum
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  cases hs:σ i <;> simp [liSign,hs]

/-- A direct rational comparison of the two circular-cap heights. This
allows the stadium conclusion without the shifted absolute-cosine integral. -/
theorem cap_height_compare (z:ℝ)(h0:1/2≤z)(h1:z≤1):
    Real.sqrt (1-(2*z-1)^2)≤Real.sqrt (1-z^2)+3/10 := by
  let t:=Real.sqrt (z*(1-z))
  let u:=Real.sqrt (1-(2*z-1)^2)
  let v:=Real.sqrt (1-z^2)
  have ht0:0≤t:=Real.sqrt_nonneg _
  have hu0:0≤u:=Real.sqrt_nonneg _
  have hv0:0≤v:=Real.sqrt_nonneg _
  have ht:t^2=z*(1-z):=Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hu:u^2=1-(2*z-1)^2:=Real.sq_sqrt (by nlinarith [mul_nonneg (show 0≤1-z by linarith) (show 0≤z by linarith)])
  have hv:v^2=1-z^2:=Real.sq_sqrt (by nlinarith [mul_nonneg (show 0≤1-z by linarith) (show 0≤1+z by linarith)])
  have htu:u≤2*t := (sq_le_sq₀ hu0 (by positivity)).mp (by nlinarith)
  have htv:(7/5:ℝ)*t≤v := (sq_le_sq₀ (by positivity) hv0).mp (by
    nlinarith [sq_nonneg (z-1),mul_nonneg ht0 ht0])
  have htmax:t≤1/2 := (sq_le_sq₀ ht0 (by norm_num)).mp (by nlinarith [sq_nonneg (z-1/2)])
  change u≤v+3/10
  linarith

private theorem li_upper_positive {ι:Type*}[Fintype ι](a b:ι→ℝ)(σ:ι→Bool)
    (ha:∀ i,0≤a i)(hAt:∑ i,a i≤8/5)(H:LiDisplacement a b)
    (hB0:0≤liSum b σ) : liSum a σ≤1+Real.sqrt (1-(liSum b σ)^2) := by
  let A:=liSum a σ
  let B:=liSum b σ
  have hb:|B|≤1 := (li_signed_abs_bound b σ).trans (li_sum_abs_total a b H)
  have hB1:B≤1 := (abs_le.mp hb).2
  have hA:A≤8/5 := calc
    A ≤ |A| := le_abs_self _
    _ ≤ ∑ i,|a i| := li_signed_abs_bound a σ
    _ = ∑ i,a i := by apply sum_congr rfl; intro i _; exact abs_of_nonneg (ha i)
    _ ≤ _ := hAt
  by_cases hsmall:B≤1/2
  · have hV0:0≤1-B^2 := by
      have Hs:=sq_le_sq₀ hB0 (by norm_num:0≤(1/2:ℝ))
      nlinarith [Hs.mpr hsmall]
    have hV:3/4≤Real.sqrt (1-B^2) := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
      have Hs: B^2≤(1/2:ℝ)^2 := (sq_le_sq₀ hB0 (by norm_num)).mpr hsmall
      rw [Real.sq_sqrt hV0]
      nlinarith)
    change A≤1+Real.sqrt (1-B^2)
    linarith
  · let J:Finset ι := univ.filter (fun i=>σ i=false ∧ b i≤0)
    let P:Finset ι := univ.filter (fun i=>0≤b i)
    let U:ℝ:=∑ i∈J,|b i|
    let C:ℝ:=∑ i∈J,a i
    let V:ℝ:=∑ i∈P,|b i|
    have HJ:=H J (Or.inr (by intro i hi; exact (mem_filter.mp hi).2.2))
    have HP:=H P (Or.inl (by intro i hi; exact (mem_filter.mp hi).2))
    have hAx:A≤(∑ i,a i)-2*C := by
      dsimp [A,C,J]
      unfold liSum
      rw [sum_filter,mul_sum,←sum_sub_distrib]
      apply sum_le_sum
      intro i _
      cases hs:σ i <;> by_cases ht:b i≤0 <;> simp [liSign,ht] <;> linarith [ha i]
    have hBx:B≤V+U := by
      dsimp [B,V,U,J,P]
      unfold liSum
      rw [sum_filter,sum_filter,←sum_add_distrib]
      apply sum_le_sum
      intro i _
      cases hs:σ i <;> by_cases hbp:0≤b i <;> by_cases hbn:b i≤0 <;>
        simp [liSign,hbp,hbn,abs_of_nonneg,abs_of_nonpos] <;> linarith [abs_nonneg (b i)]
    have hU0:0≤U:=HJ.1
    have hU1:U≤1/2:=HJ.2.1
    have hV1:V≤1/2:=HP.2.1
    have hC:2*C≥1-Real.sqrt (1-(2*U)^2):=HJ.2.2
    have hcomp:Real.sqrt (1-(2*U)^2)≤Real.sqrt (1-(2*B-1)^2) := by
      apply Real.sqrt_le_sqrt
      have hB2:0≤2*B-1 := by linarith [not_le.mp hsmall]
      have Hsq:(2*B-1)^2≤(2*U)^2:= (sq_le_sq₀ hB2 (by linarith)).mpr (by linarith)
      linarith
    have hcap:=cap_height_compare B (by linarith [not_le.mp hsmall]) hB1
    change A≤1+Real.sqrt (1-B^2)
    linarith

private theorem li_upper_all {ι:Type*}[Fintype ι](a b:ι→ℝ)(σ:ι→Bool)
    (ha:∀ i,0≤a i)(hAt:∑ i,a i≤8/5)(H:LiDisplacement a b):
    liSum a σ≤1+Real.sqrt (1-(liSum b σ)^2) := by
  by_cases hs:0≤liSum b σ
  · exact li_upper_positive a b σ ha hAt H hs
  · have hp:0≤liSum (fun i=>-b i) σ := by rw [li_sum_neg_weight]; linarith [not_le.mp hs]
    have HH:=li_upper_positive a (fun i=>-b i) σ ha hAt (li_displacement_neg a b H) hp
    rw [li_sum_neg_weight,neg_sq] at HH
    exact HH

/-- The same-sign subfamily displacement bounds and the horizontal mass
bound imply the entire stadium assertion. No probability premise is used. -/
theorem stadium_of_displacement {ι:Type*}[Fintype ι](a b:ι→ℝ)
    (ha:∀ i,0≤a i)(hAt:∑ i,a i≤8/5)(H:LiDisplacement a b)(σ:ι→Bool):
    LiStadium (liSum a σ) (liSum b σ) := by
  let A:=liSum a σ
  let B:=liSum b σ
  have hb:|B|≤1 := (li_signed_abs_bound b σ).trans (li_sum_abs_total a b H)
  have hBS:B^2≤1 := by
    have HH:= (sq_le_sq₀ (abs_nonneg B) (by norm_num:0≤(1:ℝ))).mpr hb
    simpa [sq_abs] using HH
  have hV:=Real.sq_sqrt (show 0≤1-B^2 by linarith)
  have hUpper:A≤1+Real.sqrt (1-B^2) := li_upper_all a b σ ha hAt H
  have hLower:-A≤1+Real.sqrt (1-B^2) := by
    have HH:=li_upper_all a b (fun i=> !(σ i)) ha hAt H
    rw [li_sum_neg_sign,li_sum_neg_sign,neg_sq] at HH
    exact HH
  change LiStadium A B
  by_cases ht:A≤1
  · by_cases ht':-1≤A
    · exact ⟨A,ht',ht,by simpa using hBS⟩
    · refine ⟨-1,by norm_num,by norm_num,?_⟩
      have hh:(-A-1)^2≤(Real.sqrt (1-B^2))^2 :=
        (sq_le_sq₀ (by linarith [not_le.mp ht']) (Real.sqrt_nonneg _)).mpr (by linarith)
      nlinarith
  · refine ⟨1,by norm_num,by norm_num,?_⟩
    have hh:(A-1)^2≤(Real.sqrt (1-B^2))^2 :=
      (sq_le_sq₀ (by linarith [not_le.mp ht]) (Real.sqrt_nonneg _)).mpr (by linarith)
    nlinarith

theorem li_conditions_of_displacement {ι:Type*}[Fintype ι](a b:ι→ℝ)
    (ha:∀ i,0≤a i)(hAt:∑ i,a i≤8/5)(H:LiDisplacement a b):
    LiConditions a b := ⟨ha,stadium_of_displacement a b ha hAt H,H⟩

#print axioms cap_height_compare
#print axioms stadium_of_displacement
#print axioms li_conditions_of_displacement
end
end RLONearCritical
