module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic
@[expose] public section
namespace RLOCollision
open Finset
open scoped BigOperators Classical
noncomputable section

def bitSign (b:Bool) : ℝ := if b then 1 else -1

def signedSum {m:ℕ} (u:Fin m→ℝ) (s:Fin m→Bool) : ℝ :=
  ∑ i, bitSign (s i)*u i

private theorem bitSign_sq (b:Bool) : bitSign b ^ 2=1 := by cases b <;> norm_num [bitSign]
private theorem bitSign_not (b:Bool) : bitSign (!b) = -bitSign b := by cases b <;> norm_num [bitSign]

private def flip {m:ℕ} (i:Fin m) : (Fin m→Bool) ≃ (Fin m→Bool) where
  toFun s k := if k=i then !s k else s k
  invFun s k := if k=i then !s k else s k
  left_inv s := by funext k; by_cases h:k=i <;> simp [h]
  right_inv s := by funext k; by_cases h:k=i <;> simp [h]

private theorem mixed_moment_zero {m:ℕ} (i j:Fin m) (h:i≠j) :
    ∑ s:Fin m→Bool, bitSign (s i)*bitSign (s j) = 0 := by
  let f : (Fin m→Bool)→ℝ := fun s=>bitSign (s i)*bitSign (s j)
  have he := (flip i).sum_comp f
  have hn : ∀ s, f (flip i s) = -f s := by
    intro s
    simp [f,flip,h.symm,bitSign_not]
  simp_rw [hn,sum_neg_distrib] at he
  change (∑ s,f s)=0
  linarith

theorem signedSum_second_moment {m:ℕ} (u:Fin m→ℝ) :
    ∑ s:Fin m→Bool, (signedSum u s)^2 =
       (Fintype.card (Fin m→Bool):ℝ)*∑ i,u i^2 := by
  classical
  calc
    _ = ∑ s:Fin m→Bool,∑ i:Fin m,∑ j:Fin m,
        (bitSign (s i)*bitSign (s j))*(u i*u j) := by
      apply sum_congr rfl
      intro s _
      rw [signedSum,pow_two,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ i:Fin m,∑ j:Fin m,∑ s:Fin m→Bool,
        (bitSign (s i)*bitSign (s j))*(u i*u j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = ∑ i:Fin m,∑ j:Fin m,if i=j then
          (Fintype.card (Fin m→Bool):ℝ)*u i^2 else 0 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases h:i=j
      · subst j
        simp [←pow_two,bitSign_sq]
      · rw [ite_eq_right h,←sum_mul,mixed_moment_zero i j h,zero_mul]
    _ = _ := by simp [mul_sum]

private theorem grid_mem (R a x:ℝ) (_hR:0≤R) (ha:0<a)
    (hx:|x|≤R) :
    ⌊(x+R)/a⌋₊ ∈ range (⌈2*R/a⌉₊+1) := by
  rw [mem_range]
  have hx' : (x+R)/a≤2*R/a := (div_le_div_iff_of_pos_right ha).mpr (by linarith [abs_le.mp hx])
  exact Nat.lt_succ_of_le ((Nat.floor_le_floor hx').trans (Nat.floor_le_ceil _))

private theorem grid_close (R a x y:ℝ) (ha:0<a)
    (hx:|x|≤R) (hy:|y|≤R) (he:⌊(x+R)/a⌋₊=⌊(y+R)/a⌋₊) : |x-y|≤a := by
  have hx0:0≤(x+R)/a:=div_nonneg (by linarith [(abs_le.mp hx).1]) ha.le
  have hy0:0≤(y+R)/a:=div_nonneg (by linarith [(abs_le.mp hy).1]) ha.le
  have hxl:=Nat.floor_le hx0
  have hyl:=Nat.floor_le hy0
  have hxu:=Nat.lt_floor_add_one ((x+R)/a)
  have hyu:=Nat.lt_floor_add_one ((y+R)/a)
  rw [he] at hxl hxu
  have h1:(x+R)/a-(y+R)/a≤1:=by linarith
  have h2:(y+R)/a-(x+R)/a≤1:=by linarith
  rw [←sub_div] at h1 h2
  have H1: x+R-(y+R)≤1*a := (div_le_iff₀ ha).mp h1
  have H2: y+R-(x+R)≤1*a := (div_le_iff₀ ha).mp h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem grid_card_bound (R a:ℝ) (hR:1≤R) (ha:0<a) (ha':a≤1) :
    ((range (⌈2*R/a⌉₊+1)).card:ℝ)*a≤4*R := by
  rw [card_range,Nat.cast_add,Nat.cast_one]
  have h:=Nat.ceil_lt_add_one (show 0≤2*R/a by positivity)
  have hm:=mul_le_mul_of_nonneg_right h.le ha.le
  have hdiv : (2*R/a)*a=2*R := div_mul_cancel₀ _ (ne_of_gt ha)
  nlinarith

/-- Pair-collision bound for a finite set of points mapped into a finite grid. -/
private theorem finite_collision {A B:Type*} [DecidableEq A] [DecidableEq B]
    (G:Finset A) (T:Finset B) (f:A→B) (hf:∀s∈G,f s∈T) :
    ((G.card:ℝ))^2 ≤ (T.card:ℝ)*
      (((G×ˢG).filter (fun p=>f p.1=f p.2)).card:ℝ) := by
  classical
  let H := (G×ˢG).filter (fun p=>f p.1=f p.2)
  let F : B→Finset A := fun k=>G.filter (fun s=>f s=k)
  have hg : G.card=∑ k∈T,(F k).card := card_eq_sum_card_fiberwise hf
  have hh : H.card = ∑ k∈T,(F k).card^2 := by
    rw [card_eq_sum_card_fiberwise (f:=fun p:A×A=>f p.1) (t:=T)
      (by intro p hp; exact hf p.1 (mem_product.mp (mem_filter.mp hp).1).1)]
    apply sum_congr rfl
    intro k _
    have he : H.filter (fun p=>f p.1=k) = F k ×ˢ F k := by
      ext p
      simp only [H,F,mem_filter,mem_product]
      constructor
      · rintro ⟨⟨⟨h1,h2⟩,h12⟩,h1k⟩
        exact ⟨⟨h1,h1k⟩,h2,h12.symm.trans h1k⟩
      · rintro ⟨⟨h1,h1k⟩,h2,h2k⟩
        exact ⟨⟨⟨h1,h2⟩,h1k.trans h2k.symm⟩,h1k⟩
    rw [he,card_product,pow_two]
  have hc:=sum_mul_sq_le_sq_mul_sq T (fun _=>(1:ℝ)) (fun k: B=>((F k).card:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  have hg' : (G.card:ℝ)=∑ k∈T,((F k).card:ℝ) := by exact_mod_cast hg
  have hh' : (H.card:ℝ)=∑ k∈T,((F k).card:ℝ)^2 := by exact_mod_cast hh
  rwa [←hg',←hh'] at hc

/-- Literal probability lower bound for two independent sign choices.
A rectangle of widths a,b (in difference coordinates) receives mass at
least a*b/(200(m+1)) for every unit-bounded planar vector family. -/
theorem rectangle_collision (m:ℕ) (u v:Fin m→ℝ)
    (hw:∀i,u i^2+v i^2≤1) (a b:ℝ) (ha:0<a) (hb:0<b) (ha':a≤1) (hb':b≤1) :
    a*b/(200*((m:ℝ)+1)) ≤
      (((univ : Finset ((Fin m→Bool)×(Fin m→Bool))).filter
        (fun p=>|signedSum u p.1-signedSum u p.2|≤a ∧
          |signedSum v p.1-signedSum v p.2|≤b)).card:ℝ)/
      (Fintype.card (Fin m→Bool):ℝ)^2 := by
  classical
  let A:=Fin m→Bool
  let N:ℝ:=Fintype.card A
  let R:=Real.sqrt (2*((m:ℝ)+1))
  let E:A→ℝ:=fun s=>signedSum u s^2+signedSum v s^2
  let G:Finset A:=univ.filter (fun s=>E s≤R^2)
  let B:Finset A:=univ.filter (fun s=>¬E s≤R^2)
  let T:=range (⌈2*R/a⌉₊+1) ×ˢ range (⌈2*R/b⌉₊+1)
  let f:A→ℕ×ℕ:=fun s=>(⌊(signedSum u s+R)/a⌋₊,⌊(signedSum v s+R)/b⌋₊)
  let H:Finset (A×A):=(G×ˢG).filter (fun p=>f p.1=f p.2)
  let P:Finset (A×A):=univ.filter (fun p=>|signedSum u p.1-signedSum u p.2|≤a ∧
          |signedSum v p.1-signedSum v p.2|≤b)
  have hN:0<N:=by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hR0:0≤R:=Real.sqrt_nonneg _
  have hR2:R^2=2*((m:ℝ)+1):=Real.sq_sqrt (by positivity)
  have hR:1≤R:=by nlinarith
  have hEsum: ∑ s:A,E s≤N*m := by
    simp only [E,sum_add_distrib]
    change (∑ s:Fin m→Bool,signedSum u s^2)+(∑ s:Fin m→Bool,signedSum v s^2)≤N*m
    rw [signedSum_second_moment u,signedSum_second_moment v,←mul_add,←sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ hN.le
    simpa using sum_le_sum (fun i (_:i∈(univ:Finset (Fin m)))=>hw i)
  have hbcard : ((B.card:ℝ))*R^2≤∑ s∈B,E s := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro s hs
    exact le_of_lt (lt_of_not_ge (mem_filter.mp hs).2)
  have hble : ∑ s∈B,E s ≤ ∑ s:A,E s :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _=>by dsimp [E]; positivity)
  have hcard : (G.card:ℝ)+(B.card:ℝ)=N := by
    have H' := card_filter_add_card_filter_not (s:=(univ:Finset A)) (fun s=>E s≤R^2)
    have H'' : G.card+B.card=Fintype.card A := by simpa [G,B] using H'
    change (G.card:ℝ)+(B.card:ℝ)=(Fintype.card A:ℝ)
    exact_mod_cast H''
  have hG : N/2≤(G.card:ℝ) := by
    have H' := hbcard.trans (hble.trans hEsum)
    rw [hR2] at H'
    by_contra! h
    have H'' : N/2 < (B.card:ℝ) := by linarith
    have Hm:=mul_lt_mul_of_pos_right H'' (show 0<2*((m:ℝ)+1) by positivity)
    nlinarith
  have hcoords (s:A) (hs:s∈G) :
      |signedSum u s|≤R ∧ |signedSum v s|≤R := by
    have hE : signedSum u s^2+signedSum v s^2≤R^2 := (mem_filter.mp hs).2
    exact ⟨by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (signedSum v s)],
      by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (signedSum u s)]⟩
  have hf (s:A) (hs:s∈G) : f s∈T := by
    exact mem_product.mpr ⟨grid_mem R a _ hR0 ha (hcoords s hs).1,
      grid_mem R b _ hR0 hb (hcoords s hs).2⟩
  have hcollision : (G.card:ℝ)^2≤(T.card:ℝ)*(H.card:ℝ) := finite_collision G T f hf
  have hHP : H⊆P := by
    intro p hp
    obtain ⟨hpG,hpf⟩:=mem_filter.mp hp
    obtain ⟨hp1,hp2⟩:=mem_product.mp hpG
    exact mem_filter.mpr ⟨mem_univ _,grid_close R a _ _ ha (hcoords p.1 hp1).1
      (hcoords p.2 hp2).1 (congrArg Prod.fst hpf),
      grid_close R b _ _ hb (hcoords p.1 hp1).2 (hcoords p.2 hp2).2 (congrArg Prod.snd hpf)⟩
  have hT : (T.card:ℝ)*(a*b)≤16*R^2 := by
    dsimp [T]
    rw [card_product,Nat.cast_mul]
    have H' := mul_le_mul (grid_card_bound R a hR ha ha') (grid_card_bound R b hR hb hb')
      (by positivity) (by positivity)
    nlinarith
  have hP : (H.card:ℝ)≤P.card := by exact_mod_cast card_le_card hHP
  have hGsq := pow_le_pow_left₀ (show 0≤N/2 by positivity) hG 2
  have hmain := hGsq.trans (hcollision.trans (mul_le_mul_of_nonneg_left hP (by positivity)))
  have hmain' := mul_le_mul_of_nonneg_right hmain (show 0≤a*b by positivity)
  have hT' := mul_le_mul_of_nonneg_right hT (show 0≤(P.card:ℝ) by positivity)
  change a*b/(200*((m:ℝ)+1))≤(P.card:ℝ)/N^2
  apply (le_div_iff₀ (by positivity : 0<N^2)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0<200*((m:ℝ)+1))).mpr
  rw [hR2] at hT'
  nlinarith

#print axioms signedSum_second_moment
#print axioms rectangle_collision
end
end RLOCollision
