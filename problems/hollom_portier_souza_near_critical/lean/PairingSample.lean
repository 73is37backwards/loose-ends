module
public import problems.hollom_portier_souza_near_critical.lean.Residual
@[expose] public section

namespace RLOCount
open scoped BigOperators Classical
open Finset
noncomputable section

theorem prob_equiv {α β:Type*} [Fintype α] [Fintype β] (e:α≃β) (Q:β→Prop) :
    prob (fun x=>Q (e x)) = prob Q := by
  unfold prob
  rw [cnt_equiv e Q]
  simp [size,Fintype.card_congr e]

theorem prob_fst {α β:Type*} [Fintype α] [Fintype β] [Nonempty β] (P:α→Prop) :
    prob (fun p:α×β=>P p.1)=prob P := by
  unfold prob
  rw [cnt_prod_sum]
  have hs : (∑ x:α,cnt (fun _y:β=>P x))=cnt P*size β := by
    unfold cnt size
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases h:P x <;> simp [h]
  rw [hs]
  have he:size (α×β)=size α*size β:=by simp [size,Fintype.card_prod]
  rw [he]
  exact mul_div_mul_right _ _ (ne_of_gt (size_pos β))

end
end RLOCount

namespace RLONearCritical
open Finset RLOCount RLOCollision
open scoped BigOperators Classical
noncomputable section

abbrev PairBits (m:ℕ) := Bits m×Bits m
abbrev PairSigns (m:ℕ) := PairBits m×Bool
abbrev Sample (m:ℕ) := PairBits m×(Bits m×Bool)

def maskEq {m:ℕ} (st:PairBits m):Finset (Fin m):=
  univ.filter (fun i=>st.1 i=st.2 i)

def leftBit (s t r:Bool):Bool := if s=t then !r else s
def rightBit (s t r:Bool):Bool := if s=t then r else s
def extraBit (s t r:Bool):Bool := if s=t then s else r

def restoreS (l r e:Bool):Bool := if l=r then l else e
def restoreT (l r e:Bool):Bool := if l=r then !l else e
def restoreR (l r e:Bool):Bool := if l=r then e else r

theorem restore_s (s t r:Bool) :
    restoreS (leftBit s t r) (rightBit s t r) (extraBit s t r)=s := by
  cases s <;> cases t <;> cases r <;> rfl
theorem restore_t (s t r:Bool) :
    restoreT (leftBit s t r) (rightBit s t r) (extraBit s t r)=t := by
  cases s <;> cases t <;> cases r <;> rfl
theorem restore_r (s t r:Bool) :
    restoreR (leftBit s t r) (rightBit s t r) (extraBit s t r)=r := by
  cases s <;> cases t <;> cases r <;> rfl
theorem restored_left (l r e:Bool) :
    leftBit (restoreS l r e) (restoreT l r e) (restoreR l r e)=l := by
  cases l <;> cases r <;> cases e <;> rfl
theorem restored_right (l r e:Bool) :
    rightBit (restoreS l r e) (restoreT l r e) (restoreR l r e)=r := by
  cases l <;> cases r <;> cases e <;> rfl
theorem restored_extra (l r e:Bool) :
    extraBit (restoreS l r e) (restoreT l r e) (restoreR l r e)=e := by
  cases l <;> cases r <;> cases e <;> rfl

/-- Each pair of actual signs carries one discarded fair bit. This is a
bijection of finite sample spaces, proving the exact independent law. -/
def sampleEquiv (m:ℕ):Sample m≃(PairSigns m×Bits m) where
  toFun p:=(((fun i=>leftBit (p.1.1 i) (p.1.2 i) (p.2.1 i),
              fun i=>rightBit (p.1.1 i) (p.1.2 i) (p.2.1 i)),p.2.2),
            fun i=>extraBit (p.1.1 i) (p.1.2 i) (p.2.1 i))
  invFun p:=((fun i=>restoreS (p.1.1.1 i) (p.1.1.2 i) (p.2 i),
              fun i=>restoreT (p.1.1.1 i) (p.1.1.2 i) (p.2 i)),
             (fun i=>restoreR (p.1.1.1 i) (p.1.1.2 i) (p.2 i),p.1.2))
  left_inv p:=by
    rcases p with ⟨⟨s,t⟩,r,u⟩
    simp [restore_s,restore_t,restore_r]
  right_inv p:=by
    rcases p with ⟨⟨⟨l,r⟩,u⟩,e⟩
    simp [restored_left,restored_right,restored_extra]

def pairSum {m:ℕ}(l r:Fin m→ℝ)(p:PairSigns m)(anchor:ℝ):ℝ:=
  signedSum l p.1.1+signedSum r p.1.2+bitSign p.2*anchor

def avg {m:ℕ} (l r:Fin m→ℝ)(i:Fin m):ℝ := (l i+r i)/2

def collisionCoord {m:ℕ}(l r:Fin m→ℝ)(st:PairBits m):ℝ:=
  signedSum (avg l r) st.1 - signedSum (avg l r) st.2

theorem pair_contrib (s t r:Bool) (l v:ℝ) :
    bitSign (leftBit s t r)*l+bitSign (rightBit s t r)*v =
    (bitSign s-bitSign t)*((l+v)/2)+
      bitSign r*(if s=t then v-l else 0) := by
  cases s <;> cases t <;> cases r <;> norm_num [leftBit,rightBit,bitSign] <;> ring

theorem pairSum_sample {m:ℕ} (l r:Fin m→ℝ)(p:Sample m)(anchor:ℝ) :
    pairSum l r (sampleEquiv m p).1 anchor =
    collisionCoord l r p.1 + signedSum (liMask (maskEq p.1) (fun i=>r i-l i)) p.2.1 +
      bitSign p.2.2*anchor := by
  unfold pairSum collisionCoord signedSum
  simp only [sampleEquiv,Equiv.coe_fn_mk]
  rw [←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [liMask,maskEq,mem_filter,mem_univ,true_and,avg,←sub_mul]
  exact pair_contrib _ _ _ _ _

def signedEvent {m:ℕ} (lx ly rx ry:Fin m→ℝ)(δ:ℝ)(p:PairSigns m):Prop:=
  (pairSum lx rx p 1)^2+(pairSum ly ry p 0)^2≤(1+δ)^2

/-- Lower bound for every paired and oriented family satisfying Li's
explicit prior geometric conditions. The new count and rectangle
transfer are finite and exact. -/
theorem paired_lower {m:ℕ}(lx ly rx ry:Fin m→ℝ)
    (hunitL:∀i,lx i^2+ly i^2≤1)(hunitR:∀i,rx i^2+ry i^2≤1)
    (hCount:LiCountingPremise)
    (hLi:LiConditions (fun i=>lx i-rx i) (fun i=>ry i-ly i))
    (hmax:∀ i,|ry i-ly i|≤2/5)(hsum:∑ i,|ry i-ly i|≤1)
    (δ:ℝ)(hδ:0<δ)(hd:δ≤1/4) :
    (1/10^12:ℝ)*Real.sqrt δ/((2*m+1:ℕ):ℝ) ≤
      prob (signedEvent lx ly rx ry δ) := by
  let a:ℝ:=1/1000
  let b:ℝ:=a*Real.sqrt δ
  let P:PairBits m→Prop:=fun st=>|collisionCoord lx rx st|≤a∧
                                      |collisionCoord ly ry st|≤b
  let Q:Sample m→Prop:=fun p=>signedEvent lx ly rx ry δ (sampleEquiv m p).1
  have ha:0<a:=by norm_num [a]
  have hb:0<b:=by dsimp [b]; positivity
  have ha':a≤1:=by norm_num [a]
  have hb':b≤1:=by
    dsimp [b,a]
    have hs:Real.sqrt δ≤1:=by
      have hh:=Real.sq_sqrt hδ.le
      nlinarith [Real.sqrt_nonneg δ]
    linarith
  have hw : ∀ i,(avg lx rx i)^2+(avg ly ry i)^2≤1 := by
    intro i
    unfold avg
    nlinarith [hunitL i,hunitR i,sq_nonneg (lx i-rx i),sq_nonneg (ly i-ry i)]
  have hCollision:=rectangle_collision m (avg lx rx) (avg ly ry) hw a b ha hb ha' hb'
  have hP:a*b/(200*((m:ℝ)+1))≤prob P := by
    unfold prob
    rw [cnt_eq_card]
    have hs : size (PairBits m) = (Fintype.card (Bits m):ℝ)^2 := by simp [size,Fintype.card_prod,pow_two]
    rw [hs]
    convert hCollision using 2
    norm_cast
    apply congrArg Finset.card
    exact Finset.filter_congr_decidable univ P (fun z=>Classical.propDecidable (P z))
  have hcond:∀ st, P st→(1/100:ℝ)≤prob (fun p:Bits m×Bool=>Q (st,p)) := by
    intro st hst
    have H:=residual_perturb_prob (fun i=>lx i-rx i) (fun i=>ry i-ly i) (maskEq st)
      hCount hLi hmax hsum (collisionCoord lx rx st) (collisionCoord ly ry st) δ hδ hd hst.1 hst.2
    have he:∀ p:Bits m×Bool,Q (st,p)↔perturbGood (fun i=>lx i-rx i) (fun i=>ry i-ly i) (maskEq st)
      (collisionCoord lx rx st) (collisionCoord ly ry st) δ p := by
      intro p
      unfold Q signedEvent
      rw [pairSum_sample,pairSum_sample]
      unfold perturbGood residualX residualY
      have hn : signedSum (liMask (maskEq st) (fun i=>rx i-lx i)) p.1 =
          -signedSum (liMask (maskEq st) (fun i=>lx i-rx i)) p.1 := by
        unfold signedSum
        rw [←sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hi:i∈maskEq st <;> simp [liMask,hi] ; ring
      rw [hn]
      ring_nf
    have heq : (fun p:Bits m×Bool=>Q (st,p)) =
      perturbGood (fun i=>lx i-rx i) (fun i=>ry i-ly i) (maskEq st)
        (collisionCoord lx rx st) (collisionCoord ly ry st) δ := by
      funext p
      exact propext (he p)
    rw [heq]
    exact H
  have hprod:=prob_prod_lower P Q (1/100) hcond
  have hq : prob Q = prob (signedEvent lx ly rx ry δ) := by
    calc
      _ = prob (fun q:PairSigns m×Bits m=>signedEvent lx ly rx ry δ q.1) :=
        prob_equiv (sampleEquiv m) _
      _ = _ := prob_fst (β:=Bits m) _
  rw [hq] at hprod
  have hmain: a*b/(200*((m:ℝ)+1))*(1/100:ℝ)≤prob (signedEvent lx ly rx ry δ) :=
    (mul_le_mul_of_nonneg_right hP (by norm_num)).trans hprod
  apply le_trans _ hmain
  dsimp [a,b]
  push_cast
  have hm:0≤(m:ℝ):=by positivity
  have hm1:0<((m:ℝ)+1):=by positivity
  have hm2:0<2*(m:ℝ)+1:=by positivity
  field_simp
  nlinarith [Real.sqrt_nonneg δ,
    mul_nonneg hm (Real.sqrt_nonneg δ)]

#print axioms paired_lower
end
end RLONearCritical
