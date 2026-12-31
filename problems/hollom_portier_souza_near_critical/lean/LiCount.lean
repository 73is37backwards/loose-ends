module
public import problems.hollom_portier_souza_near_critical.lean.LiBlocks
public import problems.hollom_portier_souza_near_critical.lean.LiMatching
@[expose] public section
namespace RLONearCritical
open Finset
open scoped Classical
noncomputable section

theorem li_stadium_admissible {A B:ℝ} (H:LiStadium A B) (h:liGap B≤|A|):
    ∃ s:Bool,(A-liSign s)^2+B^2≤1:=by
  obtain ⟨t,ht,ht',hball⟩:=H
  let r:=Real.sqrt (1-B^2)
  have hr:0≤r:=Real.sqrt_nonneg _
  have hr2:r^2=1-B^2:=Real.sq_sqrt (by nlinarith [sq_nonneg (A-t)])
  have hdiff:|A-t|≤r:=by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs,hr2]; linarith
  have ha:|A|≤1+r:=by
    obtain ⟨hlo,hhi⟩:=abs_le.mp hdiff
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  change 1-r≤|A| at h
  by_cases hA:0≤A
  · refine ⟨true,?_⟩
    rw [abs_of_nonneg hA] at h ha
    have hs:|A-1|≤r:=abs_le.mpr ⟨by linarith,by linarith⟩
    have HH:|A-1|^2≤r^2:=pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs,hr2] at HH
    simpa [liSign] using (show (A-1)^2+B^2≤1 by linarith)
  · refine ⟨false,?_⟩
    rw [abs_of_neg (lt_of_not_ge hA)] at h ha
    have hs:|A+1|≤r:=abs_le.mpr ⟨by linarith,by linarith⟩
    have HH:|A+1|^2≤r^2:=pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs,hr2] at HH
    simpa [liSign] using (show (A+1)^2+B^2≤1 by linarith)

theorem li_sum_change {ι:Type*}[Fintype ι][DecidableEq ι]
    (w:ι→ℝ)(s t:ι→Bool)(H:∀ i,s i≤t i):
    liSum w t-liSum w s=2*∑ i∈univ.filter (fun i=>s i≠t i),w i:=by
  unfold liSum
  rw [←sum_sub_distrib,mul_sum,sum_filter]
  apply sum_congr rfl
  intro i _
  have Hi:=H i
  cases hs:s i <;> cases ht:t i <;> simp_all [liSign,Bool.le_iff_imp]; ring

theorem li_pair_parameters {ι:Type*}[Fintype ι][DecidableEq ι]
    (a b:ι→ℝ)(p:Bool→ι→Bool)
    (hmono:∀ i,p false i≤p true i)
    (hlo:liSum b (p false)≤0)(hhi:0≤liSum b (p true))
    (hdisp:∀ J:Finset ι,0≤∑ i∈J,b i ∧ (∑ i∈J,b i)≤1/2 ∧ liGap (2*∑ i∈J,b i)≤2*∑ i∈J,a i):
    ∃ t h c d:ℝ,0≤t ∧ t≤1/2 ∧ |c|≤t ∧ liGap (2*t)≤2*h ∧
      (∀ s:Bool,liSum b (p s)=c+liSign s*t) ∧ (∀ s:Bool,liSum a (p s)=d+liSign s*h):=by
  let J:=univ.filter (fun i=>p false i≠p true i)
  let t:=∑ i∈J,b i
  let h:=∑ i∈J,a i
  have hB:liSum b (p true)-liSum b (p false)=2*t:=li_sum_change b _ _ hmono
  have hA:liSum a (p true)-liSum a (p false)=2*h:=li_sum_change a _ _ hmono
  obtain ⟨ht,ht',hg⟩:=hdisp J
  refine ⟨t,h,liSum b (p false)+t,liSum a (p false)+h,ht,ht',abs_le.mpr ⟨by linarith,by linarith⟩,hg,?_,?_⟩
    <;> intro s <;> cases s <;> simp [liSign] <;> linarith

def liMix {ι:Type*}(P:ι→Prop)[DecidablePred P](s t:ι→Bool):ι→Bool:=fun i=>if P i then s i else t i
def liShuffle {ι:Type*}(P:ι→Prop)[DecidablePred P] : Equiv.Perm ((ι→Bool)×(ι→Bool)) where
  toFun z := (liMix P z.1 z.2,liMix P z.2 z.1)
  invFun z := (liMix P z.1 z.2,liMix P z.2 z.1)
  left_inv z := by ext i <;> by_cases h:P i <;> simp [liMix,h]
  right_inv z := by ext i <;> by_cases h:P i <;> simp [liMix,h]

theorem liCounting : LiCountingPremise := by
  intro ι _ _ a b hLi
  by_cases hempty:IsEmpty ι
  · let :=hempty
    have H:∀ σ:ι→Bool,LiAdmissible a b σ:=by
      intro σ
      refine ⟨true,?_⟩
      simp [liSum,liSign]
    simp [liAdmissibleCount,H]
  have : Nonempty ι := not_isEmpty_iff.mp hempty
  let P (i:ι):Prop:=0≤b i
  let N (i:ι):Prop:=¬P i
  let aP(i:ι):ℝ:=if P i then a i else 0
  let aN(i:ι):ℝ:=if N i then a i else 0
  let bP(i:ι):ℝ:=if P i then |b i| else 0
  let bN(i:ι):ℝ:=if N i then |b i| else 0
  have disp (Q:ι→Prop)[DecidablePred Q](hQ:Q=P ∨ Q=N) (J:Finset ι):
      0≤∑ i∈J,(if Q i then |b i| else 0) ∧
      (∑ i∈J,(if Q i then |b i| else 0))≤1/2 ∧
      liGap (2*∑ i∈J,(if Q i then |b i| else 0))≤2*∑ i∈J,(if Q i then a i else 0):=by
    have H:(∀ i∈J.filter Q,0≤b i)∨(∀ i∈J.filter Q,b i≤0):=by
      rcases hQ with rfl|rfl
      · exact Or.inl (fun i hi=>(mem_filter.mp hi).2)
      · exact Or.inr (fun i hi=>le_of_lt (lt_of_not_ge (mem_filter.mp hi).2))
    simpa [sum_filter,liGap] using hLi.displacement (J.filter Q) H
  obtain ⟨L,eL,hL⟩:=li_balance_matching bP (fun i=>by dsimp [bP];split <;> positivity)
  obtain ⟨M,eM,hM⟩:=li_balance_matching bN (fun i=>by dsimp [bN];split <;> positivity)
  let score(s:ι→Bool):ℕ:=if LiAdmissible a b s then 1 else 0
  have coords (s t:ι→Bool):
      liSum a (liMix P s t)=liSum aP s+liSum aN t ∧
      liSum b (liMix P s t)=liSum bP s-liSum bN t:=by
    unfold liSum
    rw [←sum_add_distrib,←sum_sub_distrib]
    constructor <;> apply sum_congr rfl <;> intro i hi
    all_goals
      by_cases hp:P i
      · simp [liMix,aP,aN,bP,bN,N,hp,abs_of_nonneg (show 0≤b i from hp)]
      · simp [liMix,aP,aN,bP,bN,N,hp,abs_of_neg (lt_of_not_ge hp)]
  have blocks (l:↥L)(r:↥M):2≤∑ x:Bool,∑ y:Bool,score (liMix P (eL (l,x)) (eM (r,y))):=by
    obtain ⟨t,h,c,d,ht,ht',hc,hg,hY,hX⟩:=li_pair_parameters aP bP (fun x=>eL (l,x))
      (hL l).1 (hL l).2.1 (hL l).2.2 (disp P (Or.inl rfl))
    obtain ⟨u,k,c',d',hu,hu',hc',hg',hY',hX'⟩:=li_pair_parameters aN bN (fun y=>eM (r,y))
      (hM r).1 (hM r).2.1 (hM r).2.2 (disp N (Or.inr rfl))
    have HB:|c-c'|≤t+u:=(abs_sub c c').trans (add_le_add hc hc')
    apply (li_block_two (d+d') (c-c') h k t u ht hu ht' hu' HB hg hg').trans
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    let s:=liMix P (eL (l,x)) (eM (r,y))
    obtain ⟨HX,HY⟩:=coords (eL (l,x)) (eM (r,y))
    change liSum a s=_ at HX
    change liSum b s=_ at HY
    rw [hX,hX'] at HX
    rw [hY,hY'] at HY
    have EX:liBlockX (d+d') h k x y=liSum a s:=by rw [HX]; unfold liBlockX;ring
    have EY:liBlockY (c-c') t u x y=liSum b s:=by rw [HY]; unfold liBlockY;ring
    rw [EX,EY]
    split
    · rename_i hgood
      have ha:=li_stadium_admissible (hLi.all_stadium s) hgood
      change 1≤score s
      have H:LiAdmissible a b s:=ha
      simp [score,H]
    · simp
  let E := (Equiv.prodProdProdComm ↥L ↥M Bool Bool).trans (eL.prodCongr eM)
  let f(z:(ι→Bool)×(ι→Bool)):=score (liMix P z.1 z.2)
  have chunk:2*Fintype.card (↥L×↥M)≤∑ z,f z:=by
    rw [←Equiv.sum_comp E,Fintype.sum_prod_type]
    have H:=sum_le_sum (s:=(univ:Finset (↥L×↥M))) (f:=fun _=>2)
      (g:=fun v=>∑ q:Bool×Bool,f (E (v,q)))
      (fun v _=>by simpa [Fintype.sum_prod_type,E,f,Equiv.prodProdProdComm] using blocks v.1 v.2)
    simpa [Nat.mul_comm] using H
  let C:=Fintype.card (ι→Bool)
  have hc:Fintype.card (↥L×↥M)*4=C*C:=by
    simpa only [Fintype.card_prod,Fintype.card_bool,Nat.reduceMul,C] using Fintype.card_congr E
  have counted:(∑ z,f z)=liAdmissibleCount a b*C:=by
    calc
      _ = ∑ z:(ι→Bool)×(ι→Bool),score z.1 :=
        Equiv.sum_comp (liShuffle P) (fun z=>score z.1)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]
        rw [Nat.mul_comm]
        congr 1
        simp [score,liAdmissibleCount]
  rw [counted] at chunk
  have H:C*C≤2*liAdmissibleCount a b*C:=by nlinarith
  exact Nat.le_of_mul_le_mul_right H (Fintype.card_pos)
#print axioms liCounting
end
end RLONearCritical
