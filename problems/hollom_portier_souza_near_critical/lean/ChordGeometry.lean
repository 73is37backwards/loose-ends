module
public import problems.hollom_portier_souza_near_critical.lean.Rectangle
public import problems.hollom_portier_souza_near_critical.lean.FiniteCounting
public import problems.hollom_portier_souza_near_critical.lean.LiHereditary
@[expose] public section

namespace RLONearCritical
open Finset RLOCount
open scoped BigOperators Classical
noncomputable section

/-- A chord that begins after the halfway point of its prefix has a bounded
upward vertical displacement, including one straddling π/2. -/
theorem sin_diff_prefix (lo hi:ℝ) (hlo:0≤lo) (hlh:lo≤hi)
    (hhi:hi≤Real.pi) (hprefix:hi≤2*lo) :
    Real.sin hi-Real.sin lo≤2/5 := by
  have hπ := Real.pi_pos
  by_cases hL:Real.pi/2≤lo
  · have H:Real.sin (Real.pi-hi)≤Real.sin (Real.pi-lo) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_sub,Real.sin_pi_sub] at H
    linarith
  · by_cases hH:hi≤Real.pi/2
    · have H:Real.sin (hi/2)≤Real.sin lo :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      linarith [sin_half_departure hi (by linarith) (by linarith)]
    · have H:Real.sin ((Real.pi/2)/2)≤Real.sin lo :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have U:=Real.sin_le_one hi
      have F:=sin_half_departure (Real.pi/2) (by linarith) (by linarith)
      rw [Real.sin_pi_div_two] at F
      linarith

/-- Prefix and reflected suffix bounds control both signs of the chord. -/
theorem vertical_chord_bound (lo hi:ℝ) (hlo:0≤lo) (hlh:lo≤hi)
    (hhi:hi≤Real.pi) (hprefix:hi≤2*lo)
    (hsuffix:Real.pi-lo≤2*(Real.pi-hi)) :
    |Real.sin hi-Real.sin lo|≤2/5 := by
  have H := sin_diff_prefix lo hi hlo hlh hhi hprefix
  have K := sin_diff_prefix (Real.pi-hi) (Real.pi-lo)
    (by linarith) (by linarith) (by linarith) hsuffix
  rw [Real.sin_pi_sub,Real.sin_pi_sub] at K
  exact abs_le.mpr ⟨by linarith,H⟩

/-- The two sign classes of Li's displacement condition already give a
bound for the sum of absolute vertical chords. -/
theorem li_vertical_total {ι:Type*}[Fintype ι] (a b:ι→ℝ) (H:LiConditions a b) :
    ∑ i,|b i|≤1 := by
  let P:Finset ι := univ.filter (fun i=>0≤b i)
  let N:Finset ι := univ.filter (fun i=>¬0≤b i)
  have HP:=H.displacement P (Or.inl (by intro i hi; exact (mem_filter.mp hi).2))
  have HN:=H.displacement N (Or.inr (by intro i hi; exact le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)))
  have HS:(∑ i∈P,|b i|)+(∑ i∈N,|b i|)=∑ i,|b i| :=
    sum_filter_add_sum_filter_not _ _ (fun i=>|b i|)
  linarith [HP.2.1,HN.2.1]

/-- Exact signing probability of a closed disk in Cartesian coordinates. -/
def signProb {ι:Type*}[Fintype ι] (x y:ι→ℝ) (r:ℝ):ℝ :=
  prob (fun σ:ι→Bool=>(liSum x σ)^2+(liSum y σ)^2≤r^2)

theorem signProb_congr_equiv {α β:Type*}[Fintype α][Fintype β]
    (e:α≃β)(x y:β→ℝ)(r:ℝ) :
    signProb (x∘e) (y∘e) r=signProb x y r := by
  let E:(α→Bool)≃(β→Bool):=Equiv.arrowCongr e (Equiv.refl Bool)
  have hSum (w:β→ℝ)(s:α→Bool):liSum (w∘e) s=liSum w (E s) := by
    unfold liSum
    simpa [E,Function.comp_def,Equiv.arrowCongr] using
      e.sum_comp (fun j=>liSign (s (e.symm j))*w j)
  unfold signProb prob
  simp_rw [hSum]
  rw [cnt_equiv E (fun σ=>liSum x σ ^ 2+liSum y σ ^ 2≤r^2)]
  unfold size
  rw [Fintype.card_congr E]

/-- Changing the orientation of any individual vector does not change the
law of a fair signed sum. -/
def flipSigns {ι:Type*}(f:ι→Bool):(ι→Bool)≃(ι→Bool) where
  toFun s i := if f i then !(s i) else s i
  invFun s i := if f i then !(s i) else s i
  left_inv s := by funext i; cases h:f i <;> simp [h]
  right_inv s := by funext i; cases h:f i <;> simp [h]

def oriented {ι:Type*}(f:ι→Bool)(w:ι→ℝ)(i:ι):ℝ :=
  if f i then -w i else w i

theorem liSum_oriented {ι:Type*}[Fintype ι](f:ι→Bool)(w:ι→ℝ)(s:ι→Bool):
    liSum (oriented f w) s=liSum w (flipSigns f s) := by
  unfold liSum
  apply sum_congr rfl
  intro i _
  cases hf:f i <;> cases hs:s i <;> simp [oriented,flipSigns,hf,hs,liSign]

theorem signProb_flip {ι:Type*}[Fintype ι](f:ι→Bool)(x y:ι→ℝ)(r:ℝ):
    signProb (oriented f x) (oriented f y) r=signProb x y r := by
  unfold signProb prob
  simp_rw [liSum_oriented]
  rw [cnt_equiv (flipSigns f) (fun σ=>liSum x σ ^ 2+liSum y σ ^ 2≤r^2)]

/-- A Cartesian rotation preserves the signed-sum norm exactly. -/
theorem liSum_linear {ι:Type*}[Fintype ι](x y:ι→ℝ)(s:ι→Bool)(c d:ℝ):
    liSum (fun i=>c*x i+d*y i) s=c*liSum x s+d*liSum y s := by
  unfold liSum
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem signProb_rotate {ι:Type*}[Fintype ι](x y:ι→ℝ)(c d r:ℝ)
    (h:c^2+d^2=1):
    signProb (fun i=>c*x i+d*y i) (fun i=>-d*x i+c*y i) r=signProb x y r := by
  unfold signProb prob cnt
  congr 1
  apply sum_congr rfl
  intro s _
  change (if liSum (fun i=>c*x i+d*y i) s ^ 2+liSum (fun i=>-d*x i+c*y i) s ^ 2≤r^2 then 1 else 0) =
      (if liSum x s ^ 2+liSum y s ^ 2≤r^2 then 1 else 0)
  simp only [liSum_linear]
  have H:(c*liSum x s+d*liSum y s)^2+(-d*liSum x s+c*liSum y s)^2=
      (c^2+d^2)*((liSum x s)^2+(liSum y s)^2) := by ring
  simp only [H,h,one_mul]

/-- Coordinates of Li's indexed, oriented normal form. `none` is the
anchor, the two Boolean labels in each pair are its ordered endpoints. -/
def pairAngle {m:ℕ}(lo hi:Fin m→ℝ):Option (Fin m×Bool)→ℝ
  | none => 0
  | some (j,b) => if b then hi j else lo j

def pairX {m:ℕ}(lo hi:Fin m→ℝ)(i:Option (Fin m×Bool)):ℝ :=
  Real.cos (pairAngle lo hi i)
def pairY {m:ℕ}(lo hi:Fin m→ℝ)(i:Option (Fin m×Bool)):ℝ :=
  Real.sin (pairAngle lo hi i)
def chordA {m:ℕ}(lo hi:Fin m→ℝ)(j:Fin m):ℝ :=Real.cos (lo j)-Real.cos (hi j)
def chordB {m:ℕ}(lo hi:Fin m→ℝ)(j:Fin m):ℝ :=Real.sin (hi j)-Real.sin (lo j)

/-- Li, Hexagon:2612.00796v1, Lemmas 3.1–3.3, isolated as a geometric
interface established in LiPairingFull. The endpoint inequalities follow from prefix/suffix half-density;
no probability or radius greater than one is assumed. The geometric
LiConditions are used also in Li's radius-one counting theorem. -/
def LiPairingPremise:Prop := ∀ (m:ℕ) (x y:Fin (2*m+1)→ℝ),
    (∀ i,x i^2+y i^2=1) →
    ∃ (lo hi:Fin m→ℝ) (e:Option (Fin m×Bool)≃Fin (2*m+1))
      (f:Option (Fin m×Bool)→Bool) (c d:ℝ),
      c^2+d^2=1 ∧
      (∀ j,0≤lo j ∧ lo j≤hi j ∧ hi j≤Real.pi ∧ hi j≤2*lo j ∧
        Real.pi-lo j≤2*(Real.pi-hi j)) ∧
      LiConditions (chordA lo hi) (chordB lo hi) ∧
      (∀ i,pairX lo hi i=c*oriented f (x∘e) i+d*oriented f (y∘e) i) ∧
      (∀ i,pairY lo hi i=-d*oriented f (x∘e) i+c*oriented f (y∘e) i)

/-- The source pairing interface transports to identical literal sign
probabilities, while our vertical chord bound is proved in Lean. -/
theorem li_normalize (hPair:LiPairingPremise) (m:ℕ)(x y:Fin (2*m+1)→ℝ)
    (hUnit:∀ i,x i^2+y i^2=1):
    ∃ lo hi:Fin m→ℝ,
      LiConditions (chordA lo hi) (chordB lo hi) ∧
      (∀ j,|chordB lo hi j|≤2/5) ∧ (∑ j,|chordB lo hi j|≤1) ∧
      (∀ r,signProb x y r=signProb (pairX lo hi) (pairY lo hi) r) := by
  obtain ⟨lo,hi,e,f,c,d,hrot,hangle,hLi,hx,hy⟩:=hPair m x y hUnit
  refine ⟨lo,hi,hLi,?_,li_vertical_total _ _ hLi,?_⟩
  · intro j
    obtain ⟨h0,h1,h2,h3,h4⟩:=hangle j
    exact vertical_chord_bound _ _ h0 h1 h2 h3 h4
  · intro r
    rw [show pairX lo hi=(fun i=>c*oriented f (x∘e) i+d*oriented f (y∘e) i) from funext hx,
      show pairY lo hi=(fun i=>-d*oriented f (x∘e) i+c*oriented f (y∘e) i) from funext hy,
      signProb_rotate _ _ _ _ _ hrot,signProb_flip,signProb_congr_equiv]

#print axioms vertical_chord_bound
#print axioms li_vertical_total
#print axioms signProb_congr_equiv
#print axioms signProb_flip
#print axioms signProb_rotate
#print axioms li_normalize
end
end RLONearCritical
