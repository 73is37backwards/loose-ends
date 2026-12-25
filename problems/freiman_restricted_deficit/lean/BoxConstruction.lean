module

public import problems.freiman_restricted_deficit.lean.ReflectionDefects
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


namespace FreimanRestricted.Box
open Finset
open scoped BigOperators

/-- Integer radix encoding of a finite vector. -/
def radix (M : ℤ) : {d : ℕ} → (Fin d → ℤ) → ℤ
  | 0, _ => 0
  | d+1, x => x 0 + M * radix M (fun i : Fin d => x i.succ)

lemma radix_add (M : ℤ) {d : ℕ} (x y : Fin d → ℤ) :
    radix M (fun i => x i + y i) = radix M x + radix M y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [radix, ih]
    ring

lemma radix_sub (M : ℤ) {d : ℕ} (x y : Fin d → ℤ) :
    radix M (fun i => x i - y i) = radix M x - radix M y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [radix, ih]
    ring

lemma radix_small_zero (M : ℤ) (hM : 0<M) {d : ℕ} (x : Fin d → ℤ)
    (hx : ∀ i, |x i|<M) (hz : radix M x=0) : ∀ i,x i=0 := by
  induction d with
  | zero => exact fun i => Fin.elim0 i
  | succ d ih =>
    change x 0 + M*radix M (fun i : Fin d => x i.succ)=0 at hz
    have H : radix M (fun i : Fin d => x i.succ)=0 := by
      by_contra h
      have Habs : 1≤|radix M (fun i : Fin d => x i.succ)| := by
        have ha : 0 < |radix M (fun i : Fin d => x i.succ)| := abs_pos.mpr h
        omega
      have hEq : x 0 = -(M*radix M (fun i : Fin d => x i.succ)) := by linarith
      have hlt := hx 0
      rw [hEq,abs_neg,abs_mul,abs_of_pos hM] at hlt
      nlinarith only [Habs,hM,hlt]
    have h0 : x 0=0 := by rw [H,mul_zero,add_zero] at hz; exact hz
    intro i
    refine Fin.cases h0 (fun j => ?_) i
    exact ih _ (fun j => hx j.succ) H j

lemma radix_inj_bounded {M : ℤ} (hM : 0<M) {d : ℕ} (x y : Fin d → ℤ)
    (hxy : ∀ i, |x i-y i|<M) (h : radix M x=radix M y) : x=y := by
  have hz : radix M (fun i => x i-y i)=0 := by rw [radix_sub,h,sub_self]
  funext i
  exact sub_eq_zero.mp (radix_small_zero M hM _ hxy hz i)

def base (q : ℕ) : ℤ := 4*(q:ℤ)+3
lemma base_pos (q : ℕ) : 0<base q := by unfold base; positivity

def code (q : ℕ) {d : ℕ} (x : Fin d → ℤ) : ℤ := radix (base q) x

def boxVector {q d : ℕ} (u : Fin d → Fin q) : Fin d → ℤ := fun i => (u i).val

def boxSet (q d : ℕ) : Finset ℤ := Finset.univ.image (fun u : Fin d → Fin q => code q (boxVector u))

lemma box_code_inj (q d : ℕ) : Function.Injective (fun u : Fin d → Fin q => code q (boxVector u)) := by
  intro u v huv
  have h : boxVector u=boxVector v := radix_inj_bounded (base_pos q) _ _ (by
    intro i
    have hu := (u i).isLt
    have hv := (v i).isLt
    have hq : (0:ℤ)≤q := by positivity
    simp only [boxVector,base]
    rw [abs_lt]
    omega) huv
  funext i
  apply Fin.ext
  have H := congrFun h i
  simpa only [boxVector,Int.ofNat_inj] using H

@[simp] lemma card_boxSet (q d : ℕ) : (boxSet q d).card=q^d := by
  rw [boxSet,Finset.card_image_of_injective _ (box_code_inj q d)]
  simp

lemma code_mem_box {q d : ℕ} (x : Fin d → ℤ) (hx : ∀ i,0≤x i ∧ x i<(q:ℤ)) :
    code q x ∈ boxSet q d := by
  let u : Fin d → Fin q := fun i => ⟨(x i).toNat, by have H := hx i; omega⟩
  have he : boxVector u=x := by
    funext i
    exact Int.toNat_of_nonneg (hx i).1
  exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,congrArg (code q) he⟩

abbrev Center (d : ℕ) := Fin d → Bool
abbrev Interior (d q : ℕ) := Fin d → Fin (q-1)
abbrev Parameter (d q : ℕ) := Center d × Interior d q

def bit (b : Bool) : ℤ := if b then 1 else 0
lemma bit_bounds (b : Bool) : 0≤bit b ∧ bit b≤1 := by cases b <;> decide

def centerVector (q : ℕ) {d : ℕ} (v : Center d) : Fin d → ℤ := fun i => (q:ℤ)-1+bit (v i)
def firstVector {q d : ℕ} (u : Interior d q) : Fin d → ℤ := fun i => (u i).val + 1
def secondVector (q : ℕ) {d : ℕ} (p : Parameter d q) : Fin d → ℤ := fun i => centerVector q p.1 i-firstVector p.2 i

def pairCode (q : ℕ) {d : ℕ} (p : Parameter d q) : ℤ×ℤ :=
  (code q (firstVector p.2),code q (secondVector q p))
def centerCode (q : ℕ) {d : ℕ} (v : Center d) : ℤ := code q (centerVector q v)
def differenceVector (q : ℕ) {d : ℕ} (p : Parameter d q) : Fin d → ℤ :=
  fun i => firstVector p.2 i - secondVector q p i

def diffCode (q : ℕ) {d : ℕ} (p : Parameter d q) : ℤ := code q (differenceVector q p)

lemma pairCode_sum (q d : ℕ) (p : Parameter d q) :
    (pairCode q p).1+(pairCode q p).2=centerCode q p.1 := by
  unfold pairCode centerCode code
  rw [←radix_add]
  congr 1
  funext i
  simp [secondVector]

lemma pairCode_diff (q d : ℕ) (p : Parameter d q) :
    (pairCode q p).1-(pairCode q p).2=diffCode q p := by
  unfold pairCode diffCode code differenceVector
  rw [radix_sub]

lemma first_bounds {q d : ℕ} (u : Interior d q) (i : Fin d) :
    1≤ firstVector u i ∧ firstVector u i < (q:ℤ) := by
  have hi := (u i).isLt
  unfold firstVector
  omega

lemma second_bounds {q d : ℕ} (p : Parameter d q) (i : Fin d) :
    0≤ secondVector q p i ∧ secondVector q p i < (q:ℤ) := by
  have hb := bit_bounds (p.1 i)
  have ha := first_bounds p.2 i
  unfold secondVector centerVector
  omega

lemma centerCode_inj (q d : ℕ) : Function.Injective (centerCode q : Center d→ℤ) := by
  intro v w h
  have H : centerVector q v=centerVector q w := radix_inj_bounded (base_pos q) _ _ (by
      intro i
      have hv := bit_bounds (v i)
      have hw := bit_bounds (w i)
      simp only [centerVector,base]
      rw [abs_lt]
      omega) h
  funext i
  have hi := congrFun H i
  simp only [centerVector] at hi
  cases hv : v i <;> cases hw : w i <;> simp [hv,hw,bit] at hi ⊢; omega

lemma diffCode_inj (q d : ℕ) : Function.Injective (diffCode q : Parameter d q→ℤ) := by
  intro p t h
  have H : differenceVector q p=differenceVector q t := radix_inj_bounded (base_pos q) _ _ (by
      intro i
      have hp := first_bounds p.2 i
      have ht := first_bounds t.2 i
      have hp' := second_bounds p i
      have ht' := second_bounds t i
      simp only [differenceVector,base]
      rw [abs_lt]
      omega) h
  have hcenter : p.1=t.1 := by
    funext i
    have hi := congrFun H i
    simp only [differenceVector,secondVector,centerVector] at hi
    cases hp : p.1 i <;> cases ht : t.1 i <;> simp only [hp,ht,bit,Bool.false_eq_true,ite_false,ite_true] at hi ⊢ <;> omega
  apply Prod.ext hcenter
  funext i
  apply Fin.ext
  have hi := congrFun H i
  simp only [differenceVector,secondVector,centerVector,hcenter,firstVector] at hi
  omega

def graph (q : ℕ) {d : ℕ} (S : Finset (Center d)) : Finset (ℤ×ℤ) :=
  (S ×ˢ (Finset.univ : Finset (Interior d q))).image (pairCode q)

lemma graph_subset_box (q d : ℕ) (S : Finset (Center d)) : graph q S ⊆ boxSet q d ×ˢ boxSet q d := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  apply Finset.mem_product.mpr
  exact ⟨code_mem_box _ (fun i => ⟨(by have H := first_bounds p.2 i; omega), (first_bounds p.2 i).2⟩),
    code_mem_box _ (second_bounds p)⟩

lemma sum_graph_eq (q d : ℕ) (hq : 2≤q) (S : Finset (Center d)) :
    sumSet (graph q S)=S.image (centerCode q) := by
  rw [sumSet,graph,Finset.image_image]
  ext c
  simp only [Finset.mem_image,Finset.mem_product,Finset.mem_univ,and_true,Function.comp_apply,pairCode_sum]
  constructor
  · rintro ⟨⟨v,u⟩,hv,hc⟩
    exact ⟨v,hv,hc⟩
  · rintro ⟨v,hv,rfl⟩
    let u : Interior d q := fun _ => ⟨0,by omega⟩
    exact ⟨(v,u),hv,rfl⟩

lemma card_sum_graph (q d : ℕ) (hq : 2≤q) (S : Finset (Center d)) :
    (sumSet (graph q S)).card=S.card := by
  rw [sum_graph_eq q d hq,Finset.card_image_of_injective _ (centerCode_inj q d)]

lemma diff_graph_eq (q d : ℕ) (S : Finset (Center d)) :
    diffSet (graph q S)= (S ×ˢ (Finset.univ : Finset (Interior d q))).image (diffCode q) := by
  rw [diffSet,graph,Finset.image_image]
  congr 1
  funext p
  exact pairCode_diff q d p

lemma card_diff_graph (q d : ℕ) (S : Finset (Center d)) :
    (diffSet (graph q S)).card=S.card*(q-1)^d := by
  rw [diff_graph_eq q d,Finset.card_image_of_injective _ (diffCode_inj q d),Finset.card_product]
  simp

lemma pow_sub_one_estimate (q d : ℕ) (hq : 2≤q) :
    q^d ≤ (q-1)^d+d*q^(d-1) := by
  have H := abs_pow_sub_pow_le (a:=(q:ℤ)) (b:=((q-1:ℕ):ℤ)) (n:=d)
  have Hq : (0:ℤ)≤q := by positivity
  have Hq' : (0:ℤ)≤((q-1:ℕ):ℤ) := by positivity
  have hqrel : ((q-1:ℕ):ℤ)≤(q:ℤ) := by omega
  have Hpow := pow_le_pow_left₀ Hq' hqrel d
  rw [abs_of_nonneg (sub_nonneg.mpr Hpow),abs_of_nonneg (sub_nonneg.mpr hqrel),abs_of_nonneg Hq,abs_of_nonneg Hq',max_eq_left hqrel,
    show (q:ℤ)-((q-1:ℕ):ℤ)=1 by omega,one_mul] at H
  exact_mod_cast (show (q:ℤ)^d ≤ ((q-1:ℕ):ℤ)^d+(d:ℤ)*(q:ℤ)^(d-1) by linarith only [H])

/-- Literal finite integer construction. The all-centers interior box is enough
for the sharp-order lower estimate; padding does not add edges. -/
theorem box_construction (m n d q : ℕ) (_hm : 2≤m) (hmd : m≤2^d) (hq : 2≤q) (hn : q^d≤n) :
    ∃ A : Finset ℤ, ∃ G : Finset (ℤ×ℤ), G⊆A×ˢA ∧ A.card=n ∧ (sumSet G).card=m ∧
      m*n≤(diffSet G).card+m*(n-q^d)+m*d*q^(d-1) := by
  classical
  have hS : m≤(Finset.univ : Finset (Center d)).card := by simpa [Fintype.card_fun] using hmd
  obtain ⟨S,_,hSc⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨A,hA,hAc⟩ := Infinite.exists_superset_card_eq (boxSet q d) n (by simpa using hn)
  refine ⟨A,graph q S,?_,hAc,?_,?_⟩
  · exact (graph_subset_box q d S).trans (Finset.product_subset_product hA hA)
  · rw [card_sum_graph q d hq,hSc]
  · rw [card_diff_graph q d,hSc]
    have H := Nat.mul_le_mul_left m (pow_sub_one_estimate q d hq)
    have hsum : q^d+(n-q^d)=n := Nat.add_sub_of_le hn
    calc
      m*n = m*(q^d+(n-q^d)) := by rw [hsum]
      _ = m*q^d+m*(n-q^d) := by ring
      _ ≤ m*((q-1)^d+d*q^(d-1))+m*(n-q^d) := Nat.add_le_add_right H _
      _ = m*(q-1)^d+m*(n-q^d)+m*d*q^(d-1) := by ring

#print axioms box_construction
end FreimanRestricted.Box
