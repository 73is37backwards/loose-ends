module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace NathansonIncomplete
open Finset

def F (A : Finset ℤ) : Finset ℤ :=
  (A.product (A.product A)).image (fun t => t.1 + 2*t.2.1 + 5*t.2.2)

theorem mem_F {A : Finset ℤ} {s : ℤ} :
    s ∈ F A ↔ ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x+2*y+5*z=s := by
  constructor
  · intro h
    obtain ⟨⟨x,y,z⟩,ht,he⟩ := Finset.mem_image.mp h
    have h1 := Finset.mem_product.mp ht
    have h2 := Finset.mem_product.mp h1.2
    exact ⟨x,h1.1,y,h2.1,z,h2.2,he⟩
  · rintro ⟨x,hx,y,hy,z,hz,he⟩
    exact Finset.mem_image.mpr ⟨(x,y,z),Finset.mem_product.mpr ⟨hx,Finset.mem_product.mpr ⟨hy,hz⟩⟩,he⟩

theorem F_mono : Monotone F := by
  intro A B h s hs
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := mem_F.mp hs
  exact mem_F.mpr ⟨x,h hx,y,h hy,z,h hz,he⟩

theorem F_bounds {A : Finset ℤ} {lo hi : ℤ}
    (h : ∀ a ∈ A, lo  ≤  a ∧ a  ≤  hi) {s : ℤ} (hs : s ∈ F A) :
    8*lo  ≤  s ∧ s  ≤  8*hi := by
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := mem_F.mp hs
  have hx' := h x hx; have hy' := h y hy; have hz' := h z hz
  constructor <;> omega

theorem F_affine (A : Finset ℤ) (c d : ℤ) :
    F (A.image (fun a => c*a+d)) = (F A).image (fun s => c*s+8*d) := by
  ext s
  constructor
  · intro hs
    obtain ⟨x,hx,y,hy,z,hz,he⟩ := mem_F.mp hs
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hy
    obtain ⟨t,ht,ht'⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨a+2*b+5*t,mem_F.mpr ⟨a,ha,b,hb,t,ht,rfl⟩,?_⟩
    rw [←he,←ha',←hb',←ht']
    ring
  · intro hs
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hs
    obtain ⟨x,hx,y,hy,z,hz,he'⟩ := mem_F.mp hr
    refine mem_F.mpr ⟨c*x+d,Finset.mem_image.mpr ⟨x,hx,rfl⟩,c*y+d,
      Finset.mem_image.mpr ⟨y,hy,rfl⟩,c*z+d,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
    rw [←he,←he']; ring

theorem card_F_affine (A : Finset ℤ) (c d : ℤ) (hc : c  ≠  0) :
    (F (A.image (fun a => c*a+d))).card = (F A).card := by
  rw [F_affine,Finset.card_image_of_injective]
  intro x y he
  apply mul_left_cancel₀ hc
  exact add_right_cancel he

def coef (i : Fin 3) : ℤ × ℤ := ![(0,0),(1,0),(0,1)] i

def W : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).image
    (fun t => ((coef t.1).1 + 2*(coef t.2.1).1+5*(coef t.2.2).1,
               (coef t.1).2 + 2*(coef t.2.1).2+5*(coef t.2.2).2))

def evalW (a b : ℤ) : Finset ℤ := W.image (fun t => t.1*a+t.2*b)

theorem W_card : W.card=27 := by decide

theorem W_bounds : ∀ x ∈ W, 0 ≤ x.1 ∧ x.1 ≤ 8 ∧ 0 ≤ x.2 ∧ x.2 ≤ 8 := by decide

def val (a b : ℤ) (i : Fin 3) : ℤ := ![0,a,b] i

theorem val_eq (a b : ℤ) (i : Fin 3) :
    val a b i = (coef i).1*a+(coef i).2*b := by fin_cases i <;> simp [val,coef]

theorem val_mem (a b : ℤ) (i : Fin 3) : val a b i ∈ ({0,a,b} : Finset ℤ) := by
  fin_cases i <;> simp [val]

theorem mem_val {a b x : ℤ} (h : x ∈ ({0,a,b}:Finset ℤ)) :
    ∃ i : Fin 3, val a b i=x := by
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem evalW_eq (a b : ℤ) : evalW a b = F ({0,a,b}:Finset ℤ) := by
  ext s
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
    obtain ⟨⟨i,j,k⟩,_,hw'⟩ := Finset.mem_image.mp hw
    refine mem_F.mpr ⟨val a b i,val_mem _ _ _,val a b j,val_mem _ _ _,val a b k,val_mem _ _ _,?_⟩
    rw [←he,←hw']
    simp only [val_eq]
    ring
  · intro h
    obtain ⟨x,hx,y,hy,z,hz,he⟩ := mem_F.mp h
    obtain ⟨i,hi⟩ := mem_val hx
    obtain ⟨j,hj⟩ := mem_val hy
    obtain ⟨k,hk⟩ := mem_val hz
    refine Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨(i,j,k),Finset.mem_univ _,rfl⟩,?_⟩
    rw [←he,←hi,←hj,←hk]
    simp only [val_eq]
    ring

theorem scale_eval (a b q p : ℤ) (hb : b  ≠  0) (hp : p  ≠  0) (he : p*a=q*b) :
    (evalW a b).card=(evalW q p).card := by
  have h : ((evalW a b).image (fun x => p*x)) = ((evalW q p).image (fun x => b*x)) := by
    unfold evalW
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext x
    dsimp only [Function.comp_apply]
    linear_combination x.1*he
  have h1 : Function.Injective (fun x : ℤ => p*x) := fun x y hxy => mul_left_cancel₀ hp hxy
  have h2 : Function.Injective (fun x : ℤ => b*x) := fun x y hxy => mul_left_cancel₀ hb hxy
  have hc := congrArg Finset.card h
  rwa [Finset.card_image_of_injective _ h1, Finset.card_image_of_injective _ h2] at hc

theorem small_nonAP (q p : ℤ) (hq : 0<q) (hqp : q<p) (hp : p ≤ 8) (hne : p ≠ 2*q) :
    21  ≤  (evalW q p).card := by
  have hp0 : 2 ≤ p := by omega
  interval_cases p <;> interval_cases q <;> first | omega | decide

theorem nonAP_norm (a b : ℤ) (ha : 0<a) (hab : a<b) (hne : b ≠ 2*a) :
    21  ≤  (evalW a b).card := by
  by_cases h : Set.InjOn (fun t : ℤ×ℤ => t.1*a+t.2*b) W
  · unfold evalW
    rw [Finset.card_image_iff.mpr h,W_card]
    decide
  · have hh : ∃ x ∈ W, ∃ y ∈ W, x.1*a+x.2*b=y.1*a+y.2*b ∧ x ≠ y := by
      unfold Set.InjOn at h
      push Not at h
      obtain ⟨x,hx,y,hy,he,hne⟩ := h
      exact ⟨x,hx,y,hy,he,hne⟩
    obtain ⟨x,hx,y,hy,he,hxy⟩ := hh
    have hne1 : x.1 ≠ y.1 := by
      intro h1
      rw [h1] at he
      have h2 : x.2*b=y.2*b := by omega
      exact hxy (Prod.ext h1 (mul_right_cancel₀ (by omega : b ≠ 0) h2))
    wlog hgt : y.1<x.1 generalizing x y
    · exact this y hy x hx he.symm hxy.symm hne1.symm (by omega)
    let p : ℤ := x.1-y.1
    let q : ℤ := y.2-x.2
    have hp : 0<p := by dsimp [p]; omega
    have hp8 : p ≤ 8 := by
      have hx' := W_bounds x hx; have hy' := W_bounds y hy
      dsimp [p]; omega
    have rel : p*a=q*b := by dsimp [p,q]; linear_combination he
    have hq : 0<q := by
      by_contra! hq
      have h1 := mul_pos hp ha
      have h2 := mul_nonpos_of_nonpos_of_nonneg hq (by omega : 0 ≤ b)
      omega
    have hqp : q<p := by
      by_contra! hqp
      have h1 := mul_pos hp (by omega : 0<b-a)
      have h2 := mul_nonneg (by omega : 0 ≤ q-p) (by omega : 0 ≤ b)
      nlinarith
    have hnp : p ≠ 2*q := by
      intro hh
      rw [hh] at rel
      have hz : q*(b-2*a)=0 := by linear_combination -rel
      exact hne (by have := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hq); omega)
    rw [scale_eval a b q p (by omega) (by omega) rel]
    exact small_nonAP q p hq hqp hp8 hnp

theorem triple_norm (a b : ℤ) (ha : 0<a) (hab : a<b) :
    17  ≤  (F ({0,a,b}:Finset ℤ)).card := by
  by_cases he : b=2*a
  · have hset : ({0,a,b}:Finset ℤ)=({0,1,2}:Finset ℤ).image (fun x => a*x+0) := by
      rw [he]; simp [mul_comm]
    rw [hset,card_F_affine _ _ _ (by omega : a ≠ 0)]
    decide
  · rw [←evalW_eq]
    exact (by decide : 17 ≤ 21).trans (nonAP_norm a b ha hab he)

theorem triple_nonAP (x y z : ℤ) (hxy : x<y) (hyz : y<z) (hne : x+z ≠ 2*y) :
    21 ≤ (F ({x,y,z}:Finset ℤ)).card := by
  have hset : ({x,y,z}:Finset ℤ)=({0,y-x,z-x}:Finset ℤ).image (fun t => 1*t+x) := by simp
  rw [hset,card_F_affine _ _ _ (by decide : (1:ℤ) ≠ 0),←evalW_eq]
  exact nonAP_norm _ _ (by omega) (by omega) (by omega)

theorem triple_lower (x y z : ℤ) (hxy : x<y) (hyz : y<z) :
    17 ≤ (F ({x,y,z}:Finset ℤ)).card := by
  have hset : ({x,y,z}:Finset ℤ)=({0,y-x,z-x}:Finset ℤ).image (fun t => 1*t+x) := by simp
  rw [hset,card_F_affine _ _ _ (by decide : (1:ℤ) ≠ 0)]
  exact triple_norm _ _ (by omega) (by omega)

theorem pair_card (x y : ℤ) (hxy : x<y) : (F ({x,y}:Finset ℤ)).card=8 := by
  have hset : ({x,y}:Finset ℤ)=({0,1}:Finset ℤ).image (fun t => (y-x)*t+x) := by simp
  rw [hset,card_F_affine _ _ _ (by omega : y-x ≠ 0)]
  decide


def block (a : ℕ → ℤ) (i j : ℕ) : Finset ℤ := (Icc i j).image a
def count (a : ℕ → ℤ) (i j : ℕ) : ℕ := (F (block a i j)).card

def ordered (a : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ i j, i<j → j ≤ n → a i<a j

theorem ordered_le {a : ℕ → ℤ} {n i j : ℕ} (h : ordered a n) (hij : i ≤ j) (hj : j ≤ n) :
    a i ≤ a j := by
  rcases Nat.eq_or_lt_of_le hij with rfl|hlt
  · exact le_rfl
  · exact (h i j hlt hj).le

theorem block_bounds {a : ℕ → ℤ} {n i j : ℕ} (h : ordered a n) (hj : j ≤ n) :
    ∀ x ∈ block a i j, a i ≤ x ∧ x ≤ a j := by
  intro x hx
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
  have hr' := mem_Icc.mp hr
  exact ⟨ordered_le h hr'.1 (hr'.2.trans hj),ordered_le h hr'.2 hj⟩

theorem block_sub {a : ℕ → ℤ} {i j k l : ℕ} (hki : k ≤ i) (hjl : j ≤ l) :
    block a i j ⊆ block a k l := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_image.mpr ⟨r,mem_Icc.mpr ⟨hki.trans (mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans hjl⟩,rfl⟩

theorem join_count {a : ℕ → ℤ} {n i j k : ℕ} (h : ordered a n)
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    count a i j + count a j k  ≤  count a i k + 1 := by
  let L := F (block a i j)
  let R := F (block a j k)
  have hsub : L∪R ⊆ F (block a i k) := Finset.union_subset
    (F_mono (block_sub le_rfl hjk)) (F_mono (block_sub hij le_rfl))
  have hi : L∩R ⊆ {8*a j} := by
    intro x hx
    have hl := F_bounds (block_bounds h (hjk.trans hk)) (mem_inter.mp hx).1
    have hr := F_bounds (block_bounds h hk) (mem_inter.mp hx).2
    exact mem_singleton.mpr (by omega)
  have hc := Finset.card_union_add_card_inter L R
  have hu := Finset.card_le_card hsub
  have hi' := Finset.card_le_card hi
  rw [card_singleton] at hi'
  unfold count
  change L.card + R.card  ≤  _ + 1
  omega

theorem block_pair (a : ℕ → ℤ) (i : ℕ) : block a i (i+1) = {a i,a (i+1)} := by
  have he : Icc i (i+1) = ({i,i+1}:Finset ℕ) := by
    ext x; simp only [mem_Icc,mem_insert,mem_singleton]; omega
  unfold block
  rw [he]; simp

theorem block_triple (a : ℕ → ℤ) (i : ℕ) : block a i (i+2) = {a i,a (i+1),a (i+2)} := by
  have he : Icc i (i+2) = ({i,i+1,i+2}:Finset ℕ) := by
    ext x; simp only [mem_Icc,mem_insert,mem_singleton]; omega
  unfold block
  rw [he]; simp

theorem count_pair {a : ℕ → ℤ} {n i : ℕ} (h : ordered a n) (hi : i+1 ≤ n) :
    count a i (i+1)=8 := by
  unfold count
  rw [block_pair]
  exact pair_card _ _ (h _ _ (by omega) hi)

theorem count_triple {a : ℕ → ℤ} {n i : ℕ} (h : ordered a n) (hi : i+2 ≤ n) :
    17 ≤ count a i (i+2) := by
  unfold count
  rw [block_triple]
  exact triple_lower _ _ _ (h _ _ (by omega) (by omega)) (h _ _ (by omega) hi)

theorem count_triple_strict {a : ℕ → ℤ} {n i : ℕ} (h : ordered a n) (hi : i+2 ≤ n)
    (hne : a i+a (i+2) ≠ 2*a (i+1)) :
    21 ≤ count a i (i+2) := by
  unfold count
  rw [block_triple]
  exact triple_nonAP _ _ _ (h _ _ (by omega) (by omega)) (h _ _ (by omega) hi) hne

theorem count_basic {a : ℕ → ℤ} {n : ℕ} (h : ordered a n) (i d : ℕ) (hd : i+d ≤ n) :
    8*d ≤ count a i (i+d) := by
  induction d using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    by_cases h0 : d=0
    · simp [h0]
    by_cases h1 : d=1
    · subst d; rw [count_pair h hd]
    have hh := ih (d-2) (by omega) (i+2) (by omega)
    have hT := count_triple h (by omega : i+2 ≤ n)
    have hj := join_count h (by omega : i ≤ i+2) (by omega : i+2 ≤ i+d) hd
    rw [show i+2+(d-2)=i+d by omega] at hh
    omega

theorem count_bad {a : ℕ → ℤ} {n i : ℕ} (h : ordered a n) (hi : i+2 ≤ n)
    (hne : a i+a (i+2) ≠ 2*a (i+1)) :
    8*n+1<count a 0 n := by
  have hp := count_basic h 0 i (by omega)
  rw [zero_add] at hp
  have hs := count_basic h (i+2) (n-(i+2)) (by omega)
  rw [show i+2+(n-(i+2))=n by omega] at hs
  have ht := count_triple_strict h hi hne
  have h1 := join_count h (by omega : 0 ≤ i) (by omega : i ≤ i+2) hi
  have h2 := join_count h (by omega : 0 ≤ i+2) hi (le_refl n)
  omega

theorem F_interval (n : ℕ) (hn : 2 ≤ n) :
    F (Icc (0:ℤ) (n:ℤ))=Icc (0:ℤ) (8*(n:ℤ)) := by
  ext s
  constructor
  · intro hs
    have hb := F_bounds (A:=Icc (0:ℤ) (n:ℤ)) (lo:=0) (hi:=n)
      (fun x hx => mem_Icc.mp hx) hs
    apply mem_Icc.mpr
    omega
  · intro hs
    have hb := mem_Icc.mp hs
    let z := min (s/5) (n:ℤ)
    let r := s-5*z
    let y := min (r/2) (n:ℤ)
    let x := r-2*y
    have hn' : 2 ≤ (n:ℤ) := by exact_mod_cast hn
    have hz : 0 ≤ z ∧ z ≤ (n:ℤ) := by dsimp [z]; omega
    have hr : 0 ≤ r ∧ r ≤ 3*(n:ℤ) := by dsimp [r,z]; omega
    have hy : 0 ≤ y ∧ y ≤ (n:ℤ) := by dsimp [y]; omega
    have hx : 0 ≤ x ∧ x ≤ (n:ℤ) := by dsimp [x,y]; omega
    exact mem_F.mpr ⟨x,mem_Icc.mpr hx,y,mem_Icc.mpr hy,z,mem_Icc.mpr hz,by dsimp [x,r]; ring⟩

def ap (n : ℕ) (x d : ℤ) : Finset ℤ :=
  (Icc (0:ℤ) (n:ℤ)).image (fun t => d*t+x)

theorem card_F_ap (n : ℕ) (hn : 2 ≤ n) (x d : ℤ) (hd : 0<d) :
    (F (ap n x d)).card=8*n+1 := by
  unfold ap
  rw [card_F_affine _ _ _ (ne_of_gt hd),F_interval n hn,Int.card_Icc]
  omega

theorem ap_from_equal_gaps {a : ℕ → ℤ} {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ i, i+2 ≤ n → a i+a (i+2)=2*a (i+1)) :
    ∀ i, i ≤ n → a i=a 0+(a 1-a 0)*(i:ℤ) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h0 : i=0
    · subst i; simp
    by_cases h1 : i=1
    · subst i; simp
    have hp := ih (i-1) (by omega) (by omega)
    have hq := ih (i-2) (by omega) (by omega)
    have he := h (i-2) (by omega)
    rw [show i-2+2=i by omega,show i-2+1=i-1 by omega] at he
    rw [hp,hq] at he
    have e1 : ((i-1:ℕ):ℤ)=(i:ℤ)-1 := by omega
    have e2 : ((i-2:ℕ):ℤ)=(i:ℤ)-2 := by omega
    rw [e1,e2] at he
    linarith

theorem equal_gaps_block {a : ℕ → ℤ} {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ i, i+2 ≤ n → a i+a (i+2)=2*a (i+1)) :
    block a 0 n=ap n (a 0) (a 1-a 0) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
    have hn' := (mem_Icc.mp hi).2
    exact Finset.mem_image.mpr ⟨(i:ℤ),mem_Icc.mpr ⟨by omega,by omega⟩,by
      rw [←he,ap_from_equal_gaps hn h i hn']; ring⟩
  · intro hx
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
    have hh := mem_Icc.mp hi
    have he' : ((i.toNat:ℕ):ℤ)=i := by omega
    have hle : i.toNat ≤ n := by omega
    exact Finset.mem_image.mpr ⟨i.toNat,mem_Icc.mpr ⟨by omega,hle⟩,by
      rw [ap_from_equal_gaps hn h i.toNat hle,he',←he]; ring⟩

theorem finite_order (A : Finset ℤ) (n : ℕ) (hn : A.card=n+1) :
    ∃ a : ℕ → ℤ, ordered a n ∧ block a 0 n=A := by
  let a : ℕ→ℤ := fun i => if hi : i<n+1 then A.orderEmbOfFin hn ⟨i,hi⟩ else 0
  refine ⟨a,?_,?_⟩
  · intro i j hij hj
    dsimp [a]
    rw [dite_eq_left (by omega : i<n+1),dite_eq_left (by omega : j<n+1)]
    exact (A.orderEmbOfFin hn).strictMono (by exact hij)
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have hh := (mem_Icc.mp hi).2
      dsimp [a]
      rw [dite_eq_left (by omega : i<n+1)]
      exact A.orderEmbOfFin_mem hn _
    · intro hx
      rw [←A.image_orderEmbOfFin_univ hn] at hx
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i.val,mem_Icc.mpr ⟨by omega,by omega⟩,by
        dsimp [a]; rw [ite_eq_left i.isLt]; exact he⟩

theorem main (A : Finset ℤ) (hk : 3 ≤ A.card) :
    8*(A.card-1)+1 ≤ (F A).card ∧
    ((F A).card=8*(A.card-1)+1 ↔ ∃ x d : ℤ, 0<d ∧ A=ap (A.card-1) x d) := by
  let n := A.card-1
  have hn : 2 ≤ n := by dsimp [n]; omega
  obtain ⟨a,ha,he⟩ := finite_order A n (by dsimp [n]; omega)
  change 8*n+1 ≤ (F A).card ∧ ((F A).card=8*n+1 ↔ _)
  have hforward : (F A).card=8*n+1 → ∃ x d : ℤ, 0<d ∧ A=ap (A.card-1) x d := by
    intro hc
    have h : ∀ i, i+2 ≤ n → a i+a (i+2)=2*a (i+1) := by
      intro i hi
      by_contra hne
      have hb := count_bad ha hi hne
      unfold count at hb
      rw [he,hc] at hb
      omega
    exact ⟨a 0,a 1-a 0,by have := ha 0 1 (by omega) (by omega); omega,
      he.symm.trans (equal_gaps_block hn h)⟩
  have hback : (∃ x d : ℤ, 0<d ∧ A=ap (A.card-1) x d) → (F A).card=8*n+1 := by
    rintro ⟨x,d,hd,hs⟩
    change A=ap n x d at hs
    rw [hs]; exact card_F_ap n hn x d hd
  refine ⟨?_,⟨hforward,hback⟩⟩
  by_cases h : ∃ i, i+2 ≤ n ∧ a i+a (i+2) ≠ 2*a (i+1)
  · obtain ⟨i,hi,hne⟩ := h
    have hb := count_bad ha hi hne
    unfold count at hb; rw [he] at hb; omega
  · push Not at h
    have hs := he.symm.trans (equal_gaps_block hn h)
    have hd : 0<a 1-a 0 := by have := ha 0 1 (by omega) (by omega); omega
    rw [hs,card_F_ap n hn _ _ hd]

theorem incomplete : 4∉(F ({0,1}:Finset ℤ)) := by decide
theorem ap_witness_three : (F ({0,1,2}:Finset ℤ)).card=17 := by decide

theorem existence (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : Finset ℤ, A.card=k ∧ (F A).card=8*k-7 := by
  refine ⟨Icc (0:ℤ) ((k-1:ℕ):ℤ),?_,?_⟩
  · rw [Int.card_Icc]; omega
  · rw [F_interval (k-1) (by omega),Int.card_Icc]
    omega

end NathansonIncomplete

namespace NathansonFamily
open Finset
open NathansonIncomplete

def affine (A : Finset ℤ) (d t : ℤ) : Finset ℤ := A.image (fun a => d*a+t)

theorem affine_card (A : Finset ℤ) {d t : ℤ} (hd : d ≠ 0) :
    (affine A d t).card=A.card := by
  apply Finset.card_image_of_injective
  intro x y he
  exact mul_left_cancel₀ hd (add_right_cancel he)

theorem affine_comp (A : Finset ℤ) (d t e s : ℤ) :
    affine (affine A d t) e s=affine A (e*d) (e*t+s) := by
  unfold affine
  rw [Finset.image_image]
  congr 1
  funext x
  dsimp only [Function.comp_apply]
  ring

def lift (A B : Finset ℤ) : Finset ℤ :=
  (A.product B).image (fun p => p.1+2*p.2)

theorem mem_lift {A B : Finset ℤ} {x : ℤ} :
    x∈lift A B ↔ ∃ a∈A, ∃ b∈B, a+2*b=x := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,hp,he⟩ := Finset.mem_image.mp hx
    have hh := Finset.mem_product.mp hp
    exact ⟨a,hh.1,b,hh.2,he⟩
  · rintro ⟨a,ha,b,hb,he⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,he⟩

theorem lift_affine (A B : Finset ℤ) (d t s : ℤ) :
    lift (affine A d t) (affine B d s) = affine (lift A B) d (t+2*s) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,he⟩ := mem_lift.mp hx
    obtain ⟨u,hu,hu'⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨u+2*v,mem_lift.mpr ⟨u,hu,v,hv,rfl⟩,?_⟩
    rw [←he,←hu',←hv']; ring
  · intro hx
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,v,hv,he'⟩ := mem_lift.mp hw
    refine mem_lift.mpr ⟨d*u+t,Finset.mem_image.mpr ⟨u,hu,rfl⟩,d*v+s,
      Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    rw [←he,←he']; ring

/-- Elementary chain lower bound for two nonempty integer sets. -/
theorem lift_lower (A B : Finset ℤ) (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card+B.card  ≤  (lift A B).card+1 := by
  let a := A.max' ha
  let b := B.min' hb
  let L := A.image (fun x => x+2*b)
  let R := B.image (fun y => a+2*y)
  have hcL : L.card=A.card := by
    apply Finset.card_image_of_injective
    intro x y h; change x+2*b=y+2*b at h; omega
  have hcR : R.card=B.card := by
    apply Finset.card_image_of_injective
    intro x y h; change a+2*x=a+2*y at h; omega
  have hL : L ⊆ lift A B := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact mem_lift.mpr ⟨u,hu,b,B.min'_mem hb,rfl⟩
  have hR : R ⊆ lift A B := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact mem_lift.mpr ⟨a,A.max'_mem ha,v,hv,rfl⟩
  have hi : L∩R ⊆ {a+2*b} := by
    intro x hx
    obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hx
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hu
    obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp hv
    have h1 : u  ≤  a := A.le_max' u hu
    have h2 : b  ≤  v := B.min'_le v hv
    exact Finset.mem_singleton.mpr (by omega)
  have hu := Finset.card_le_card (Finset.union_subset hL hR)
  have hi' := Finset.card_le_card hi
  rw [Finset.card_singleton] at hi'
  have hc := Finset.card_union_add_card_inter L R
  omega

/-- The extra factor of two comes from the two disjoint parity slices. -/
theorem lift_mixed (A B : Finset ℤ) (he : ∃ a∈A, a%2=0)
    (ho : ∃ a∈A, a%2=1) (hb : B.Nonempty) :
    A.card+2*B.card  ≤  (lift A B).card+2 := by
  let E := A.filter (fun a=>a%2=0)
  let O := A.filter (fun a=>a%2=1)
  have hE : E.Nonempty := by
    obtain ⟨a,ha,hr⟩ := he
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hr⟩⟩
  have hO : O.Nonempty := by
    obtain ⟨a,ha,hr⟩ := ho
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hr⟩⟩
  have hc : E.card+O.card=A.card := by
    have hd : Disjoint E O := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      omega
    rw [←Finset.card_union_of_disjoint hd]
    congr 1
    ext x
    simp only [E,O,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      by_cases hp : x%2=0
      · exact Or.inl ⟨h,hp⟩
      · exact Or.inr ⟨h,by omega⟩
  have hsubE : lift E B ⊆ lift A B := by
    intro x hx
    obtain ⟨u,hu,v,hv,he⟩ := mem_lift.mp hx
    exact mem_lift.mpr ⟨u,(Finset.mem_filter.mp hu).1,v,hv,he⟩
  have hsubO : lift O B ⊆ lift A B := by
    intro x hx
    obtain ⟨u,hu,v,hv,he⟩ := mem_lift.mp hx
    exact mem_lift.mpr ⟨u,(Finset.mem_filter.mp hu).1,v,hv,he⟩
  have hd : Disjoint (lift E B) (lift O B) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u,hu,v,hv,he⟩ := mem_lift.mp hx
    obtain ⟨u',hu',v',hv',he'⟩ := mem_lift.mp hy
    have hr := (Finset.mem_filter.mp hu).2
    have hr' := (Finset.mem_filter.mp hu').2
    omega
  have hsum : (lift E B).card+(lift O B).card  ≤  (lift A B).card := by
    rw [←Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset hsubE hsubO)
  have h1 := lift_lower E B hE hb
  have h2 := lift_lower O B hO hb
  omega

/-- A nontrivial nonnegative finite set containing zero can be repeatedly divided
by two until it contains an odd integer. -/
theorem normalize_nonneg (D : ℕ) (A : Finset ℤ) (h0 : 0∈A) (hk : 3 ≤ A.card)
    (hb : ∀ a∈A, 0 ≤ a ∧ a ≤ (D:ℤ)) :
    ∃ B : Finset ℤ, ∃ d : ℤ, 0<d ∧ A=affine B d 0 ∧
      0∈B ∧ (∃ o∈B, o%2=1) := by
  induction D using Nat.strong_induction_on generalizing A with
  | ind D ih =>
    by_cases hodd : ∃ o∈A, o%2=1
    · exact ⟨A,1,by decide,by simp [affine],h0,hodd⟩
    have heven : ∀ a∈A, a%2=0 := by
      intro a ha
      by_contra he
      exact hodd ⟨a,ha,by omega⟩
    let B := A.image (fun a => a/2)
    have hBA : affine B 2 0=A := by
      unfold affine B
      rw [Finset.image_image]
      ext x
      constructor
      · intro hx
        obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
        have h := heven a ha
        dsimp only [Function.comp_apply] at he
        have e : a=x := by omega
        rwa [←e]
      · intro hx
        have h := heven x hx
        exact Finset.mem_image.mpr ⟨x,hx,by dsimp only [Function.comp_apply]; omega⟩
    have hc : B.card=A.card := by rw [←hBA,affine_card _ (by decide : (2:ℤ) ≠ 0)]
    have hB0 : 0∈B := Finset.mem_image.mpr ⟨0,h0,by decide⟩
    have hBb : ∀ b∈B, 0 ≤ b ∧ b ≤ ((D/2:ℕ):ℤ) := by
      intro b hmem
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hmem
      have h := hb a ha
      omega
    have hD : 0<D := by
      by_contra! h
      have hs : A⊆{0} := by
        intro a ha
        exact Finset.mem_singleton.mpr (by have := hb a ha; omega)
      have := Finset.card_le_card hs
      rw [Finset.card_singleton] at this
      omega
    obtain ⟨C,d,hd,hC,hC0,hCo⟩ := ih (D/2) (by omega) B hB0 (by omega) hBb
    refine ⟨C,2*d,by positivity,?_,hC0,hCo⟩
    rw [←hBA,hC,affine_comp]
    simp

theorem normalize (A : Finset ℤ) (hk : 3 ≤ A.card) :
    ∃ B : Finset ℤ, ∃ d t : ℤ, 0<d ∧ A=affine B d t ∧
      0∈B ∧ (∃ o∈B, o%2=1) := by
  have he : A.Nonempty := Finset.card_pos.mp (by omega)
  let t := A.min' he
  let D := (A.max' he-t).toNat
  let N := affine A 1 (-t)
  have hN0 : 0∈N := Finset.mem_image.mpr ⟨t,A.min'_mem he,by ring⟩
  have hNc : N.card=A.card := affine_card _ (by decide)
  have hNb : ∀ a∈N, 0 ≤ a ∧ a ≤ (D:ℤ) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have h1 : t  ≤  x := A.min'_le x hx
    have h2 : x  ≤  A.max' he := A.le_max' x hx
    dsimp [D]
    omega
  obtain ⟨B,d,hd,hN,hB0,hBo⟩ := normalize_nonneg D N hN0 (by omega) hNb
  refine ⟨B,d,t,hd,?_,hB0,hBo⟩
  have ha : affine N 1 t=A := by
    unfold N
    rw [affine_comp]
    simp [affine]
  rw [←ha,hN,affine_comp]
  simp

def U : ℕ→ℕ
  | 0 => 8
  | r+1 => 2*U r+1

def G : ℕ→Finset ℤ→Finset ℤ
  | 0,A => F A
  | r+1,A => lift A (G r A)

theorem U_pos (r : ℕ) : 0<U r := by
  cases r <;> simp [U]

theorem U_formula (r : ℕ) : U r=9*2^r-1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [U,ih,pow_succ]
    have h : 0<2^r := by positivity
    omega

theorem G_nonempty (r : ℕ) (A : Finset ℤ) (hA : A.Nonempty) : (G r A).Nonempty := by
  induction r with
  | zero =>
    obtain ⟨a,ha⟩ := hA
    exact ⟨a+2*a+5*a,mem_F.mpr ⟨a,ha,a,ha,a,ha,rfl⟩⟩
  | succ r ih =>
    obtain ⟨a,ha⟩ := hA
    obtain ⟨b,hb⟩ := ih
    exact ⟨a+2*b,mem_lift.mpr ⟨a,ha,b,hb,rfl⟩⟩

theorem G_affine (r : ℕ) (A : Finset ℤ) (d t : ℤ) :
    G r (affine A d t)=affine (G r A) d ((U r:ℤ)*t) := by
  induction r with
  | zero =>
    change F (affine A d t)=affine (F A) d ((U 0:ℤ)*t)
    unfold affine
    rw [F_affine]
    rfl
  | succ r ih =>
    rw [G,G,ih,lift_affine,U]
    push_cast
    congr 1
    ring

theorem G_affine_card (r : ℕ) (A : Finset ℤ) {d t : ℤ} (hd : d ≠ 0) :
    (G r (affine A d t)).card=(G r A).card := by
  rw [G_affine,affine_card _ hd]

theorem lift_interval (n m : ℕ) (hn : 1 ≤ n) :
    lift (Icc (0:ℤ) (n:ℤ)) (Icc (0:ℤ) (m:ℤ)) =
      Icc (0:ℤ) ((n:ℤ)+2*(m:ℤ)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,he⟩ := mem_lift.mp hx
    have h1 := Finset.mem_Icc.mp ha
    have h2 := Finset.mem_Icc.mp hb
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro hx
    have h := Finset.mem_Icc.mp hx
    let b := min (x/2) (m:ℤ)
    let a := x-2*b
    have hn' : 1 ≤ (n:ℤ) := by omega
    have hb : 0 ≤ b ∧ b ≤ (m:ℤ) := by dsimp [b]; omega
    have ha : 0 ≤ a ∧ a ≤ (n:ℤ) := by dsimp [a,b]; omega
    exact mem_lift.mpr ⟨a,Finset.mem_Icc.mpr ha,b,Finset.mem_Icc.mpr hb,by dsimp [a]; ring⟩

theorem G_interval (r n : ℕ) (hn : 2 ≤ n) :
    G r (Icc (0:ℤ) (n:ℤ))=Icc (0:ℤ) ((U r:ℤ)*(n:ℤ)) := by
  induction r with
  | zero => exact F_interval n hn
  | succ r ih =>
    rw [G,ih,←Nat.cast_mul,lift_interval n (U r*n) (by omega),U]
    push_cast
    congr 1
    ring

theorem G_ap (r n : ℕ) (hn : 2 ≤ n) (x d : ℤ) (hd : 0<d) :
    (G r (ap n x d)).card=U r*n+1 := by
  change (G r (affine (Icc (0:ℤ) (n:ℤ)) d x)).card=_
  rw [G_affine_card _ _ (ne_of_gt hd),G_interval _ _ hn,Int.card_Icc]
  omega

theorem main_family (r : ℕ) (A : Finset ℤ) (hk : 3 ≤ A.card) :
    U r*(A.card-1)+1 ≤ (G r A).card ∧
    ((G r A).card=U r*(A.card-1)+1 ↔ ∃ x d : ℤ, 0<d ∧ A=ap (A.card-1) x d) := by
  induction r generalizing A with
  | zero => exact NathansonIncomplete.main A hk
  | succ r ih =>
    obtain ⟨B,d,t,hd,hA,hB0,hBo⟩ := normalize A hk
    have hc : A.card=B.card := hA ▸ affine_card _ (ne_of_gt hd)
    have hBk : 3 ≤ B.card := by omega
    have hG := ih B hBk
    have hGe : ∃ a∈B, a%2=0 := ⟨0,hB0,by decide⟩
    have hGn : (G r B).Nonempty := G_nonempty _ _ (Finset.card_pos.mp (by omega))
    have hL := lift_mixed B (G r B) hGe hBo hGn
    have hcard : (G (r+1) A).card=(G (r+1) B).card := hA ▸ G_affine_card _ _ (ne_of_gt hd)
    change (G (r+1) A).card=(lift B (G r B)).card at hcard
    have hcalc : U (r+1)*(A.card-1)+1=2*(U r*(B.card-1)+1)+B.card-2 := by
      rw [hc,U,Nat.add_mul,Nat.mul_assoc,one_mul]
      omega
    have hlow : U (r+1)*(A.card-1)+1 ≤ (G (r+1) A).card := by
      rw [hcalc,hcard]
      omega
    refine ⟨hlow,⟨?_,?_⟩⟩
    · intro he
      rw [hcalc,hcard] at he
      have hE : (G r B).card=U r*(B.card-1)+1 := by omega
      obtain ⟨x,s,hs,hB⟩ := hG.2.mp hE
      refine ⟨d*x+t,d*s,by positivity,?_⟩
      rw [hc]
      calc
        A = affine B d t := hA
        _ = affine (ap (B.card-1) x s) d t := congrArg (fun C => affine C d t) hB
        _ = ap (B.card-1) (d*x+t) (d*s) := affine_comp _ _ _ _ _
    · rintro ⟨x,s,hs,hA'⟩
      have hn : 2 ≤ A.card-1 := by omega
      have he := G_ap (r+1) (A.card-1) hn x s hs
      rw [←hA'] at he
      exact he

theorem existence_family (r k : ℕ) (hk : 3 ≤ k) :
    ∃ A : Finset ℤ, A.card=k ∧ (G r A).card=U r*(k-1)+1 := by
  refine ⟨Icc (0:ℤ) ((k-1:ℕ):ℤ),?_,?_⟩
  · rw [Int.card_Icc]; omega
  · rw [G_interval r (k-1) (by omega),Int.card_Icc]
    omega

theorem missing_family (r : ℕ) : ((4*2^r:ℕ):ℤ)∉G r ({0,1}:Finset ℤ) := by
  induction r with
  | zero => exact incomplete
  | succ r ih =>
    intro h
    obtain ⟨a,ha,b,hb,he⟩ := mem_lift.mp h
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    push_cast at he
    rw [pow_succ] at he
    rcases ha with rfl|rfl
    · have hbe : b=((4*2^r:ℕ):ℤ) := by push_cast; omega
      exact ih (hbe ▸ hb)
    · omega

end NathansonFamily
