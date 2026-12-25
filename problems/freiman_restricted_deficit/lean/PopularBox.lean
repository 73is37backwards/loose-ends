module

public import problems.freiman_restricted_deficit.lean.PopularInterval

@[expose] public section


namespace FreimanRestricted.Popular
open Finset
open scoped BigOperators

abbrev Vec (d : ℕ) := Fin d → ℤ

def base (N : ℤ) := 4*N+3
def code (N : ℤ) {d : ℕ} (x : Vec d) : ℤ := Box.radix (base N) x

lemma code_add (N : ℤ) {d : ℕ} (x y : Vec d) :
    code N (fun i => x i+y i)=code N x+code N y := Box.radix_add _ _ _

lemma code_sub (N : ℤ) {d : ℕ} (x y : Vec d) :
    code N (fun i => x i-y i)=code N x-code N y := Box.radix_sub _ _ _

lemma code_inj {N : ℤ} (hN:3≤N) {d : ℕ} {x y : Vec d}
    (hxy : ∀ i, |x i-y i|≤4*N) (he : code N x=code N y) : x=y := by
  apply Box.radix_inj_bounded (M:=base N) (by unfold base; omega) x y _ he
  intro i
  have H := hxy i
  unfold base
  omega

def vecBox (N : ℤ) (d : ℕ) : Finset (Vec d) := Fintype.piFinset (fun _=>punctured N)
def intBox (N : ℤ) (d : ℕ) : Finset ℤ := (vecBox N d).image (code N)

lemma mem_vecBox {N : ℤ} {d : ℕ} {x : Vec d} :
    x ∈ vecBox N d ↔ ∀ i, x i ∈ punctured N := Fintype.mem_piFinset

lemma vec_bounds {N : ℤ} {d : ℕ} {x : Vec d} (hx : x∈vecBox N d) (i : Fin d) :
    -N≤x i ∧ x i≤N-1 :=
  ⟨(mem_punctured.mp (mem_vecBox.mp hx i)).2.1,(mem_punctured.mp (mem_vecBox.mp hx i)).2.2⟩

lemma code_injOn_box {N : ℤ} (hN:3≤N) (d : ℕ) :
    Set.InjOn (code N) (vecBox N d : Set (Vec d)) := by
  intro x hx y hy he
  apply code_inj hN _ he
  intro i
  have H := vec_bounds (show x∈vecBox N d from hx) i
  have J := vec_bounds (show y∈vecBox N d from hy) i
  rw [abs_le]
  omega

lemma card_intBox (N : ℤ) (hN : 3≤N) (d : ℕ) :
    (intBox N d).card=((2*N-1).toNat)^d := by
  rw [intBox,card_image_of_injOn (code_injOn_box hN d),vecBox,Fintype.card_piFinset]
  simp [card_punctured N hN]

def vectorFiber (N : ℤ) {d : ℕ} (s : Vec d) : Finset (Vec d) :=
  Fintype.piFinset (fun i => fiber (punctured N) (s i))

lemma vectorFiber_mem {N : ℤ} {d : ℕ} {s a : Vec d} :
    a∈vectorFiber N s ↔ a∈vecBox N d ∧ (fun i=>s i-a i)∈vecBox N d := by
  simp only [vectorFiber,Fintype.mem_piFinset,mem_fiber,mem_vecBox,forall_and]

lemma fiber_intBox (N : ℤ) (hN : 3≤N) (d : ℕ) (s : Vec d)
    (hs : ∀ i, -2*N≤s i ∧ s i≤2*N-2) :
    fiber (intBox N d) (code N s) = (vectorFiber N s).image (code N) := by
  ext a
  constructor
  · intro ha
    obtain ⟨ha,hb⟩ := mem_fiber.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,hycode⟩ := mem_image.mp hb
    have H : code N (fun i=>x i+y i)=code N s := by rw [code_add,hycode]; ring
    have H' := code_inj hN (x:=fun i=>x i+y i) (y:=s) (by
      intro i
      have X:=vec_bounds hx i
      have Y:=vec_bounds hy i
      have S:=hs i
      rw [abs_le]
      omega) H
    have hy' : (fun i=>s i-x i)=y := by
      funext i
      have h := congrFun H' i
      omega
    exact mem_image.mpr ⟨x,vectorFiber_mem.mpr ⟨hx,hy' ▸ hy⟩,rfl⟩
  · rintro ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hy⟩ := vectorFiber_mem.mp hx
    apply mem_fiber.mpr
    exact ⟨mem_image.mpr ⟨x,hx,rfl⟩,mem_image.mpr ⟨_,hy,code_sub N s x⟩⟩

lemma reps_intBox (N : ℤ) (hN : 3≤N) (d : ℕ) (s : Vec d)
    (hs : ∀ i, -2*N≤s i ∧ s i≤2*N-2) :
    reps (intBox N d) (code N s) = ∏ i, reps (punctured N) (s i) := by
  rw [reps,fiber_intBox N hN d s hs,card_image_of_injOn,vectorFiber,Fintype.card_piFinset]
  · rfl
  · apply (code_injOn_box hN d).mono
    intro x hx
    exact (vectorFiber_mem.mp hx).1

lemma reps_intBox_le (N : ℤ) (hN : 3≤N) (d : ℕ) (s : ℤ) :
    reps (intBox N d) s≤((2*N-2).toNat)^d := by
  by_cases h : reps (intBox N d) s=0
  · omega
  · have hn : (fiber (intBox N d) s).Nonempty := card_pos.mp (by unfold reps at h; omega)
    obtain ⟨a,ha⟩ := hn
    obtain ⟨ha,hb⟩ := mem_fiber.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,hycode⟩ := mem_image.mp hb
    have hs : s=code N (fun i=>x i+y i) := by rw [code_add,hycode]; ring
    rw [hs,reps_intBox N hN d _ (by intro i; have X:=vec_bounds hx i; have Y:=vec_bounds hy i; omega)]
    simpa using prod_le_pow_card (univ : Finset (Fin d)) (fun i=>reps (punctured N) (x i+y i)) _ (fun i _=>reps_le N _ hN)

def centerVec {d : ℕ} (v : Fin d → Bool) : Vec d := fun i=>if v i then 0 else -1
def topSums (N : ℤ) (d : ℕ) : Finset ℤ := univ.image (fun v : Fin d → Bool => code N (centerVec v))

lemma center_bounds {d : ℕ} (v : Fin d→Bool) (i : Fin d) :
    -1≤centerVec v i ∧ centerVec v i≤0 := by
  unfold centerVec
  split <;> omega

lemma center_inj (N : ℤ) (hN : 3≤N) (d : ℕ) :
    Function.Injective (fun v : Fin d → Bool=>code N (centerVec v)) := by
  intro v w h
  have H := code_inj hN (x:=centerVec v) (y:=centerVec w) (by
    intro i
    have V:=center_bounds v i
    have W:=center_bounds w i
    rw [abs_le]; omega) h
  funext i
  have hi := congrFun H i
  dsimp only [centerVec] at hi
  cases hv : v i <;> cases hw : w i <;> simp [hv,hw] at hi ⊢

lemma card_topSums (N : ℤ) (hN : 3≤N) (d : ℕ) : (topSums N d).card=2^d := by
  rw [topSums,card_image_of_injective _ (center_inj N hN d)]
  simp

lemma reps_topSums (N : ℤ) (hN : 3≤N) (d : ℕ) {s : ℤ} (hs : s∈topSums N d) :
    reps (intBox N d) s=((2*N-2).toNat)^d := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hs
  rw [reps_intBox N hN d _ (by intro i; have V:=center_bounds v i; omega)]
  have he (i : Fin d) : reps (punctured N) (centerVec v i)=(2*N-2).toNat :=
    (top_exact N _ hN).mpr (by unfold centerVec; split <;> simp)
  simp [he]

lemma subset_top_popular (N : ℤ) (hN : 3≤N) (d : ℕ) (S : Finset ℤ)
    (hS : S⊆topSums N d) : IsPopular (intBox N d) S := by
  intro s hs
  rw [reps_topSums N hN d (hS hs)]
  constructor
  · apply Nat.pow_pos
    omega
  · intro t _
    exact reps_intBox_le N hN d t

#print axioms reps_intBox
#print axioms subset_top_popular
end FreimanRestricted.Popular
