module

public import Mathlib.Tactic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval

@[expose] public section
open scoped Pointwise
namespace MSTDInterior
set_option maxRecDepth 100000

def embed (P Q : Finset ℤ) (W : ℤ) : Finset ℤ :=
  (P.product Q).image (fun z => z.1+W*z.2)

theorem mem_embed {P Q : Finset ℤ} {W n : ℤ} :
    n∈embed P Q W ↔ ∃ a∈P,∃ b∈Q,a+W*b=n := by
  constructor
  · intro hn
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hn
    exact ⟨a,(Finset.mem_product.mp hab).1,b,(Finset.mem_product.mp hab).2,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩

theorem card_embed (P Q : Finset ℤ) (W : ℤ) (hW : 0<W)
    (hP : ∀ a∈P, ∀ b∈P, -W < a-b ∧ a-b < W) :
    (embed P Q W).card=P.card*Q.card := by
  unfold embed
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_product P Q
  · intro x hx y hy he
    have hx' := (Finset.mem_product.mp hx).1
    have hy' := (Finset.mem_product.mp hy).1
    have hh := hP x.1 hx' y.1 hy'
    have h2 : x.2=y.2 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · have h' : (1:ℤ)≤y.2-x.2 := by omega
        have hh' : W≤W*(y.2-x.2) := by nlinarith
        change x.1+W*x.2=y.1+W*y.2 at he
        nlinarith
      · have h' : (1:ℤ)≤x.2-y.2 := by omega
        have hh' : W≤W*(x.2-y.2) := by nlinarith
        change x.1+W*x.2=y.1+W*y.2 at he
        nlinarith
    change x.1+W*x.2=y.1+W*y.2 at he
    rw [h2] at he
    exact Prod.ext (by omega) h2

theorem embed_add (P Q : Finset ℤ) (W : ℤ) :
    embed P Q W+embed P Q W=embed (P+P) (Q+Q) W := by
  ext n
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_embed.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_embed.mp hy
    exact mem_embed.mpr ⟨a+c,Finset.mem_add.mpr ⟨a,ha,c,hc,rfl⟩,b+d,
      Finset.mem_add.mpr ⟨b,hb,d,hd,rfl⟩,by ring⟩
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_embed.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_add.mp hy
    exact Finset.mem_add.mpr ⟨a+W*c,mem_embed.mpr ⟨a,ha,c,hc,rfl⟩,b+W*d,
      mem_embed.mpr ⟨b,hb,d,hd,rfl⟩,by ring⟩

theorem embed_sub (P Q : Finset ℤ) (W : ℤ) :
    embed P Q W-embed P Q W=embed (P-P) (Q-Q) W := by
  ext n
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_embed.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_embed.mp hy
    exact mem_embed.mpr ⟨a-c,Finset.mem_sub.mpr ⟨a,ha,c,hc,rfl⟩,b-d,
      Finset.mem_sub.mpr ⟨b,hb,d,hd,rfl⟩,by ring⟩
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_embed.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_sub.mp hy
    exact Finset.mem_sub.mpr ⟨a+W*c,mem_embed.mpr ⟨a,ha,c,hc,rfl⟩,b+W*d,
      mem_embed.mpr ⟨b,hb,d,hd,rfl⟩,by ring⟩

def S : Finset ℤ := {0,2,3,4,7,11,12,14}
theorem S_card : S.card=8 := by decide
theorem S_sum : (S+S).card=26 := by decide
theorem S_diff : (S-S).card=25 := by decide

theorem S_bounds {a : ℤ} (ha : a∈S) : 0≤a ∧ a≤14 := by simp [S] at ha; omega

def P : ℕ → Finset ℤ
| 0 => {0}
| n+1 => embed S (P n) 29

theorem P_card (n : ℕ) : (P n).card=8^n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P,card_embed,S_card,ih,pow_succ,mul_comm]
    · omega
    · intro a ha b hb
      have h := S_bounds ha
      have h' := S_bounds hb
      omega

theorem P_sum (n : ℕ) : (P n+P n).card=26^n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P,embed_add,card_embed,S_sum,ih,pow_succ,mul_comm]
    · omega
    · intro a ha b hb
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp ha
      obtain ⟨z,hz,w,hw,rfl⟩ := Finset.mem_add.mp hb
      have h1 := S_bounds hx
      have h2 := S_bounds hy
      have h3 := S_bounds hz
      have h4 := S_bounds hw
      omega

theorem P_diff (n : ℕ) : (P n-P n).card=25^n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P,embed_sub,card_embed,S_diff,ih,pow_succ,mul_comm]
    · omega
    · intro a ha b hb
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp ha
      obtain ⟨z,hz,w,hw,rfl⟩ := Finset.mem_sub.mp hb
      have h1 := S_bounds hx
      have h2 := S_bounds hy
      have h3 := S_bounds hz
      have h4 := S_bounds hw
      omega

def layers (Q : Finset ℤ) (W r : ℤ) := embed Q (Finset.Icc 0 (r-1)) W

theorem interval_sum (r : ℤ) (hr : 1≤r) :
    Finset.Icc (0:ℤ) (r-1)+Finset.Icc 0 (r-1)=Finset.Icc 0 (2*r-2) := by
  ext n
  constructor
  · intro hn
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hn
    obtain ⟨ha1,ha2⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1,hb2⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro hn
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    by_cases h : n≤r-1
    · exact Finset.mem_add.mpr ⟨n,Finset.mem_Icc.mpr ⟨hn1,h⟩,0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · exact Finset.mem_add.mpr ⟨r-1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,n-(r-1),Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

theorem interval_diff (r : ℤ) (hr : 1≤r) :
    Finset.Icc (0:ℤ) (r-1)-Finset.Icc 0 (r-1)=Finset.Icc (1-r) (r-1) := by
  ext n
  constructor
  · intro hn
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hn
    obtain ⟨ha1,ha2⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1,hb2⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro hn
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    by_cases h : 0≤n
    · exact Finset.mem_sub.mpr ⟨n,Finset.mem_Icc.mpr ⟨h,hn2⟩,0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · exact Finset.mem_sub.mpr ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,-n,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

theorem layers_sizes (Q : Finset ℤ) (W r M : ℤ) (hM : 0≤M)
    (hQ : ∀ a∈Q, 0≤a ∧ a≤M) (hW : 2*M<W) (hr : 1≤r) :
    (layers Q W r+layers Q W r).card=(Q+Q).card*(2*r-1).toNat ∧
    (layers Q W r-layers Q W r).card=(Q-Q).card*(2*r-1).toNat := by
  constructor
  · rw [layers,embed_add,card_embed,interval_sum r hr,Int.card_Icc]
    · congr 1; omega
    · omega
    · intro a ha b hb
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp ha
      obtain ⟨z,hz,w,hw,rfl⟩ := Finset.mem_add.mp hb
      have h1 := hQ x hx
      have h2 := hQ y hy
      have h3 := hQ z hz
      have h4 := hQ w hw
      omega
  · rw [layers,embed_sub,card_embed,interval_diff r hr,Int.card_Icc]
    · congr 1; omega
    · omega
    · intro a ha b hb
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp ha
      obtain ⟨z,hz,w,hw,rfl⟩ := Finset.mem_sub.mp hb
      have h1 := hQ x hx
      have h2 := hQ y hy
      have h3 := hQ z hz
      have h4 := hQ w hw
      omega

theorem P_bounds (n : ℕ) {a : ℤ} (ha : a∈P n) :
    0≤a ∧ 2*a < (29:ℤ)^n := by
  induction n generalizing a with
  | zero =>
    simp [P] at ha
    subst a
    norm_num
  | succ n ih =>
    rw [P] at ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_embed.mp ha
    have h1 := S_bounds hx
    have h2 := ih hy
    rw [pow_succ]
    constructor <;> omega

theorem power_gap (n : ℕ) :
    (26:ℤ)^(n+1)-25^(n+1) ≥ (n+1:ℕ)*(8:ℤ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : (8:ℤ)^(n+1) ≤ 25^(n+1) := by gcongr; norm_num
    have hpos : 0≤(8:ℤ)^n := by positivity
    have hgap : 0≤(26:ℤ)^(n+1)-25^(n+1) := sub_nonneg.mpr (by gcongr; norm_num)
    rw [pow_succ (8:ℤ)] at hpow
    rw [show n+1+1=n+1+1 by rfl,pow_succ (26:ℤ),pow_succ (25:ℤ)]
    push_cast
    rw [pow_succ (8:ℤ)]
    push_cast at ih
    nlinarith

theorem unbounded_arithmetic (K : ℕ) :
    ∃ n : ℕ, 0<n ∧ (K:ℤ)*(8:ℤ)^n < 2*((26:ℤ)^n-25^n) := by
  refine ⟨4*K+1,by omega,?_⟩
  have hh := power_gap (4*K)
  have hpos : 0<(8:ℤ)^(4*K) := by positivity
  push_cast at hh
  rw [pow_succ (8:ℤ)]
  nlinarith

/-- With this period, the layered construction has exact cardinalities and
strictly positive defect increment, exceeding any prescribed multiple K
of the length of one block. -/
theorem unbounded_layer_growth (K : ℕ) :
    ∃ n : ℕ, 0<n ∧ ∃ W : ℤ, ∀ r : ℤ, 1≤r →
      let X := layers (P n) W r
      let Y := layers (P n) W (r+1)
      ((X-X).card < (X+X).card) ∧
        (K:ℤ)*((P n).card:ℤ) <
          ((Y+Y).card:ℤ)-((Y-Y).card:ℤ)-(((X+X).card:ℤ)-((X-X).card:ℤ)) := by
  obtain ⟨n,hn,hK⟩ := unbounded_arithmetic K
  let M : ℤ := 29^n
  let W : ℤ := 2*M+1
  refine ⟨n,hn,W,?_⟩
  intro r hr
  have hM : 0≤M := by dsimp [M]; positivity
  have hQ : ∀ a∈P n, 0≤a ∧ a≤M := by
    intro a ha
    have h := P_bounds n ha
    change 0≤a ∧ 2*a<M at h
    omega
  have hW : 2*M<W := by dsimp [W]; omega
  have hsz := layers_sizes (P n) W r M hM hQ hW hr
  have hsz' := layers_sizes (P n) W (r+1) M hM hQ hW (by omega)
  dsimp
  rw [hsz.1,hsz.2,hsz'.1,hsz'.2,P_card,P_sum,P_diff]
  constructor
  · have hh : (25:ℕ)^n < 26^n := by
      exact Nat.pow_lt_pow_left (by omega) (by omega)
    exact Nat.mul_lt_mul_of_pos_right hh (by omega)
  · push_cast
    rw [Int.toNat_of_nonneg (by omega : 0≤2*(r+1)-1),
      Int.toNat_of_nonneg (by omega : 0≤2*r-1)]
    nlinarith

end MSTDInterior
