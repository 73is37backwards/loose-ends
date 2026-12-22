module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

@[expose] public section
open Finset Function
namespace ErdosHall
noncomputable section

/-- Literal strict interlocking condition, excluding only divisor 1. -/
def Interlock (m n : ℕ) : Prop :=
  (∀ a b : ℕ, 1<a → 1<b → a∣n → b∣n → a<b → ∃ d,d∣m ∧ a<d ∧ d<b) ∧
  (∀ a b : ℕ, 1<a → 1<b → a∣m → b∣m → a<b → ∃ d,d∣n ∧ a<d ∧ d<b)

def tau (n:ℕ) : ℕ := n.divisors.card

def countLe (n y:ℕ) : ℕ := (n.divisors.filter (·≤y)).card

def nontriv (n : ℕ) : Finset ℕ := n.divisors.filter (fun d=>1<d)

def Between (X Y : Finset ℕ) : Prop := ∀ a∈X,∀ b∈X,a<b → ∃ d∈Y,a<d ∧ d<b

theorem mem_nontriv {n d : ℕ} (hn : 0<n) : d∈nontriv n ↔ d∣n ∧ 1<d := by
  simp [nontriv,Nat.mem_divisors,ne_of_gt hn]

theorem nontriv_card {n : ℕ} (hn : 0<n) : (nontriv n).card+1=tau n := by
  classical
  have h : nontriv n = n.divisors.erase 1 := by
    ext d
    simp only [nontriv,mem_filter,mem_erase,Nat.mem_divisors]
    have hp : d∣n → 0<d := fun hd => Nat.pos_of_dvd_of_pos hd hn
    grind
  rw [h,card_erase_of_mem (Nat.one_mem_divisors.mpr (ne_of_gt hn))]
  unfold tau
  have H := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (ne_of_gt hn)⟩
  omega

theorem between_nontriv {m n : ℕ} (hm : 0<m) (hn : 0<n) (h:Interlock m n) :
    Between (nontriv n) (nontriv m) ∧ Between (nontriv m) (nontriv n) := by
  constructor
  · intro a ha b hb hab
    obtain ⟨ha',ha1⟩ := (mem_nontriv hn).mp ha
    obtain ⟨hb',hb1⟩ := (mem_nontriv hn).mp hb
    obtain ⟨d,hd,had,hdb⟩ := h.1 a b ha1 hb1 ha' hb' hab
    exact ⟨d,(mem_nontriv hm).mpr ⟨hd,by omega⟩,had,hdb⟩
  · intro a ha b hb hab
    obtain ⟨ha',ha1⟩ := (mem_nontriv hm).mp ha
    obtain ⟨hb',hb1⟩ := (mem_nontriv hm).mp hb
    obtain ⟨d,hd,had,hdb⟩ := h.2 a b ha1 hb1 ha' hb' hab
    exact ⟨d,(mem_nontriv hn).mpr ⟨hd,by omega⟩,had,hdb⟩

/-- At most one extra point in the first set, by injecting its adjacent gaps
into the second set. -/
theorem between_card (X Y : Finset ℕ) (h : Between X Y) : X.card≤Y.card+1 := by
  classical
  let E : Fin X.card ↪o ℕ := X.orderEmbOfFin rfl
  let lo : Fin (X.card-1) → Fin X.card := fun i=>⟨i.val,by have hi:=i.isLt; omega⟩
  let hi : Fin (X.card-1) → Fin X.card := fun i=>⟨i.val+1,by have hi:=i.isLt; omega⟩
  have hg (i : Fin (X.card-1)) : ∃ d∈Y,E (lo i) < d ∧ d < E (hi i) := by
    have hl : lo i < hi i := by change i.val < i.val+1; omega
    exact h _ (orderEmbOfFin_mem X rfl _) _ (orderEmbOfFin_mem X rfl _) (E.strictMono hl)
  choose f hf hfl hfr using hg
  let g : Fin (X.card-1) → ↥Y := fun i=>⟨f i,hf i⟩
  have hj : Injective g := by
    intro i j eq
    have H := congrArg Subtype.val eq
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hij
    · have h' : E (hi i) ≤ E (lo j) := E.monotone (by change i.val+1 ≤ j.val; omega)
      change f i=f j at H
      have H1 := hfr i
      have H2 := hfl j
      omega
    · have h' : E (hi j) ≤ E (lo i) := E.monotone (by change j.val+1 ≤ i.val; omega)
      change f i=f j at H
      have H1 := hfr j
      have H2 := hfl i
      omega

  have H := Fintype.card_le_of_injective g hj
  rw [Fintype.card_fin,Fintype.card_coe] at H
  omega

/-- A common point of strictly alternating sets forces both sets to be singletons. -/
theorem common_point_singleton (X Y : Finset ℕ) (hXY : Between X Y) (hYX : Between Y X)
    {d:ℕ} (hdX : d∈X) (hdY : d∈Y) : X∪Y={d} := by
  classical
  have H (e:ℕ) (he:e∈X∪Y) : e=d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let P := (X∪Y).filter (·<d)
      have hP : P.Nonempty := ⟨e,mem_filter.mpr ⟨he,hlt⟩⟩
      let c := P.max' hP
      have hcP := max'_mem P hP
      obtain ⟨hc, hcd⟩ := mem_filter.mp hcP
      obtain hcX|hcY := mem_union.mp hc
      · obtain ⟨z,hz,hcz,hzd⟩ := hXY c hcX d hdX hcd
        have hzP : z∈P := mem_filter.mpr ⟨mem_union_right _ hz,hzd⟩
        exact (not_lt_of_ge (le_max' P z hzP)) hcz
      · obtain ⟨z,hz,hcz,hzd⟩ := hYX c hcY d hdY hcd
        have hzP : z∈P := mem_filter.mpr ⟨mem_union_left _ hz,hzd⟩
        exact (not_lt_of_ge (le_max' P z hzP)) hcz
    · let P := (X∪Y).filter (d<·)
      have hP : P.Nonempty := ⟨e,mem_filter.mpr ⟨he,hgt⟩⟩
      let c := P.min' hP
      have hcP := min'_mem P hP
      obtain ⟨hc,hdc⟩ := mem_filter.mp hcP
      obtain hcX|hcY := mem_union.mp hc
      · obtain ⟨z,hz,hdz,hzc⟩ := hXY d hdX c hcX hdc
        have hzP : z∈P := mem_filter.mpr ⟨mem_union_right _ hz,hdz⟩
        exact (not_lt_of_ge (min'_le P z hzP)) hzc
      · obtain ⟨z,hz,hdz,hzc⟩ := hYX d hdY c hcY hdc
        have hzP : z∈P := mem_filter.mpr ⟨mem_union_left _ hz,hdz⟩
        exact (not_lt_of_ge (min'_le P z hzP)) hzc
  ext e
  constructor
  · intro he; simp [H e he]
  · intro he; rcases mem_singleton.mp he with rfl; exact mem_union_left Y hdX

theorem nontriv_disjoint {m n : ℕ} (hm:0<m) (hn:0<n) (h:Interlock m n) (hτ:4≤tau n) :
    Disjoint (nontriv n) (nontriv m) := by
  apply disjoint_left.mpr
  intro d hdN hdM
  obtain ⟨h1,h2⟩ := between_nontriv hm hn h
  have H := common_point_singleton _ _ h1 h2 hdN hdM
  have hs : (nontriv n).card ≤ 1 := by
    calc
      _ ≤ ((nontriv n)∪(nontriv m)).card := card_le_card subset_union_left
      _ = 1 := by rw [H,card_singleton]
  have hcard := nontriv_card hn
  omega

theorem common_divisor_one {m n d:ℕ} (hm:0<m) (hn:0<n) (h:Interlock m n) (hτ:4≤tau n)
    (hdm:d∣m) (hdn:d∣n) : d=1 := by
  have hdpos := Nat.pos_of_dvd_of_pos hdn hn
  by_contra hne
  have hd1 : 1<d := by omega
  exact disjoint_left.mp (nontriv_disjoint hm hn h hτ) ((mem_nontriv hn).mpr ⟨hdn,hd1⟩) ((mem_nontriv hm).mpr ⟨hdm,hd1⟩)

theorem tau_cases {m n:ℕ} (hm:0<m) (hn:0<n) (h:Interlock m n) (_hτ:4≤tau n) :
    tau m=tau n ∨ tau m+1=tau n ∨ tau m=tau n+1 := by
  obtain ⟨H1,H2⟩ := between_nontriv hm hn h
  have h1 := between_card _ _ H1
  have h2 := between_card _ _ H2
  have h3 := nontriv_card hn
  have h4 := nontriv_card hm
  omega

theorem unique_gap {m n y z:ℕ} (_hm:0<m) (_hn:0<n) (h:Interlock m n) (hY:1<y) (hYZ:y<z)
    (hy:y∣n) (hz:z∣n) (hgap:∀ d,d∣n → ¬(y<d ∧ d<z)) :
    ∃! d, d∣m ∧ y<d ∧ d<z := by
  obtain ⟨d,hd,hyd,hdz⟩ := h.1 y z hY (by omega) hy hz hYZ
  refine ⟨d,⟨hd,hyd,hdz⟩,?_⟩
  intro e he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · obtain ⟨v,hv,hev,hvd⟩ := h.2 e d (by omega) (by omega) he.1 hd hlt
    exact hgap v hv (by omega)
  · obtain ⟨v,hv,hdv,hve⟩ := h.2 d e (by omega) (by omega) hd he.1 hgt
    exact hgap v hv (by omega)

/-- The rank difference at a point of X is 0 or 1. The suffix difference
is 0 or -1. This follows by applying gap counts to the cut intervals. -/
theorem cut_bounds (X Y : Finset ℕ) (hXY:Between X Y) (hYX:Between Y X)
    {y:ℕ} (hy:y∈X) :
    let A:=X.filter (·≤y)
    let B:=Y.filter (·≤y)
    let C:=X.filter (y<·)
    let D:=Y.filter (y<·)
    B.card≤A.card ∧ A.card≤B.card+1 ∧ C.card≤D.card ∧ D.card≤C.card+1 := by
  classical
  let A:=X.filter (·≤y)
  let B:=Y.filter (·≤y)
  let C:=X.filter (y<·)
  let D:=Y.filter (y<·)
  let E:=X.filter (·<y)
  let F:=X.filter (y≤·)
  have hAE : A=insert y E := by
    ext x
    simp only [A,E,mem_filter,mem_insert]
    constructor
    · rintro ⟨hx,hxy⟩
      rcases lt_or_eq_of_le hxy with hlt|he
      · exact Or.inr ⟨hx,hlt⟩
      · exact Or.inl he
    · rintro (rfl|⟨hx,hlt⟩)
      · exact ⟨hy,le_rfl⟩
      · exact ⟨hx,hlt.le⟩
  have hyE : y∉E := by simp [E]
  have hFC : F=insert y C := by
    ext x
    simp only [F,C,mem_filter,mem_insert]
    constructor
    · rintro ⟨hx,hyx⟩
      rcases lt_or_eq_of_le hyx with hlt|he
      · exact Or.inr ⟨hx,hlt⟩
      · exact Or.inl he.symm
    · rintro (rfl|⟨hx,hlt⟩)
      · exact ⟨hy,le_rfl⟩
      · exact ⟨hx,hlt.le⟩
  have hyC : y∉C := by simp [C]
  have hE : A.card=E.card+1 := by rw [hAE,card_insert_of_notMem hyE]
  have hF : F.card=C.card+1 := by rw [hFC,card_insert_of_notMem hyC]
  have hBE : Between B E := by
    intro a ha b hb hab
    obtain ⟨ha',hay⟩ := mem_filter.mp ha
    obtain ⟨hb',hby⟩ := mem_filter.mp hb
    obtain ⟨d,hd,had,hdb⟩ := hYX a ha' b hb' hab
    exact ⟨d,mem_filter.mpr ⟨hd,by omega⟩,had,hdb⟩
  have hAB : Between A B := by
    intro a ha b hb hab
    obtain ⟨ha',hay⟩ := mem_filter.mp ha
    obtain ⟨hb',hby⟩ := mem_filter.mp hb
    obtain ⟨d,hd,had,hdb⟩ := hXY a ha' b hb' hab
    exact ⟨d,mem_filter.mpr ⟨hd,by omega⟩,had,hdb⟩
  have hFD : Between F D := by
    intro a ha b hb hab
    obtain ⟨ha',hay⟩ := mem_filter.mp ha
    obtain ⟨hb',hby⟩ := mem_filter.mp hb
    obtain ⟨d,hd,had,hdb⟩ := hXY a ha' b hb' hab
    exact ⟨d,mem_filter.mpr ⟨hd,by omega⟩,had,hdb⟩
  have hDC : Between D C := by
    intro a ha b hb hab
    obtain ⟨ha',hay⟩ := mem_filter.mp ha
    obtain ⟨hb',hby⟩ := mem_filter.mp hb
    obtain ⟨d,hd,had,hdb⟩ := hYX a ha' b hb' hab
    exact ⟨d,mem_filter.mpr ⟨hd,by omega⟩,had,hdb⟩
  have h1 := between_card _ _ hBE
  have h2 := between_card _ _ hAB
  have h3 := between_card _ _ hFD
  have h4 := between_card _ _ hDC
  change B.card≤A.card ∧ A.card≤B.card+1 ∧ C.card≤D.card ∧ D.card≤C.card+1
  omega

theorem countLe_split {n y : ℕ} (hn:0<n) (hy:1<y) :
    countLe n y=( (nontriv n).filter (·≤y)).card+1 := by
  classical
  have h : n.divisors.filter (·≤y) = insert 1 ((nontriv n).filter (·≤y)) := by
    ext x
    simp only [nontriv,mem_filter,mem_insert,Nat.mem_divisors]
    have hp : x∣n → 0<x := fun hx=>Nat.pos_of_dvd_of_pos hx hn
    have H : 1∣n := one_dvd n
    grind
  unfold countLe
  rw [h,card_insert_of_notMem]
  simp [nontriv]

theorem cut_card (X : Finset ℕ) (y:ℕ) :
    (X.filter (·≤y)).card+(X.filter (y<·)).card=X.card := by
  have h : X.filter (y<·) = X.filter (fun d=>¬d≤y) := by ext d; simp
  rw [h]
  exact card_filter_add_card_filter_not (s:=X) (fun d=>d≤y)

theorem countLe_of_tau_smaller {m n y:ℕ} (hm:0<m) (hn:0<n) (h:Interlock m n) (_hτ:4≤tau n)
    (hy:y∣n) (hy1:1<y) (ht:tau m+1=tau n) : countLe m y+1=countLe n y := by
  obtain ⟨hNM,hMN⟩ := between_nontriv hm hn h
  have H := cut_bounds _ _ hNM hMN ((mem_nontriv hn).mpr ⟨hy,hy1⟩)
  dsimp only at H
  have hcN := cut_card (nontriv n) y
  have hcM := cut_card (nontriv m) y
  have hN := nontriv_card hn
  have hM := nontriv_card hm
  rw [countLe_split hm hy1,countLe_split hn hy1]
  omega

theorem countLe_of_tau_larger {m n y:ℕ} (hm:0<m) (hn:0<n) (h:Interlock m n) (_hτ:4≤tau n)
    (hy:y∣n) (hy1:1<y) (ht:tau m=tau n+1) : countLe m y=countLe n y := by
  obtain ⟨hNM,hMN⟩ := between_nontriv hm hn h
  have H := cut_bounds _ _ hNM hMN ((mem_nontriv hn).mpr ⟨hy,hy1⟩)
  dsimp only at H
  have hcN := cut_card (nontriv n) y
  have hcM := cut_card (nontriv m) y
  have hN := nontriv_card hn
  have hM := nontriv_card hm
  rw [countLe_split hm hy1,countLe_split hn hy1]
  omega


#print axioms unique_gap
#print axioms common_divisor_one
#print axioms tau_cases
#print axioms countLe_of_tau_smaller
#print axioms countLe_of_tau_larger
end
end ErdosHall
