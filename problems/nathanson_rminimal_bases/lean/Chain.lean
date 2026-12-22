module

public import problems.nathanson_rminimal_bases.lean.Stage
public import problems.nathanson_rminimal_bases.lean.Endpoint
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

@[expose] public section

namespace NathansonRMinimal

structure Chain where
  s : ℕ → Stage
  e : (j : ℕ) → Extension (s j)
  succ_eq : ∀ j, s (j+1) = (e j).out

namespace Chain

variable (C : Chain)

theorem M_succ_gt (j : ℕ) : (C.s j).M < (C.s (j+1)).M := by
  rw [C.succ_eq]
  exact (C.e j).out_M_gt

theorem M_mono : Monotone (fun j => (C.s j).M) :=
  monotone_nat_of_le_succ (fun j => (C.M_succ_gt j).le)

theorem index_le_M (j : ℕ) : j ≤ (C.s j).M := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hm := C.M_succ_gt j
    omega

theorem D_mono : Monotone (fun j => (C.s j).D) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [C.succ_eq]
  exact (C.e j).D_mono

theorem F_mono : Monotone (fun j => (C.s j).F) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [C.succ_eq]
  exact (C.e j).F_mono

theorem D_freeze {i j d : ℕ} (hij : i≤j) (hd : d≤(C.s i).M) :
    d∈(C.s j).D ↔ d∈(C.s i).D := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [C.succ_eq, (C.e j).D_freeze (hd.trans (C.M_mono hij)), ih]

theorem F_freeze {i j d : ℕ} (hij : i≤j) (hd : d≤(C.s i).M) :
    d∈(C.s j).F ↔ d∈(C.s i).F := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [C.succ_eq, (C.e j).F_freeze (hd.trans (C.M_mono hij)), ih]

def D : Set ℕ := {x | ∃ j, x∈(C.s j).D}
def F : Set ℕ := {x | ∃ j, x∈(C.s j).F}

theorem mem_D_freeze {j d : ℕ} (hd : d≤(C.s j).M) :
    d∈C.D ↔ d∈(C.s j).D := by
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := hm
    by_cases hij : i≤j
    · exact C.D_mono hij hi
    · exact (C.D_freeze (le_of_not_ge hij) hd).mp hi
  · intro hm
    exact ⟨j, hm⟩

theorem mem_F_freeze {j d : ℕ} (hd : d≤(C.s j).M) :
    d∈C.F ↔ d∈(C.s j).F := by
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := hm
    by_cases hij : i≤j
    · exact C.F_mono hij hi
    · exact (C.F_freeze (le_of_not_ge hij) hd).mp hi
  · intro hm
    exact ⟨j, hm⟩

def levels : ℕ → Finset ℕ
  | 0 => (C.s 0).D
  | j+1 => (C.e j).level

def groupLevels : ℕ → Finset (Finset ℕ)
  | 0 => ∅
  | j+1 => (C.e j).groups

noncomputable def lev (x : ℕ) : ℕ := by
  classical
  exact if hx : x∈C.D then Nat.find hx else 0

theorem lev_mem {x : ℕ} (hx : x∈C.D) : x∈(C.s (C.lev x)).D := by
  classical
  simpa only [lev, dite_eq_left hx] using Nat.find_spec hx

theorem lev_le_iff {x j : ℕ} (hx : x∈C.D) :
    C.lev x≤j ↔ x∈(C.s j).D := by
  classical
  constructor
  · intro h
    exact C.D_mono h (C.lev_mem hx)
  · intro h
    simpa only [lev, dite_eq_left hx] using Nat.find_min' hx h

theorem lev_eq_zero_iff {x : ℕ} (hx : x∈C.D) :
    C.lev x=0 ↔ x∈C.levels 0 := by
  simpa only [levels, Nat.le_zero] using C.lev_le_iff (j:=0) hx

theorem lev_eq_succ_iff {x j : ℕ} (hx : x∈C.D) :
    C.lev x=j+1 ↔ x∈(C.e j).level := by
  constructor
  · intro h
    have hm : x∈(C.s (j+1)).D := (C.lev_le_iff hx).mp h.le
    rw [C.succ_eq] at hm
    rcases Finset.mem_union.mp hm with hm|hm
    · have hle := (C.lev_le_iff hx).mpr hm
      omega
    · exact hm
  · intro hm
    have hnext : x∈(C.s (j+1)).D := by
      rw [C.succ_eq]
      exact Finset.mem_union_right _ hm
    have hle := (C.lev_le_iff hx).mpr hnext
    have hgt : j < C.lev x := by
      by_contra! h
      have hD := (C.lev_le_iff hx).mp h
      have hDle := (C.s j).D_bound x hD
      have hL := (C.e j).level_low x hm
      have hLM := (C.e j).L_gt
      omega
    omega

theorem mem_final_of_level {j x : ℕ} (hx : x∈C.levels j) : x∈C.D := by
  cases j with
  | zero => exact ⟨0,hx⟩
  | succ j =>
    refine ⟨j+1, ?_⟩
    rw [C.succ_eq]
    exact Finset.mem_union_right _ hx

theorem level_iff_lev {x j : ℕ} (hx : x∈C.D) :
    x∈C.levels j ↔ C.lev x=j := by
  cases j with
  | zero => exact (C.lev_eq_zero_iff hx).symm
  | succ j => exact (C.lev_eq_succ_iff hx).symm

theorem D_eq_levels : C.D = {x | ∃ j, x∈C.levels j} := by
  ext x
  constructor
  · intro hx
    exact ⟨C.lev x, (C.level_iff_lev hx).mpr rfl⟩
  · rintro ⟨j,hj⟩
    exact C.mem_final_of_level hj

theorem F_eq_del (h0 : (C.s 0).F=∅) :
    C.F = {x | ∃ j, x∈(C.e j).del} := by
  ext x
  constructor
  · rintro ⟨j,hj⟩
    induction j with
    | zero => simp [h0] at hj
    | succ j ih =>
      rw [C.succ_eq] at hj
      rcases Finset.mem_union.mp hj with hj|hj
      · exact ih hj
      · exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    refine ⟨j+1, ?_⟩
    rw [C.succ_eq]
    exact Finset.mem_union_right _ hj

theorem final_eligible {h r j : ℕ} {S : Finset ℕ}
    (hh : 0<h) (hS : (↑S : Set ℕ) ⊆ AOf h C.D C.F)
    (hc : S.card=r) (hb : ∀ x∈S,x≤(C.s j).M) : Eligible h r (C.s j) S := by
  refine ⟨hc, ?_⟩
  intro x hx
  rcases hS hx with ⟨d,hd,hx'⟩|⟨d,hd,hx'⟩
  · change h*d+1=x at hx'
    have hd1 : d≤h*d := by
      calc d = 1*d := by simp
           _ ≤ h*d := Nat.mul_le_mul_right d (by omega)
    have hdm : d≤(C.s j).M := by
      have := hb x hx
      omega
    exact ⟨d,hdm,Or.inl ⟨hx'.symm,(C.mem_D_freeze hdm).mp hd⟩⟩
  · change h*d=x at hx'
    have hd1 : d≤h*d := by
      calc d = 1*d := by simp
           _ ≤ h*d := Nat.mul_le_mul_right d (by omega)
    have hdm : d≤(C.s j).M := by
      have := hb x hx
      omega
    exact ⟨d,hdm,Or.inr ⟨hx'.symm,fun hbad => hd ((C.mem_F_freeze hdm).mpr hbad)⟩⟩

private theorem quotient_bound {h M k x d : ℕ}
    (hk : k<h) (hx : x≤h*M+k) (hd : h*d≤x) : d≤M := by
  by_contra! hdm
  have hm := Nat.mul_le_mul_left h (show M+1≤d by omega)
  rw [Nat.mul_succ] at hm
  omega

theorem AOf_freeze {h k j x : ℕ} (hk : k<h) (hx : x≤h*(C.s j).M+k) :
    x∈AOf h C.D C.F ↔ x∈AOf h (C.s j).D (C.s j).F := by
  constructor
  · rintro (⟨d,hd,hx'⟩|⟨d,hd,hx'⟩)
    · change h*d+1=x at hx'
      have hdm := quotient_bound hk hx (show h*d≤x by omega)
      exact Or.inl ⟨d,(C.mem_D_freeze hdm).mp hd,hx'⟩
    · change h*d=x at hx'
      have hdm := quotient_bound hk hx (show h*d≤x by omega)
      exact Or.inr ⟨d,fun hd' => hd ((C.mem_F_freeze hdm).mpr hd'),hx'⟩
  · rintro (⟨d,hd,hx'⟩|⟨d,hd,hx'⟩)
    · change h*d+1=x at hx'
      have hdm := quotient_bound hk hx (show h*d≤x by omega)
      exact Or.inl ⟨d,(C.mem_D_freeze hdm).mpr hd,hx'⟩
    · change h*d=x at hx'
      have hdm := quotient_bound hk hx (show h*d≤x by omega)
      exact Or.inr ⟨d,fun hd' => hd ((C.mem_F_freeze hdm).mp hd'),hx'⟩

private theorem mem_le_sum {t : Multiset ℕ} {x : ℕ} (hx : x∈t) : x≤t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp at hx
  | cons a t ih =>
    rw [Multiset.sum_cons]
    rcases Multiset.mem_cons.mp hx with he|hm
    · omega
    · have := ih hm
      omega

theorem rep_freeze {h k j : ℕ} (hk : k<h) (S : Set ℕ) :
    HasSumRep h (AOf h C.D C.F \ S) (h*(C.s j).M+k) ↔
      HasSumRep h (AOf h (C.s j).D (C.s j).F \ S) (h*(C.s j).M+k) := by
  constructor
  · rintro ⟨t,hc,hs,hm⟩
    refine ⟨t,hc,hs,fun x hx => ?_⟩
    have hxb := mem_le_sum hx
    rw [hs] at hxb
    exact ⟨(C.AOf_freeze hk hxb).mp (hm x hx).1,(hm x hx).2⟩
  · rintro ⟨t,hc,hs,hm⟩
    refine ⟨t,hc,hs,fun x hx => ?_⟩
    have hxb := mem_le_sum hx
    rw [hs] at hxb
    exact ⟨(C.AOf_freeze hk hxb).mpr (hm x hx).1,(hm x hx).2⟩

end Chain

noncomputable def builtChain {h r k : ℕ} {base : Finset ℕ}
    (Good : (j : ℕ) → (s : Stage) → Finset ℕ → Extension s → Prop)
    (build : LocalBuilder (h:=h) (r:=r) (k:=k) Good)
    (init : BasedStage h r base) : Chain :=
  ⟨stages Good build init, extensions Good build init, stages_succ Good build init⟩

theorem repeatedly_selected {h r k : ℕ} {base : Finset ℕ}
    (Good : (j : ℕ) → (s : Stage) → Finset ℕ → Extension s → Prop)
    (build : LocalBuilder (h:=h) (r:=r) (k:=k) Good)
    (init : BasedStage h r base) (hh : 0<h) (S : Finset ℕ)
    (hS : (↑S : Set ℕ) ⊆ AOf h (builtChain Good build init).D (builtChain Good build init).F)
    (hc : S.card=r) (N : ℕ) :
    ∃ j≥N, chooseSelected h r base j (history Good build init j)=S := by
  obtain ⟨j,hj,he,hb⟩ := recurFinset_bounded S N
  refine ⟨j,hj,?_⟩
  have hs := (builtChain Good build init).final_eligible hh hS hc
    (j:=j) (fun x hx => (hb x hx).le.trans ((builtChain Good build init).index_le_M j))
  rw [← he] at hs
  exact (chooseSelected_eq hs).trans he

#print axioms Chain.rep_freeze
#print axioms repeatedly_selected

end NathansonRMinimal

