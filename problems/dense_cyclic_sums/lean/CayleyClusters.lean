module
public import problems.dense_cyclic_sums.lean.CayleyBall

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset Filter Topology

theorem exists_cluster_radius (K : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ R : ℕ, 1≤R ∧ ((R:ℝ)+1)^(2*K) < (1+δ)^R := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (2*K)
    (show 1<1+δ by linarith)
  have he : ∀ᶠ R : ℕ in atTop,
      (R:ℝ)^(2*K)/(1+δ)^R < 1/(2:ℝ)^(2*K) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let R := max N 1
  have hR : 1≤R := le_max_right _ _
  have h := hN R (le_max_left _ _)
  have hp : (0:ℝ)<(1+δ)^R := by positivity
  have hq : (0:ℝ)<(2:ℝ)^(2*K) := by positivity
  have hmul := (div_lt_iff₀ hp).mp h
  have h1 : (R:ℝ)+1≤2*(R:ℝ) := by exact_mod_cast (show R+1≤2*R by omega)
  have h2 := pow_le_pow_left₀ (by positivity : 0≤(R:ℝ)+1) h1 (2*K)
  rw [mul_pow] at h2
  have h3 : (2:ℝ)^(2*K)*(R:ℝ)^(2*K)<(1+δ)^R := by
    calc
      _ < (2:ℝ)^(2*K)*(1/(2:ℝ)^(2*K)*(1+δ)^R) := mul_lt_mul_of_pos_left hmul hq
      _ = _ := by field_simp [hq.ne']
  exact ⟨R,hR,h2.trans_lt h3⟩

/-- Uniform radius chosen from exponential versus polynomial growth. -/
noncomputable def clusterRadius (K : ℕ) (δ : ℝ) : ℕ :=
  if h : 0<δ then Classical.choose (exists_cluster_radius K h) else 1

noncomputable def clusterBound (K : ℕ) (δ : ℝ) : ℕ :=
  (clusterRadius K δ+1)^(2*K)

theorem clusterBound_pos (K : ℕ) (δ : ℝ) : 0<clusterBound K δ := by
  unfold clusterBound
  positivity

theorem clusterRadius_spec (K : ℕ) {δ : ℝ} (hδ : 0<δ) :
    1≤clusterRadius K δ ∧
      ((clusterRadius K δ:ℝ)+1)^(2*K)<(1+δ)^clusterRadius K δ := by
  simp only [clusterRadius,dite_eq_left hδ]
  exact Classical.choose_spec (exists_cluster_radius K hδ)

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

theorem cayleyBall_bounded (S H : Finset G) (a : G) (K : ℕ)
    (δ : ℝ) (hH : H.card≤K) {r : ℕ} (hr : r≤clusterRadius K δ) :
    (cayleyBall S (symmetricGenerators H) a r).card≤clusterBound K δ := by
  apply (cayleyBall_card S (symmetricGenerators H) a r).trans
  unfold clusterBound
  have hL : (symmetricGenerators H).card≤2*K :=
    (symmetricGenerators_card H).trans (by omega)
  exact (Nat.pow_le_pow_right (by omega : 0<r+1) hL).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem small_shell_exists (S H : Finset G) {a : G} (ha : a∈S) (K : ℕ)
    {δ : ℝ} (hδ : 0<δ) (hH : H.card≤K) :
    ∃ r : ℕ, r<clusterRadius K δ ∧
      ((cayleyBall S (symmetricGenerators H) a (r+1)).card:ℝ) ≤
        (1+δ)*(cayleyBall S (symmetricGenerators H) a r).card := by
  classical
  by_contra hn
  push Not at hn
  let R:=clusterRadius K δ
  have hg (j : ℕ) (hj : j≤R) :
      (1+δ)^j≤((cayleyBall S (symmetricGenerators H) a j).card:ℝ) := by
    induction j with
    | zero =>
      simp only [pow_zero]
      exact_mod_cast Finset.card_pos.mpr ⟨a,mem_cayleyBall_self ha 0⟩
    | succ j ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans
        (hn j (by omega)).le
  have hb := cayleyBall_bounded S H a K δ hH (show R≤clusterRadius K δ from le_rfl)
  have hc : ((cayleyBall S (symmetricGenerators H) a R).card:ℝ)≤((R:ℝ)+1)^(2*K) := by
    exact_mod_cast hb
  exact (not_lt_of_ge ((hg R le_rfl).trans hc)) (clusterRadius_spec K hδ).2

/-- Partition any induced vertex set, assigning each retained cluster a
representative in it and keeping the boundary vertices as singletons. -/
theorem cayley_cluster_partition (S H : Finset G) (K : ℕ)
    {δ : ℝ} (hδ : 0<δ) (hH : H.card≤K) :
    ∃ (cls : G→G) (bad : Finset G), bad⊆S ∧
      (bad.card:ℝ)≤δ*(S.card:ℝ) ∧
      (∀ x∈S,cls x∈S) ∧ (∀ x∉S,cls x=x) ∧
      (∀ c:G,(S.filter fun x=>cls x=c).card≤clusterBound K δ) ∧
      (∀ x∈S,∀ y∈S,x∉bad→y∉bad→(y-x∈H∨x-y∈H)→cls x=cls y) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨a,ha⟩ := hS
      obtain ⟨r,hr,hgrowth⟩ := small_shell_exists S H ha K hδ hH
      let core := cayleyBall S (symmetricGenerators H) a r
      let outer := cayleyBall S (symmetricGenerators H) a (r+1)
      let shell := outer\core
      let rest := S\outer
      have hcoreout : core⊆outer := cayleyBall_step S _ a r
      have houtS : outer⊆S := cayleyBall_subset S _ a _
      have hcoreS : core⊆S := hcoreout.trans houtS
      have haCore : a∈core := mem_cayleyBall_self ha r
      have haOuter : a∈outer := hcoreout haCore
      have haRest : a∉rest := by simp [rest,haOuter]
      have hrestS : rest⊆S := sdiff_subset
      have hrest : rest⊂S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hrestS,fun he=>haRest (he.symm ▸ ha)⟩
      obtain ⟨cl,bad',hbRest,hbδ,hclIn,hclOut,hcard,hsep⟩ := ih rest hrest
      let cls := fun x=>if x∈core then a else cl x
      let bad := shell∪bad'
      have hsS : shell⊆S := sdiff_subset.trans houtS
      have hbS : bad⊆S := union_subset hsS (hbRest.trans hrestS)
      have hsDisj : Disjoint shell bad' := by
        apply disjoint_left.mpr
        intro x hx hxb
        exact (mem_sdiff.mp (hbRest hxb)).2 (sdiff_subset hx)
      have hsCard : (shell.card:ℝ)≤δ*(core.card:ℝ) := by
        have hsum : shell.card+core.card=outer.card := card_sdiff_add_card_eq_card hcoreout
        have hsumR : (shell.card:ℝ)+(core.card:ℝ)=(outer.card:ℝ) := by exact_mod_cast hsum
        change (outer.card:ℝ)≤(1+δ)*(core.card:ℝ) at hgrowth
        linarith
      have hsum : core.card+rest.card≤S.card := by
        have hh : rest.card+outer.card=S.card := card_sdiff_add_card_eq_card houtS
        have hc := card_le_card hcoreout
        omega
      have hsumR : (core.card:ℝ)+(rest.card:ℝ)≤S.card := by exact_mod_cast hsum
      have hbcard : (bad.card:ℝ)≤δ*S.card := by
        rw [show bad.card=shell.card+bad'.card from card_union_of_disjoint hsDisj,Nat.cast_add]
        have := mul_le_mul_of_nonneg_left hsumR hδ.le
        nlinarith
      have hcoreB : core.card≤clusterBound K δ :=
        cayleyBall_bounded S H a K δ hH hr.le
      refine ⟨cls,bad,hbS,hbcard,?_,?_,?_,?_⟩
      · intro x hx
        unfold cls
        by_cases hc : x∈core
        · simp [hc,ha]
        · simp only [hc,ite_false]
          by_cases hxr : x∈rest
          · exact hrestS (hclIn x hxr)
          · rwa [hclOut x hxr]
      · intro x hx
        unfold cls
        have hc : x∉core := fun hh=>hx (hcoreS hh)
        simp only [hc,ite_false]
        exact hclOut x (fun hh=>hx (hrestS hh))
      · intro c
        by_cases hca : c=a
        · subst c
          apply (card_le_card (t:=core) ?_).trans hcoreB
          intro x hx
          obtain ⟨hxS,hxe⟩ := mem_filter.mp hx
          by_contra hn
          have hcl : cl x=a := by simpa [cls,hn] using hxe
          by_cases hxR : x∈rest
          · exact haRest (hcl ▸ hclIn x hxR)
          · have he := hclOut x hxR
            rw [he] at hcl
            exact hn (hcl.symm ▸ haCore)
        · by_cases hcR : c∈rest
          · apply (card_le_card (t:=rest.filter fun x=>cl x=c) ?_).trans (hcard c)
            intro x hx
            obtain ⟨hxS,hxe⟩ := mem_filter.mp hx
            have hn : x∉core := by
              intro hh
              have he : a=c := by simpa [cls,hh] using hxe
              exact hca he.symm
            have hcl : cl x=c := by simpa [cls,hn] using hxe
            rw [mem_filter]
            refine ⟨?_,hcl⟩
            by_contra hnR
            rw [hclOut x hnR] at hcl
            exact hnR (hcl.symm ▸ hcR)
          · apply (card_le_card (t:={c}) ?_).trans
              (by simpa using (Nat.succ_le_of_lt (clusterBound_pos K δ)))
            intro x hx
            obtain ⟨hxS,hxe⟩ := mem_filter.mp hx
            have hn : x∉core := by
              intro hh
              have he : a=c := by simpa [cls,hh] using hxe
              exact hca he.symm
            have hcl : cl x=c := by simpa [cls,hn] using hxe
            have hxnr : x∉rest := fun hh=>hcR (hcl ▸ hclIn x hh)
            rw [hclOut x hxnr] at hcl
            simpa using hcl
      · intro x hx y hy hxb hyb hadj
        have hxShell : x∉shell := fun hh=>hxb (mem_union_left _ hh)
        have hyShell : y∉shell := fun hh=>hyb (mem_union_left _ hh)
        have hxb' : x∉bad' := fun hh=>hxb (mem_union_right _ hh)
        have hyb' : y∉bad' := fun hh=>hyb (mem_union_right _ hh)
        have hloc (z:G) (hz:z∈S) (hs:z∉shell) :
            z∈core ∨ z∈rest := by
          by_cases hc : z∈core
          · exact Or.inl hc
          · right
            have ho : z∉outer := fun hh=>hs (mem_sdiff.mpr ⟨hh,hc⟩)
            exact mem_sdiff.mpr ⟨hz,ho⟩
        rcases hloc x hx hxShell with hxC|hxR <;>
          rcases hloc y hy hyShell with hyC|hyR
        · simp [cls,hxC,hyC]
        · have ho : y∈outer :=
            cayleyBall_adjacent hxC hy (mem_symmetricGenerators.mpr hadj)
          exact False.elim ((mem_sdiff.mp hyR).2 ho)
        · have ho : x∈outer :=
            cayleyBall_adjacent hyC hx (mem_symmetricGenerators.mpr (hadj.elim Or.inr Or.inl))
          exact False.elim ((mem_sdiff.mp hxR).2 ho)
        · have hxNC : x∉core := fun hh=>(mem_sdiff.mp hxR).2 (hcoreout hh)
          have hyNC : y∉core := fun hh=>(mem_sdiff.mp hyR).2 (hcoreout hh)
          simpa [cls,hxNC,hyNC] using hsep x hxR y hyR hxb' hyb' hadj
    · have hEmpty : S=∅ := not_nonempty_iff_eq_empty.mp hS
      subst S
      refine ⟨id,∅,by simp,by simp,by simp,by simp,by simp,by simp⟩

theorem cayley_clusters [Fintype G] (H : Finset G) (K:ℕ) (δ:ℝ)
    (hH:H.card≤K) (hδ:0<δ) :
    ∃ (cls:G→G) (bad:Finset G),
      (bad.card:ℝ)≤δ*(Fintype.card G:ℝ) ∧
      (∀ c:G,(Finset.univ.filter fun x=>cls x=c).card≤clusterBound K δ) ∧
      (∀ x y:G,x∉bad→y∉bad→(y-x∈H∨x-y∈H)→cls x=cls y) := by
  obtain ⟨cl,bad,_,hb,_,_,hc,he⟩ := cayley_cluster_partition (Finset.univ : Finset G) H K hδ hH
  exact ⟨cl,bad,by simpa using hb,hc,fun x y hx hy hd=>he x (mem_univ _) y (mem_univ _) hx hy hd⟩

end DenseCyclicSums
