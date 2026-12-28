module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSProductMatching
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTapeData
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCExtreme
@[expose] public section
namespace LSZTightCycles.ShortCycle

open scoped BigOperators
open Finset
open LSZTightCycles.GeneralCycle
variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

noncomputable def fsBadPairs (w : C→ℝ) (K : Finset (Tuple k C)) : Finset (Fin k×Fin k) := by
  classical
  exact univ.filter (fun p=>p.1≠p.2 ∧ pairMass w (pairProjection K p.1 p.2)≤9/10)

def fsCover (M : Finset (Fin k×Fin k)) : Finset (Fin k) :=
  M.biUnion fsEndpoints

theorem fsCover_card (M : Finset (Fin k×Fin k)) : (fsCover M).card≤2*M.card := by
  unfold fsCover
  apply Finset.card_biUnion_le.trans
  have H := Finset.sum_le_sum (s:=M) (fun p _=>show (fsEndpoints p).card≤2 by
    unfold fsEndpoints
    have := Finset.card_insert_le p.1 {p.2}
    simpa using this)
  simpa [mul_comm] using H

theorem fsMatching_exists_max (B : Finset (Fin k×Fin k)) :
    ∃ M⊆B, fsMatching M ∧ ∀ N⊆B, fsMatching N → N.card≤M.card := by
  classical
  let L := B.powerset.filter fsMatching
  have hn : L.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,by simp [fsMatching]⟩⟩
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image L Finset.card hn
  obtain ⟨hsub,hmatch⟩ := Finset.mem_filter.mp hM
  refine ⟨M,Finset.mem_powerset.mp hsub,hmatch,?_⟩
  intro N hNB hN
  exact hmax N (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hNB,hN⟩)

theorem fsCover_hits {B M : Finset (Fin k×Fin k)} (hM : M⊆B) (hmatch : fsMatching M)
    (hB : ∀ p∈B,p.1≠p.2) (hmax : ∀ N⊆B,fsMatching N → N.card≤M.card)
    (p : Fin k×Fin k) (hp : p∈B) :
    p.1∈fsCover M ∨ p.2∈fsCover M := by
  classical
  by_contra! h
  have hpM : p∉M := by
    intro he
    exact h.1 (Finset.mem_biUnion.mpr ⟨p,he,by simp [fsEndpoints]⟩)
  have hdis : ∀ q∈M,Disjoint (fsEndpoints p) (fsEndpoints q) := by
    intro q hq
    apply Finset.disjoint_left.mpr
    intro i hi hq'
    have hmem : i∈fsCover M := Finset.mem_biUnion.mpr ⟨q,hq,hq'⟩
    simp only [fsEndpoints,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact h.1 hmem
    · exact h.2 hmem
  have hn : fsMatching (insert p M) := by
    constructor
    · intro q hq
      rcases Finset.mem_insert.mp hq with hEq|hq
      · subst q; exact hB p hp
      · exact hmatch.1 q hq
    · intro q hq z hz hne
      rcases Finset.mem_insert.mp hq with hEq|hqM
      · subst q
        rcases Finset.mem_insert.mp hz with hEz|hzM
        · exact (hne hEz.symm).elim
        · exact hdis z hzM
      · rcases Finset.mem_insert.mp hz with hEz|hzM
        · subst z; exact (hdis q hqM).symm
        · exact hmatch.2 q hqM z hzM hne
  have H := hmax (insert p M) (Finset.insert_subset_iff.mpr ⟨hp,hM⟩) hn
  rw [Finset.card_insert_of_notMem hpM] at H
  omega

theorem fsMass_le_subset_projection {w : C→ℝ} (hw : weightOK w)
    (K : Finset (Tuple k C)) (J : Finset (Fin k)) :
    mass w K≤∏ i∈J,colorMass w (projection K i) := by
  exact mass_le_restricted_prod hw K J (projection K) (fun t ht i _=>projection_mem ht i)

theorem fsSmallProjection_card {w : C→ℝ} (hw : weightOK w)
    (K : Finset (Tuple k C)) (c : ℝ) (h0 : 0≤c) (h1 : c≤1) (H : ℕ)
    (hm : c^H < mass w K) :
    ((univ : Finset (Fin k)).filter (fun i=>colorMass w (projection K i)≤c)).card<H := by
  classical
  let J := (univ : Finset (Fin k)).filter (fun i=>colorMass w (projection K i)≤c)
  by_contra! h
  have H' := fsMass_le_subset_projection hw K J
  have Hp : (∏ i∈J,colorMass w (projection K i))≤c^J.card := by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun i _=>colorMass_nonneg hw _)
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  exact (not_le_of_gt hm) (H'.trans (Hp.trans (pow_le_pow_of_le_one h0 h1 h)))

/-- Small vertex cover for the bad pair graph, and small complement of high
singleton projections. Coordinate sets use actual Fin k slots; ranks are mapped
by the oriented bijection later. -/
theorem fs_projection_sets_aux (b H Lbound : ℕ) (rho : ℝ)
    {w : C→ℝ} (hw : weightOK w) (K : Finset (Tuple k C))
    (hHcount : 3*H≤2^b) (hGcount : 2^b+Lbound≤2^(12*b))
    (hrho : 0<rho ∧ rho≤1)
    (hsmall : (9/10:ℝ)^H < mass w K)
    (hlarge : (1-rho/2)^Lbound < mass w K)
    (htiny : rho^13 < mass w K) :
    ∃ S G tiny : Finset (Fin k),
      S.card≤2^b ∧ (univ\G).card≤2^(12*b) ∧ tiny.card≤12 ∧
      (∀ i, i∉S → (9/10:ℝ)<colorMass w (projection K i)) ∧
      (∀ i j, i≠j → i∉S → j∉S →
        (9/10:ℝ)<pairMass w (pairProjection K i j)) ∧
      (∀ i∈G, 1-rho/2<colorMass w (projection K i)) ∧
      (∀ i∉tiny, rho<colorMass w (projection K i)) ∧
      (∀ i∈G,i∉S) := by
  classical
  let B := fsBadPairs w K
  obtain ⟨M,hMB,hmatch,hmax⟩ := fsMatching_exists_max B
  have hB (p : Fin k×Fin k) (hp : p∈B) :
      p.1≠p.2 ∧ pairMass w (pairProjection K p.1 p.2)≤9/10 :=
    (Finset.mem_filter.mp hp).2
  have hMcard : M.card<H := by
    by_contra! hc
    have Hp := fsMass_le_matching_prod hw K hmatch
    have H' : (∏ p : M,pairMass w (pairProjection K p.val.1 p.val.2)) ≤ (9/10:ℝ)^M.card := by
      calc
        _ ≤ ∏ _p : M, (9/10:ℝ) :=
          Finset.prod_le_prod₀ (fun p _=>pairMass_nonneg hw _)
            (fun p _=>(hB p.val (hMB p.property)).2)
        _ = _ := by simp [div_pow]
    exact (not_le_of_gt hsmall) (Hp.trans (H'.trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)))
  let low := (univ : Finset (Fin k)).filter (fun i=>colorMass w (projection K i)≤9/10)
  have hlow : low.card<H := fsSmallProjection_card hw K _ (by norm_num) (by norm_num) _ hsmall
  let S := fsCover M∪low
  have hSc : S.card≤2^b := by
    have H1 := Finset.card_union_le (fsCover M) low
    have H2 := fsCover_card M
    unfold S
    omega
  let L := (univ : Finset (Fin k)).filter (fun i=>colorMass w (projection K i)≤1-rho/2)
  let G := univ\(S∪L)
  have hL : L.card < Lbound := by
    exact fsSmallProjection_card hw K _ (by linarith [hrho.2]) (by linarith [hrho.1]) _ hlarge
  have hGc : (univ\G).card≤2^(12*b) := by
    have H1 := Finset.card_union_le S L
    have he : univ\G=S∪L := by
      ext i
      simp [G]
    rw [he]
    omega
  let tiny := (univ : Finset (Fin k)).filter (fun i=>colorMass w (projection K i)≤rho)
  have htc : tiny.card≤12 := by
    have H := fsSmallProjection_card hw K _ hrho.1.le hrho.2 13 htiny
    unfold tiny
    omega
  refine ⟨S,G,tiny,hSc,hGc,htc,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_contra! hc
    exact hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))
  · intro i j hij hi hj
    by_contra! hc
    have hp : (i,j)∈B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hc⟩
    rcases fsCover_hits hMB hmatch (fun p hp=>(hB p hp).1) hmax _ hp with h|h
    · exact hi (Finset.mem_union_left _ h)
    · exact hj (Finset.mem_union_left _ h)
  · intro i hi
    by_contra! hc
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))
  · intro i hi
    by_contra! hc
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
  · intro i hi hS
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hS)

end LSZTightCycles.ShortCycle
