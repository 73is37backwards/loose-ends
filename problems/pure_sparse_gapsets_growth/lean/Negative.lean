module

public import problems.pure_sparse_gapsets_growth.lean.Params
public import problems.pure_sparse_gapsets_growth.lean.Weight
public import problems.pure_sparse_gapsets_growth.lean.TailNumeric
public import Mathlib.Tactic

@[expose] public section


open Finset
namespace GapsetGrowth

private theorem slot_card (n : ℕ) (s : Finset ℕ)
    (h0 : 0 ∉ s) (hbound : ∀ a ∈ s, a ≤ n) :
    (∑ i : Fin n, if i.val+1∈s then (1:ℕ) else 0) = s.card := by
  classical
  let T := (univ : Finset (Fin n)).filter (fun i => i.val+1∈s)
  let f : Fin n ↪ ℕ := ⟨fun i=>i.val+1, by intro a b h; change a.val+1=b.val+1 at h; apply Fin.ext; omega⟩
  have he : T.map f=s := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      exact (mem_filter.mp hi).2
    · intro ha
      have ha0 : 0<a := Nat.pos_of_ne_zero (fun hz => h0 (hz ▸ ha))
      have han := hbound a ha
      let i : Fin n := ⟨a-1,by omega⟩
      have hi : f i=a := by change a-1+1=a; omega
      have him : i.val+1∈s := by change f i∈s; rwa [hi]
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,him⟩,hi⟩
  have hc : T.card=s.card := by rw [←he,card_map]
  simpa [T,Finset.sum_boole] using hc

private noncomputable def negUpper (u : ℕ) (p : Param) (i : Fin u) : Fin 3 :=
  if i.val+1∈p.C then 2 else if i.val+1∈p.L then 1 else 0

private noncomputable def negLower (r : ℕ) (p : Param) (i : Fin r) : Fin 2 :=
  if i.val+1∈p.H then 1 else 0

private theorem upper_val (u : ℕ) (p : Param) (hc : p.C ⊆ p.L) (i : Fin u) :
    (negUpper u p i).val = (if i.val+1∈p.L then 1 else 0) +
      (if i.val+1∈p.C then 1 else 0) := by
  by_cases hC : i.val+1∈p.C
  · have hL := hc hC
    simp [negUpper,hC,hL]
  · by_cases hL : i.val+1∈p.L <;> simp [negUpper,hC,hL]

private theorem upper_prod (x : ℝ) (u : ℕ) (p : Param)
    (hv : p.Valid) (hu : p.L.sup id=u) :
    (∏ i : Fin u, x^(negUpper u p i).val) = x^(p.L.card+p.C.card) := by
  rw [prod_pow_eq_pow_sum]
  congr 1
  simp_rw [upper_val u p hv.2.2.1]
  rw [sum_add_distrib,slot_card u p.L hv.1 (fun a ha=>by
    rw [←hu]; exact Finset.le_sup (f:=id) ha),
    slot_card u p.C (fun h => hv.1 (hv.2.2.1 h)) (fun a ha=>by
      rw [←hu]; exact Finset.le_sup (f:=id) (hv.2.2.1 ha))]

private theorem maxH_mem (p : Param) (hh : p.H.Nonempty) (hr : p.H.sup id=r+1) :
    r+1 ∈ p.H := by
  have h := Finset.sup_mem_of_nonempty (f:=id) hh
  simpa [hr] using h

private theorem lower_prod (x : ℝ) (r : ℕ) (p : Param)
    (hv : p.Valid) (hh : p.H.Nonempty) (hr : p.H.sup id=r+1) :
    (∏ i : Fin r, x^(negLower r p i).val) = x^(p.H.card-1) := by
  have hm := maxH_mem p hh hr
  have hB (a : ℕ) (ha : a∈p.H.erase (r+1)) : a≤r := by
    have ha' := mem_erase.mp ha
    have hle : a≤p.H.sup id := Finset.le_sup (f:=id) ha'.2
    omega
  have h0 : 0∉p.H.erase (r+1) := fun h=>hv.2.1 (mem_erase.mp h).2
  rw [prod_pow_eq_pow_sum]
  congr 1
  have hval (i : Fin r) : (negLower r p i).val = if i.val+1∈p.H.erase (r+1) then 1 else 0 := by
    have hne' : i.val≠r := by have := i.isLt; omega
    by_cases h : i.val+1∈p.H <;> simp [negLower,mem_erase,hne',h]
  simp_rw [hval]
  rw [slot_card r _ h0 hB,card_erase_of_mem hm]

private theorem L_empty_iff_sup_zero (p : Param) (h0 : 0∉p.L) :
    p.L=∅ ↔ p.L.sup id=0 := by
  constructor
  · intro h; simp [h]
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hle : a≤p.L.sup id := Finset.le_sup (f:=id) ha
    have hz : a=0 := by omega
    exact h0 (hz ▸ ha)

private theorem neg_weight_formula (u r : ℕ) (p : Param) (hv : p.Valid)
    (hh : p.H.Nonempty) (hu : p.L.sup id=u) (hr : p.H.sup id=r+1) :
    p.weight = (if u=0 then r else u+r+1)+p.L.card+p.C.card+(p.H.card-1) := by
  have hcpos : 0<p.H.card := card_pos.mpr hh
  by_cases hu0 : u=0
  · have hL : p.L=∅ := (L_empty_iff_sup_zero p hv.1).2 (hu.trans hu0)
    have hC : p.C=∅ := by simpa [hL] using hv.2.2.1
    simp [Param.weight,Param.a,Param.u,Param.v,hL,hC,hh,hr,hu0]
    omega
  · have hL : p.L.Nonempty := by
      by_contra h
      have h' := Finset.not_nonempty_iff_eq_empty.mp h
      exact hu0 (hu.symm.trans ((L_empty_iff_sup_zero p hv.1).1 h'))
    simp [Param.weight,Param.a,Param.u,Param.v,hL,hh,hu,hr,hu0]
    omega

private theorem neg_enc_inj (u r : ℕ) (s : Finset Param)
    (hs : ∀ p∈s, p.Valid ∧ p.H.Nonempty ∧ p.L.sup id=u ∧ p.H.sup id=r+1) :
    Set.InjOn (fun p => (negUpper u p,negLower r p)) s := by
  intro p hp q hq he
  obtain ⟨hpv,hph,hpu,hpr⟩ := hs p hp
  obtain ⟨hqv,hqh,hqu,hqr⟩ := hs q hq
  have hUpper : negUpper u p=negUpper u q := congrArg Prod.fst he
  have hLower : negLower r p=negLower r q := congrArg Prod.snd he
  have hLp (a : ℕ) (ha : a∈p.L) : 0<a ∧ a≤u := by
    have hle : a≤p.L.sup id := Finset.le_sup (f:=id) ha
    constructor
    · exact Nat.pos_of_ne_zero (fun hz => hpv.1 (hz ▸ ha))
    · omega
  have hLq (a : ℕ) (ha : a∈q.L) : 0<a ∧ a≤u := by
    have hle : a≤q.L.sup id := Finset.le_sup (f:=id) ha
    constructor
    · exact Nat.pos_of_ne_zero (fun hz => hqv.1 (hz ▸ ha))
    · omega
  have hLC (a : ℕ) (ha0 : 0<a) (hau : a≤u) :
      (a∈p.L ↔ a∈q.L) ∧ (a∈p.C ↔ a∈q.C) := by
    let i : Fin u := ⟨a-1,by omega⟩
    have hi : i.val+1=a := by dsimp [i];omega
    have heq := congrFun hUpper i
    unfold negUpper at heq
    rw [hi] at heq
    by_cases hpc : a∈p.C
    · have hpl := hpv.2.2.1 hpc
      by_cases hqc : a∈q.C
      · have hql := hqv.2.2.1 hqc
        simp [hpc,hpl,hqc,hql]
      · simp [hpc,hqc] at heq
        split_ifs at heq <;> omega
    · by_cases hqc : a∈q.C
      · simp [hpc,hqc] at heq
        split_ifs at heq <;> omega
      · by_cases hpl : a∈p.L <;> by_cases hql : a∈q.L <;>
          simp [hpc,hqc,hpl,hql] at heq ⊢
  have hL : p.L=q.L := by
    ext a
    by_cases hp : a∈p.L
    · exact ⟨fun _ => (hLC a (hLp a hp).1 (hLp a hp).2).1.mp hp,fun _=>hp⟩
    by_cases hq : a∈q.L
    · exact False.elim (hp ((hLC a (hLq a hq).1 (hLq a hq).2).1.mpr hq))
    · simp [hp,hq]
  have hC : p.C=q.C := by
    ext a
    by_cases hp : a∈p.C
    · have hh := hLp a (hpv.2.2.1 hp)
      exact ⟨fun _=>(hLC a hh.1 hh.2).2.mp hp,fun _=>hp⟩
    by_cases hq : a∈q.C
    · have hh := hLq a (hqv.2.2.1 hq)
      exact False.elim (hp ((hLC a hh.1 hh.2).2.mpr hq))
    · simp [hp,hq]
  have hH : p.H=q.H := by
    ext a
    by_cases ha : a=r+1
    · subst a
      simp [maxH_mem p hph hpr,maxH_mem q hqh hqr]
    by_cases hp : a∈p.H
    · have ha0 : 0<a := Nat.pos_of_ne_zero (fun hz => hpv.2.1 (hz ▸ hp))
      have hb : a≤p.H.sup id := Finset.le_sup (f:=id) hp
      let i : Fin r := ⟨a-1,by omega⟩
      have hi : i.val+1=a := by dsimp [i];omega
      have heq := congrFun hLower i
      unfold negLower at heq
      rw [hi] at heq
      by_cases hq : a∈q.H
      · simp [hp,hq]
      · simp [hp,hq] at heq
    by_cases hq : a∈q.H
    · have ha0 : 0<a := Nat.pos_of_ne_zero (fun hz => hqv.2.1 (hz ▸ hq))
      have hb : a≤q.H.sup id := Finset.le_sup (f:=id) hq
      let i : Fin r := ⟨a-1,by omega⟩
      have hi : i.val+1=a := by dsimp [i];omega
      have heq := congrFun hLower i
      unfold negLower at heq
      rw [hi] at heq
      simp [hp,hq] at heq
    · simp [hp,hq]
  cases p
  cases q
  simp_all

theorem negative_fiber_bound (u r : ℕ) (s : Finset Param)
    (hs : ∀ p∈s, p.Valid ∧ p.H.Nonempty ∧ p.L.sup id=u ∧ p.H.sup id=r+1) :
    ∑ p∈s, tailX^p.weight ≤
      (if u=0 then (tailX*(1+tailX))^r
       else tailX*tailB^u*(tailX*(1+tailX))^r) := by
  classical
  let enc := fun p : Param => (negUpper u p,negLower r p)
  let c := tailX^(if u=0 then r else u+r+1)
  let W := fun q : (Fin u→Fin 3) × (Fin r→Fin 2) =>
    c*(∏ i, tailX^(q.1 i).val)*(∏ j, tailX^(q.2 j).val)
  have hc : 0≤tailX := by norm_num [tailX]
  have hW : ∀ p∈s, tailX^p.weight=W (enc p) := by
    intro p hp
    obtain ⟨hv,hh,hu,hr⟩ := hs p hp
    dsimp [W,enc,c]
    rw [neg_weight_formula u r p hv hh hu hr,upper_prod tailX u p hv hu,lower_prod tailX r p hv hh hr]
    simp only [pow_add]
    ring
  have hsum3 : ∑ f : Fin u→Fin 3, ∏ i, tailX^(f i).val =
      (1+tailX+tailX^2)^u := by
    rw [sum_all_functions (fun (_ : Fin u) (j : Fin 3) => tailX^j.val)]
    have hh : ∑ i : Fin 3, tailX^i.val=1+tailX+tailX^2 := by rw [Fin.sum_univ_three]; simp
    simp [hh]
  have hsum2 : ∑ f : Fin r→Fin 2, ∏ i, tailX^(f i).val = (1+tailX)^r := by
    rw [sum_all_functions (fun (_ : Fin r) (j : Fin 2) => tailX^j.val)]
    have hh : ∑ i : Fin 2, tailX^i.val=1+tailX := by rw [Fin.sum_univ_two]; simp
    simp [hh]
  calc
    _ = ∑ p∈s, W (enc p) := sum_congr rfl hW
    _ = ∑ q∈s.image enc, W q := (sum_image (neg_enc_inj u r s hs)).symm
    _ ≤ ∑ q, W q := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun q _ _=>by dsimp [W,c];positivity)
    _ = c*(1+tailX+tailX^2)^u*(1+tailX)^r := by
      unfold W
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [←sum_mul_sum,←mul_sum,hsum3,hsum2]
    _ = _ := by
      by_cases hu : u=0
      · simp [hu,c,mul_pow]
      · simp [hu,c,tailB,mul_pow,pow_add]
        ring

theorem negative_all_bound (s : Finset Param)
    (hs : ∀ p∈s, p.Valid ∧ p.H.Nonempty) :
    ∑ p∈s, tailX^p.weight ≤ 20 := by
  classical
  let f := fun p : Param => (p.L.sup id,p.H.sup id-1)
  let U := (s.sup (fun p=>p.L.sup id))+1
  let R := (s.sup (fun p=>p.H.sup id-1))+1
  let T := range U ×ˢ range R
  let F (u r : ℕ) := s.filter (fun p => f p=(u,r))
  let a := tailX*(1+tailX)
  have ha0 : 0≤a := by norm_num [a,tailX]
  have ha1 : a≤(3/4:ℝ) := by norm_num [a,tailX]
  have hB0 : 0≤tailB := by norm_num [tailB,tailX]
  have hx0 : 0≤tailX := by norm_num [tailX]
  have hmap : ∀ p∈s, f p∈T := by
    intro p hp
    apply mem_product.mpr
    constructor <;> apply mem_range.mpr
    · exact Nat.lt_succ_of_le (Finset.le_sup (f:=fun p=>p.L.sup id) hp)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f:=fun p=>p.H.sup id-1) hp)
  have hF (u r : ℕ) :
      ∑ p∈F u r, tailX^p.weight ≤ if u=0 then a^r else tailX*tailB^u*a^r := by
    apply negative_fiber_bound
    intro p hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    obtain ⟨hv,hh⟩ := hs p hp
    have hu := congrArg Prod.fst hf
    have hr := congrArg Prod.snd hf
    have hHt : 0<p.H.sup id := by
      obtain ⟨z,hz⟩ := hh
      have hz0 : 0<z := Nat.pos_of_ne_zero (fun h => hv.2.1 (h ▸ hz))
      exact hz0.trans_le (Finset.le_sup (f:=id) hz)
    change p.L.sup id=u at hu
    change p.H.sup id-1=r at hr
    exact ⟨hv,hh,hu,by omega⟩
  have hsum : ∑ p∈s, tailX^p.weight =
      ∑ u∈range U, ∑ r∈range R, ∑ p∈F u r, tailX^p.weight := by
    rw [←sum_fiberwise_of_maps_to hmap (fun p=>tailX^p.weight)]
    rw [sum_product]
  have hR : ∑ r∈range R,a^r≤4 := by
    have h := finite_geom_le a ha0 (lt_of_le_of_lt ha1 (by norm_num)) R
    apply h.trans
    have hh : 1-a≥(1/4:ℝ) := by linarith
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have hU : ∑ u∈range U,tailB^u≤4 := by
    have h := finite_geom_le tailB hB0 (lt_of_le_of_lt tailB_le (by norm_num)) U
    apply h.trans
    apply (div_le_iff₀ (by linarith [tailB_le])).2
    linarith [tailB_le]
  have hUpos : 0<U := by dsimp [U];omega
  rw [hsum]
  calc
    _ ≤ ∑ u∈range U, ∑ r∈range R, if u=0 then a^r else tailX*tailB^u*a^r := by
      apply sum_le_sum;intro u _;exact sum_le_sum (fun r _=>hF u r)
    _ ≤ (1+tailX*(∑ u∈range U,tailB^u))*(∑ r∈range R,a^r) := by
      rw [show (∑ u∈range U, ∑ r∈range R, if u=0 then a^r else tailX*tailB^u*a^r) =
          ∑ u∈range U, (if u=0 then 1 else tailX*tailB^u)*(∑ r∈range R,a^r) by
        apply sum_congr rfl;intro u _
        by_cases h : u=0 <;> simp [h,mul_sum]]
      rw [←sum_mul]
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun r _=>pow_nonneg ha0 r)
      rw [←sum_erase_add _ _ (mem_range.mpr hUpos)]
      have hsub : (range U).erase 0⊆range U := erase_subset _ _
      have hle : ∑ u∈(range U).erase 0, (if u=0 then (1:ℝ) else tailX*tailB^u) ≤ tailX*(∑ u∈range U,tailB^u) := by
        rw [mul_sum]
        have hEq : ∑ u∈(range U).erase 0, (if u=0 then (1:ℝ) else tailX*tailB^u) =
            ∑ u∈(range U).erase 0, tailX*tailB^u := by
          apply sum_congr rfl
          intro u hu
          simp [(mem_erase.mp hu).1]
        rw [hEq]
        exact sum_le_sum_of_subset_of_nonneg hsub (fun u _ _=>by positivity)
      calc
        _ ≤ tailX*(∑ u∈range U,tailB^u)+1 := add_le_add hle le_rfl
        _ = _ := by ring
    _ ≤ (1+tailX*4)*4 := by
      have hcoef := mul_le_mul_of_nonneg_left hU hx0
      exact mul_le_mul (by linarith) hR (sum_nonneg fun r _=>pow_nonneg ha0 r) (by positivity)
    _ ≤ _ := by norm_num [tailX]

#print axioms negative_fiber_bound
#print axioms negative_all_bound
end GapsetGrowth
