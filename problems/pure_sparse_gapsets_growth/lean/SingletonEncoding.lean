module

public import problems.pure_sparse_gapsets_growth.lean.Encoding

@[expose] public section


open Finset
open scoped BigOperators
namespace GapsetGrowth
namespace Param

lemma pair_mem_index_unique {v : ℕ} {i j : Fin ((v-1)/2)} {n : ℕ}
    (hi : n=left v i ∨ n=right v i) (hj : n=left v j ∨ n=right v j) : i=j := by
  have hli := left_lt_right v i; have hlj := left_lt_right v j
  have hsi := pair_sum v i; have hsj := pair_sum v j
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · apply Fin.ext; unfold left at *; omega
  · omega
  · omega
  · apply Fin.ext; unfold left at *; omega

lemma lowSet_mem_index {v : ℕ} (lo : Fin ((v-1)/2)→Fin 3) {i : Fin ((v-1)/2)} {n : ℕ}
    (hi : n=left v i ∨ n=right v i) : n∈lowSet v lo ↔ n∈pairSet v i (lo i) := by
  constructor
  · intro hn
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hn
    have hij := pair_mem_index_unique hi (pairSet_mem hj)
    subst j
    exact hj
  · intro hn
    exact mem_biUnion.mpr ⟨i,mem_univ i,hn⟩

lemma decode_low_mem {v d : ℕ} (lo : Fin ((v-1)/2)→Fin 3) (up : Fin d→Fin 3)
    {i : Fin ((v-1)/2)} {n : ℕ} (hi : n=left v i ∨ n=right v i) :
    n∈(decode v d lo up).L ↔ n∈pairSet v i (lo i) := by
  have hli := left_lt_right v i
  have hls := left_pos v i
  have hri := right_lt v i
  have hs := pair_sum v i
  have hh : n<v ∧ n+n≠v := by rcases hi with rfl|rfl <;> omega
  have hmid : n∉midV v := by
    unfold midV
    split
    · rename_i he
      simp only [mem_insert,mem_singleton,not_or]; omega
    · simp [show n≠v by omega]
  have hup : n∉upperL v d up := by
    intro hn
    have := (upperL_sub_range hn).1; omega
  simp only [decode,mem_union,hup,or_false,hmid]
  exact lowSet_mem_index lo hi

lemma decode_lowState (v d : ℕ) (lo : Fin ((v-1)/2)→Fin 3) (up : Fin d→Fin 3) :
    lowState (decode v d lo up) v = lo := by
  funext i
  unfold lowState
  simp only [decode_low_mem lo up (i:=i) (Or.inl rfl),
      decode_low_mem lo up (i:=i) (Or.inr rfl)]
  have hh := ne_of_lt (left_lt_right v i)
  have hh' := Ne.symm hh
  generalize hs : lo i = t
  fin_cases t <;> simp [pairSet,hh,hh']

lemma upperL_mem_iff (v d : ℕ) (up : Fin d→Fin 3) (k : Fin d) :
    v+k.val+1∈upperL v d up ↔ up k≠0 := by
  simp only [upperL,mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,hje⟩
    change v+j.val+1=v+k.val+1 at hje
    have hjk : j=k := Fin.ext (by omega)
    subst j
    exact hj
  · intro hk
    exact ⟨k,hk,rfl⟩

lemma upperC_mem_iff (v d : ℕ) (up : Fin d→Fin 3) (k : Fin d) :
    v+k.val+1∈upperC v d up ↔ up k=2 := by
  simp only [upperC,mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,hje⟩
    change v+j.val+1=v+k.val+1 at hje
    have hjk : j=k := Fin.ext (by omega)
    subst j
    exact hj
  · intro hk
    exact ⟨k,hk,rfl⟩

lemma decode_upperState (v d : ℕ) (lo : Fin ((v-1)/2)→Fin 3) (up : Fin d→Fin 3) :
    upperState (decode v d lo up) v d = up := by
  funext k
  have hlow : v+k.val+1∉lowSet v lo := by
    intro hk
    have := (lowSet_sub_range hk).2.1; omega
  have hmid : v+k.val+1∉midV v := by
    unfold midV
    split <;> simp only [mem_insert,mem_singleton,not_or] <;> omega
  have hv : v+k.val+1≠v := by omega
  unfold upperState
  simp only [decode,mem_insert,hv,false_or,mem_union,hlow,hmid,or_false,false_or,
    upperL_mem_iff,upperC_mem_iff]
  generalize hs : up k = t
  fin_cases t <;> decide

lemma singleton_decode_C (v d : ℕ) (lo : Fin ((v-1)/2)→Fin 3) (up : Fin d→Fin 3)
    (hs : ∀ k, up k≠2) : (decode v d lo up).C={v} := by
  ext n
  simp only [decode,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|hn)
    · rfl
    · obtain ⟨k,hk,_⟩ := mem_map.mp hn
      have := (mem_filter.mp hk).2
      exact False.elim (hs k this)
  · exact Or.inl

lemma decode_L_range {v d : ℕ} (hv:0<v) (lo : Fin ((v-1)/2)→Fin 3) (up : Fin d→Fin 3) :
    ∀ n∈(decode v d lo up).L, 0<n ∧ n≤v+d := by
  intro n hn
  simp only [decode,mem_union] at hn
  rcases hn with (hn|hn) | hn
  · obtain ⟨a,b,_⟩ := lowSet_sub_range hn; omega
  · unfold midV at hn
    split at hn
    · rename_i he
      simp only [mem_insert,mem_singleton] at hn
      omega
    · simp at hn; omega
  · obtain ⟨a,b⟩ := upperL_sub_range hn; omega

lemma decode_v_mem (v d : ℕ) (lo : Fin ((v-1)/2)→Fin 3) (up : Fin d→Fin 3) :
    v∈(decode v d lo up).L := by
  simp only [decode,mem_union]
  left; right
  unfold midV
  split <;> simp

lemma singleton_decode_positive (v d : ℕ) (hv:0<v)
    (lo : Fin ((v-1)/2)→Fin 3) (up : Fin d→Fin 3)
    (hs : ∀ k, up k≠2) (hmax : ∀ k, k.val+1=d → up k=1) :
    (decode v d lo up).Positive v d := by
  let p := decode v d lo up
  change p.Positive v d
  have hC : p.C={v} := singleton_decode_C v d lo up hs
  have hH : p.H=∅ := rfl
  have hvL : v∈p.L := decode_v_mem v d lo up
  have hLn : p.L.Nonempty := ⟨v,hvL⟩
  have hCn : p.C.Nonempty := by rw [hC]; simp
  have hbound := decode_L_range hv lo up
  have hmaxL : v+d∈p.L := by
    by_cases hd:d=0
    · simpa [hd] using hvL
    · let k : Fin d := ⟨d-1,by omega⟩
      have hk : k.val+1=d := by dsimp [k];omega
      have hkv : v+k.val+1=v+d := by omega
      change v+d∈lowSet v lo ∪ midV v ∪ upperL v d up
      apply mem_union.mpr; right
      rw [←hkv,upperL_mem_iff,hmax k hk]
      decide
  have hup : p.L.sup id=v+d := by
    apply le_antisymm
    · exact Finset.sup_le (fun n hn => (hbound n hn).2)
    · exact Finset.le_sup (f:=id) hmaxL
  have hval : p.Valid := by
    refine ⟨?_,by rw [hH];simp,?_,Or.inr hCn,?_⟩
    · intro hn
      have := (hbound 0 hn).1; omega
    · rw [hC]
      exact singleton_subset_iff.mpr hvL
    · intro c hc i j hi hj hij
      have he : c=v := by simpa [hC] using hc
      subst c
      by_cases hsame : i=j
      · left
        have hev : v%2=0 := by omega
        have him : i=v/2 := by omega
        rw [him]
        change v/2∈lowSet v lo ∪ midV v ∪ upperL v d up
        apply mem_union.mpr; left
        apply mem_union.mpr; right
        simp [midV,hev]
      · have hlt : i<v := by omega
        have hmid : i+i≠v := by omega
        let k := blockIndex v i hi hlt hmid
        have hleft : left v k=min i j := by
          have hh:v-i=j := by omega
          simp only [k,blockIndex,left,hh]
          omega
        have hright : right v k=max i j := by
          unfold right; rw [hleft]; omega
        have hmem : left v k∈pairSet v k (lo k) ∨ right v k∈pairSet v k (lo k) := by
          by_cases h0 : lo k=0
          · simp [pairSet,h0]
          · by_cases h1 : lo k=1 <;> simp [pairSet,h0,h1]
        rcases hmem with hl|hr
        · have hdmem := (decode_low_mem lo up (i:=k) (Or.inl rfl)).mpr hl
          change left v k ∈ p.L at hdmem
          rw [hleft] at hdmem
          by_cases hcmp:i≤j
          · left; simpa [min_eq_left hcmp] using hdmem
          · right; simpa [min_eq_right (by omega : j≤i)] using hdmem
        · have hdmem := (decode_low_mem lo up (i:=k) (Or.inr rfl)).mpr hr
          change right v k ∈ p.L at hdmem
          rw [hright] at hdmem
          by_cases hcmp:i≤j
          · right; simpa [max_eq_right hcmp] using hdmem
          · left; simpa [max_eq_left (by omega : j≤i)] using hdmem
  refine ⟨hval,hH,?_,?_,hv⟩
  · simp [Param.v,hH,hC]
  · simp [Param.u,hLn,hup]


lemma positive_of_H_empty {p : Param} (hv : p.Valid) (hh : p.H=∅) :
    ∃ v d,p.Positive v d := by
  have hc : p.C.Nonempty := by
    rcases hv.2.2.2.1 with h|h
    · simp [hh] at h
    · exact h
  let v := p.C.min' hc
  have hvc : v∈p.C := min'_mem p.C hc
  have hl := hv.2.2.1 hvc
  let d := p.L.sup id-v
  have hle : v≤p.L.sup id := le_sup (f:=id) hl
  have hld : v+d=p.L.sup id := by dsimp [d]; omega
  have hLn : p.L.Nonempty := ⟨v,hl⟩
  refine ⟨v,d,hv,hh,?_,?_,?_⟩
  · simp [Param.v,hh,hc,v]
  · simp [Param.u,hLn,hld]
  · apply Nat.pos_of_ne_zero
    intro hz; exact hv.1 (hz ▸ hl)

lemma singleton_C_eq {p : Param} {v d : ℕ} (h:p.Positive v d)
    (hc:p.C.card=1) : p.C={v} := by
  symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr (pos_v_mem h)
  · simp [hc]

lemma singleton_up_no_two {p : Param} {v d : ℕ} (h:p.Positive v d)
    (hc:p.C.card=1) (k:Fin d) : upperState p v d k≠2 := by
  have he := singleton_C_eq h hc
  have hn : v+k.val+1∉p.C := by rw [he]; simp; omega
  by_cases hl : v+k.val+1∈p.L <;> simp [upperState,hl,hn]

lemma singleton_up_last {p : Param} {v d : ℕ} (h:p.Positive v d)
    (hc:p.C.card=1) (k:Fin d) (hk:k.val+1=d) : upperState p v d k=1 := by
  have hs : p.L.sup id ∈ p.L := by
    have := Finset.sup_mem_of_nonempty (s:=p.L) (f:=id) (pos_L_nonempty h)
    simpa using this
  have hm : v+k.val+1∈p.L := by
    rw [show v+k.val+1=p.L.sup id by rw [pos_L_sup h]; omega]
    exact hs
  have hn : v+k.val+1∉p.C := by rw [singleton_C_eq h hc]; simp; omega
  simp [upperState,hm,hn]

lemma statePairWeight_eq (x : ℝ) (s : Fin 3) :
    pairWeight x s = if s=2 then x*x else x := by
  by_cases hs:s=2 <;> simp [pairWeight,lowCost,hs,pow_two]

/-- At fixed positive onset and width, singleton parameters are exactly independent pair
choices and zero-or-one upper choices with the final position forced. -/
def singletonEquiv (v d : ℕ) (hv:0<v) :
  {p : Param // p.Positive v d ∧ p.C.card=1} ≃
  {s : (Fin ((v-1)/2)→Fin 3) × (Fin d→Fin 3) //
    (∀ k,s.2 k≠2) ∧ (∀ k,k.val+1=d → s.2 k=1)} where
  toFun p := ⟨(lowState p.val v,upperState p.val v d),
    singleton_up_no_two p.property.1 p.property.2,
    singleton_up_last p.property.1 p.property.2⟩
  invFun s := ⟨decode v d s.val.1 s.val.2,
    singleton_decode_positive v d hv s.val.1 s.val.2 s.property.1 s.property.2,
    by rw [singleton_decode_C v d s.val.1 s.val.2 s.property.1]; simp⟩
  left_inv p := Subtype.ext (decode_encode p.property.1)
  right_inv s := Subtype.ext (Prod.ext (decode_lowState v d s.val.1 s.val.2)
       (decode_upperState v d s.val.1 s.val.2))

#print axioms states_injective
#print axioms weight_factorization
#print axioms low_omission
#print axioms singleton_decode_positive
#print axioms decode_lowState
#print axioms decode_upperState
#print axioms singletonEquiv
#print axioms positive_of_H_empty

end Param
end GapsetGrowth
