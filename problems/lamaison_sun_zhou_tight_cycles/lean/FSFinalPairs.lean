module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFinalRanks
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCAdjacentRank
@[expose] public section
namespace LSZTightCycles.GeneralCycle

theorem fs_final_incoming_val {k r : ℕ} (hr : 2  ≤  r) (i : Fin (k+r)) :
    (incoming k i).val = if i.val  <  r then i.val+k else i.val-r := by
  unfold incoming
  rw [step_val i (by omega)]
  by_cases h : i.val  <  r
  · rw [ite_eq_left h,ite_eq_left (by omega)]
  · rw [ite_eq_right h,ite_eq_right (by omega)]
    omega

theorem fsSep_zero_pair (k r j : ℕ) (hk : 3  ≤  k) (hr : 2  ≤  r) (hrk : r  <  k)
    (hj : 1  ≤  j) (hjk : j  <  k) :
    rankPair k (fsSepP k r j) (⟨0,by omega⟩ : Fin (k+r))=(k,j) := by
  let i : Fin (k+r) := ⟨0,by omega⟩
  have hp := fsSep_order k r j hr hrk hj hjk
  have hmax : fsSepP k r j i.val=k+r := by simp [i,fsSepP]
  have H := fs_rank_top (by omega : k  ≤  k+r) (fsSepP k r j) i i
    (current_mem hk (by omega) i) (fun x _ hx=>fs_less_than_top hp x i hmax hx)
  have he := fsSep_first_count k r j hr hrk hj hjk
  have H' := rankPair_eq_rankAt hk (by omega : k+2  ≤  k+r) (fsSepP k r j) i
  have h := rankAt_actual (by omega : k  ≤  k+r) (fsSepP k r j) i 0
  rw [step_zero,H] at h
  change rankPair k (fsSepP k r j) i=(k,j)
  rw [H',h]
  change (k,rankAt (k+r) k (fsSepP k r j) ((0+1)%(k+r)) (k-1))=_
  rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1  <  k+r),he]

theorem fsSep_exit_pair (k r j : ℕ) (hk : 3  ≤  k) (hr : 2  ≤  r) (hrk : r  <  k)
    (hj : 1  ≤  j) (hjk : j  <  k) :
    rankPair k (fsSepP k r j) (⟨r,by omega⟩ : Fin (k+r))=(k,k) := by
  let i : Fin (k+r) := ⟨r,by omega⟩
  let z : Fin (k+r) := ⟨0,by omega⟩
  have hp := fsSep_order k r j hr hrk hj hjk
  have hz : fsSepP k r j z.val=k+r := by simp [z,fsSepP]
  have hm : fsSepP k r j i.val=k+r-1 := by
    simp [i,fsSepP,show r  ≠  0 by omega]
  have hze : z∉edge k i := by
    rw [fs_mem_edge (by omega)]
    dsimp [z,i]
    omega
  have hi : incoming k i=z := by
    apply Fin.ext
    rw [fs_final_incoming_val hr]
    change (if r  <  r then r+k else r-r)=0
    simp
  have H1 := fs_rank_top (by omega : k  ≤  k+r) (fsSepP k r j) i i
    (current_mem hk (by omega) i)
    (fun x hx hne=>fs_less_than_second hp x i z hz hm hne (fun he=>hze (he ▸ hx)))
  have H2 := fs_rank_top (by omega : k  ≤  k+r) (fsSepP k r j) (next i) z
    (hi ▸ incoming_mem hk (by omega) i) (fun x _ hne=>fs_less_than_top hp x z hz hne)
  change rankPair k (fsSepP k r j) i=(k,k)
  unfold rankPair
  rw [hi,H1,H2]

theorem fsSep_middle_pair (k r j : ℕ) (hk : 3  ≤  k) (hr : 2  ≤  r) (hrk : r  <  k)
    (hj : 1  ≤  j) (hjk : j  <  k) (i : Fin (k+r)) (hi : 1  ≤  i.val) (hir : i.val  <  r) :
    (rankPair k (fsSepP k r j) i).1=(rankPair k (fsSepP k r j) i).2 := by
  apply rankPair_adjacent_numeric hk (by omega) (fsSep_order k r j hr hrk hj hjk)
  left
  rw [fs_final_incoming_val hr,ite_eq_left hir]
  rw [Nat.add_comm i.val k]
  exact fsSep_pair_consecutive k r j i.val hr hrk hj hjk hi hir

theorem fsSep_other_pair (k r j : ℕ) (hk : 3  ≤  k) (hr : 2  ≤  r) (hrk : r  <  k)
    (hj : 1  ≤  j) (hjk : j  <  k) (i : Fin (k+r)) (hi : r  <  i.val) :
    1  ≤  (rankPair k (fsSepP k r j) i).1 ∧ (rankPair k (fsSepP k r j) i).1  <  k ∧
      1  ≤  (rankPair k (fsSepP k r j) i).2 ∧ (rankPair k (fsSepP k r j) i).2  <  k := by
  let z : Fin (k+r) := ⟨0,by omega⟩
  have hp := fsSep_order k r j hr hrk hj hjk
  have hz : fsSepP k r j z.val=k+r := by simp [z,fsSepP]
  have h1 : z∈edge k i := by
    rw [fs_mem_edge (by omega)]
    dsimp [z];omega
  have h2 : z∈edge k (next i) := by
    rw [fs_mem_edge (by omega),fs_val_next]
    dsimp [z]
    split_ifs
    all_goals omega
  have hn1 : i ≠ z := by intro h;have H:=congrArg Fin.val h;dsimp [z] at H;omega
  have hn2 : incoming k i ≠ z := by
    intro h
    have H:=congrArg Fin.val h
    rw [fs_final_incoming_val hr,ite_eq_right (by omega : ¬ i.val  <  r)] at H
    dsimp [z] at H
    omega
  exact fs_rankPair_common_max hk (by omega) _ i z h1 h2
    (fs_less_than_top hp i z hz hn1) (fs_less_than_top hp (incoming k i) z hz hn2)

theorem fsExteriorX_zero_pair (k r : ℕ) (hk : 4  ≤  k) (hr : 2  ≤  r) (hrk : r  ≤  k-2) :
    rankPair k (fsExteriorXP k r) (⟨0,by omega⟩ : Fin (k+r))=(1,k) := by
  let i : Fin (k+r) := ⟨0,by omega⟩
  let z : Fin (k+r) := ⟨k,by omega⟩
  have hp := fsExteriorX_order k r hr hrk
  have hz : fsExteriorXP k r z.val=k+r := by
    dsimp [z,fsExteriorXP]
    split_ifs  <;> omega
  have hi : fsExteriorXP k r i.val=1 := by simp [i,fsExteriorXP]
  have H1 := fs_rank_bottom (k:=k) (fsExteriorXP k r) i i (fun x _=>fs_ge_first hp x i hi)
  have he : incoming k i=z := by
    apply Fin.ext
    rw [fs_final_incoming_val hr]
    dsimp [i,z]
    rw [ite_eq_left (by omega)]
    omega
  have H2 := fs_rank_top (by omega : k  ≤  k+r) (fsExteriorXP k r) (next i) z
    (he ▸ incoming_mem (by omega) (by omega) i) (fun x _ hne=>fs_less_than_top hp x z hz hne)
  change rankPair k (fsExteriorXP k r) i=(1,k)
  unfold rankPair
  rw [he,H1,H2]

theorem fsExteriorX_one_pair (k r : ℕ) (hk : 4  ≤  k) (hr : 2  ≤  r) (hrk : r  ≤  k-2) :
    rankPair k (fsExteriorXP k r) (⟨1,by omega⟩ : Fin (k+r))=(1,1) := by
  let i : Fin (k+r) := ⟨1,by omega⟩
  let a : Fin (k+r) := ⟨0,by omega⟩
  let b : Fin (k+r) := ⟨k+1,by omega⟩
  have hp := fsExteriorX_order k r hr hrk
  have ha : fsExteriorXP k r a.val=1 := by simp [a,fsExteriorXP]
  have hi : fsExteriorXP k r i.val=2 := by simp [i,fsExteriorXP]
  have hb : fsExteriorXP k r b.val=3 := by dsimp [b,fsExteriorXP];split_ifs  <;> omega
  have hA : a∉edge k i := by rw [fs_mem_edge (by omega)];dsimp [a,i];omega
  have hA' : a∉edge k (next i) := by
    rw [fs_mem_edge (by omega),fs_val_next]
    dsimp [a,i]
    split_ifs  <;> omega
  have hI : i∉edge k (next i) := current_not_next (by omega) i
  have H1 := fs_rank_bottom (k:=k) (fsExteriorXP k r) i i
    (fun x hx=>fs_ge_second hp x i a ha hi (fun he=>hA (he ▸ hx)))
  have he : incoming k i=b := by
    apply Fin.ext
    rw [fs_final_incoming_val hr]
    dsimp [i,b];rw [ite_eq_left (by omega)]
    omega
  have H2 := fs_rank_bottom (k:=k) (fsExteriorXP k r) (next i) b
    (fun x hx=>fs_ge_third hp x b i a ha hi hb (fun he=>hI (by simpa only [he] using hx)) (fun he=>hA' (he ▸ hx)))
  change rankPair k (fsExteriorXP k r) i=(1,1)
  unfold rankPair
  rw [he,H1,H2]

theorem fsExteriorX_exit_pair (k r : ℕ) (hk : 4  ≤  k) (hr : 2  ≤  r) (hrk : r  ≤  k-2) :
    rankPair k (fsExteriorXP k r) (⟨k,by omega⟩ : Fin (k+r))=(k,k) := by
  let i : Fin (k+r) := ⟨k,by omega⟩
  let z : Fin (k+r) := ⟨k-r,by omega⟩
  have hp := fsExteriorX_order k r hr hrk
  have hi : fsExteriorXP k r i.val=k+r := by dsimp [i,fsExteriorXP];split_ifs  <;> omega
  have hz : fsExteriorXP k r z.val=k+r-1 := by dsimp [z,fsExteriorXP];split_ifs  <;> omega
  have he : incoming k i=z := by
    apply Fin.ext
    rw [fs_final_incoming_val hr]
    dsimp [i,z];rw [ite_eq_right (by omega)]
  have H1 := fs_rank_top (by omega : k  ≤  k+r) (fsExteriorXP k r) i i
    (current_mem (by omega) (by omega) i) (fun x _ hne=>fs_less_than_top hp x i hi hne)
  have he' : i∉edge k (next i) := current_not_next (by omega) i
  have H2 := fs_rank_top (by omega : k  ≤  k+r) (fsExteriorXP k r) (next i) z
    (he ▸ incoming_mem (by omega) (by omega) i)
    (fun x hx hne=>fs_less_than_second hp x z i hi hz hne (fun H=>he' (by simpa only [H] using hx)))
  change rankPair k (fsExteriorXP k r) i=(k,k)
  unfold rankPair
  rw [he,H1,H2]

theorem fsExteriorX_other_pair (k r : ℕ) (hk : 4  ≤  k) (hr : 2  ≤  r) (hrk : r  ≤  k-2)
    (i : Fin (k+r)) (h0 : i.val ≠ 0) (h1 : i.val ≠ 1) (hK : i.val ≠ k) :
    1  ≤  (rankPair k (fsExteriorXP k r) i).1 ∧ (rankPair k (fsExteriorXP k r) i).1  <  k ∧
      1  ≤  (rankPair k (fsExteriorXP k r) i).2 ∧ (rankPair k (fsExteriorXP k r) i).2  <  k := by
  let v : Fin (k+r) := ⟨k,by omega⟩
  let z : Fin (k+r) := ⟨k-r,by omega⟩
  have hp := fsExteriorX_order k r hr hrk
  have hv : fsExteriorXP k r v.val=k+r := by dsimp [v,fsExteriorXP];split_ifs  <;> omega
  have hz : fsExteriorXP k r z.val=k+r-1 := by dsimp [z,fsExteriorXP];split_ifs  <;> omega
  have hneV : i ≠ v := by intro h;have H:=congrArg Fin.val h;dsimp [v] at H;omega
  have hneV' : incoming k i ≠ v := by
    intro h
    have H:=congrArg Fin.val h
    rw [fs_final_incoming_val hr] at H
    dsimp [v] at H
    split_ifs at H  <;> omega
  by_cases hi : i.val  <  k
  · have H1 : v∈edge k i := by rw [fs_mem_edge (by omega)];dsimp [v];omega
    have H2 : v∈edge k (next i) := by rw [fs_mem_edge (by omega),fs_val_next];dsimp [v];split_ifs  <;> omega
    exact fs_rankPair_common_max (by omega) (by omega) _ i v H1 H2
      (fs_less_than_top hp i v hv hneV) (fs_less_than_top hp (incoming k i) v hv hneV')
  · have H1 : z∈edge k i := by rw [fs_mem_edge (by omega)];dsimp [z];omega
    have H2 : z∈edge k (next i) := by rw [fs_mem_edge (by omega),fs_val_next];dsimp [z];split_ifs  <;> omega
    have hneZ : i ≠ z := by intro h;have H:=congrArg Fin.val h;dsimp [z] at H;omega
    have hneZ' : incoming k i ≠ z := by
      intro h;have H:=congrArg Fin.val h
      rw [fs_final_incoming_val hr] at H
      dsimp [z] at H
      split_ifs at H  <;> omega
    exact fs_rankPair_common_max (by omega) (by omega) _ i z H1 H2
      (fs_less_than_second hp i z v hv hz hneZ hneV)
      (fs_less_than_second hp (incoming k i) z v hv hz hneZ' hneV')

theorem fsExteriorA_zero_pair (k r : ℕ) (hk : 4  ≤  k) (hr : 2  ≤  r) (hrk : r  ≤  k-2) :
    rankPair k (fsExteriorAP k r) (⟨0,by omega⟩ : Fin (k+r))=(1,k) := by
  let i : Fin (k+r) := ⟨0,by omega⟩
  let v : Fin (k+r) := ⟨k,by omega⟩
  let z : Fin (k+r) := ⟨k+1,by omega⟩
  have hp := fsExteriorA_order k r hr hrk
  have hi : fsExteriorAP k r i.val=1 := by simp [i,fsExteriorAP]
  have hv : fsExteriorAP k r v.val=k+r-1 := by dsimp [v,fsExteriorAP];split_ifs  <;> omega
  have hz : fsExteriorAP k r z.val=k+r := by dsimp [z,fsExteriorAP];split_ifs  <;> omega
  have he : incoming k i=v := by apply Fin.ext;rw [fs_final_incoming_val hr];dsimp [i,v];rw [ite_eq_left (by omega)];omega
  have H1 := fs_rank_bottom (k:=k) (fsExteriorAP k r) i i (fun x _=>fs_ge_first hp x i hi)
  have hZ : z∉edge k (next i) := by
    rw [fs_mem_edge (by omega),fs_val_next]
    dsimp [z,i];split_ifs  <;> omega
  have H2 := fs_rank_top (by omega : k  ≤  k+r) (fsExteriorAP k r) (next i) v
    (he ▸ incoming_mem (by omega) (by omega) i)
    (fun x hx hne=>fs_less_than_second hp x v z hz hv hne (fun ee=>hZ (ee ▸ hx)))
  change rankPair k (fsExteriorAP k r) i=(1,k)
  unfold rankPair
  rw [he,H1,H2]

theorem fsExteriorA_one_pair (k r : ℕ) (hk : 4  ≤  k) (hr : 2  ≤  r) (hrk : r  ≤  k-2) :
    rankPair k (fsExteriorAP k r) (⟨1,by omega⟩ : Fin (k+r))=(1,k) := by
  let i : Fin (k+r) := ⟨1,by omega⟩
  let a : Fin (k+r) := ⟨0,by omega⟩
  let z : Fin (k+r) := ⟨k+1,by omega⟩
  have hp := fsExteriorA_order k r hr hrk
  have hi : fsExteriorAP k r i.val=2 := by simp [i,fsExteriorAP]
  have ha : fsExteriorAP k r a.val=1 := by simp [a,fsExteriorAP]
  have hz : fsExteriorAP k r z.val=k+r := by dsimp [z,fsExteriorAP];split_ifs  <;> omega
  have he : incoming k i=z := by apply Fin.ext;rw [fs_final_incoming_val hr];dsimp [i,z];rw [ite_eq_left (by omega)];omega
  have hA : a∉edge k i := by rw [fs_mem_edge (by omega)];dsimp [a,i];omega
  have H1 := fs_rank_bottom (k:=k) (fsExteriorAP k r) i i (fun x hx=>fs_ge_second hp x i a ha hi (fun ee=>hA (ee ▸ hx)))
  have H2 := fs_rank_top (by omega : k  ≤  k+r) (fsExteriorAP k r) (next i) z
    (he ▸ incoming_mem (by omega) (by omega) i) (fun x _ hne=>fs_less_than_top hp x z hz hne)
  change rankPair k (fsExteriorAP k r) i=(1,k)
  unfold rankPair
  rw [he,H1,H2]

theorem fsExteriorA_exit_pair (k r : ℕ) (hk : 4  ≤  k) (hr : 2  ≤  r) (hrk : r  ≤  k-2) :
    rankPair k (fsExteriorAP k r) (⟨k+1,by omega⟩ : Fin (k+r))=(k,k) := by
  let i : Fin (k+r) := ⟨k+1,by omega⟩
  let v : Fin (k+r) := ⟨k,by omega⟩
  let z : Fin (k+r) := ⟨k+1-r,by omega⟩
  have hp := fsExteriorA_order k r hr hrk
  have hi : fsExteriorAP k r i.val=k+r := by dsimp [i,fsExteriorAP];split_ifs  <;> omega
  have hv : fsExteriorAP k r v.val=k+r-1 := by dsimp [v,fsExteriorAP];split_ifs  <;> omega
  have hz : fsExteriorAP k r z.val=k+r-2 := by dsimp [z,fsExteriorAP];split_ifs  <;> omega
  have he : incoming k i=z := by
    apply Fin.ext
    rw [fs_final_incoming_val hr]
    dsimp [i,z];rw [ite_eq_right (by omega)]
  have hV : v∉edge k (next i) := by rw [fs_mem_edge (by omega),fs_val_next];dsimp [v,i];split_ifs  <;> omega
  have hI : i∉edge k (next i) := current_not_next (by omega) i
  have H1 := fs_rank_top (by omega : k  ≤  k+r) (fsExteriorAP k r) i i
    (current_mem (by omega) (by omega) i) (fun x _ hne=>fs_less_than_top hp x i hi hne)
  have H2 := fs_rank_top (by omega : k  ≤  k+r) (fsExteriorAP k r) (next i) z
    (he ▸ incoming_mem (by omega) (by omega) i)
    (fun x hx hne=>fs_less_than_third hp x z v i hi hv hz hne (fun ee=>hV (ee ▸ hx)) (fun ee=>hI (by simpa only [ee] using hx)))
  change rankPair k (fsExteriorAP k r) i=(k,k)
  unfold rankPair
  rw [he,H1,H2]

theorem fsExteriorA_other_pair (k r : ℕ) (hk : 4  ≤  k) (hr : 2  ≤  r) (hrk : r  ≤  k-2)
    (i : Fin (k+r)) (h0 : i.val ≠ 0) (h1 : i.val ≠ 1) (hK : i.val ≠ k+1) :
    1  ≤  (rankPair k (fsExteriorAP k r) i).1 ∧ (rankPair k (fsExteriorAP k r) i).1  <  k ∧
      1  ≤  (rankPair k (fsExteriorAP k r) i).2 ∧ (rankPair k (fsExteriorAP k r) i).2  <  k := by
  let u : Fin (k+r) := ⟨k+1,by omega⟩
  let v : Fin (k+r) := ⟨k,by omega⟩
  let z : Fin (k+r) := ⟨k+1-r,by omega⟩
  have hp := fsExteriorA_order k r hr hrk
  have hu : fsExteriorAP k r u.val=k+r := by dsimp [u,fsExteriorAP];split_ifs  <;> omega
  have hv : fsExteriorAP k r v.val=k+r-1 := by dsimp [v,fsExteriorAP];split_ifs  <;> omega
  have hz : fsExteriorAP k r z.val=k+r-2 := by dsimp [z,fsExteriorAP];split_ifs  <;> omega
  have hneU : i ≠ u := by intro h;have H:=congrArg Fin.val h;dsimp [u] at H;omega
  have hneU' : incoming k i ≠ u := by
    intro h
    have H:=congrArg Fin.val h
    rw [fs_final_incoming_val hr] at H
    dsimp [u] at H
    split_ifs at H  <;> omega
  by_cases hi : i.val  <  k+1
  · have H1 : u∈edge k i := by rw [fs_mem_edge (by omega)];dsimp [u];omega
    have H2 : u∈edge k (next i) := by rw [fs_mem_edge (by omega),fs_val_next];dsimp [u];split_ifs  <;> omega
    exact fs_rankPair_common_max (by omega) (by omega) _ i u H1 H2
      (fs_less_than_top hp i u hu hneU) (fs_less_than_top hp (incoming k i) u hu hneU')
  · have H1 : z∈edge k i := by rw [fs_mem_edge (by omega)];dsimp [z];omega
    have H2 : z∈edge k (next i) := by rw [fs_mem_edge (by omega),fs_val_next];dsimp [z];split_ifs  <;> omega
    have hneZ : i ≠ z := by intro h;have H:=congrArg Fin.val h;dsimp [z] at H;omega
    have hneZ' : incoming k i ≠ z := by
      intro h;have H:=congrArg Fin.val h
      rw [fs_final_incoming_val hr] at H
      dsimp [z] at H
      split_ifs at H  <;> omega
    have hneV : i ≠ v := by intro h;have H:=congrArg Fin.val h;dsimp [v] at H;omega
    have hneV' : incoming k i ≠ v := by
      intro h;have H:=congrArg Fin.val h
      rw [fs_final_incoming_val hr] at H
      dsimp [v] at H
      split_ifs at H  <;> omega
    exact fs_rankPair_common_max (by omega) (by omega) _ i z H1 H2
      (fs_less_than_third hp i z v u hu hv hz hneZ hneV hneU)
      (fs_less_than_third hp (incoming k i) z v u hu hv hz hneZ' hneV' hneU')

end LSZTightCycles.GeneralCycle
