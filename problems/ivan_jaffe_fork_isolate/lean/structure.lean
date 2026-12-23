module

public import problems.ivan_jaffe_fork_isolate.lean.basic

/-! Nonseparable families and witnesses for deleting one atom coordinate. -/

@[expose] public section


namespace VHat
variable {α : Type*} [DecidableEq α]

private theorem lower_third {F : Finset (Finset α)} (hf : Free F)
    {A B C R : Finset α} (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hr : R ∈ F)
    (ab : Inc A B) (ac : Inc A C) (bc : Inc B C) (ra : R ≤ A) (rb : R ≤ B) :
    R ≤ C := by
  by_contra hn
  have ra' : R < A := lt_of_le_not_ge ra (fun h => ab.1 (h.trans rb))
  have rb' : R < B := lt_of_le_not_ge rb (fun h => ab.2 (h.trans ra))
  exact hf R hr A ha B hb C hc ⟨ra',rb',ab,⟨fun h => ac.2 (h.trans ra),hn⟩,ac.symm,bc.symm⟩

/-- Two shared lower arms of a 3-antichain force a proper separator. -/
theorem anti_of_inseparable {L H : Finset α} {F : Finset (Finset α)}
    (sat : Sat L H F) (ns : ¬ Sep L H F) : AntiLaw L F := by
  classical
  intro R hr hL A ha B hb C hc ab ac bc ra rb
  have rc := lower_third sat.free ha hb hc hr ab ac bc ra rb
  let G := F.filter fun T => T ≤ A ∧ T ≤ B ∧ T ≤ C
  let S := G.biUnion id
  have incl : ∀ T ∈ G, T ≤ S := by
    intro T ht x hx
    exact Finset.mem_biUnion.mpr ⟨T,ht,hx⟩
  have hrs := incl R (Finset.mem_filter.mpr ⟨hr,ra,rb,rc⟩)
  have hsa : S ≤ A := by
    intro x hx
    obtain ⟨T,ht,hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ht).2.1 hx
  have hah : A < H := lt_of_le_not_ge (sat.bounds A ha).2
    (fun h => ab.2 ((sat.bounds B hb).2.trans h))
  apply ns
  refine ⟨S,hL.trans_le hrs,lt_of_le_of_lt hsa hah,?_⟩
  intro X hx
  by_cases hxG : X ∈ G
  · exact Or.inl (incl X hxG)
  right
  intro x hxs
  obtain ⟨T,htG,hxt⟩ := Finset.mem_biUnion.mp hxs
  obtain ⟨htf,ta,tb,tc⟩ := Finset.mem_filter.mp htG
  suffices hh : T ≤ X by exact hh hxt
  by_contra htx
  have hxt' : ¬ X ≤ T := fun h => hxG (Finset.mem_filter.mpr
    ⟨hx,h.trans ta,h.trans tb,h.trans tc⟩)
  have xa : ¬ A ≤ X := fun h => htx (ta.trans h)
  have xb : ¬ B ≤ X := fun h => htx (tb.trans h)
  have xc : ¬ C ≤ X := fun h => htx (tc.trans h)
  have reject : ∀ {U V : Finset α}, U ∈ F → V ∈ F → Inc U V → T ≤ U → T ≤ V →
      Inc X U → Inc X V → False := by
    intro U V hu hv uv tu tv xu xv
    exact sat.free T htf U hu V hv X hx ⟨lt_of_le_not_ge tu (fun h => uv.1 (h.trans tv)),
      lt_of_le_not_ge tv (fun h => uv.2 (h.trans tu)),uv,⟨hxt',htx⟩,xu,xv⟩
  by_cases ax : X ≤ A <;> by_cases bx : X ≤ B <;> by_cases cx : X ≤ C
  · exact hxG (Finset.mem_filter.mpr ⟨hx,ax,bx,cx⟩)
  · exact cx (lower_third sat.free ha hb hc hx ab ac bc ax bx)
  · exact bx (lower_third sat.free ha hc hb hx ac ab bc.symm ax cx)
  · exact reject hb hc bc tb tc ⟨bx,xb⟩ ⟨cx,xc⟩
  · exact ax (lower_third sat.free hb hc ha hx bc ab.symm ac.symm bx cx)
  · exact reject ha hc ac ta tc ⟨ax,xa⟩ ⟨cx,xc⟩
  · exact reject ha hb ab ta tb ⟨ax,xa⟩ ⟨bx,xb⟩
  · exact reject ha hb ab ta tb ⟨ax,xa⟩ ⟨bx,xb⟩

/-- A minimal nonbottom row can be witnessed after deleting any one of at least two
    of its nonbottom coordinates. -/
theorem co_witness {L H : Finset α} {F : Finset (Finset α)} (sat : Sat L H F)
    {S : Finset α} (atS : Atom L F S) {b : α} (hbs : b ∈ S) (_hbl : b ∉ L)
    (hne : L < S.erase b) :
    ∃ Q ∈ F, S.erase b ≤ Q ∧ b ∉ Q := by
  classical
  let X := S.erase b
  have hxs : X < S := Finset.erase_ssubset hbs
  have hxF : X ∉ F := fun h => atS.2.2 X h hne hxs
  have hxu := hxs.le.trans (sat.bounds S atS.1).2
  obtain bot | top | iso := sat.new_roles hne.le hxu hxF
  · obtain ⟨P,hP,Q,hQ,Z,hZ,xp,xq,pq,zx,zp,zq⟩ := bot
    have old : ¬(S ≤ P ∧ S ≤ Q) := by
      rintro ⟨sp,sq⟩
      have zs : Inc Z S := by
        constructor
        · intro zsub
          have lz : L < Z := lt_of_le_not_ge (sat.bounds Z hZ).1 (fun h => zx.1 (h.trans hne.le))
          have zstrict : Z < S := lt_of_le_not_ge zsub (fun h => zx.2 (hxs.le.trans h))
          exact atS.2.2 Z hZ lz zstrict
        · exact fun hz => zx.2 (hxs.le.trans hz)
      exact sat.free S atS.1 P hP Q hQ Z hZ
        ⟨lt_of_le_not_ge sp (fun h => pq.1 (h.trans sq)),
         lt_of_le_not_ge sq (fun h => pq.2 (h.trans sp)),pq,zs,zp,zq⟩
    have aux : ∀ {U : Finset α}, X ≤ U → ¬ S ≤ U → b ∉ U := by
      intro U xx hn hu
      apply hn
      intro i hi
      by_cases e : i = b
      · simpa [e] using hu
      · exact xx (Finset.mem_erase.mpr ⟨e,hi⟩)
    by_cases h : S ≤ P
    · exact ⟨Q,hQ,xq.le,aux xq.le (fun hs => old ⟨h,hs⟩)⟩
    · exact ⟨P,hP,xp.le,aux xp.le h⟩
  · obtain ⟨R,hR,Q,hQ,Z,hZ,rx,_,_,zr,_,_⟩ := top
    have lr : L < R := lt_of_le_not_ge (sat.bounds R hR).1
      (fun hh => zr.2 (hh.trans (sat.bounds Z hZ).1))
    exact False.elim (atS.2.2 R hR lr (rx.trans hxs))
  · obtain ⟨R,hR,P,hP,Q,hQ,rp,rq,pq,xr,xp,xq⟩ := iso
    have aux : ∀ {U : Finset α}, U ∈ F → Inc X U → Inc S U := by
      intro U hu xu
      refine ⟨fun h => xu.1 (hxs.le.trans h),?_⟩
      intro us
      have lu : L < U := lt_of_le_not_ge (sat.bounds U hu).1 (fun h => xu.2 (h.trans hne.le))
      exact atS.2.2 U hu lu (lt_of_le_not_ge us (fun h => xu.1 (hxs.le.trans h)))
    exact False.elim (sat.free R hR P hP Q hQ S atS.1
      ⟨rp,rq,pq,aux hR xr,aux hP xp,aux hQ xq⟩)
/-- In an inseparable interval of dimension at least two the co-witness may always
    be chosen nonbottom, including when removing b leaves precisely the bottom. -/
theorem co_witness_pos {L H : Finset α} {F : Finset (Finset α)} (sat : Sat L H F)
    (ns : ¬ Sep L H F) (dim : 2 ≤ (H \ L).card)
    {S : Finset α} (atS : Atom L F S) {b : α} (hbs : b ∈ S) (hbl : b ∉ L) :
    ∃ Q ∈ F, L < Q ∧ S.erase b ≤ Q ∧ b ∉ Q := by
  classical
  have ls : L ≤ S.erase b := fun i hi => Finset.mem_erase.mpr
    ⟨fun h => hbl (h ▸ hi), atS.2.1.le hi⟩
  by_cases hh : L < S.erase b
  · obtain ⟨Q,hq,hw,hn⟩ := co_witness sat atS hbs hbl hh
    exact ⟨Q,hq,hh.trans_le hw,hw,hn⟩
  have he : S.erase b = L := (eq_of_le_of_not_lt ls hh).symm
  have single : S = insert b L := by rw [← he, Finset.insert_erase hbs]
  have hlh : S < H := by
    refine lt_of_le_of_ne (sat.bounds S atS.1).2 ?_
    intro eqh
    have dd : H \ L = {b} := by
      ext i
      by_cases e : i = b <;> simp [←eqh,single,e,hbl]
    simp [dd] at dim
  by_contra! h
  apply ns
  refine ⟨S,atS.2.1,hlh,?_⟩
  intro X hx
  by_cases e : X = L
  · exact Or.inl (e ▸ atS.2.1.le)
  · have hlx := lt_of_le_of_ne (sat.bounds X hx).1 (Ne.symm e)
    have hsub : S.erase b ≤ X := he ▸ (sat.bounds X hx).1
    have hbX := h X hx hlx hsub
    exact Or.inr (single ▸ Finset.insert_subset hbX (sat.bounds X hx).1)
end VHat
