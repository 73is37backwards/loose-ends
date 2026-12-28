module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLongKernel
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSPairCoverFinal
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSOverlapCount
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCMainCore
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSEuler
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCArgument
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCEuler
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset
open scoped BigOperators
variable {b n k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- Temporary interface used to assemble the proof from the generic tape closure.
The final theorem proves this interface without additional assumptions. -/
def fsClosureOK (F : FullTapeFamily b n k) (hk : 3≤k) (hn : k+2≤n)
    (w : C→ℝ) (T : Finset (Tuple k C)) : Prop :=
  let K := kernel w T (fsTests F hk)
  ∀ (S G tiny : Finset (Fin k)) (W : List (ℕ×ℕ)) (j u : ℕ),
    W∈F.tapes → fsGoodTape k (fsL b) (fsRanks false S) (fsRanks false G) (fsRanks false tiny) j u W →
    (∀ i, i∉S → (9/10:ℝ)<colorMass w (projection K i)) →
    (∀ i j, i≠j → i∉S → j∉S → (9/10:ℝ)<pairMass w (pairProjection K i j)) →
    (∀ i∈G, 1-fsRho b/2<colorMass w (projection K i)) →
    (∀ i∉tiny, fsRho b<colorMass w (projection K i)) →
    Overlap k hk false K k j → Overlap k hk false K 1 u →
    Admits n k hk hn T

/-- Temporary interface for the final exact separation and deficit payment,
proved by the explicit short rank orders in the final assembly. -/
def fsFinishOK (F : FullTapeFamily b n k) (hk : 3≤k)
    (w : C→ℝ) (T : Finset (Tuple k C)) : Prop :=
  let K := kernel w T (fsTests F hk)
  ∀ rev : Bool,
    let last := ocoord k hk rev k
    let A := projection K last
    (∀ i c, fiberMass w i c (T\K)≤fsEps b k) →
    (199/200:ℝ)<(k:ℝ)*colorMass w A →
    (k:ℝ)*colorMass w A<201/200 →
    (∀ c∈A,∀ i : Fin k, i≠last →
      (99/100:ℝ)<colorMass w (projection (K.filter (fun t=>t last=c)) i)) →
    (∀ c∈A,∀ i j : Fin k, i≠last → j≠last → i≠j →
      (99/100:ℝ)<pairMass w (pairProjection (K.filter (fun t=>t last=c)) i j)) →
    mass w T≤tcDelta k

theorem fs_upper_maximized (hs : fsSlab b k) (hk : 3≤k) (hn : k+2≤n) (hn' : n≤2*k+1)
    (F : FullTapeFamily b n k)
    (w : C→ℝ) (T : Finset (Tuple k C)) (hw : weightOK w)
    (hmax : ∀ v, weightOK v→mass v T ≤ mass w T)
    (hpositive : ∀ t∈T,∀ i,0<w (t i))
    (hnot : ¬Admits n k hk hn T)
    (hclose : fsClosureOK F hk hn w T)
    (hfinish : fsFinishOK F hk w T) : mass w T≤tcDelta k := by
  classical
  by_contra! hp
  let K := kernel w T (fsTests F hk)
  have hK : K⊆T := kernel_subset w T _
  have hmass := fs_core_mass hs (mass w T) hp
  have hthreshold : (2/3:ℝ)^fsR b < mass w T/2 :=
    (fs_complement hs).trans hmass.1
  have hloss : ∀ i c, fiberMass w i c (T\K)≤fsEps b k := by
    intro i c
    have H := kernel_fiber_loss (r:=fsR b) (words:=fsTests F hk) hw
      (fun W hW=>⟨(fsTests_spec F hk W hW).1,by
        rw [(fsTests_spec F hk W hW).2]; rfl⟩)
      (by unfold fsR; positivity) hthreshold i c
    apply H.trans
    unfold fsEps fsEta
    have Hcard : ((fsTests F hk).card:ℝ)≤(2:ℝ)^15*(k:ℝ)^12 := by
      exact_mod_cast fsTests_card F hk hn'
    gcongr
  have hmassLoss := mass_loss_of_fiber hw (T\K) (ocoord k hk false k) (fsEps b k)
    (hloss (ocoord k hk false k))
  rw [mass_sdiff w hK] at hmassLoss
  have H := mul_le_mul_of_nonneg_left hmassLoss (Nat.cast_nonneg k)
  have hq : Real.exp (-1)-1/1000000000000 < (k:ℝ)*mass w K := by
    nlinarith [hmass.2.1]
  have hq365 : (73/200:ℝ)<(k:ℝ)*mass w K := by
    nlinarith [hmass.2.2]
  have hqthird : 1/(3*(k:ℝ)) < mass w K := by
    have hkpos : (0:ℝ)<k := by positivity
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  obtain ⟨S,G,tiny,hSc,hGc,hTc,hSone,hSpair,hG,hTiny,hGS⟩ :=
    fs_projection_sets hs hw K hqthird
  have hSc' : (fsRanks false S).card≤2^b := by rwa [fsRanks_card hk]
  have hGc' : (Finset.Icc 1 k\fsRanks false G).card≤2^(12*b) := by
    rwa [fsRanks_compl hk]
  have hTc' : (fsRanks false tiny).card≤12 := by rwa [fsRanks_card hk]
  obtain ⟨B,hBcard,hcovers⟩ := F.cover (fsRanks false S) (fsRanks false G)
    (fsRanks false tiny) hSc' hGc' hTc'
  have hbad : ∀ j u,1≤j→j≤k→1≤u→u≤k→Overlap k hk false K k j →
    Overlap k hk false K 1 u → (j,u)∈B := by
    intro j u hj1 hj2 hu1 hu2 hkj h1u
    by_contra hB
    obtain ⟨W,hW,hgood⟩ := hcovers j u hj1 hj2 hu1 hu2 hB
    exact hnot (hclose S G tiny W j u hW hgood hSone hSpair hG hTiny hkj h1u)
  obtain ⟨rev,J,hlast,hJcard,hsep⟩ := fsJcard_large hs hk K B hBcard hbad
  let last := ocoord k hk rev k
  let A := projection K last
  let a := colorMass w A
  have hqcap := fs_mass_bound hw K last J hlast hsep
  have htau := fs_t_from_q k J.card hJcard a (mass w K)
    (colorMass_nonneg hw A) (colorMass_le_one hw A) hq hqcap
  have hEuler : ∀ c∈A,∑ i,fiberMass w i c T=(k:ℝ)*mass w T := by
    intro c hc
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hc
    have H := hpositive t (hK ht) last
    rw [he] at H
    exact euler_fiberSum hw hmax H
  have hfiber (c : C) (hc : c∈A) :
      Real.exp (-1)-3/1000000000000<fiberMass w last c K :=
    fs_fiber_large hw T K hK last J hlast hJcard hsep (fsEps b k) hloss
      hmass.2.1 htau.2 hEuler c hc
  have hpower := fs_projection_power k J.card (fs_k_large hs) hJcard a
    (colorMass_nonneg hw A) (colorMass_le_one hw A) htau.1
  have hsingle : ∀ c∈A, ∀ i : Fin k,i≠last →
      (99/100:ℝ)<colorMass w (projection (K.filter (fun t=>t last=c)) i) := by
    intro c hc i hi
    exact fs_single_projection_large hw K last J hlast hsep c (hfiber c hc) hpower i hi
  have hpair : ∀ c∈A,∀ i j : Fin k,i≠last → j≠last → i≠j →
      (99/100:ℝ)<pairMass w (pairProjection (K.filter (fun t=>t last=c)) i j) := by
    intro c hc i j hi hj hij
    exact fs_pair_projection_large hw K last J hlast hsep c (hfiber c hc) hpower i j hi hj hij
  exact (not_le_of_gt hp) (hfinish rev hloss htau.1 htau.2 hsingle hpair)

theorem fs_upper_fromFamily (hs : fsSlab b k) (hk : 3≤k) (hn : k+2≤n) (hn' : n≤2*k+1)
    (F : FullTapeFamily b n k)
    [Nonempty C] (T : Finset (Tuple k C)) (hnot : ¬Admits n k hk hn T)
    (w : C→ℝ) (hw : weightOK w)
    (hclose : ∀ (v : C→ℝ) (S : Finset (Tuple k C)),weightOK v→fsClosureOK F hk hn v S)
    (hfinish : ∀ (v : C→ℝ) (S : Finset (Tuple k C)),weightOK v→¬Admits n k hk hn S→fsFinishOK F hk v S) :
    mass w T≤tcDelta k := by
  classical
  obtain ⟨w₀,hw₀,hmax⟩ := exists_maximizer T
  let T₀ := positiveTuples w₀ T
  have hnot₀ : ¬Admits n k hk hn T₀ := fun h =>
    hnot (gc_admits_mono hk hn (positiveTuples_subset w₀ T) h)
  have hmax₀ := positiveTuples_max hw₀ hmax
  have hbound := fs_upper_maximized hs hk hn hn' F w₀ T₀ hw₀ hmax₀
    (fun t ht i=>positiveTuples_positive ht i) hnot₀
    (hclose w₀ T₀ hw₀) (hfinish w₀ T₀ hw₀ hnot₀)
  have hmEq : mass w₀ T₀=mass w₀ T := mass_positiveTuples hw₀ T
  apply (hmax w hw).trans
  rw [←hmEq]
  exact hbound

end LSZTightCycles.GeneralCycle
