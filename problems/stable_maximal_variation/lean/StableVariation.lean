module

public import problems.stable_maximal_variation.lean.EnvelopeLimit
public import problems.stable_maximal_variation.lean.Flow

@[expose] public section


set_option warningAsError true

open Set Filter Topology MeasureTheory
namespace StableMaximal

theorem flow_shift {α a : ℝ} (ha : 0≤a) {u ux uxx ut : ℝ → ℝ → ℝ}
    (hu : CurvatureFlow α u ux uxx ut) :
    CurvatureFlow α (fun t x => u (a+t) x) (fun t x => ux (a+t) x)
      (fun t x => uxx (a+t) x) (fun t x => ut (a+t) x) := by
  constructor
  · intro t ht x; exact hu.dx (a+t) (add_pos_of_nonneg_of_pos ha ht) x
  · intro t ht x; exact hu.dxx (a+t) (add_pos_of_nonneg_of_pos ha ht) x
  · intro t ht x
    simpa [Function.comp_def,add_comm a t] using
      (hu.dt (a+t) (add_pos_of_nonneg_of_pos ha ht) x).comp t ((hasDerivAt_id t).const_add a)
  · intro t ht x
    change Integrable (fun s => (u (a+(t+s)) x-u (a+t) x-s*ut (a+t) x)*weight (2/α) s) posVol
    have h := hu.integ (a+t) (add_pos_of_nonneg_of_pos ha ht) x
    change Integrable (fun s => (u ((a+t)+s) x-u (a+t) x-s*ut (a+t) x)*weight (2/α) s) posVol at h
    simpa [add_assoc] using h
  · intro t ht x
    simpa [future,add_assoc] using hu.identity (a+t) (add_pos_of_nonneg_of_pos ha ht) x

theorem tailSup_noContact {α a m U : ℝ} (ha1 : 1<α) (ha2 : α<2) (ha : 0<a)
    {u ux uxx ut : ℝ → ℝ → ℝ} (hu : CurvatureFlow α u ux uxx ut)
    (hU : ∀ t>0, ∀ x, u t x≤U)
    (hm : ∀ x, Tendsto (fun t => u t x) atTop (𝓝 m)) :
    NoConcaveContact (u a) (tailSup u a) := by
  let G := tailSup u a
  have hb : ∀ t≥a, ∀ x, u t x≤U := fun t ht => hU t (ha.trans_le ht)
  let v : ℝ → ℝ → ℝ := fun x t => u (a+t) x
  let vx : ℝ → ℝ → ℝ := fun x t => ux (a+t) x
  have hs := flow_shift ha.le hu
  apply noContact_of_attained (u a) G v vx m
  · intro x; exact tailSup_ge_limit u a x m U hb (hm x)
  · intro x t ht; exact le_tailSup u a x (a+t) U (by linarith) hb
  · intro x hx
    have hcont : ContinuousOn (fun t => u t x) (Ici a) := by
      intro t ht
      exact (hu.dt t (ha.trans_le ht) x).continuousAt.continuousWithinAt
    rcases tailSup_attained u a x m U hb hcont (hm x) hx with h|⟨t,ht,hte⟩
    · exact Or.inl h
    · exact Or.inr ⟨t-a,sub_pos.mpr ht, by simpa [v] using hte⟩
  · intro t ht x; exact hs.dx t ht x
  · intro x t ht he
    have hmax : ∀ w>0, u (a+w) x≤u (a+t) x := by
      intro w hw
      rw [show u (a+t) x=G x from he]
      exact le_tailSup u a x (a+w) U (by linarith) hb
    exact ⟨uxx (a+t) x,flow_temporal_peak ha1 ha2 hs ht hmax,hs.dxx t ht x⟩

/-- All mathematical steps from the compensated curvature identity to
total variation control of the full maximal envelope. -/
theorem fullSup_variation {α m U V : ℝ} (ha1 : 1<α) (ha2 : α<2)
    {u ux uxx ut : ℝ → ℝ → ℝ} (hu : CurvatureFlow α u ux uxx ut)
    (hU : ∀ t>0, ∀ x, u t x≤U)
    (hm : ∀ x, Tendsto (fun t => u t x) atTop (𝓝 m))
    (hL : ∀ a>0, ∃ L : NNReal, ∀ t≥a, LipschitzWith L (u t))
    (hV : ∀ t>0, ∀ x l, pathOrdered x l → pathCost (u t) x l≤V) :
    ∀ x l, pathOrdered x l → pathCost (fullSup u) x l≤V := by
  intro x l ho
  apply le_of_tendsto (pathCost_tendsto u x U l hU)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0<a := ha
  have hb : ∀ t≥a, ∀ x, u t x≤U := fun t ht => hU t (ha'.trans_le ht)
  obtain ⟨L,hL'⟩ := hL a ha'
  exact envelope_variation (u a) (tailSup u a)
    (tailSup_continuous u a U hb L hL') (tailSup_noContact ha1 ha2 ha' hu hU hm)
    U (fun x => tailSup_le u a x U (fun t ht => hb t ht x))
    (fun x => le_tailSup u a x a U le_rfl hb)
    V (hV a ha') x l ho

end StableMaximal
