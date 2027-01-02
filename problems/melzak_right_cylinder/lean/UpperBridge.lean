module
public import problems.melzak_right_cylinder.lean.SliceScaling
public import problems.melzak_right_cylinder.lean.TubeVolume
public import problems.melzak_right_cylinder.lean.UpperAssembly
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
noncomputable section

/-- The upper argument's auxiliary Euclidean volume identities are theorems,
not unproved assumptions. -/
theorem upperMeasureFacts (n : ℕ) : UpperMeasureFacts n where
  vol_pos := fun _ hK => vol_pos hK
  vol_affine := fun K T c _ => affine_vol K T c
  body_affine := fun _ T c hK => affine_body hK T c
  area_mono := fun _ _ _ _ _ hB hAB hu => area_mono hB hAB hu
  area_homothety_bound := fun _ _ _ _ hn _ hr hM h _ s hu =>
    area_homothety_bound hn hr hM h s hu
  vol_tube_oblique := fun B u v s l hB hu ha hl hp =>
    vol_tube_oblique B u v s l hB hu ha hl hp

end
end MelzakCylinder
