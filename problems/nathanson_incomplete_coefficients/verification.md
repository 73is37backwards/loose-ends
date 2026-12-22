# Verification

Lean 4.36 and mathlib compiled the full proofs without admitted lemmas. Each of the six entry points below uses only `propext`, `Classical.choice`, and `Quot.sound`:
- `NathansonIncomplete.main`, `existence`, `incomplete`: extremal inequality, equality classification, exact witnesses, and missing subset sum of the base form.
- `NathansonFamily.main_family`, `existence_family`, `missing_family`: exact inequality and equality classification for every recursive step, exact witnesses, and missing subset sum at every step.

The base finite collision cases are certified by kernel `decide`, after reducing to positive coordinate differences at most eight. Run `python scripts/check.py` for an independent enumeration of the finite triple table. Run `python scripts/check_family.py` for a separate finite regression, which is not used in the proof.
