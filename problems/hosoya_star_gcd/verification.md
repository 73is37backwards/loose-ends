# Verification

The complete formulas for the two triangle GCDs and their common GCD are kernel-checked in Lean 4.36. The proof uses a direct recurrence identity, positive local GCDs, normalization, and exact GCD arithmetic on integers (including zero and negative entries). The literal conjecture is refuted for every positive modulus and every stride, using ordinary Fibonacci numbers. Two separate finite certificates establish that no positive modulus works at length four in the literal interpretation or at length seven when testing endpoints only. All three printed examples are checked by Lean without axioms.

Headline declarations:

- `Hosoya.sequence_triangles` (exact GCD formulas for every sequence satisfying the stated recurrence and a nonzero initial pair);
- `HosoyaLiteral.no_positive_modulus` (all strides and positive moduli, on ordinary Fibonacci);
- `HosoyaFinite.no_natural_modulus_length_four` and `HosoyaFinite.no_natural_endpoint_modulus_length_seven` (finite certificates, including modulus zero);
- `HosoyaFinite.paper_literal_example`, `HosoyaFinite.paper_endpoint_examples`;
- `Hosoya.sequence_equal_iff_prime_exclusions`, `Hosoya.sequence_endpoint_criterion_primitive`, and `Hosoya.endpoint_single_modulus_iff_prime_power`;
- `Hosoya.endpoint_modulus_fib_double` (the stated single modulus when the Lucas number is a prime power).

The repository-qualified modules compile under the pinned Lean 4.36/Mathlib toolchain; the headline declarations depend only on the standard axiom set (`propext`, `Classical.choice`, `Quot.sound`), or no axioms. The PDF was built using Tectonic, references resolved, all four pages visually inspected.

The normalized prime-power criterion, its equivalent globally primitive endpoint form (equation (3)), the complete endpoint-only classification, and the explicit modulus in the prime-power case are also kernel-checked. The globally normalized case reduces to coprime initial seeds. The primary-source comparison includes the original paper and the later polynomial unit-step formulas. No priority guarantee is made.

Independently run `python3 scripts/check.py` here. Expected result:

```
2090000 stars checked; 9396 unequal; 44904 contain zero coordinates; all exact identities passed.
```

This test is evidence supplementary to the formal proof, and its explicit length-four example rejects the conjectured modulus-16 rule.
