# Standalone verification notes

These notes describe the originally checked standalone package. For the integrated proof, use `lake build` at repository root; the current script paths are linked from the problem README. Archived papers: [paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mandal_mohan_fibonacci_means/paper.pdf), [even-strides-paper.pdf](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/mandal_mohan_fibonacci_means/even-strides-paper.pdf).

# Odd integral means along Fibonacci progressions

The main theorem proves integral signed means at infinitely many odd lengths at zero offset, for every positive stride and power with the favorable sign condition. `FibStrideMain.lean` also proves that the family F_(2p), p prime and p = 17 mod 30, has only finitely many failures.

## Reproduction

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

```sh
lake update
lake exe cache get
lake build FibStrideMain
lake env lean FibStrideMain.lean
# Or use ./verify-lean.sh for the direct kernel compilation.
python3 verify.py
```

The attached logs are from direct kernel compilation of all modules, in a workspace using the same pinned toolchain and Mathlib commit. The standalone package was also built successfully with Lake (18,262 jobs) using a cached path manifest for the same pinned dependencies. Lake emitted legacy module-system style warnings for full Mathlib imports; all proof declarations compiled, and direct kernel compilation had no warnings.

## Files

- `FibStrideCore.lean`: shift-operator recurrence and periodic sums.
- `FibStrideBinet.lean`: explicit integer annihilator and Binet expansion.
- `FibStrideAssembly.lean`: integrality, period and finite exceptional-prime lemmas.
- `FibStrideMain.lean`: all public theorems with printed axiom reports.
- `verify.py`: independent integer computations on a finite parameter grid and a direct example.

## Third-party formalizations

The two files under `LeanClassics/` are from Rotem Ashkenazi's
[lean-classics](https://github.com/rotem4997/lean-classics/tree/7f3ccc270d7261c7d9a0f7c9f411d5d36f83a1e7),
under the Apache-2.0 licence (`ROTE_LICENSE`). The upstream sources had SHA-256
3f7e50085be831263c3f0d28a4adbe25a1fe7929f89ee323fbd9cbc28e81e042
(FibCubes.lean) and
c41fadd26c7d78aec0547d3b09578beee71fd332670d808d6ccf03cae34b3428
(FibHarmonic.lean). In FibCubes.lean, the polynomial coefficient projection is type-qualified and an unused simp argument is removed for Lean 4.36 compatibility. No mathematical statement is changed. These files supply the prior congruence and supporting lemmas, not the new general result.

The original Flynn-Connolly congruence is attributed in the paper. This result is an extension of earlier work; nonzero offsets remain outside the scope.

---

# Odd integral means along even-step Fibonacci progressions

Result. For even d ≥ 4, d ≠ 6, and every positive exponent k, there exists an odd q > 1 depending only on d, k, such that every offset r ≥ 0 and every a ≥ 0 satisfy

    q^a | sum_{i=1}^{q^a} F_{r+di}^k.

For d ≡ 2 (mod 4), d ≥ 10, this extends the first-power result of [TrureTuring #40982](https://github.com/the-omega-institute/trureturing/issues/40982) to all positive powers, uniformly in the offset. It also extends previously proved special powers (1, 2, 3) for d divisible by 4. The proof does not settle odd steps, step 6, or step 2.

- `EvenStride.lean`, `Lift.lean`, `EvenStrideMain.lean` (called `Main.lean` in the standalone package), `Anti.lean`, `ExtraLift.lean`, `ExtraFib.lean`, `Final.lean`: standalone formal proof. The main declarations are `EvenStrideFinal.uniformOddBase` and `EvenStrideFinal.allEvenStridesExceptTwoAndSix`. The latter states unbounded odd lengths directly.
- `verify.sh`: compile all modules using Lean 4.36.0 (set `LEAN` to an executable path if needed); no Mathlib or external dependency. The two main declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- `check.py`: independent finite numerical check by modular recurrence; no external dependency.

The analytic proof uses the near-identity lifting ideas already in Mandal–Mohan Lemmas 2.15–2.16. It identifies an odd divisor of the Lucas number in the formerly open even-step range. The [step-five proof](https://github.com/the-omega-institute/trureturing/pull/39626) covers zero offset and the first power. The 22 December search missed [TrureTuring #40982](https://github.com/the-omega-institute/trureturing/issues/40982), which also treats positive-sign first powers for all offsets when d ≡ 2 (mod 4), d ≥ 10. The [follow-up on stride six](https://github.com/the-omega-institute/trureturing/issues/40982#issuecomment-7465164420) gives partial results for first powers at that exceptional stride.

Source: Sagar Mandal and Mohan, *Integral Means of Fibonacci Numbers: Divisibility, Density, and Arithmetic Structure*, [arXiv:2611.32519v1](https://arxiv.org/abs/2611.32519v1) (24 November 2026).
