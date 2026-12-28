# Complementary equations with two advanced subscripts

**Source:** [Kimberling–Moses, 2021, Section 3, Conjecture 6](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=8).\
**Status:** Proved. General two-multiplier theorem; independently recovers an earlier resolution of Conjecture 6.

## Statement and result

For positive integers $p,q$ with $d=\gcd(p,q)\ge2$, the strictly increasing complementary sequences satisfying $a_n=b_{pn}+b_{qn}$, $b_0=1$, are uniquely determined. Set $H=p+q$, $L=H+1$, $D=H/d$, and $c_n=2$ if $D\mid n$, or $3$ otherwise. Then

```text
a[n] = L*n + c[n]
b[H*u+r] = L*u + r + 1 + [r+1 >= c[u]]    (0 <= r < H)
```

For the original $p=h$, $q=kh$, $h,k\ge2$, the corrected modulus for the first sequence is $(k+1)(h(k+1)+1)$, and the second recurrence uses $m=h(k+1)^2$. Both printed values fail explicit cases.

## Prior work

The case $h=k=2$ was proved in the source, Theorem 3. Recent related results concern [Conjectures 14–16](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S1/Recurrence/KimberlingMosesConjectures14To16.html), [Conjecture 20](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S1/Recurrence/KimberlingMosesConjectureTwenty.html) and [Ashburn (2026)](https://arxiv.org/abs/2611.36931), on different equations or offsets. [Luke Michael Ayre (LuminaBench)](https://github.com/LuminaBench/solved-conjectures/blob/ef737df8308c78de7f100d7427cd34d305bcef46/solves/kimberling-moses-multiplied-subscripts/paper.tex) proved the exact original case and corrected both period parameters on 6 December 2026, before our independent publication on 22 December. The broader theorem here allows arbitrary positive multipliers with a common divisor at least two, including neither dividing the other. No priority is claimed for Conjecture 6 itself.

## Verification and files

[Archived paper](https://github.com/73is37backwards/loose-ends/blob/fe60fc6a7b565488b662e4ff084632d71a43ce5a/problems/kimberling_moses_complementary/paper.pdf) · [Lean](lean/) · [Archived verification](https://github.com/73is37backwards/loose-ends/blob/9076ae0c418c068df6aed7a87d6968b6651fdea8/problems/kimberling_moses_complementary/verification.md)
