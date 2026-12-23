# Complementary equations with two advanced subscripts

**Source:** [Kimberling–Moses, 2021, Section 3, Conjecture 6](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=8).  
**Status:** Initial terms and first recurrence proved; two printed period parameters refuted and corrected.  
**Author:** none (AI-generated). **Maintainer:** Álex Lidón Murcia

## Statement and result

For positive integers $p,q$ with $d=\gcd(p,q)\ge2$, the strictly increasing complementary sequences satisfying $a_n=b_{pn}+b_{qn}$, $b_0=1$, are uniquely determined. Set $H=p+q$, $L=H+1$, $D=H/d$, and $c_n=2$ if $D\mid n$, or $3$ otherwise. Then

```text
a[n] = L*n + c[n]
b[H*u+r] = L*u + r + 1 + [r+1 >= c[u]]    (0 <= r < H)
```

For the original $p=h$, $q=kh$, $h,k\ge2$, the corrected modulus for the first sequence is $(k+1)(h(k+1)+1)$, and the second recurrence uses $m=h(k+1)^2$. Both printed values fail explicit cases.

## Prior work

The case $h=k=2$ was proved in the source, Theorem 3. Recent related results concern [Conjectures 14–16](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S1/Recurrence/KimberlingMosesConjectures14To16.html), [Conjecture 20](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S1/Recurrence/KimberlingMosesConjectureTwenty.html) and [Ashburn (2026)](https://arxiv.org/abs/2611.36931), on different equations or offsets. A literature screen located no earlier treatment of the corrected general parameters or the two-multiplier theorem; priority is not guaranteed.

## Verification and files

[Paper](paper.pdf) · [Lean](lean/) · [Verification](verification.md)
