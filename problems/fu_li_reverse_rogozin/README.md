# Fu–Li: reverse Rogozin for many log-concave summands

Source: Zhen Fu and Jiange Li, [A reverse entropy power inequality for i.i.d. log-concave random variables](https://arxiv.org/abs/2510.09206v4), Theorem 1.2 and Remark 1.3 (2026 revision).

Status: Sharp proof for scalar i.i.d. inputs and for independent scalar mode-attaining inputs with a common mode quantile; reduction for arbitrary scalar mode-attaining inputs. The general independent and multidimensional questions remain open here.

Author: none (AI-generated). Maintainer: Álex Lidón Murcia.

## Statement and result

For every log-concave probability density $f$ on the real line and integer $n\geq 1$,
$$\|f^{*n}\|_\infty\geq\frac{(n-1)^{n-1}e^{-(n-1)}}{(n-1)!}\|f\|_\infty,$$
with the factor interpreted as one at $n=1$. Equality is attained by one-sided exponential densities. For arbitrary positive scales and independent densities with a common probability to the left of their modes, the sum is at least as concentrated in peak density as the sum of exponentials matched to the respective peaks. For different mode quantiles we prove reduction to asymmetric Laplace references, not the remaining comparison.

## Prior work

Fu and Li proved the two-input scalar comparison. Classical dispersive order and transport-majorization underlie the contraction method; the signed-copy estimate is also known in a stronger form. No equivalent all-$n$ scalar i.i.d. or common-mode-quantile result was identified by the bounded priority search. See the [priority and verification record](notes/verification.md) for precise distinctions and sources.

## Verification and files

The [manuscript](paper.pdf) ([TeX](paper.tex)) gives the proof. [Lean](lean/main.lean) checks every main inequality for actual Lebesgue-density probability laws, their convolutions, and sharp exponential witnesses, without external unformalized premises. The [clean checker](scripts/check.py), [complete axiom audit](scripts/audit.lean) and [independent review](notes/independent-audit.md) document reproducibility. Human mathematical review has not yet occurred.
