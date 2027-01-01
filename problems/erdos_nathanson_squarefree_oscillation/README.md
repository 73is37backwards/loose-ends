# Erdős–Nathanson: simultaneous oscillation of higher-order bases and nonbases

**Source:** [Nathanson (1977), p. 219](https://doi.org/10.1007/BFb0063066); [Erdős–Nathanson (1979), §5, p. 207](https://doi.org/10.1016/0022-314X(79)90039-8); [Nathanson (2015), p. 142](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2015-157.pdf#page=3).\
**Status:** Proved for every $h\ge3$, using published probabilistic estimates: simultaneous oscillation and both squarefree existence questions.

## Statement and result

An asymptotic basis of order $h$ represents every sufficiently large integer by exactly $h$ terms, allowing repetitions. The simultaneous oscillation question asks for a partition into a minimal basis and a maximal nonbasis that reverses these roles whenever one element of the current basis is moved to the nonbasis.

More generally, every $E\subseteq\mathbb{N}_0$ of lower asymptotic density greater than $1/2$ admits a partition into $A_0$ and $A_1$ such that, for $s\in\{0,1\}$ and all finite $F\subseteq A_s$, $G\subseteq\mathbb{N}_0\setminus A_s$, the set $(A_s\setminus F)\cup G$ is a basis of order $h$ exactly when $|F|<|G|+s$. This applies to positive squarefree integers, even with additions outside $E$. The universal density threshold is sharp (the even nonnegative integers except 2 obstruct absolute maximality); the order-two absolute squarefree obstruction is classical.

## Prior work

[Erdős–Nathanson (1976)](https://doi.org/10.1007/BF02568149) established simultaneous oscillation for order two. [Deshouillers–Grekos (1979)](https://doi.org/10.24033/bsmf.1900) and [Turjányi (1982)](https://doi.org/10.5486/PMD.1982.29.3-4.07) constructed higher-order maximal nonbases without host restrictions. [Chen (2026)](https://arxiv.org/abs/2609.07361) obtained a static higher-order minimal/maximal partition; [Davis (2026)](https://itsdavis.com/solved-conjectures/results/erdos-nathanson-squarefree-partitions/) solved the order-two relative squarefree partition. The present construction maintains both absolute exchange laws simultaneously in a dense host.

## Verification and files

[Lean](lean/main.lean) checks density, restriction to dense hosts, packet construction and all finite exchanges, including the alternating reversal. Explicit published premises: Janson’s lower-tail inequality ([Janson–Warnke, (1)–(2)](https://arxiv.org/abs/1406.1248)), [Erdős–Tetali (1990)](https://doi.org/10.1002/rsa.3240010302) (Theorem 2 and Lemma 11), and [Erdős–Nathanson–Tetali (1995)](https://doi.org/10.4064/aa-69-3-243-258) (Lemmas 2 and 5(ii)).
