# Erdős #835

**Source:** [Erdős Problems #835](https://www.erdosproblems.com/835).  
**Status:** Partial results. The first open case identified in the research record is $k=16$.  
**Author:** Álex Lidón Murcia (the two papers linked below)

## Statement and result

Can the $k$-subsets of a $2k$-element set be coloured with $k+1$ colours, for some $k>2$, so that every $(k+1)$-subset sees all the colours? The results here give symmetry restrictions, repair and distance bounds, and a two-point reduction. They do not settle a new value of $k$.

## Prior work

[Jørgensen](https://arxiv.org/abs/2502.15019) already ruled out $k=10,12$ via bounds on Johnson-graph independence numbers, and the argument used in our paper was posted in the [problem's forum](https://www.erdosproblems.com/forum/thread/835) on 21 May 2026. [Bonfioli (18 July 2026)](https://doi.org/10.5281/zenodo.21431725) published it in full, with a Lean proof, together with a one-point version of the reduction to a smaller graph. Our first paper is a separate account of the same argument. Yi Yu ([30 November](https://doi.org/10.5281/zenodo.24698683) and [1 December 2026](https://doi.org/10.5281/zenodo.24702044)) proved restrictions on symmetries of order two and four. [Prior and independent work](notes/prior_work.md) explains the distinction.

## Verification and files

| Start here | What you will find |
| :--- | :--- |
| [The cases k = 10 and 12](paper.pdf) · [Repair and distance](repair.pdf) | The two papers. |
| [Results by topic](notes/results.md) | The four main results and their exact scope. The exponential gap and the symmetry bound are still under study. |
| [Verification record](PROBLEM.md) · [Lean and checks](notes/verification.md) | Which statements are checked in Lean, and how to reproduce computations. |
| [Research notes](notes/) | Cyclic and symmetry reductions, earlier arguments, and exploratory work. |
