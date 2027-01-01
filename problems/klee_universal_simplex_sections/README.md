# Klee's universal polytope sections

**Source:** [Klee (1960), Problem K22, p. 56](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60).\
**Status:** Partial; exact minimum for all simplices, improved general upper bound.

## Statement and result

Klee asks for the least dimension $S^f(n,r)$ of a fixed bounded polytope in which every $n$-polytope with $r+1$ facets appears, up to similarity, as a proper section (one meeting the relative interior). The analogous $S^v(n,r)$ uses $r+1$ vertices.

For every $n\ge2$, the simplex case is determined exactly:

$$S^f(n,n)=S^v(n,n)=2n.$$

A unit cube in dimension $2n$ is universal. Scale the facet-normal matrix until its largest singular value is one, then complete its columns to an orthonormal frame using at most $n-1$ additional rows. Shrinking the section and centring the added coordinates keeps the other cube constraints inactive. This also proves $S^f(n,r)\le n+r$ for $r\ge n\ge2$. Conversely, increasingly flat simplices force $n+1$ independent directions from the containing facets and $n-1$ further perpendicular directions. In particular $S^f(2,2)=4$ and $S^v(3,3)=6$, both listed as unknown in K22. The other unknown exact values in K22 are not determined here.

## Prior work

[Naumann (1956)](https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0065/LOG_0014.pdf) already completed facet normals to an orthogonal matrix, and obtained a universal cube of dimension exponential in $n$. [Klee (1960)](https://doi.org/10.1007/BF02546358) gave bounds and asked for the exact value even for triangles. [Shephard (1964)](https://doi.org/10.4153/CMB-1964-052-5) proved the three-dimensional obstruction for triangles; the general lower argument extends his flattening idea. No earlier equivalent answer was found in the priority searches of 1 January 2027.

## Verification and files

[Lean](lean/main.lean) proves the geometric simplex statement, both bounds and the proper cube section, with no external mathematical premises.
