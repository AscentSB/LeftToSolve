# Kernel-checked classification of tetrahedron-free 3-graphs (10 Dec 2026, day run)

`Frame.lean`, `Part2.lean`, `Final.lean` (Fin 10) prove step H1 of
`opg-turans-problem-for-hypergraphs.R1.H1.R1.H2.R1.H1.R1`: a tetrahedron-free family of at least 54
triples on 9 vertices is G0 or G1 after relabelling. `gen.py` writes the certificates and
relabellings, `emit.py` the Lean data; the submitted file is `findings/submitted/...R1.H1.lean`.

`n11/` (Fin 11) proves `opg-turans-problem-for-hypergraphs.R1.H1.R1.H2.R1.H2` directly. The induction
runs to n = 10 (28 classes on 9 vertices with 53 or 54 triples, 20 classes on 10 vertices), then
bounds the link of an eleventh vertex by 27 over each class. `gen11c.py` and `emit11c.py` write
the data. Certificates are token streams (7 bits per token, 40 tokens per hex numeral): `v + 1`
branches on pair `v`; `64 + k` is a leaf followed by k clause numbers (a packing). The kernel
accepts a leaf if some clause is violated, the packing bound is below the target, or the link is a
listed solution. The file must stay under the lint's 512 KiB cap; the accepted one is 508 KB and
checks in about 8 minutes.

Method per step n -> n + 1: move a minimum-degree vertex to n; by induction the rest is a listed
class; enumerate links (pairs of 0..n-1 none of whose triangles is a triple of the class) with at
least ex(n+1) - |class| pairs by branch and bound; map each solution onto a class at n + 1 by an
explicit permutation, checked over all triples through bitmasks (`Rel`).
