# Link bounds H2 and H3 of the n = 10 Turán reduction (10 Dec 2026, night run)

Steps `opg-turans-problem-for-hypergraphs.R1.H1.R1.H2.R1.H1.R1.H2` and `.H3`: if a tetrahedron-free
family on `Fin 10` has exactly the triples of `G0` (Turán 3+3+3) or of `G1` on `0..8`, the vertex 9
lies in at most 21 triples. Both are proved in Lean and pass `tools/oma.sh check` (kernel accepted,
axioms propext, Classical.choice, Quot.sound; about 40 s each). They were added to batch PR #247237,
next to the reduction they belong to (a proof filed before its reduction is merged is rejected, but a
proof may travel in the same batch as its reduction).

Method: the link is a set of pairs of `0..8` (36 Boolean variables) with one clause per triple of the
family (not all three of its pairs). `Core.lean` defines a certificate (`bad` leaf = violated clause,
`bnd` leaf = count bound with a packing of clauses disjoint on their free pairs, `br` = branch on a
pair), a Boolean checker over `Nat` bitmasks, and proves it sound. `Bridge.lean` turns the Finset
statement into the Boolean one. The kernel runs the checker with `decide +kernel` (no native code).
`gen.py G0|G1` writes the certificates (2555 and 1265 nodes); `mk.py` assembles the proof files.

What did not work here:
- Plain deletion averaging: the 8-vertex restrictions of the link reach 18, so averaging gives 23 (`f.py`).
- The same branch and bound for ex(10, K5^(3)) <= 100 passes a million nodes without closing (`k5.py`).
- The classification step H1 (54-triple families on 9 vertices are G0 or G1) is still open; it needs
  isomorphism witnesses and a search far larger than these link bounds.
