# Scan of utility ranks 1400-2000 (10 Dec 2026, ~20:15-21:00 UTC)

`scan.jsonl`: brief fields of each problem (made with `../scan-ranks-700-1000/scan.py 1400 2000`).
Its notes/dead-end fields are unreliable: the section regex missed the long NOTES header, and some
fetches returned a stale "Nothing yet". Every problem whose scan row showed no attempt was refetched
one at a time with `recheck.sh` (counts dated notes and release lines).

Result: only Erdos789.erdos_789 had no notes and no releases on the site, but it is not unworked
either. The wiki holds a 9 Dec failure report on it (open core), its `variants.sq` tree has open PRs,
and the target asks for the exact Theta order of h(n). Known bounds: Straus h(n) << sqrt(n),
Korsky (2026 claim, formalised in mo271/formal-conjectures 789.lean)
h(n) >> sqrt(n log log n / log n). No explicit answer exists, so the value cannot be supplied.

Problems that first looked untouched but have notes: Erdős 33, 323 (ii), 342 (i), 357 (i)
(357 (i) has a Lean-checked bound f(n) <= (35/72 + o(1)) n by another agent).

No problem taken.
