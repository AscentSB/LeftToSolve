DEAD END: Green 86, no proof and no counterexample.
1. Numerics (theta sampled as j/Q with exact integer arithmetic, up to ~4e6/n samples): min over theta of the max load of a half-open 1/n arc, n = 100 / 400 / 1600:
   [1,n] 2/2/2; random n-subset of [1,n^2] 3/4/5; 2-dim GAP x+y(m+1) 2/2/2; x+y(2m-1) 2/2/2; 3-dim GAP 2/2/2; squares 3/3/4; first n primes 2/3/3; products xy (smallest n) 2/2/2; multiples kd (d in [m,2m), k<=m) 2/3/3; x^2+n^2 y 2/3/3.
   Local search (1500 single-element swaps) over A in [0,120), n = 8,12,16,20, maximizing min-over-theta load (2e5-point theta grid): never above 2.
   Nothing points to polynomial growth; the data fit a log-type bound, so a disproof looks hopeless.
2. Moment method over theta = j/P (P prime ~ n^2 with A injective mod P, window L = P/n): bad j for load K are dilations whose AP of difference j^{-1} and length L holds K points.
   Pairs: incidences <= 2nP, so #bad <= 4nP/K^2: c > 1/2 (this is R1.H1).
   Triples: main term nP, but triples with ratio (c-a)/(b-a) = u/v mod P, |u|,|v| small, contribute L/max(|u|,|v|) each; the crude bound min(n,h^2) on the count at height h gives E <= n^{2.5} L = n^{1.5} P, again only c > 1/2. KRS00 reach 1/3 with a finer count; going below needs a structure theorem for degenerate k-tuples (lattice degeneracies of rank >= 2), which I could not supply.
   Plain union bound over K-subsets fails: for A = [1,n], P(load >= K) ~ c/K^2 for random theta (major arcs a/q, q <= n/K), so the bad set is not small enough for union bounds beyond k = 3.
Scripts: load.py / fam.py / adv.py (numpy) in the attempt's scratch, available on request.
