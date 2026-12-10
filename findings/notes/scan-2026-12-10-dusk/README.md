# Dusk scan, 10 Dec 2026 (~19:00 UTC)

- Top 220 by utility: no new frontier leaves since the late scan.
- Ranks 221-400, new leaves since the morning: Erdős 19 (EFL) steps, each with an open reduction PR
  by another account (#248095, #248118, #248145, #248174, #248194); Steiner t = 4 R1.H1.R1.H1 (trivial,
  N₀ = 100001) already has PR #248475; Grimm, Andrica, Oppermann and Fujita leaves are open cores
  (prime gaps of size (log p)^2.5 or 2√p, Baker-type bounds, Oppermann itself).
- Ranks 401-700: 251 step leaves (`leaves-ranks-401-700.txt`). Agrawal R3.H1 (prime-power case) is
  worked by others down to a Wieferich-type obstruction; Sierpiński steps need primality certificates
  for numbers of up to ~2500 digits (H3.R1.H3 has PR #244905); the rest are open cores.
- Kaplansky R1.H2.R1.H2.R1.H2 (char p) concludes b = 0: the conjecture itself, not the Frobenius
  trace identity (that one is a hypothesis).

## Grimm.grimm_conjecture_weak.R1.H1.R1.H2.R1.H1 (analysis only, not taken)

Window of k numbers containing L = lcm(1..k-1); claim: at most π(k) are k-smooth.
Elementary bound proved on paper: at most π(k) + 1. For m ≠ 0, L+m = |m|·(L/|m| ± 1); a smooth
L+m gets a prime q ≤ k with q^(e_q+1) | L+m (e_q = v_q(L)), and two numbers sharing q would differ by
a multiple of q^(e_q+1) ≥ k. L itself uses no prime, hence the +1. Closing the last 1 needs an
exponential Diophantine fact (e.g. L/P ± 1 ≠ P^a·k^b for the largest prime P < k). `inj.py` checks
the injection for k = 21..40: only L is smooth in every window. Wiki failure report
3aa2d09303b1c9b6dd9791eb (`report.json`).
