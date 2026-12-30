# Erdős Problem #19 — Long-Line Edge-Colouring Extensions

Main consequence: Varadarajan's long-line conjecture holds for every linear space in which each point of the long line lies on at most one other line of size $\ge 3$; this includes $15$ points with a $7$-point line, the first open size. Partial all-$n$ results on Erdős Problem #19 (the Erdős–Faber–Lovász conjecture), proved by hand using only Hall's marriage theorem (with self-contained proofs of the Mendelsohn–Dulmage matching lemma and König's edge-colouring theorem):

- **Theorem 1:** Fixed-colouring extension of any proper $(m + t)$-edge-colouring of $\mathcal{H}_{\mathrm{bf}}$ (free lines in an $m$-palette $E$, remaining $t$ colours on big anchored lines) to $S$ for all $t \ge 0$ and $k \ge m + t$.
- **Theorem 2 & Corollaries:** Sharp threshold $k \ge \max(2, m - 1)$ whenever $\chi'(\mathcal{H}_{\mathrm{bf}}) \le m$, settling Varadarajan's Long-Line Conjecture 1.2 for every linear space with $g_a \le 1$ (removing condition (ii) and lowering $k \ge m$ to $k \ge m - 1$ in Varadarajan's Theorem 3.7, and yielding unconditional all-$n$ and $n = 15$ consequences).
- **Theorem 3:** Exact threshold $|L_0| + b_{\mathrm{col}} \le m - 1$ for unchanged extension at $k = m - 1$, with an explicit infinite obstruction family for every even $m \ge 6$.

## Files and Reproduction

- `PROOF.md`: complete self-contained proofs, prior-art references, and limitations.
- `body.md`: concise summary (< 6000 characters).
- `verify_constructive.py` and `verify_independent.py`: two separately written verification scripts with positive and negative controls (stdlib only; optional PySAT/OR-Tools cross-checks).
- `run_all.sh`: reproduces all checks and writes `certificates/witnesses.json` and `logs/` (runtime < 1s).
- `NOTES.md`: prior-art search log, dead ends, and checks.

## Use of AI

This work (proofs, exposition, and verification scripts) was developed and written by Google Gemini in Antigravity at Daniel Seijo's request, and checked with two independent Python verification scripts. It has not been reviewed by a human mathematician.
