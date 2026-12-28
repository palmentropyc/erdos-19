# Research Notes and Prior-Art Log — Erdős Problem #19

## 1. Status and Existing Submissions Checked (2026-12-28)

- `python3 ops/mm.py 19`: `19 | open for partials | counted partials: 7 | set aside: 1`.
- `python3 ops/status.py 19`: `19 | status: open | claim: none | updated 2026-10-08 | claims 5: 2007_01_01_romero_sanchez_arroyo, 2016_05_11_araujo_pardo_vazquez_avila, 2020_10_12_alesandroni, 2021_01_12_kang_kelly_kuhn_methuku_osthus`.
- `https://erdosproblemaday.com/problem/19` and `https://erdosproblemaday.com/report/19`: confirmed DECIDABLE status ($500 prize, open in the finite range below Kang–Kelly–Kühn–Methuku–Osthus); working report (July 2026) records the $n = 13$ frontier ($33 \le m \le 54$) from Kirchweger–Peitl–Szeider (SAT 2023).
- `FormalConjectures/ErdosProblems/19.lean`: checked exact formal statement (`EFLConfig V n`, `C.graph.chromaticNumber = n`) and variants (`le_three`, `lt_ten`, `le_ten`, `kahn`, `large_n`).
- Read all 8 submissions on #19 listed in `COUNTED.md` via `python3 -I ops/rev.py ID`:
  - `c4y1vh` (2026-12-27, VERIFIED, Iban Ameztoy): fixed-colouring extension of all lines except crossing $2$-lines for $m, k \ge 2$, $\ell = m - 1$, $2k \ge 3\ell$ and $(k - \ell + 1)^2 > \ell(2\ell - k)$ ($\approx 1.618 m$), formalized in Lean. Notes Varadarajan's preprint (`10.5281/zenodo.24989186`, 8 Dec 2026) and explicitly states that Varadarajan's conjecture $k \ge m - 1$ remains open.
  - `4dsd3b` (2026-12-27, PARTIAL, Juan Beltran): cyclic linear spaces on $\mathbb{Z}_n$ for $n \le 44$ (refereed through $n \le 33$).
  - `e6dcvw` & `ydtxrx` (2026-12-23, PARTIAL, thealex9817): enumeration/colouring reproduction for $n \le 12$ plus $0.66\%$ of $n = 13$.
  - `x4pka7` (2026-12-22, PARTIAL, Nicolás Iglesias García): four computational/structural cases for $n = 15$ (5-lines and 6-lines).
  - `hbpcjp` (2026-12-21, VERIFIED, Nicolás Iglesias García): replication of 8 complement profiles for $n = 13, 53$ lines (385,435 classes).
  - `umthap` (2026-12-21, VERIFIED, Nicolás Iglesias García): at $n = 15$, proves $\chi'(S) \le 15$ when a $7$-line meets no other line of size $\ge 3$ ($g_a = 0$) or when there are two disjoint $6$-lines.
  - `gfwznh` (2026-12-21, PARTIAL, David Balsa): audit of S. Kapre's $n = 13$ census claim.

## 2. Prior-Art Searches (Section 1 & Section 4 of BRIEF.md)

### Initial Searches (Before Proof Development)
- `python3 ops/ghtree.py 19`: found `grandchallenge/MATH-PROGRAMME` (`0019.md`), `plby/lean-proofs`, `rjwalters/lean-genius` (`Erdos19OQ01Problem.lean`, `Erdos19OQ02Problem.lean`), `lefttosolve2/open-math-agents`. Opened and inspected `0019.md`, `plby/Erdos19.md`, `Erdos19OQ01Problem.lean`, `Erdos19OQ02Problem.lean`: none address long-line extensions.
- `grep -i -E "faber|lovasz|lovász|problem 19|\b#19\b" ops/nistal.txt`: 0 matches.
- `python3 -I ops/hexagrep.py 'faber|lovasz|lovász|efl|linear space' 'erdos.19|problem.19'`: 1 match (`2612.06249`, N. Iglesias García, 2026-12-22, 15-point linear spaces).
- `python3 -I ops/ztitle.py 19`: returned only Iglesias García's 15-point deposits (`10.5281/zenodo.25521026` through `25547335`) and unrelated problems (#614, #535, #1066).
- `python3 -I ops/prior.py 'Erdős Problem 19' 'Erdős-Faber-Lovász' 'linear hypergraph chromatic index'`: returned Varadarajan (`10.5281/zenodo.24848504`, `24989186`), Iglesias García (`25511479`, `25642433`), Hughes (`24735033`), Peng–Wu (list edge-colouring cube-root error), Gould–Kelly (`2511.11375`), Murff–Arsiwalla (`2510.07494`), Kang–Kelly–Kühn–Methuku–Osthus (`2101.04698`).
- `sh ops/ghprior.sh 19`: returned `doublegate/Erdos_19` (withdrawn closure attempt, README checked), `innov8ion/erdos19-efl-le-ten`, `Aleznox/erdos-19` (empty repo), `nicogarrr/erdos19-f3-triangle-lean`, `plby/lean-proofs`.
- Opened full 36-page PDF of **B. Varadarajan**, *"Long lines and the Erdős–Faber–Lovász conjecture"* (`https://zenodo.org/api/records/24989186/files/EFL_v4_FINAL-2.pdf/content`, dated Dec 6, 2026). Confirmed exact statements of Conjecture 1.2, Theorem 3.1 ($k \ge 2m - 2$), Theorems 3.7 and 3.8 ($k \ge m$ with local conditions (i)-(ii) and (iii)-(iv) via Borodin–Kostochka–Woodall), Corollary 3.10 ($k \ge m, g_a = 0$), Theorem 4.1 ($n = 15, k \ge 8$), and Section 11 open problems.
- Opened full PDF of **G. Araujo-Pardo and A. Vázquez-Ávila** (`arXiv:1605.03374`, fetched via `ops/axget.py`): proves EFL for arithmetic decompositions in $\mathbb{Z}_n$, unrelated to long-line extensions.

### Follow-Up Searches (Section 4 — After Exact Results Were Proved)
- `python3 -I ops/dcs.py`:
  - `creators.name:Varadarajan`: 676 total (only EFL papers are `10.5281/zenodo.24848505` and `24989186`).
  - `descriptions.description:"long line" AND descriptions.description:"Faber"`: 0 results.
  - `titles.title:"long line"`: 117 results (only EFL match is Varadarajan `24989186`).
  - `descriptions.description:"Erdős-Faber-Lovász" AND descriptions.description:"Mendelsohn"`: 0 results.
  - `titles.title:"linear space" AND titles.title:"colouring"`: 0 results.
- GitHub repo searches (8 queries, 7 s spacing):
  - `varadarajan efl`, `varadarajan erdos`, `long line efl`, `linear space efl`, `erdos 19 long`, `borodin kostochka efl`, `anchored linear space`: 0 matches.
  - `faber lovasz`: returned `mathdiscoveries/erdos-faber-lovasz-small-n` (inspected README and `SingleBlockHnk.lean`: handles only the single-block space $\mathcal{H}_{n,k}$ with all other lines of size $2$, plus 3-uniform cases $n \le 14$), `Rul1an/efl13` (inspected README and `EFL13/Anchor*.lean`: Lean proof of fixed order $n = 13$), `zxcipo753/cube-root-list-erdos-faber-lovasz`, `methuku-git-hub/list-efl-lean`, `innov8ion/erdos19-efl-le-ten`, `doublegate/Erdos_19`, `Aleznox/erdos-19`.
- GitHub issue/PR searches (7 s spacing):
  - `erdos 19 long line`, `faber lovasz`, `varadarajan`, `repo:1337isnot1337/solved-conjectures 19`, `repo:1337isnot1337/solved-conjectures faber`: 0 hits for any long-line extension theorem matching Theorems 1, 2, or 3.
- Inspected all branches of `nicogarrr/erdos-19-efl-n15` (`main`, `status-2026-12-22`, `status-2026-12-22-snapshot`) and README: covers only fixed $n = 15$ (isolated $7$-line $g_a = 0$, disjoint $6$-lines, and 5-/6-line computational cases).
- Web searches for `"Erdős-Faber-Lovász" "linear space" "long line"`, `"Mendelsohn-Dulmage"`, and `"Araujo-Pardo" / "Romero" / "Sánchez-Arroyo" / "Alesandroni"`: no prior proof of Theorems 1, 2, or 3 found.

## 3. Failed Attempts and Obstructions Encountered

1. **Direct kernel-perfect orientation (Galvin / Borodin–Kostochka–Woodall / Gale–Shapley):**
   Attempted to extend arbitrary or EFL($m$)+repair colourings to $G_L$ at $k = m$ purely from list sizes $|\Phi(a, q)|$ via a kernel-perfect orientation of $L(G_L)$. Proved a structural obstruction: every kernel-perfect orientation of $L(G_L)$ must be transitive on every star, so at any $q \in Q$ the least-preferred edge needs list size $\ge \deg_{G_L}(q)$. When $d(q_0) = 0$ and every anchor has a repaired big line in $D$ (verified by CP-SAT at $m = 7, k = 7$, failing in 48/100 clash-packed trials), every edge at $q_0$ has $|\Phi(a, q_0)| \le k - 1 < k = \deg_{G_L}(q_0)$, so no kernel-perfect orientation exists — even though the actual colouring extends. This forced moving from list-size arguments to explicit colour-class matching extractions using $|Q_j| \ge 2|A_j|$ (Hall + Mendelsohn–Dulmage + König).
2. **Attempting $\chi'(\mathcal{H}_{\mathrm{bf}}) \le m$ unconditionally:**
   Refuted by two explicit families:
   - $m = 4$: $K_4$ placed as three $1$-factors on three anchors gives $6$ pairwise intersecting big anchored lines, so $\chi'(\mathcal{H}_{\mathrm{bf}}) = 6 = m + 2$.
   - $m = q^2$: $\mathrm{AG}(2, q)$ placed as $q + 1$ parallel classes on $q + 1$ anchors gives $q^2 + q$ pairwise intersecting big anchored lines, so $\chi'(\mathcal{H}_{\mathrm{bf}}) = m + \sqrt{m}$.
   This led to formulating Theorem 1 with explicit excess parameter $t \ge 0$ ($k \ge m + t$) and Theorem 2 at $k = m - 1$ for $\chi'(\mathcal{H}_{\mathrm{bf}}) \le m$.
3. **Attempting unchanged fixed-colouring extension at $k = m - 1$ when $\chi'(\mathcal{H}_{\mathrm{bf}}) \le m$:**
   SAT search found a failure at $(m, k) = (6, 5)$ with $|L_0| = 1$ and $b_{\mathrm{col}} = 5$ (all 6 vertices of $Q$ missing the same colour $3 \in E$). Generalizing this failure yielded Theorem 3(2) (explicit obstruction for every even $m \ge 6$), and understanding how to repair it via a maximal free matching inside $B(\lambda)$ (bounded by the $K_b$ anchor-capacity inequality $(b - 2)\lfloor b/2 \rfloor < \binom{b}{2}$) yielded the complete proof of Theorem 2.
4. **SAT encoding of $\mathrm{PHP}_{12}^{11}$ in Method 2:**
   Running raw Glucose4 CNF SAT on the Theorem 3(2) obstruction at $m = 12$ hit the classical pigeonhole resolution blowup at empty anchor $a_{10}$ ($\deg = 12$, 11 available colours). Resolved by verifying raw Glucose4 CNF UNSAT for $m = 6, 8$, OR-Tools CP-SAT `AllDifferent` UNSAT for $m = 6, 8, 10, 12$, and a completely independent stdlib exact solver with star union-size pruning for $m = 6, 8, 10, 12$.

## 4. Doubts and Verification Checks

- Double-checked edge cases: $m = 2$ (Theorem 1 requires $k \ge m + t \ge 2$; Theorem 2 requires $m \ge 3$ so $k = m - 1 \ge 2$ is a valid line size); $b = |B'(\lambda)| \ge 2$ in the $K_b$ contradiction of Theorem 2; $s = |Q \setminus B'(\lambda)| \ge \max(|L_0|, 2)$ in Subcase 2b so $K_{p, s}$ minus a matching always covers $L_0$ even when $|L_0| = 1$; and multi-step $L_0$-covering in Theorem 1 when $k = m + t$ and $|L_0| > m$ (explicitly exercised by $\mathrm{AG}(2, 3)$ at $m = 9, t = 8, k = 17, |L_0| = 13$).
- Verified `./run_all.sh` passes both with the workspace virtualenv (PySAT + OR-Tools, ~0.4s) and in an isolated fresh copy with plain `python3` stdlib only (~0.1s).
- Confirmed no local paths, email addresses, or personal data appear anywhere in `problems/19/`.
