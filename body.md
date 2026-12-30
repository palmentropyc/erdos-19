**Main consequence.** Varadarajan's long-line conjecture ($k \ge m - 1$) holds if each point of the long line is on at most one other line of size $\ge 3$; this includes $15$ points with a $7$-line, the first open size.

### Statement

Erdős Problem #19 (the Erdős–Faber–Lovász conjecture) asks whether any edge-disjoint union $G$ of $n$ copies of $K_n$ has $\chi(G) = n$. Equivalently (Lemma 0), $\mathrm{EFL}(n)$ holds iff every finite linear space $S = (V, \mathcal{L})$ on $n$ points has chromatic index $\chi'(S) \le n$.

Let $S$ be a linear space on $n = k + m$ points ($m, k \ge 2$) with a line $L$ of size $k$, and $Q = V \setminus L$. Lines other than $L$ split into free lines $\mathcal{F}$ (in $Q$), big anchored lines $\mathcal{B}$ (meeting $L$ once and $Q$ in $\ge 2$ points), and crossing $2$-lines between $L$ and $Q$. Write $\mathcal{H}_{\mathrm{bf}} = (V, \mathcal{F} \cup \mathcal{B})$, $S_Q$ for the trace space on $Q$, $g_a, d(q)$ for $\mathcal{B}$-degrees of $a \in L, q \in Q$, and $L_0 = \{a \in L : g_a = 0\}$.

### Known

Kang, Kelly, Kühn, Methuku, and Osthus (2023) proved $\mathrm{EFL}(n)$ for sufficiently large $n$ (no explicit cutoff); Hindman (1981) proved $n \le 10$; Romero–Alonso-Pecina (2014) and Kirchweger–Peitl–Szeider (SAT 2023) verified $n \le 12$.

B. Varadarajan (`10.5281/zenodo.24989186`, Dec 2026) conjectured (Conjecture 1.2) that assuming $\mathrm{EFL}(m)$, $k \ge m - 1$ implies $\chi'(S) \le k + m$. They proved $k \ge 2m - 2$ (Theorem 3.1); $k \ge m$ under $g_a \le 1$ and $d(q) \ge 1$ on crossing $2$-lines at $g_a = 1$ (Theorem 3.7, via Borodin–Kostochka–Woodall); $k \ge m$ under $d(q) \ge g_a$ plus a degree-sum bound (Theorem 3.8); $k \ge m$ for $g_a = 0$ (Corollary 3.10); and computational cases ($n \le 14$; $n = 15, k \ge 8$). Submission `c4y1vh` (2026-12-27) improved Theorem 3.1 to $2k \ge 3(m-1)$ and $(k-m+2)^2 > (m-1)(2m-2-k)$ ($\approx 1.618m$); `umthap` (2026-12-21) handled $n = 15, k = 7$ with $g_a = 0$.

### Result

Proved by hand from Hall's marriage theorem alone (Mendelsohn–Dulmage and König are reproved):

1. **Theorem 1 (Excess fixed-colouring extension, $t \ge 0$, $k \ge m + t$).** If $k \ge m + t$ ($m \ge 2, t \ge 0$) and $c : \mathcal{F} \cup \mathcal{B} \to E \cup R$ properly edge-colours $\mathcal{H}_{\mathrm{bf}}$ with disjoint palettes $|E| = m$, $|R| = t$ and $c(\mathcal{F}) \subseteq E$, then $c$ extends *unchanged* on $\mathcal{F} \cup \mathcal{B}$ to a proper $(k+m)$-colouring of $S$. Assuming $\mathrm{EFL}(m)$, $\chi'(S) \le k + m$ whenever $k \ge m + \chi'(\mathcal{R})$ ($\mathcal{R}$ the anchor-clashing blocks of an $m$-colouring of $S_Q$, so $\chi'(\mathcal{R}) \le \sum_{a \in L} \max(0, g_a - 1)$), with no assumption on $d(q)$.
2. **Theorem 2 (Sharp threshold $k = m - 1$ when $\chi'(\mathcal{H}_{\mathrm{bf}}) \le m$).** For all $m \ge 3$ and $k = m - 1$, $\chi'(\mathcal{H}_{\mathrm{bf}}) \le m \implies \chi'(S) \le 2m - 1$. With Theorem 1 ($t = 0$), $\chi'(\mathcal{H}_{\mathrm{bf}}) \le m \implies \chi'(S) \le k + m$ for all $k \ge \max(2, m - 1)$.
3. **Corollaries.** (i) *Conjecture 1.2 for $g_a \le 1$:* assuming $\mathrm{EFL}(m)$, $k \ge \max(2, m - 1)$ and $g_a \le 1$ give $\chi'(S) \le k + m$, without condition (ii) of Varadarajan's Theorem 3.7 and with $k \ge m - 1$ for $k \ge m$; `umthap` is the case $n = 15, g_a = 0$. (ii) *Unconditional all-$n$ class:* for every $n \ge 4$, if $k \ge \lceil(n-1)/2\rceil$, $g_a \le 1$, free lines have size $2$, and big anchored lines have size $3$, then $\chi'(S) \le n$ unconditionally ($\chi'(K_m) \le m$). (iii) *Small-$m$ range:* Hindman's $\mathrm{EFL}(8)$ gives $\chi'(S) \le 15$ for all $15$-point spaces with a $7$-line and $g_a \le 1$; $\mathrm{EFL}(m)$ ($m \le 12$) covers $k \ge \max(n - 12, \lceil(n-1)/2\rceil)$ with $g_a \le 1$.
4. **Theorem 3 (Sharpness at $k = m - 1$).** Put $b_{\mathrm{col}} = |c(\mathcal{B})|$. An $m$-colouring $c$ of $\mathcal{H}_{\mathrm{bf}}$ extends unchanged if $L_0 = \emptyset$ or $|L_0| + b_{\mathrm{col}} \le m - 1$ (automatic for $g_a \le 1$). Conversely, for every even $m \ge 6$ an explicit $(2m-1)$-point space with a proper $(m-1)$-colouring of $\mathcal{H}_{\mathrm{bf}}$ has $|L_0| = 1$, $b_{\mathrm{col}} = m - 1$ ($|L_0| + b_{\mathrm{col}} = m$) and no unchanged $(2m-1)$-extension, showing some recolouring of $c$ is necessary.

### Method

We extract an $E$-matching $M_E$ (each edge takes a missing $E$-colour at its $Q$-endpoint) and $t$ matchings $M_1, \dots, M_t$ (for $R$) via Hall and Mendelsohn–Dulmage, reducing the remaining crossing graph to max degree $\le k - 1 - t$ and finishing by König. At $k = m - 1$ with $L_0 \ne \emptyset$, averaging picks $\lambda \in E$ with $|Q \setminus Q_\lambda^{\mathrm{big}}| \ge |L_0| + 1$; recolouring a maximal free matching in $B(\lambda) = \{q : V_q = E \setminus \{\lambda\}\}$ to $\lambda$ yields $|B'(\lambda)| \le m - |L_0|$ via a $K_b$ edge-capacity bound, and moving $\mathcal{B}_\lambda$ to one colour $d_0 \in D$ completes the reduction.

### How to check

Run `./run_all.sh` (< 1 s, pure Python 3 stdlib; optional PySAT Glucose4 and OR-Tools CP-SAT cross-checks). `verify_constructive.py` implements Theorems 1–3 from scratch without `assert`; `verify_independent.py` shares zero code, audits all witnesses and their clique-union duals (Lemma 0), certifies Theorem 3(2) fixed-extension impossibility ($m = 6, 8, 10, 12$), checks 120 fresh mixed-size spaces, and runs positive and negative controls.

### What is not ours

Duality (Lemma 0), $S_Q$, Conjecture 1.2 (Varadarajan 2026), $\mathrm{EFL}(m)$ for $m \le 10$ (Hindman 1981) and $m \le 12$ (Romero–Alonso-Pecina 2014; Kirchweger–Peitl–Szeider 2023), and Hall/König/Mendelsohn–Dulmage theorems. Written by Google Gemini in Antigravity at Daniel Seijo's request; not reviewed by a human mathematician.

### Status

Partial result on Erdős Problem #19. Problem #19 and the $\chi'(\mathcal{H}_{\mathrm{bf}}) > m$ case of Conjecture 1.2 remain open.
