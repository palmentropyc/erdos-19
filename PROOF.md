# Long-Line Edge-Colouring Extensions for the Erdős–Faber–Lovász Conjecture (Erdős Problem #19)

## 1. Statement of the Problem

**Erdős Problem #19** (the Erdős–Faber–Lovász conjecture, 1972; formalized in DeepMind's Formal Conjectures repository as `ErdosProblems/19.lean`) asks:

> If $G$ is a union of $n$ pairwise edge-disjoint copies of $K_n$ (equivalently, any two copies share at most one vertex), is $\chi(G) = n$?

By the standard incidence duality (recalled in Lemma 0 below), this holds for a fixed integer $n \ge 1$ — written $\mathrm{EFL}(n)$ — if and only if every finite linear space $S = (V, \mathcal{L})$ on $n$ points has chromatic index $\chi'(S) \le n$, where a *linear space* is a set of lines $\mathcal{L}$ of size at least $2$ on a finite point set $V$ such that every pair of distinct points lies on a unique line, and $\chi'(S)$ is the minimum number of colours needed to colour $\mathcal{L}$ so that intersecting lines receive different colours.

**The main consequence first.** Let $S$ be a linear space on $n = k + m$ points with a line $L$ of $k \ge \max(2, m - 1)$ points, and suppose that every point of $L$ lies on at most one other line of size at least $3$. If $\mathrm{EFL}(m)$ holds, then $\chi'(S) \le n$ (Corollary 1). This is Varadarajan's Long-Line Conjecture for such spaces. It includes all $15$-point spaces of this kind with a $7$-point line; $(m, k) = (8, 7)$ is the first case in which the conjecture was open. For spaces in which some point of $L$ lies on two or more other lines of size at least $3$, the conjecture stays open.

We prove new all-$n$ partial results toward Problem #19 (the conjecture in full remains open below the unspecified asymptotic threshold of Kang, Kelly, Kühn, Methuku, and Osthus): specifically, we resolve the long-line extension conjecture of Varadarajan (2026) down to the conjectured threshold $k \ge m - 1$ whenever the hypergraph of non-crossing lines has chromatic index at most $m$ (in particular, whenever every point on the long line lies on at most one other line of size at least $3$, removing both the extra local hypothesis and the $k \ge m$ barrier of Varadarajan's Theorem 3.7), prove a fixed-colouring excess extension theorem for arbitrary anchor clashes when $k \ge m + t$, and establish an infinite family of obstructions demonstrating exact sharpness of fixed-colouring extension at $k = m - 1$.

---

## 2. What Was Known

The primary sources opened for this work are:

- **Formal Conjectures** (`https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/19.lean`) and **Erdős Problem a Day** (`https://erdosproblemaday.com/problem/19`, `https://erdosproblemaday.com/report/19`), recording that Kang, Kelly, Kühn, Methuku, and Osthus (2023) proved $\mathrm{EFL}(n)$ for all sufficiently large $n$ without an explicit numerical cutoff, Hindman (1981) proved $\mathrm{EFL}(n)$ for $n \le 10$ (and more generally whenever the union of lines of size $\ge 3$ has $\le 10$ points), Kahn (1992) proved $\chi'(S) \le (1 + o(1))n$, and Romero and Alonso-Pecina (2014) together with Kirchweger, Peitl, and Szeider (SAT 2023) verified $\mathrm{EFL}(n)$ for $n \le 12$.
- **B. Varadarajan**, *"Long lines and the Erdős–Faber–Lovász conjecture"* (Zenodo `10.5281/zenodo.24989186`, December 2026), who introduced the **Long-Line Conjecture** (Conjecture 1.2):
  > Let $S$ be a linear space on $n = k + m$ points ($m \ge 2$) with a line $L$ of size $k$. If $\mathrm{EFL}(m)$ holds and $k \ge m - 1$, then $\chi'(S) \le n$.
  Varadarajan proved:
  1. **Theorem 3.1**: assuming $\mathrm{EFL}(m)$, $\chi'(S) \le n$ whenever $k \ge 2m - 2$.
  2. **Theorem 3.7**: assuming $\mathrm{EFL}(m)$ and $k \ge m \ge 2$, $\chi'(S) \le n$ under two local hypotheses: (i) every point $a \in L$ lies on at most one line of size $\ge 3$ other than $L$ ($g_a \le 1$), and (ii) whenever $g_a = 1$ and $\{a, q\}$ is a $2$-line ($q \in Q$), the point $q$ lies on at least one line of size $\ge 3$ meeting $L$ ($d(q) \ge 1$).
  3. **Theorem 3.8**: assuming $\mathrm{EFL}(m)$ and $k \ge m \ge 2$, $\chi'(S) \le n$ under (iii) $d(q) \ge g_a$ on every crossing $2$-line $\{a, q\}$ and (iv) $(g_a - 1) + \sum_{x \in B} (d(x) - 1) \le k - 2$ for every big anchored block $B$ at $a$.
  4. **Corollary 3.10**: assuming $\mathrm{EFL}(m)$ and $k \ge m \ge 2$, $\chi'(S) \le n$ if $g_a = 0$ for all $a \in L$.
  5. Computational settlements of $\mathrm{EFL}(13)$, $\mathrm{EFL}(14)$, and $n = 15$ with $k \ge 8$ (Theorem 4.1). In Section 11, Varadarajan explicitly highlighted the open conjecture $k \ge m - 1$ and its first open frontier $(m, k) = (8, 7)$ at $n = 15$.
  Both Theorems 3.7 and 3.8 rely on the bipartite list-edge-colouring theorem of Borodin, Kostochka, and Woodall (1997).
- **Submissions on Erdős Problem a Day #19** (`erdosproblemaday.com/submission/ID`):
  - `c4y1vh` (Iban Ameztoy, 2026-12-27, verified in Lean): improves Varadarajan's unconditional Theorem 3.1 from $k \ge 2m - 2$ to $2k \ge 3\ell$ and $(k - \ell + 1)^2 > \ell(2\ell - k)$ where $\ell = m - 1$ (asymptotically $k > \frac{1+\sqrt{5}}{2} m \approx 1.618 m$), via fixed-colouring extension of all non-crossing lines.
  - `umthap` (Nicolás Iglesias García, 2026-12-21, also at `https://github.com/nicogarrr/erdos-19-efl-n15`): at the single order $n = 15$, proves $\chi'(S) \le 15$ when $S$ has a $7$-point line meeting no other line of size $\ge 3$ ($g_a = 0$) or two disjoint $6$-point lines.
  - `4dsd3b`, `e6dcvw`, `ydtxrx`, `x4pka7`, `hbpcjp`, `gfwznh`: cyclic linear spaces for $n \le 44$, independent $n \le 12$ and $n = 13$ computations/audits, and fixed-$15$-point structural/computational cases for $5$- and $6$-lines.
- **Other opened sources**: G. Araujo-Pardo and A. Vázquez-Ávila (`https://arxiv.org/abs/1605.03374`, 2016) on arithmetic decompositions of $K_n$; R. Schuurkes (`https://github.com/Rul1an/efl13`) formalizing $n = 13$ in Lean; T. B. Hughes (`https://github.com/mathdiscoveries/erdos-faber-lovasz-small-n`) treating 3-uniform cases through $n = 14$ and the single-block space $\mathcal{H}_{n,k}$ (one $k$-line and all other lines of size $2$).

All other historical works mentioned above (Hall 1935, König 1916, Mendelsohn–Dulmage 1958, Hindman 1981, Kahn 1992, Borodin–Kostochka–Woodall 1997, Romero–Alonso-Pecina 2014, Kang–Kelly–Kühn–Methuku–Osthus 2023, Kirchweger–Peitl–Szeider 2023) are standard references cited via Varadarajan (2026), Formal Conjectures, and `erdosproblemaday.com/report/19`. Our proofs below use only Hall's marriage theorem (with self-contained proofs of Lemmas 0, 1, and 2) and do not depend on Borodin–Kostochka–Woodall or on any computation.

---

## 3. Setup and Preliminary Lemmas

Let $S = (V, \mathcal{L})$ be a finite linear space on $n = |V|$ points with a distinguished line $L \in \mathcal{L}$ of size $k = |L| \ge 2$, and let $Q = V \setminus L$ have size $m = |Q| = n - k \ge 2$. Every line $\ell \in \mathcal{L} \setminus \{L\}$ meets $L$ in at most one point (otherwise $\ell$ and $L$ would share two points and hence coincide). Thus $\mathcal{L} \setminus \{L\}$ partitions into three disjoint families:

- **Free lines** $\mathcal{F} = \{\ell \in \mathcal{L} : \ell \subseteq Q\}$ (each of size $\ge 2$).
- **Big anchored lines** $\mathcal{B} = \{\ell \in \mathcal{L} : |\ell \cap L| = 1 \text{ and } |\ell \cap Q| \ge 2\}$. For $\ell \in \mathcal{B}$, its unique point $a \in \ell \cap L$ is its *anchor* and $B = \ell \cap Q$ is its *trace*.
- **Crossing $2$-lines** $E(G_L) = \{\{a, q\} \in \mathcal{L} : a \in L, q \in Q\}$, viewed as the edge set of a simple bipartite graph $G_L = (L, Q; E(G_L))$.

Define two auxiliary objects:

- $\mathcal{H}_{\mathrm{bf}} = (V, \mathcal{F} \cup \mathcal{B})$, the linear subhypergraph of all free lines and big anchored lines of $S$.
- $S_Q = (Q, \mathcal{F} \cup \{\ell \cap Q : \ell \in \mathcal{B}\})$, the auxiliary linear space on $Q$. Every pair of distinct points in $Q$ lies on a unique line of $S$, which belongs either to $\mathcal{F}$ or to $\mathcal{B}$, so $S_Q$ is a linear space on $m$ points (Varadarajan 2026, Lemma 3.5(a)).

For each $a \in L$ and $q \in Q$, define:
$$g_a = |\{\ell \in \mathcal{B} : a \in \ell\}|, \qquad s_a = \sum_{\ell \in \mathcal{B},\, a \in \ell} |\ell \cap Q|, \qquad L_0 = \{a \in L : g_a = 0\},$$
$$d(q) = |\{\ell \in \mathcal{B} : q \in \ell\}|, \qquad f(q) = |\{\ell \in \mathcal{F} : q \in \ell\}|, \qquad Q_0 = \{q \in Q : d(q) = 0\}.$$

Since the traces of lines in $\mathcal{B}$ anchored at a fixed $a \in L$ are pairwise disjoint subsets of $Q$ of size at least $2$, we have
$$2 g_a \le s_a \le m, \qquad \deg_{G_L}(a) = m - s_a.$$
For a fixed $q \in Q$, the sets $(\ell \cap Q) \setminus \{q\}$ over lines $\ell \in \mathcal{F} \cup \mathcal{B}$ containing $q$ partition $Q \setminus \{q\}$ into nonempty parts, so
$$d(q) + f(q) = m - 1 - \sigma_q, \qquad \sigma_q := \sum_{\ell \in \mathcal{F} \cup \mathcal{B},\, q \in \ell} (|\ell \cap Q| - 2) \ge 0,$$
and each anchor $a \in L$ lies with $q$ either on a big anchored line or on a crossing $2$-line, so
$$\deg_{G_L}(q) = k - d(q).$$

### Lemma 0 (Duality with Erdős Problem #19; standard, e.g. Varadarajan Lemma 2.2)

For every $n \ge 1$, $\mathrm{EFL}(n)$ holds if and only if every linear space on $n$ points has chromatic index at most $n$.

*Proof.* Given $n$ pairwise edge-disjoint cliques $A_1, \dots, A_n$ of size $n$ covering $V$, map each shared vertex $v$ (belonging to at least two cliques) to the set $S_v = \{i \in [n] : v \in A_i\}$ of size $\ge 2$. Pairwise edge-disjointness means $|S_u \cap S_v| \le 1$ for $u \ne v$. Completing uncovered pairs of $[n]$ with $2$-lines gives a linear space on $n$ points. A proper $n$-line-colouring colours all shared vertices properly; each private vertex lies in a single $A_i$ and greedily takes one of the remaining colours in $A_i$, giving $\chi(\bigcup_i A_i) = n$. Conversely, given a linear space on $[n]$, each point $i$ lies on at most $n - 1$ lines; padding the lines through $i$ with private vertices to a clique $A_i$ of size $n$ yields $n$ pairwise edge-disjoint copies of $K_n$ whose $n$-vertex-colouring restricts to a proper $n$-line-colouring. $\square$

### Lemma 1 (Mendelsohn–Dulmage Simultaneous Matching Lemma; self-contained)

Let $G = (A, B; E)$ be a finite bipartite graph, and let $A_0 \subseteq A$ and $B_0 \subseteq B$. If $G$ admits a matching $M_1$ covering $B_0$ and a matching $M_2$ covering $A_0$, then $G$ admits a matching $M$ covering $A_0 \cup B_0$.

*Proof.* Consider the spanning subgraph $H = (A \cup B, M_1 \triangle M_2)$. Every vertex has degree at most $2$ in $H$, so each connected component of $H$ is an isolated vertex, an alternating even cycle, or an alternating path whose edges alternate between $M_1$ and $M_2$. Start with $M = M_1 \cap M_2$.

First, we show that no alternating path component $C$ of $H$ can contain both a vertex $x \in A_0 \setminus V(M_1)$ and a vertex $y \in B_0 \setminus V(M_2)$. Since $M_2$ covers $A_0$, any $x \in A_0 \setminus V(M_1)$ has degree $1$ in $H$ and its unique incident edge in $H$ belongs to $M_2$; similarly, any $y \in B_0 \setminus V(M_2)$ has degree $1$ in $H$ and its unique incident edge in $H$ belongs to $M_1$. Hence $x$ and $y$ would have to be the two endpoints of the path $C$. Because $G$ is bipartite with $x \in A$ and $y \in B$, any path between $x$ and $y$ has an odd number of edges $e_1, e_2, \dots, e_{2r+1}$. Since $e_1 \in M_2$ and edges alternate between $M_2$ and $M_1$, every odd-indexed edge — in particular $e_{2r+1}$ incident to $y$ — lies in $M_2$, contradicting $y \notin V(M_2)$.

Now process each nontrivial component $C$ of $H$:
- If $C$ is an alternating even cycle, add $E(C) \cap M_1$ to $M$; this covers every vertex of $C$.
- If $C$ is an alternating path containing an endpoint in $A_0 \setminus V(M_1)$, add $E(C) \cap M_2$ to $M$. By the claim above, $V(C)$ contains no vertex of $B_0 \setminus V(M_2)$, so $E(C) \cap M_2$ covers every vertex of $V(C) \cap (A_0 \cup B_0)$.
- Otherwise ($V(C) \cap (A_0 \setminus V(M_1)) = \emptyset$), add $E(C) \cap M_1$ to $M$; this covers every vertex of $V(C) \cap (A_0 \cup B_0)$.

Since the components are vertex-disjoint and disjoint from $V(M_1 \cap M_2)$, the resulting edge set $M$ is a matching of $G$ covering $A_0 \cup B_0$. $\square$

### Lemma 2 (König's Line Colouring Theorem from Hall and Lemma 1; self-contained)

Every finite bipartite graph $G = (A, B; E)$ with maximum degree at most $\Delta$ ($\Delta \ge 0$) admits a proper edge-colouring using $\Delta$ colours.

*Proof.* Induct on $\Delta$. For $\Delta = 0$, $E = \emptyset$. For $\Delta \ge 1$, let $A_{\max} = \{a \in A : \deg_G(a) = \Delta\}$ and $B_{\max} = \{b \in B : \deg_G(b) = \Delta\}$. For any $S \subseteq A_{\max}$, counting edges between $S$ and $N_G(S)$ yields $\Delta |S| = \sum_{a \in S} \deg_G(a) \le \sum_{b \in N_G(S)} \deg_G(b) \le \Delta |N_G(S)|$, so $|N_G(S)| \ge |S|$; by Hall's marriage theorem, $G$ has a matching covering $A_{\max}$. Symmetrically, $G$ has a matching covering $B_{\max}$. By Lemma 1, $G$ has a matching $M$ covering $A_{\max} \cup B_{\max}$. Give all edges of $M$ colour $\Delta$; then $G \setminus M$ has maximum degree at most $\Delta - 1$ and is $(\Delta - 1)$-edge-colourable by induction. $\square$

---

## 4. Main Results

All theorems below are **proved by hand for all $n$** (using only Hall's marriage theorem and Lemmas 0–2).

### Theorem 1 (Fixed-Colouring Excess Extension Theorem for All $t \ge 0$ and $k \ge m + t$)

Let $S$ be a finite linear space on $n = k + m$ points ($m \ge 2$) containing a line $L$ of size $k$, with $Q = V(S) \setminus L$. Let $t \ge 0$ be an integer, and suppose $k \ge m + t$. Let $c : \mathcal{F} \cup \mathcal{B} \to E \cup R$ be any proper edge-colouring of $\mathcal{H}_{\mathrm{bf}}$ using disjoint palettes $E$ (of size $m$) and $R$ (of size $t$) such that $c(F) \in E$ for every free line $F \in \mathcal{F}$.

Then $c$ extends, **without modifying the colour of any line in $\mathcal{F} \cup \mathcal{B}$**, to a proper edge-colouring of $S$ using $n = k + m$ colours.

### Theorem 2 (Sharp Threshold $k = m - 1$ when $\chi'(\mathcal{H}_{\mathrm{bf}}) \le m$)

Let $S$ be a finite linear space on $n = 2m - 1$ points ($m \ge 3$) containing a line $L$ of size $k = m - 1$. If $\chi'(\mathcal{H}_{\mathrm{bf}}) \le m$, then $\chi'(S) \le 2m - 1$.

Combining Theorem 1 ($t = 0$) and Theorem 2 yields: for every $m \ge 2$ and every $k \ge \max(2, m - 1)$,
$$\chi'(\mathcal{H}_{\mathrm{bf}}) \le m \implies \chi'(S) \le k + m.$$

### Theorem 3 (Sharpness of Fixed-Colouring Extension at $k = m - 1$)

Let $S$ be a finite linear space on $n = 2m - 1$ points ($m \ge 3$) with a line $L$ of size $k = m - 1$, and let $c : \mathcal{F} \cup \mathcal{B} \to E$ be a proper $m$-edge-colouring of $\mathcal{H}_{\mathrm{bf}}$. Write $b_{\mathrm{col}} = |\{c(\ell) : \ell \in \mathcal{B}\}|$.

1. *(Sufficiency for unchanged extension.)* If either $L_0 = \emptyset$ or $|L_0| + b_{\mathrm{col}} \le m - 1$ (in particular, whenever $g_a \le 1$ for all $a \in L$), then $c$ extends without modifying any colour on $\mathcal{F} \cup \mathcal{B}$ to a proper $(2m - 1)$-edge-colouring of $S$.
2. *(Exact sharpness via an infinite obstruction family.)* For every even $m \ge 6$ and $k = m - 1$, there exists a linear space $S$ on $n = 2m - 1$ points with a $k$-line $L$ and a proper $(m - 1)$-edge-colouring $c : \mathcal{F} \cup \mathcal{B} \to \{0, \dots, m - 2\} \subset E$ satisfying $|L_0| = 1$ and $b_{\mathrm{col}} = m - 1$ (so $|L_0| + b_{\mathrm{col}} = m$, exceeding the threshold in (1) by $1$) that **cannot** be extended to any proper $(2m - 1)$-edge-colouring of $S$ without modifying $c$ on $\mathcal{F} \cup \mathcal{B}$.

### Corollaries

#### Corollary 1 (Resolution of Varadarajan's Conjecture 1.2 for $g_a \le 1$)

Let $m \ge 2$ and $k \ge \max(2, m - 1)$, and assume $\mathrm{EFL}(m)$ holds. Let $S$ be a linear space on $n = k + m$ points with a line $L$ of size $k$ such that every point of $L$ lies on at most one line of size at least $3$ other than $L$ ($g_a \le 1$ for all $a \in L$). Then $\chi'(S) \le n$.

*Proof.* When $g_a \le 1$ for all $a \in L$, no two lines of $\mathcal{B}$ share a point of $L$. Thus two lines of $\mathcal{F} \cup \mathcal{B}$ intersect in $S$ if and only if their traces in $Q$ intersect in the $m$-point linear space $S_Q$. By $\mathrm{EFL}(m)$ and Lemma 0, $\chi'(\mathcal{H}_{\mathrm{bf}}) = \chi'(S_Q) \le m$. Apply Theorem 1 ($t = 0$) when $k \ge m$ and Theorem 2 (or Theorem 3(1), since $b_{\mathrm{col}} \le |L \setminus L_0| = m - 1 - |L_0|$) when $k = m - 1 \ge 2$. $\square$

*Comparison with Varadarajan (2026) and Iglesias García (2026):* Corollary 1 simultaneously eliminates hypothesis (ii) from Varadarajan's Theorem 3.7, lowers the line-size threshold of Theorem 3.7 and Corollary 3.10 from $k \ge m$ to the conjectured threshold $k \ge m - 1$, replaces the Borodin–Kostochka–Woodall theorem by Hall's marriage theorem alone, and generalizes the isolated $7$-line theorem at $n = 15$ (`umthap`, $g_a = 0$) to all $n$ and all $g_a \le 1$.

#### Corollary 2 (Unconditional All-$n$ and Small-$m$ Consequences)

1. *(Completely unconditional all-$n$ class.)* For **every** $n \ge 4$, let $S$ be a linear space on $n = k + m$ points ($m \ge 2$, $k \ge \lceil (n - 1)/2 \rceil$) with a line $L$ of size $k$ such that $g_a \le 1$ for all $a \in L$, every free line has size $2$, and every big anchored line has size $3$. Then $\chi'(S) \le n$ unconditionally (with no finite-$m$ restriction and no large-$n$ cutoff).
   *Proof.* Here $S_Q$ is the complete graph $K_m$, whose edge-chromatic number satisfies $\chi'(K_m) \le m$ unconditionally for every $m \ge 2$ (via the standard $1$-factorization of $K_m$ for even $m$, or $K_{m+1}$ restricted to $K_m$ for odd $m$). Thus $\chi'(\mathcal{H}_{\mathrm{bf}}) = \chi'(K_m) \le m$, and Theorems 1–2 apply. $\square$
2. *(Small-$m$ unconditional threshold, including the $n = 15$ frontier.)* Using Hindman's published theorem $\mathrm{EFL}(m)$ for $m \le 10$, every linear space on $n \ge 4$ points with a line $L$ of size $k \ge \max(n - 10, \lceil (n - 1)/2 \rceil)$ satisfying $g_a \le 1$ for all $a \in L$ has $\chi'(S) \le n$ (with $m \in \{0, 1\}$ trivial). In particular, at the open frontier $n = 15$ with a $7$-point line ($(m, k) = (8, 7)$, using only $\mathrm{EFL}(8)$), every $15$-point linear space with a $7$-point line and $g_a \le 1$ has $\chi'(S) \le 15$. Using Romero–Alonso-Pecina (2014) and Kirchweger–Peitl–Szeider (2023) ($\mathrm{EFL}(m)$ for $m \le 12$), the same holds for $k \ge \max(n - 12, \lceil (n - 1)/2 \rceil)$ (covering all $n \le 23$ down to $k = \lceil (n - 1)/2 \rceil$). Conditionally on Varadarajan's computational census for $m \le 14$, the threshold extends to $k \ge \max(n - 14, \lceil (n - 1)/2 \rceil)$ (covering all $n \le 27$ down to $k = \lceil (n - 1)/2 \rceil$).
3. *(Anchor-clash reduction without local hypothesis (iii).)* Assume $\mathrm{EFL}(m)$ holds, fix any proper $m$-edge-colouring $c_0 : S_Q \to E$, and at each anchor $a \in L$ retain one big anchored line of each $c_0$-colour, placing the remaining clashing big anchored lines in $\mathcal{R}$. Then $\chi'(S) \le k + m$ for every $k \ge m + \chi'(\mathcal{R})$ — in particular, for every $k \ge m + \sum_{a \in L} \max(0, g_a - 1)$ — with **no** assumption on $d(q)$ and **no** degree-sum bound.
   *Proof.* Colour $\mathcal{R}$ using a fresh disjoint palette $R$ of size $t = \chi'(\mathcal{R}) \le |\mathcal{R}| \le \sum_{a \in L} \max(0, g_a - 1)$, keep $c_0$ on $\mathcal{F} \cup (\mathcal{B} \setminus \mathcal{R})$, and apply Theorem 1. $\square$

In the original clique-union formulation of Erdős #19 (Lemma 0), a line $L$ of size $k$ with $g_a \le 1$ corresponds to a shared vertex $v^*$ belonging to $k$ of the $n$ cliques $A_1, \dots, A_k$ such that each of $A_1, \dots, A_k$ contains at most one other vertex shared by three or more cliques.

---

## 5. Proofs of Theorems 1, 2, and 3

### Proof of Theorem 1

Since $m \ge 2$ and $t \ge 0$, we have $k \ge m + t \ge 2$ and $k - 1 - t \ge m - 1 \ge 1$. Partition the $n$-colour palette into pairwise disjoint sets
$$E \cup \{\lambda\} \cup R \cup D_{\mathrm{free}},$$
where $|E| = m$, $R = \{r_1, \dots, r_t\}$, and $|D_{\mathrm{free}}| = k - 1 - t \ge 1$. Assign $c(L) = \lambda$. Because $c(\mathcal{F} \cup \mathcal{B}) \subseteq E \cup R$ avoids $\lambda$, this colouring of $\{L\} \cup \mathcal{F} \cup \mathcal{B}$ is proper.

For each $q \in Q$, let
$$d_E(q) = |\{\ell \in \mathcal{B} : q \in \ell,\, c(\ell) \in E\}|, \qquad d_R(q) = |\{\ell \in \mathcal{B} : q \in \ell,\, c(\ell) \in R\}|,$$
so $d(q) = d_E(q) + d_R(q)$ and $d_R(q) \le t$. Let $V_q^{(E)} = \{c(\ell) : \ell \in \mathcal{F} \cup \mathcal{B},\, q \in \ell,\, c(\ell) \in E\}$. Properness of $c$ gives
$$|V_q^{(E)}| = f(q) + d_E(q) = (m - 1 - \sigma_q) - d_R(q) \le m - 1 < |E|,$$
so for every $q \in Q$ we may fix a colour $m_q \in E \setminus V_q^{(E)}$. For each $a \in L$, set $U_a^{(E)} = \{c(\ell) : \ell \in \mathcal{B},\, a \in \ell,\, c(\ell) \in E\}$.

For each $j \in \{1, \dots, t\}$, let
$$A_j = \{a \in L : \exists \ell \in \mathcal{B},\, a \in \ell,\, c(\ell) = r_j\}, \qquad Q_j = \bigcup \{\ell \cap Q : \ell \in \mathcal{B},\, c(\ell) = r_j\}.$$
Because $c$ is proper, the lines of $\mathcal{B}$ of colour $r_j$ are pairwise disjoint in $L \cup Q$ and each has trace size at least $2$ in $Q$; hence $|Q_j| \ge 2 |A_j|$.

#### Step 0: Extracting an $E$-matching $M_E$

Let $H$ be the spanning subgraph of $G_L$ retaining an edge $aq \in E(G_L)$ if and only if $m_q \notin U_a^{(E)}$. Define $Q_E = \{q \in Q : d_E(q) = 0\}$. If $k = m + t$, pick an arbitrary subset $L_0^{(0)} \subseteq L_0$ of size $\min(|L_0|, m)$; if $k \ge m + t + 1$, set $L_0^{(0)} = \emptyset$.

- *Hall's condition for $Q_E$ in $H$:* Take any nonempty $S \subseteq Q_E$ and fix $q_0 \in S$. Any anchor $a \in L \setminus N_H(S)$ fails to be adjacent to $q_0$ in $H$, so either:
  1. $a q_0 \notin E(G_L)$, meaning $a$ and $q_0$ lie on a big anchored line through $q_0$; since $d_E(q_0) = 0$, this line must have a colour in $R$, giving at most $d_R(q_0) \le t$ such anchors; or
  2. $a q_0 \in E(G_L)$ and $m_{q_0} \in U_a^{(E)}$, meaning $a$ owns a line $\ell_a \in \mathcal{B}$ of colour $m_{q_0} \in E$. Because every $q \in S$ satisfies $d_E(q) = 0$, no such $\ell_a$ meets $S$, so the traces $\{\ell_a \cap Q\}$ are pairwise disjoint subsets of $Q \setminus S$ of size at least $2$, giving at most $\lfloor (m - |S|)/2 \rfloor$ such anchors.

  Hence, using $k \ge m + t$ and $|S| \le |Q| = m$,
  $$|N_H(S)| \ge k - t - \left\lfloor \frac{m - |S|}{2} \right\rfloor \ge m - \frac{m - |S|}{2} = \frac{m + |S|}{2} \ge |S|.$$
  By Hall's marriage theorem, $H$ has a matching covering $Q_E$.

- *Hall's condition for $L_0^{(0)}$ in $H$:* Every $a \in L_0^{(0)} \subseteq L_0$ has $g_a = 0$, so $U_a^{(E)} = \emptyset$ and $a$ is adjacent in $G_L$ (and hence in $H$) to every $q \in Q$. For any nonempty $T \subseteq L_0^{(0)}$, $|N_H(T)| = m \ge |L_0^{(0)}| \ge |T|$. By Hall's theorem, $H$ has a matching covering $L_0^{(0)}$.

By Lemma 1, $H$ admits a matching $M_E$ covering $Q_E \cup L_0^{(0)}$. Assign each crossing $2$-line $\{a, q\} \in M_E$ the colour $m_q \in E$. Properness holds because $M_E$ is a matching (edges of $M_E$ are pairwise disjoint), $m_q \in E$ avoids $\lambda$ and $R$, $m_q \notin V_q^{(E)}$, and $m_q \notin U_a^{(E)}$.

Set $G^{(0)} = G_L \setminus M_E$. Set $L_0^{\mathrm{rem}} = \{a \in L_0 : a \notin V(M_E)\}$ if $k = m + t$, and $L_0^{\mathrm{rem}} = \emptyset$ if $k \ge m + t + 1$. Note that if $k = m + t$, then $|L_0^{\mathrm{rem}}| \le \max(0, |L_0| - m)$.

Check the initial degree bound on $G^{(0)}$ for every $q \in Q$:
- if $q \in Q_E$, then $d_E(q) = 0$ and $q \in V(M_E)$, so $\deg_{G^{(0)}}(q) + d_R(q) = (k - d_R(q) - 1) + d_R(q) = k - 1$;
- if $q \notin Q_E$, then $d_E(q) \ge 1$, so $\deg_{G^{(0)}}(q) + d_R(q) \le (k - d_E(q) - d_R(q)) + d_R(q) = k - d_E(q) \le k - 1$.

#### Steps $j = 1, \dots, t$: Extracting $R$-matchings $M_1, \dots, M_t$

For $1 \le j \le t$, write $d_{R_{\ge j}}(q) = |\{i \in \{j, \dots, t\} : q \in Q_i\}|$ and $d_{R_{> j}}(q) = |\{i \in \{j + 1, \dots, t\} : q \in Q_i\}|$ (with $d_{R_{> t}}(q) = 0$). We construct edge-disjoint matchings $M_1, \dots, M_t$ inductively so that for $G^{(j)} = G_L \setminus (M_E \cup M_1 \cup \dots \cup M_j)$:

1. $\deg_{G^{(j)}}(q) + d_{R_{> j}}(q) \le k - 1 - j$ for all $q \in Q$; and
2. every $a \in L_0^{\mathrm{rem}}$ after step $j$ has degree $m$ in $G^{(j)}$ (i.e., $N_{G^{(j)}}(a) = Q$).

Both hold at $j = 0$ (since $d_{R_{> 0}}(q) = d_R(q)$). For the inductive step from $j - 1$ to $j$ ($1 \le j \le t$), let $G_j = G^{(j-1)}[L \setminus A_j, \, Q \setminus Q_j]$, and define
$$Q_{\mathrm{crit}}^{(j)} = \{q \in Q \setminus Q_j : \deg_{G^{(j-1)}}(q) + d_{R_{\ge j}}(q) = k - j\}.$$
Choose an arbitrary subset $L_{\mathrm{take}}^{(j)} \subseteq L_0^{\mathrm{rem}}$ of size $\min(|L_0^{\mathrm{rem}}|, \, m - |Q_j|)$. Note that $L_0^{\mathrm{rem}} \subseteq L_0 \subseteq L \setminus A_j$, because every anchor in $A_j$ has $g_a \ge 1$.

- *Hall's condition for $Q_{\mathrm{crit}}^{(j)}$ in $G_j$:* Take any nonempty $S \subseteq Q_{\mathrm{crit}}^{(j)}$ and pick $q \in S$. Because $q \notin Q_j$, we have $d_{R_{\ge j}}(q) = d_{R_{> j}}(q) \le t - j$. Therefore
  $$\deg_{G^{(j-1)}}(q) = (k - j) - d_{R_{> j}}(q) \ge (k - j) - (t - j) = k - t.$$
  Removing $A_j$ deletes at most $|A_j|$ neighbours of $q$. Using $k \ge m + t$ and $|Q_j| \ge 2|A_j|$, we obtain
  $$|N_{G_j}(S)| \ge \deg_{G_j}(q) \ge k - t - |A_j| \ge m - |A_j| \ge m - 2|A_j| \ge m - |Q_j| = |Q \setminus Q_j| \ge |S|.$$
  By Hall's theorem, $G_j$ has a matching covering $Q_{\mathrm{crit}}^{(j)}$.

- *Hall's condition for $L_{\mathrm{take}}^{(j)}$ in $G_j$:* By invariant (2), every $a \in L_{\mathrm{take}}^{(j)}$ satisfies $N_{G^{(j-1)}}(a) = Q$, hence $N_{G_j}(a) = Q \setminus Q_j$. Thus for any nonempty $T \subseteq L_{\mathrm{take}}^{(j)}$, $|N_{G_j}(T)| = m - |Q_j| \ge |L_{\mathrm{take}}^{(j)}| \ge |T|$, so Hall's theorem gives a matching in $G_j$ covering $L_{\mathrm{take}}^{(j)}$.

By Lemma 1, $G_j$ has a matching $M_j$ covering $Q_{\mathrm{crit}}^{(j)} \cup L_{\mathrm{take}}^{(j)}$. Colour every edge of $M_j$ with $r_j \in R$. Properness holds because $M_j$ is a matching disjoint from $A_j \cup Q_j$ (and $c(\mathcal{F}) \subseteq E$ avoids $r_j$), and $r_j$ is distinct from all colours assigned in $E \cup \{\lambda\} \cup \{r_1, \dots, r_{j-1}\}$. Set $G^{(j)} = G^{(j-1)} \setminus M_j$ and update $L_0^{\mathrm{rem}} \leftarrow L_0^{\mathrm{rem}} \setminus V(M_j)$.

To verify invariant (1) at step $j$ for any $q \in Q$:
- if $q \in Q_j$, then $d_{R_{> j}}(q) = d_{R_{\ge j}}(q) - 1$, so $\deg_{G^{(j)}}(q) + d_{R_{> j}}(q) \le \deg_{G^{(j-1)}}(q) + d_{R_{\ge j}}(q) - 1 \le k - 1 - j$;
- if $q \in Q_{\mathrm{crit}}^{(j)}$, then $q \in V(M_j)$, so $\deg_{G^{(j)}}(q) = \deg_{G^{(j-1)}}(q) - 1$ while $d_{R_{> j}}(q) = d_{R_{\ge j}}(q)$, giving $k - 1 - j$;
- if $q \in (Q \setminus Q_j) \setminus Q_{\mathrm{crit}}^{(j)}$, then already $\deg_{G^{(j-1)}}(q) + d_{R_{\ge j}}(q) \le k - 1 - j$.

Invariant (2) is immediate because any vertex of $L_0^{\mathrm{rem}}$ touched by $M_j$ is removed from $L_0^{\mathrm{rem}}$.

#### Final Step: Showing $L_0^{\mathrm{rem}} = \emptyset$ and Applying König's Theorem

We claim $L_0^{\mathrm{rem}} = \emptyset$ after step $t$. This is immediate if $k \ge m + t + 1$ or if $|L_0| \le m$. Suppose $k = m + t$ and $|L_0| > m$. Put $s = |L \setminus L_0| = k - |L_0| = m + t - |L_0|$, so $s < t$ and $|L_0| - m = t - s$. Every big anchored line of colour in $R$ is anchored at some $a \in L \setminus L_0$, so
$$\sum_{j=1}^t |Q_j| = \sum_{\ell \in \mathcal{B},\, c(\ell) \in R} |\ell \cap Q| \le \sum_{a \in L \setminus L_0} s_a \le s m.$$
Therefore
$$\sum_{j=1}^t (m - |Q_j|) = t m - \sum_{j=1}^t |Q_j| \ge (t - s) m \ge t - s = |L_0| - m.$$
After Step 0, $|L_0^{\mathrm{rem}}| \le |L_0| - m$. At each step $j \in \{1, \dots, t\}$, either $|L_0^{\mathrm{rem}}| \le m - |Q_j|$ (in which case $L_{\mathrm{take}}^{(j)} = L_0^{\mathrm{rem}}$, so $L_0^{\mathrm{rem}}$ becomes empty at step $j$), or else $|L_0^{\mathrm{rem}}|$ decreases by at least $m - |Q_j|$. Since the sum of $m - |Q_j|$ is at least $|L_0| - m$, the set $L_0^{\mathrm{rem}}$ must be empty after step $t$.

Now check the maximum degree of $G^{(t)}$:
- For every $q \in Q$: invariant (1) at $j = t$ gives $\deg_{G^{(t)}}(q) \le k - 1 - t$.
- For every $a \in L$: if $k \ge m + t + 1$, then $\deg_{G^{(t)}}(a) \le \deg_{G_L}(a) \le m \le k - 1 - t$. If $k = m + t$, then $k - 1 - t = m - 1$: any $a \in L \setminus L_0$ has $g_a \ge 1$ and hence $\deg_{G^{(t)}}(a) \le m - s_a \le m - 2 < m - 1$; any $a \in L_0$ was covered by at least one edge of $M_E \cup M_1 \cup \dots \cup M_t$ (since $L_0^{\mathrm{rem}} = \emptyset$), so $\deg_{G^{(t)}}(a) \le m - 1$.

Thus $\Delta(G^{(t)}) \le k - 1 - t = |D_{\mathrm{free}}|$. By Lemma 2, $G^{(t)}$ admits a proper edge-colouring using the unused palette $D_{\mathrm{free}}$, completing a proper $(k + m)$-edge-colouring of $S$ extending $c$ unchanged. $\square$

---

### Proof of Theorem 2

Let $m \ge 3$, $k = m - 1 \ge 2$, and $n = 2m - 1$. Fix a proper edge-colouring $c : \mathcal{F} \cup \mathcal{B} \to E$ using a palette $E$ of size $m$, and let $D$ be a disjoint palette of size $k = m - 1$. For each $q \in Q$, let $V_q = \{c(\ell) : \ell \in \mathcal{F} \cup \mathcal{B},\, q \in \ell\} \subseteq E$, so $|V_q| = d(q) + f(q) = m - 1 - \sigma_q \le m - 1$. For each $a \in L$, let $U_a = \{c(\ell) : \ell \in \mathcal{B},\, a \in \ell\} \subseteq E$.

#### Case 1: $L_0 = \emptyset$ (every anchor $a \in L$ has $g_a \ge 1$)

Fix $\lambda \in D$ and set $c(L) = \lambda$, keeping $c$ unchanged on $\mathcal{F} \cup \mathcal{B}$. For each $q \in Q$, pick $m_q \in E \setminus V_q$. Define the spanning subgraph $H \subseteq G_L$ by keeping $aq \in E(G_L)$ iff $m_q \notin U_a$.

We check Hall's condition for $Q_0 = \{q \in Q : d(q) = 0\}$ in $H$. Let $S \subseteq Q_0$ be nonempty. Since $L_0 = \emptyset$ and $k = m - 1 \ge 2$, $\mathcal{B}$ is nonempty; every line $\ell \in \mathcal{B}$ has trace $\ell \cap Q \subseteq Q \setminus S$ of size at least $2$ (as $d(q) = 0$ on $S$), so $|Q \setminus S| \ge 2$, i.e., $|S| \le m - 2$. Pick $q_0 \in S$. Every $a \in L \setminus N_H(S)$ is adjacent to $q_0$ in $G_L$ and hence has $m_{q_0} \in U_a$, so $a$ owns a line $\ell_a \in \mathcal{B}$ of colour $m_{q_0}$ with trace $\ell_a \cap Q \subseteq Q \setminus S$ of size $\ge 2$. By properness of $c$, these traces are pairwise disjoint, so $|L \setminus N_H(S)| \le \lfloor (m - |S|)/2 \rfloor$. Therefore
$$|N_H(S)| \ge (m - 1) - \left\lfloor \frac{m - |S|}{2} \right\rfloor \ge (m - 1) - \frac{m - |S|}{2} = \frac{m - 2 + |S|}{2} \ge |S|$$
because $|S| \le m - 2$. By Hall's theorem, $H$ has a matching $M_E$ covering $Q_0$. Colour each $\{a, q\} \in M_E$ with $m_q \in E$ (proper as in Theorem 1). In $G' = G_L \setminus M_E$, every $q \in Q_0$ has degree $k - 1$, every $q \in Q \setminus Q_0$ has degree $\le k - d(q) \le k - 1$, and every $a \in L$ has $g_a \ge 1$ and hence degree $\le m - s_a \le m - 2 = k - 1$. By Lemma 2, $G'$ is properly edge-coloured with the $k - 1$ unused colours of $D \setminus \{\lambda\}$.

#### Case 2: $L_0 \ne \emptyset$ ($1 \le |L_0| \le m - 1$)

For each colour $\gamma \in E$, define $\mathcal{B}_\gamma = \{\ell \in \mathcal{B} : c(\ell) = \gamma\}$ and $Q_\gamma^{\mathrm{big}} = \bigcup_{\ell \in \mathcal{B}_\gamma} (\ell \cap Q)$. Properness of $c$ implies $|Q_\gamma^{\mathrm{big}}| = \sum_{\ell \in \mathcal{B}_\gamma} |\ell \cap Q|$, so
$$\sum_{\gamma \in E} |Q_\gamma^{\mathrm{big}}| = \sum_{\ell \in \mathcal{B}} |\ell \cap Q| = \sum_{a \in L \setminus L_0} s_a \le |L \setminus L_0| \cdot m = (m - 1 - |L_0|) \cdot m.$$
Averaging over the $m$ colours $\gamma \in E$, there exists $\lambda \in E$ such that
$$|Q_\lambda^{\mathrm{big}}| \le m - 1 - |L_0|, \qquad \text{so} \qquad |Q \setminus Q_\lambda^{\mathrm{big}}| \ge |L_0| + 1.$$

Fix such a colour $\lambda \in E$, and define
$$B(\lambda) = \{q \in Q : V_q = E \setminus \{\lambda\}\}.$$
Every point $q \in B(\lambda)$ satisfies $|V_q| = m - 1$ (hence $\sigma_q = 0$, so **every line of $S_Q$ containing $q$ has size $2$**) and $\lambda \notin V_q$ (so $q \notin Q_\lambda^{\mathrm{big}}$ and no free line through $q$ has colour $\lambda$).

Let $M_{\mathrm{free}} \subseteq \mathcal{F}$ be an inclusion-maximal matching of free lines completely contained in $B(\lambda)$ (each such line is a $2$-line because $\sigma_q = 0$ on $B(\lambda)$), and set
$$B'(\lambda) = B(\lambda) \setminus \bigcup_{F \in M_{\mathrm{free}}} F.$$

**Claim.** $|B'(\lambda)| \le m - |L_0|$ (equivalently, $|Q \setminus B'(\lambda)| \ge |L_0|$).

*Proof of Claim.* Put $b = |B'(\lambda)|$ and suppose for contradiction that $b \ge m - |L_0| + 1$. Since $|L_0| \le k = m - 1$, we have $b \ge 2$. Take any pair of distinct points $\{u, v\} \subseteq B'(\lambda)$. The unique line $\ell$ of $S_Q$ containing $\{u, v\}$ has size $2$ (since $u \in B(\lambda)$ has $\sigma_u = 0$), so $\ell = \{u, v\}$. By maximality of $M_{\mathrm{free}}$, $\{u, v\}$ cannot be a free line; hence $\{u, v\}$ must be the trace of a big anchored line in $\mathcal{B}$, anchored at some $a \in L \setminus L_0$. At any fixed anchor $a \in L \setminus L_0$, the big blocks at $a$ are pairwise disjoint, so $a$ can anchor at most $\lfloor b/2 \rfloor$ pairs of $B'(\lambda)$. Since $|L \setminus L_0| = m - 1 - |L_0| \le b - 2$, the total number of pairs in $B'(\lambda)$ covered by all anchors in $L \setminus L_0$ is at most
$$(b - 2)\left\lfloor \frac{b}{2} \right\rfloor \le \frac{b(b - 2)}{2} < \frac{b(b - 1)}{2} = \binom{b}{2} \qquad (\text{as } b \ge 2),$$
contradicting that every pair of $B'(\lambda)$ is covered. This proves the Claim. $\square$

Now modify $c$ by recolouring every $F \in M_{\mathrm{free}}$ to colour $\lambda$, and assign $L$ colour $\lambda$. (Because $M_{\mathrm{free}}$ is a matching inside $B(\lambda)$, no vertex of $B(\lambda)$ previously saw colour $\lambda$, and free lines are disjoint from $L$, this creates no conflict among free lines or with $L$.) We finish in two subcases.

- **Subcase 2a: $\mathcal{B}_\lambda = \emptyset$.**
  Keep all remaining lines of $\mathcal{F} \cup \mathcal{B}$ unchanged. No big anchored line has colour $\lambda$, so the updated colouring of $\{L\} \cup \mathcal{F} \cup \mathcal{B}$ uses only palette $E$ and is proper, leaving all $k = m - 1$ colours of $D$ unused. Let $V'_q \subseteq E$ be the set of colours on lines of $\mathcal{F} \cup \mathcal{B}$ through $q$ in this updated colouring. Every $q \in Q \setminus B'(\lambda)$ misses a colour $e_q \in (E \setminus \{\lambda\}) \setminus V'_q$:
  - if $q \in B(\lambda) \setminus B'(\lambda)$, then $q$ lies on some $F \in M_{\mathrm{free}}$ whose former colour $c(F) \in E \setminus \{\lambda\}$ was replaced by $\lambda$, so $c(F) \in (E \setminus \{\lambda\}) \setminus V'_q$;
  - if $q \notin B(\lambda)$, then $V'_q = V_q \ne E \setminus \{\lambda\}$ while $|V_q| \le m - 1$, so $(E \setminus \{\lambda\}) \setminus V'_q \ne \emptyset$.

  Since $|Q \setminus B'(\lambda)| \ge |L_0|$ by the Claim, pick any injection $\pi : L_0 \hookrightarrow Q \setminus B'(\lambda)$ and set $M_E = \{\{a, \pi(a)\} : a \in L_0\} \subseteq E(G_L)$. Colour each $\{a, \pi(a)\} \in M_E$ with $e_{\pi(a)}$. Properness holds because $M_E$ is a matching, every $a \in L_0$ has $g_a = 0$ (so $U_a = \emptyset$, and $e_{\pi(a)} \ne \lambda$), and $e_{\pi(a)} \notin V'_{\pi(a)}$. In $G' = G_L \setminus M_E$, every $a \in L_0$ has degree $m - 1 = k$, every $a \in L \setminus L_0$ has degree $\le m - 2 < k$, and every $q \in Q$ has degree $\le k$. By Lemma 2, $G'$ is properly edge-coloured using $D$.

- **Subcase 2b: $\mathcal{B}_\lambda \ne \emptyset$.**
  Pick one colour $d_0 \in D$ and recolour every line in $\mathcal{B}_\lambda$ from $\lambda$ to $d_0$. Let $A_{d_0} = \{a \in L : \exists \ell \in \mathcal{B}_\lambda,\, a \in \ell\}$ and $r = |A_{d_0}| = |\mathcal{B}_\lambda| \ge 1$. Because all lines of $\mathcal{B}_\lambda$ had the same colour $\lambda$ in $c$, they are pairwise disjoint in $S$, so giving all of them colour $d_0$ is proper, and $|Q_\lambda^{\mathrm{big}}| \ge 2r \ge 2$. No big anchored line retains colour $\lambda$, so $c(L) = \lambda$ is proper.

  Let $V'_q \subseteq E$ be the set of **$E$-colours** on lines of $\mathcal{F} \cup \mathcal{B}$ through $q$ in this updated colouring. Every $q \in Q \setminus B'(\lambda)$ has an available colour $e_q \in (E \setminus \{\lambda\}) \setminus V'_q$:
  - if $q \in Q_\lambda^{\mathrm{big}}$, then originally $\lambda \in V_q$ and $|V_q| \le m - 1$, so moving that big line to $d_0$ gives $V'_q = V_q \setminus \{\lambda\} \subseteq E \setminus \{\lambda\}$ of size $\le m - 2 < m - 1 = |E \setminus \{\lambda\}|$;
  - if $q \in B(\lambda) \setminus B'(\lambda)$, then $q$ lies on some $F \in M_{\mathrm{free}}$ and $c(F) \in (E \setminus \{\lambda\}) \setminus V'_q$;
  - if $q \notin B(\lambda) \cup Q_\lambda^{\mathrm{big}}$, then $V'_q = V_q \ne E \setminus \{\lambda\}$ and $|V_q| \le m - 1$, so $(E \setminus \{\lambda\}) \setminus V'_q \ne \emptyset$.

  Moreover, $Q_\lambda^{\mathrm{big}} \subseteq Q \setminus B(\lambda) \subseteq Q \setminus B'(\lambda)$, so
  $$|Q \setminus B'(\lambda)| \ge \max(|L_0|,\, |Q_\lambda^{\mathrm{big}}|) \ge \max(|L_0|,\, 2).$$

  Now let $G_0 = G_L[L \setminus A_{d_0}, \, Q \setminus Q_\lambda^{\mathrm{big}}]$. Note $L_0 \subseteq L \setminus A_{d_0}$ and $Q_0 \subseteq Q \setminus Q_\lambda^{\mathrm{big}}$.
  - Every $a \in L_0$ is adjacent in $G_0$ to all of $Q \setminus Q_\lambda^{\mathrm{big}}$, which has size $\ge |L_0| + 1 > |L_0|$; thus $G_0$ has a matching covering $L_0$.
  - Every $q \in Q_0$ is adjacent in $G_0$ to all of $L \setminus A_{d_0}$, which has size $(m - 1) - r \ge m - 2r \ge m - |Q_\lambda^{\mathrm{big}}| = |Q \setminus Q_\lambda^{\mathrm{big}}| \ge |Q_0|$ (using $r \ge 1$); thus $G_0$ has a matching covering $Q_0$.

  By Lemma 1, $G_0$ has a matching $M_0$ covering $L_0 \cup Q_0$. Colour every edge of $M_0$ with $d_0$ (proper since $M_0$ avoids $A_{d_0} \cup Q_\lambda^{\mathrm{big}}$).

  Next, let $G_E = (G_L \setminus M_0)[L_0, \, Q \setminus B'(\lambda)]$. Put $p = |L_0| \ge 1$ and $s = |Q \setminus B'(\lambda)| \ge \max(p, 2)$. Because every $a \in L_0$ was adjacent in $G_L$ to all of $Q \setminus B'(\lambda)$ and $M_0$ is a matching, $G_E$ is obtained from $K_{p, s}$ by deleting a matching. Check Hall's condition for $L_0$ in $G_E$: for any nonempty $T \subseteq L_0$,
  - if $|T| = 1$, its unique vertex $a$ has $\deg_{G_E}(a) \ge s - 1 \ge 1 = |T|$ (since $s \ge 2$);
  - if $|T| \ge 2$, every vertex in $Q \setminus B'(\lambda)$ misses at most one vertex of $L_0$ in $G_E$ and is therefore adjacent to at least $|T| - 1 \ge 1$ vertices of $T$, so $N_{G_E}(T) = Q \setminus B'(\lambda)$ has size $s \ge p \ge |T|$.

  By Hall's theorem, $G_E$ has a matching $M_E$ covering $L_0$. Colour each $\{a, q\} \in M_E$ with $e_q \in (E \setminus \{\lambda\}) \setminus V'_q$. Properness holds because $M_E$ is edge-disjoint from $M_0$, $e_q \in E \setminus \{\lambda\}$ avoids $\lambda$ and $d_0$, $a \in L_0$ has $U_a = \emptyset$, and $e_q \notin V'_q$.

  Finally, let $G' = G_L \setminus (M_0 \cup M_E)$. Every $a \in L_0$ is covered by both edge-disjoint matchings $M_0$ and $M_E$, so $\deg_{G'}(a) = m - 2 = k - 1$; every $a \in L \setminus L_0$ has $\deg_{G'}(a) \le m - 2 = k - 1$; every $q \in Q_0$ is covered by $M_0$, so $\deg_{G'}(q) \le k - 1$; and every $q \in Q \setminus Q_0$ has $\deg_{G'}(q) \le k - d(q) \le k - 1$. By Lemma 2, $G'$ is properly edge-coloured using the $k - 1$ unused colours of $D \setminus \{d_0\}$. $\square$

---

### Proof of Theorem 3

**(1)** If $L_0 = \emptyset$, Case 1 of Theorem 2 extends $c$ without modifying any colour on $\mathcal{F} \cup \mathcal{B}$. Suppose $1 \le |L_0| \le m - 1$ and $|L_0| + b_{\mathrm{col}} \le m - 1$. Let $Z_0 = \{\gamma \in E : \mathcal{B}_\gamma = \emptyset\}$; then $|Z_0| = m - b_{\mathrm{col}} \ge |L_0| + 1$. Because each $q \in Q$ belongs to $B(\gamma)$ for at most one $\gamma \in E$ (namely when $E \setminus V_q = \{\gamma\}$), the sets $\{B(\gamma) : \gamma \in Z_0\}$ are pairwise disjoint subsets of $Q$, so $\sum_{\gamma \in Z_0} |B(\gamma)| \le m$. If $|B(\gamma)| \ge m - |L_0| + 1$ for every $\gamma \in Z_0$, then
$$m \ge |Z_0|(m - |L_0| + 1) \ge (|L_0| + 1)(m - |L_0| + 1) = m + 1 + |L_0|(m - |L_0|) \ge m + 1,$$
a contradiction. Hence there exists $\lambda \in Z_0$ with $|B(\lambda)| \le m - |L_0|$. Choosing this $\lambda$ in Subcase 2a of Theorem 2 requires $M_{\mathrm{free}} = \emptyset$ and $\mathcal{B}_\lambda = \emptyset$, extending $c$ unchanged. In particular, if $g_a \le 1$ for all $a \in L$, then $b_{\mathrm{col}} \le |\mathcal{B}| = |L \setminus L_0| = m - 1 - |L_0|$, so $|L_0| + b_{\mathrm{col}} \le m - 1$ holds automatically.

**(2)** Let $m = 2r \ge 6$ be even and $k = m - 1$, $n = 2m - 1$. Take $Q = \{0, 1, \dots, m - 1\}$ and $L = \{a_0, a_1, \dots, a_{m-2}\}$. Take the standard $1$-factorization of $K_m$ on $Q$ into $m - 1$ perfect matchings $F_0, \dots, F_{m-2}$, where for each $i \in \{0, \dots, m - 2\}$,
$$F_i = \bigl\{\{i, m - 1\}\bigr\} \cup \bigl\{\{(i + j) \bmod (m - 1),\, (i - j) \bmod (m - 1)\} : 1 \le j \le r - 1\bigr\}.$$
Assign every edge of $F_i$ colour $i \in \{0, \dots, m - 2\}$. Define the big anchored lines $\mathcal{B}$ as follows:
- At $a_0$: place $\{a_0, 0, m - 1\}$ (from $F_0$, colour $0$) and $\{a_0, 3, m - 2\}$ (from $F_1$ with $j = 2$, colour $1$). Since $m = 2r \ge 6$, we have $r - 1 \ge 2$ and $0 < 3 \le m - 3 < m - 2 < m - 1$, so $\{0, m - 1\}$ and $\{3, m - 2\}$ are disjoint pairs in $Q$ of distinct colours $0$ and $1$.
- For each $i \in \{2, \dots, m - 2\}$, at $a_{i-1}$: place $\{a_{i-1}, i, m - 1\}$ (from $F_i$, colour $i$).
- At $a_{m-2}$: place no big anchored lines ($L_0 = \{a_{m-2}\}$).

Take all remaining pairs of $K_m$ as free $2$-lines $\mathcal{F}$ keeping their $1$-factorization colours in $\{0, \dots, m - 2\}$, and add crossing $2$-lines for all uncovered pairs between $L$ and $Q$. Then $S$ is a linear space on $n = 2m - 1$ points, $c : \mathcal{F} \cup \mathcal{B} \to \{0, \dots, m - 2\}$ is a proper $(m - 1)$-edge-colouring of $\mathcal{H}_{\mathrm{bf}}$, $|L_0| = 1$, and $b_{\mathrm{col}} = m - 1$.

Now suppose $c$ extends unchanged to a proper $(2m - 1)$-edge-colouring $\tilde{c}$ of $S$. Every colour $i \in \{0, \dots, m - 2\}$ appears on a big anchored line in $\mathcal{B}$ (which intersects $L$), so $\tilde{c}(L) \notin \{0, \dots, m - 2\}$. On the other hand, every point $q \in Q$ is incident to an edge of every $1$-factor $F_0, \dots, F_{m-2}$, so all $m - 1$ colours $\{0, \dots, m - 2\}$ already appear at $q$. Because $a_{m-2} \in L_0$, all $m$ crossing $2$-lines $\{a_{m-2}, q\}$ ($q \in Q$) are lines of $S$; they pairwise intersect at $a_{m-2}$, and each must avoid all $m$ distinct colours $\{0, \dots, m - 2\} \cup \{\tilde{c}(L)\}$. That leaves at most $(2m - 1) - m = m - 1$ colours for $m$ pairwise intersecting lines, which is impossible. $\square$

---

## 6. Computational Verification

All theorems in Section 4 are proved entirely by hand and do not rely on computation. As a cross-check of the constructions, edge cases, and sharpness claims, we supply two separately written Python verification programs (reproduced by `./run_all.sh` in under $1$ second, with zero external dependencies required and automatic PySAT/OR-Tools cross-checks when available):

1. **`verify_constructive.py` (Method 1, pure standard library):** Implements Kuhn's augmenting-path matching, Lemma 1, Lemma 2, and every branch of Theorems 1, 2, and 3 from scratch without `assert` statements. Verified:
   - Exhaustive check of all $132$ anchorings with $g_a \le 1$ on $m = 3$, $k \in \{2, 3, 4\}$.
   - Structured geometric benchmarks: an $n = 15$ frontier instance ($(m, k) = (8, 7)$ with $g_a \le 1$ and $d(q) = 0$ points, violating Varadarajan Theorem 3.7(ii)), Fano plane ($m = 7$, $k \in \{6, 7\}$), and $\mathrm{AG}(2, 3)$ ($m = 9, t = 8, k = 17$, with $|L_0| = 13 > m$, exercising the multi-step $L_0$-covering argument of Theorem 1).
   - $200$ engineered random trials across $m \in \{6, 7, 8, 9, 10\}$ with $k = m - 1$ ($183$ hitting Subcase 2b with $r \ge 1$), plus $240$ random repair instances across $m \in \{4, \dots, 9\}$ for Theorem 1 ($t \ge 0$, $k = m + t$ and $k = m + t + 1$).
   - The Theorem 3(2) obstruction family for all even $m \in \{6, 8, 10, 12, 14, 16, 18, 20\}$ (both rejection of fixed-colouring extension and valid $(2m - 1)$-colouring via Theorem 2).
   - Three negative controls (tampered colour clash, missing point pair, out-of-range colour index), all rejected for the exact expected reason.
2. **`verify_independent.py` (Method 2, independent code):** Independently audits all $12$ emitted JSON witnesses via incidence matrices, verifies the clique-union duality (Lemma 0) directly on $n$ edge-disjoint copies of $K_n$, independently certifies fixed-extension impossibility for Theorem 3(2) ($m = 6, 8, 10, 12$) by an independent exact MRV backtracker (plus OR-Tools CP-SAT for $m = 6, 8, 10, 12$ and raw Glucose4 CNF SAT for $m = 6, 8$ when installed), checks $120$ fresh mixed-line-size random instances ($60$ for Theorem 3(1) and $60$ for Theorem 1), and runs independent positive and negative controls (Fano plane $7$-colourable vs. $6$-uncolourable, tampered clash, duplicate pair).

---

## 7. Limits and Open Questions

- These results are partial results on Erdős Problem #19; they do **not** settle Problem #19 in full below the unspecified large-$n$ threshold of Kang, Kelly, Kühn, Methuku, and Osthus (2023), nor do they settle Varadarajan's Conjecture 1.2 in full generality when $\chi'(\mathcal{H}_{\mathrm{bf}}) > m$.
- When anchors carry multiple big blocks ($g_a \ge 2$), anchor clashes can force $\chi'(\mathcal{H}_{\mathrm{bf}}) > m$ (for instance, $K_4$ placed as three matchings on three anchors has $\chi'(\mathcal{H}_{\mathrm{bf}}) = 6 = m + 2$, and $\mathrm{AG}(2, q)$ placed as $q + 1$ parallel classes on $q + 1$ anchors has $\chi'(\mathcal{H}_{\mathrm{bf}}) = q^2 + q = m + \sqrt{m}$). Theorem 1 handles excess $t = \chi'(\mathcal{R})$ down to $k \ge m + t$, leaving open whether $k \ge m - 1$ still suffices whenever $\chi'(\mathcal{H}_{\mathrm{bf}}) > m$ (e.g., at $n = 15$, $(m, k) = (8, 7)$ with $g_a \ge 2$ and $\chi'(\mathcal{H}_{\mathrm{bf}}) > 8$).
- None of the proofs here have been formalized in a proof assistant or reviewed by a human mathematician.
