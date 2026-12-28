#!/usr/bin/env python3
"""
Constructive verification of Theorems 1, 2, and 3 for Erdős Problem #19
(Long-line edge-colouring extensions for finite linear spaces).

Method 1: Completely self-contained implementation (standard library only;
no networkx, no SAT solver, no assert statements) of:
  - Kuhn's augmenting-path bipartite matching,
  - Lemma 1 (Mendelsohn-Dulmage simultaneous covering matching),
  - Lemma 2 (König bipartite edge colouring via Lemma 1),
  - Theorem 1 (fixed-colouring extension for all t >= 0 and k >= m + t),
  - Theorem 2 (sharp threshold k = m - 1 when chi'(H_bf) <= m),
  - Theorem 3 (sharpness of fixed-colouring extension at k = m - 1).

Emits JSON certificates in certificates/witnesses.json for independent
verification by verify_independent.py, writes a checkpoint log, and
executes explicit positive and negative controls.
"""

import json
import os
import random
import sys
import time


TIME_LIMIT_SECONDS = 45.0


class VerificationError(Exception):
    pass


class LinearSpaceError(VerificationError):
    pass


class ColorClashError(VerificationError):
    pass


class FixedExtensionImpossibleError(VerificationError):
    pass


def check_time(start_time, phase):
    if time.monotonic() - start_time > TIME_LIMIT_SECONDS:
        raise TimeoutError(f"Exceeded time limit ({TIME_LIMIT_SECONDS}s) during {phase}")


def verify_linear_space_and_coloring(n, lines, colors, max_colors=None):
    """Verify from scratch that `lines` is a valid linear space on {0..n-1}
    and `colors` is a proper edge-colouring using {0..max_colors-1}."""
    if max_colors is None:
        max_colors = n
    if len(lines) != len(colors):
        raise LinearSpaceError(f"Line count {len(lines)} != color count {len(colors)}")
    seen_pairs = set()
    for idx, line in enumerate(lines):
        pts = sorted(set(line))
        if len(pts) != len(line):
            raise LinearSpaceError(f"Line {idx} has duplicate points: {line}")
        if len(pts) < 2:
            raise LinearSpaceError(f"Line {idx} has size < 2: {pts}")
        for p in pts:
            if not (0 <= p < n):
                raise LinearSpaceError(f"Line {idx} has out-of-range point {p} for n={n}")
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                pair = (pts[i], pts[j])
                if pair in seen_pairs:
                    raise LinearSpaceError(f"Pair {pair} covered by multiple lines")
                seen_pairs.add(pair)
    expected_pairs = n * (n - 1) // 2
    if len(seen_pairs) != expected_pairs:
        raise LinearSpaceError(
            f"Pair coverage incomplete: got {len(seen_pairs)}, expected {expected_pairs}"
        )

    used_at_pt = [set() for _ in range(n)]
    for idx, (line, c) in enumerate(zip(lines, colors)):
        if not isinstance(c, int) or not (0 <= c < max_colors):
            raise ColorClashError(f"Line {idx} has invalid color {c} (max {max_colors - 1})")
        for p in line:
            if c in used_at_pt[p]:
                raise ColorClashError(f"Color clash: point {p} sees color {c} twice (at line {idx})")
            used_at_pt[p].add(c)


def bipartite_max_matching(left_nodes, adj):
    """Kuhn's augmenting-path algorithm for maximum matching in a bipartite graph.
    adj[u] is a list of right-side neighbours of u in left_nodes.
    Returns (match_left, match_right) dicts."""
    match_right = {}
    match_left = {}

    def dfs(u, visited):
        for v in adj.get(u, ()):
            if v in visited:
                continue
            visited.add(v)
            if v not in match_right or dfs(match_right[v], visited):
                match_right[v] = u
                match_left[u] = v
                return True
        return False

    for u in left_nodes:
        dfs(u, set())
    return match_left, match_right


def mendelsohn_dulmage(left_nodes, right_nodes, edges, req_left, req_right):
    """Lemma 1: Given bipartite graph (left_nodes, right_nodes, edges), find a
    matching covering req_left U req_right, raising VerificationError if impossible."""
    req_left_set = set(req_left)
    req_right_set = set(req_right)
    adj_from_right = {v: [] for v in right_nodes}
    adj_from_left = {u: [] for u in left_nodes}
    for u, v in edges:
        if u in adj_from_left and v in adj_from_right:
            adj_from_left[u].append(v)
            adj_from_right[v].append(u)

    # M1: matching covering req_right (run Kuhn from req_right to left_nodes)
    adj_r_sub = {v: adj_from_right[v] for v in req_right_set}
    m1_r, m1_l = bipartite_max_matching(list(req_right_set), adj_r_sub)
    for v in req_right_set:
        if v not in m1_r:
            raise VerificationError(f"Hall condition failed for req_right (missing {v})")
    M1 = {(m1_r[v], v) for v in req_right_set}

    # M2: matching covering req_left (run Kuhn from req_left to right_nodes)
    adj_l_sub = {u: adj_from_left[u] for u in req_left_set}
    m2_l, m2_r = bipartite_max_matching(list(req_left_set), adj_l_sub)
    for u in req_left_set:
        if u not in m2_l:
            raise VerificationError(f"Hall condition failed for req_left (missing {u})")
    M2 = {(u, m2_l[u]) for u in req_left_set}

    # Symmetric difference M1 ^ M2 using tagged nodes ('L', u) and ('R', v)
    sym_adj = {}
    for u, v in M1:
        if (u, v) not in M2:
            lu, rv = ("L", u), ("R", v)
            sym_adj.setdefault(lu, []).append((rv, 1))
            sym_adj.setdefault(rv, []).append((lu, 1))
    for u, v in M2:
        if (u, v) not in M1:
            lu, rv = ("L", u), ("R", v)
            sym_adj.setdefault(lu, []).append((rv, 2))
            sym_adj.setdefault(rv, []).append((lu, 2))

    result = set(M1 & M2)
    visited = set()
    for start in list(sym_adj.keys()):
        if start in visited:
            continue
        # BFS/DFS component
        comp_nodes = []
        comp_edges_1 = []
        comp_edges_2 = []
        stack = [start]
        visited.add(start)
        while stack:
            x = stack.pop()
            comp_nodes.append(x)
            for y, src in sym_adj[x]:
                if x[0] == "L":
                    edge = (x[1], y[1])
                    if src == 1:
                        comp_edges_1.append(edge)
                    else:
                        comp_edges_2.append(edge)
                if y not in visited:
                    visited.add(y)
                    stack.append(y)
        # Check if any endpoint is in req_left \ V(M1)
        use_m2 = False
        for node in comp_nodes:
            if len(sym_adj[node]) == 1 and node[0] == "L":
                if node[1] in req_left_set and node[1] not in m1_l:
                    use_m2 = True
                    break
        result.update(comp_edges_2 if use_m2 else comp_edges_1)

    # Explicitly verify matching property and coverage
    used_l = set()
    used_r = set()
    for u, v in result:
        if u in used_l or v in used_r:
            raise VerificationError("Mendelsohn-Dulmage produced non-matching")
        used_l.add(u)
        used_r.add(v)
    if not req_left_set.issubset(used_l) or not req_right_set.issubset(used_r):
        raise VerificationError("Mendelsohn-Dulmage failed to cover required sets")
    return result


def konig_edge_coloring(left_nodes, right_nodes, edges, num_colors):
    """Lemma 2: Edge-colour a bipartite graph with max degree <= num_colors
    into {0..num_colors-1} by iteratively extracting matchings covering all
    maximum-degree vertices via Lemma 1."""
    rem_edges = set(edges)
    deg_l = {u: 0 for u in left_nodes}
    deg_r = {v: 0 for v in right_nodes}
    for u, v in rem_edges:
        deg_l[u] += 1
        deg_r[v] += 1
    for u, d in deg_l.items():
        if d > num_colors:
            raise VerificationError(f"Konig input left degree {d} > {num_colors}")
    for v, d in deg_r.items():
        if d > num_colors:
            raise VerificationError(f"Konig input right degree {d} > {num_colors}")

    coloring = {}
    for c in range(num_colors):
        d_cur = num_colors - c
        req_l = [u for u in left_nodes if deg_l[u] == d_cur]
        req_r = [v for v in right_nodes if deg_r[v] == d_cur]
        M = mendelsohn_dulmage(left_nodes, right_nodes, rem_edges, req_l, req_r)
        for u, v in M:
            coloring[(u, v)] = c
            rem_edges.remove((u, v))
            deg_l[u] -= 1
            deg_r[v] -= 1
    if rem_edges:
        raise VerificationError(f"Konig left {len(rem_edges)} edges uncolored")
    return coloring


def extend_theorem1(m, k, t, big_anchored, free_lines, col_big, col_free):
    """Constructive implementation of Theorem 1 (k >= m + t, t >= 0).
    E = {0..m-1}, lam = m, R = {m+1..m+t}, D_free = {m+t+1..k+m-1}.
    Never modifies col_big or col_free."""
    if m < 2 or t < 0 or k < m + t:
        raise VerificationError(f"Invalid parameters for Theorem 1: m={m}, k={k}, t={t}")
    n = k + m
    lam = m
    R_cols = list(range(m + 1, m + t + 1))

    V_q_E = [set() for _ in range(m)]
    U_a_E = [set() for _ in range(k)]
    A_r = {r: set() for r in R_cols}
    Q_r = {r: set() for r in R_cols}
    d_E = [0] * m
    d_R = [0] * m
    g_a = [0] * k
    covered = set()

    for (a, B), c in zip(big_anchored, col_big):
        g_a[a] += 1
        if 0 <= c < m:
            U_a_E[a].add(c)
            for q in B:
                V_q_E[q].add(c)
                d_E[q] += 1
                covered.add((a, q))
        elif c in A_r:
            A_r[c].add(a)
            for q in B:
                Q_r[c].add(q)
                d_R[q] += 1
                covered.add((a, q))
        else:
            raise VerificationError(f"Invalid big-line color {c} for m={m}, t={t}")

    for F, c in zip(free_lines, col_free):
        if not (0 <= c < m):
            raise VerificationError(f"Free line color {c} outside E={{0..{m-1}}}")
        for q in F:
            V_q_E[q].add(c)

    L_nodes = list(range(k))
    Q_nodes = list(range(m))
    G_edges = {(a, q) for a in L_nodes for q in Q_nodes if (a, q) not in covered}

    all_lines = [list(range(k))]
    all_cols = [lam]
    for F, c in zip(free_lines, col_free):
        all_lines.append([k + q for q in F])
        all_cols.append(c)
    for (a, B), c in zip(big_anchored, col_big):
        all_lines.append([a] + [k + q for q in B])
        all_cols.append(c)

    L0_rem = [a for a in L_nodes if g_a[a] == 0] if k == m + t else []

    # Step 0: M_E in H covering Q_E and up to m vertices of L0_rem
    m_q = []
    for q in Q_nodes:
        missing = [c for c in range(m) if c not in V_q_E[q]]
        if not missing:
            raise VerificationError(f"No missing E-color at q={q}")
        m_q.append(missing[0])

    H_edges = {(a, q) for (a, q) in G_edges if m_q[q] not in U_a_E[a]}
    Q_E = [q for q in Q_nodes if d_E[q] == 0]
    take0 = L0_rem[:m]
    M_E = mendelsohn_dulmage(L_nodes, Q_nodes, H_edges, take0, Q_E)
    covered_L0 = set()
    for a, q in M_E:
        all_lines.append([a, k + q])
        all_cols.append(m_q[q])
        G_edges.remove((a, q))
        if g_a[a] == 0:
            covered_L0.add(a)
    L0_rem = [a for a in L0_rem if a not in covered_L0]

    # Steps j = 1..t
    for j_idx, r in enumerate(R_cols):
        j = j_idx + 1
        rem_R_ge_j = R_cols[j_idx:]
        L_avail = [a for a in L_nodes if a not in A_r[r]]
        Q_avail = [q for q in Q_nodes if q not in Q_r[r]]
        L_avail_set = set(L_avail)
        Q_avail_set = set(Q_avail)
        Gj_edges = {(a, q) for (a, q) in G_edges if a in L_avail_set and q in Q_avail_set}

        deg_q = {q: 0 for q in Q_nodes}
        for _, q in G_edges:
            deg_q[q] += 1
        Q_crit = []
        for q in Q_avail:
            d_r_ge = sum(1 for r2 in rem_R_ge_j if q in Q_r[r2])
            val = deg_q[q] + d_r_ge
            if val > k - j:
                raise VerificationError(f"Step {j} invariant violated at q={q}: {val} > {k - j}")
            if val == k - j:
                Q_crit.append(q)

        take_j = L0_rem[: len(Q_avail)]
        M_j = mendelsohn_dulmage(L_avail, Q_avail, Gj_edges, take_j, Q_crit)
        covered_now = set()
        for a, q in M_j:
            all_lines.append([a, k + q])
            all_cols.append(r)
            G_edges.remove((a, q))
            covered_now.add(a)
        L0_rem = [a for a in L0_rem if a not in covered_now]

    if L0_rem:
        raise VerificationError(f"Uncovered L0 vertices after step t: {L0_rem}")

    rem_col = konig_edge_coloring(L_nodes, Q_nodes, G_edges, k - 1 - t)
    for (a, q), c in rem_col.items():
        all_lines.append([a, k + q])
        all_cols.append(m + t + 1 + c)

    verify_linear_space_and_coloring(n, all_lines, all_cols, max_colors=n)
    return all_lines, all_cols


def extend_theorem2(m, big_anchored, free_lines, col_big, col_free):
    """Constructive implementation of Theorem 2 (k = m - 1, m >= 3, chi'(H_bf) <= m).
    Returns (all_lines, all_cols, branch_tag, modified_flag)."""
    k = m - 1
    n = k + m
    if m < 3:
        raise VerificationError(f"Theorem 2 requires m >= 3, got m={m}")

    col_big = list(col_big)
    col_free = list(col_free)
    V_q = [set() for _ in range(m)]
    U_a = [set() for _ in range(k)]
    g_a = [0] * k
    d_q = [0] * m
    covered = set()

    for (a, B), c in zip(big_anchored, col_big):
        if not (0 <= c < m):
            raise VerificationError(f"Invalid color {c} for Theorem 2")
        g_a[a] += 1
        U_a[a].add(c)
        for q in B:
            V_q[q].add(c)
            d_q[q] += 1
            covered.add((a, q))
    for F, c in zip(free_lines, col_free):
        if not (0 <= c < m):
            raise VerificationError(f"Invalid color {c} for Theorem 2")
        for q in F:
            V_q[q].add(c)

    L_nodes = list(range(k))
    Q_nodes = list(range(m))
    G_edges = {(a, q) for a in L_nodes for q in Q_nodes if (a, q) not in covered}
    L0 = [a for a in L_nodes if g_a[a] == 0]
    Q0 = [q for q in Q_nodes if d_q[q] == 0]

    # Case 1: L0 == empty (fixed-colouring extension!)
    if not L0:
        lam = m
        all_lines = [list(range(k))]
        all_cols = [lam]
        for F, c in zip(free_lines, col_free):
            all_lines.append([k + q for q in F])
            all_cols.append(c)
        for (a, B), c in zip(big_anchored, col_big):
            all_lines.append([a] + [k + q for q in B])
            all_cols.append(c)

        m_q = [next(c for c in range(m) if c not in V_q[q]) for q in Q_nodes]
        H_edges = {(a, q) for (a, q) in G_edges if m_q[q] not in U_a[a]}
        M_E = mendelsohn_dulmage(L_nodes, Q_nodes, H_edges, [], Q0)
        for a, q in M_E:
            all_lines.append([a, k + q])
            all_cols.append(m_q[q])
            G_edges.remove((a, q))

        rem_col = konig_edge_coloring(L_nodes, Q_nodes, G_edges, k - 1)
        for (a, q), c in rem_col.items():
            all_lines.append([a, k + q])
            all_cols.append(m + 1 + c)
        verify_linear_space_and_coloring(n, all_lines, all_cols, max_colors=n)
        return all_lines, all_cols, "k=m-1,L0=0", False

    # Case 2: L0 != empty
    Q_big_by_c = [set() for _ in range(m)]
    for (a, B), c in zip(big_anchored, col_big):
        Q_big_by_c[c].update(B)
    # Also check Theorem 3(1) preference: if a color in Z0 has |B(lam)| <= m - |L0|,
    # pick it to avoid unnecessary recoloring; otherwise pick argmin |Q_lam^big|.
    B_by_c = [set() for _ in range(m)]
    for q in Q_nodes:
        miss = [c for c in range(m) if c not in V_q[q]]
        if len(miss) == 1:
            B_by_c[miss[0]].add(q)

    lam = None
    for c in range(m):
        if not Q_big_by_c[c] and len(B_by_c[c]) <= m - len(L0):
            lam = c
            break
    if lam is None:
        lam = min(range(m), key=lambda c: len(Q_big_by_c[c]))

    Q_lam_big = Q_big_by_c[lam]
    if len(Q_lam_big) > m - 1 - len(L0):
        raise VerificationError(
            f"Averaging bound failed: |Q_lam^big|={len(Q_lam_big)} > {m - 1 - len(L0)}"
        )

    B_lam = set(B_by_c[lam])
    matched_in_B = set()
    modified = False
    if len(B_lam) > m - len(L0):
        for idx, F in enumerate(free_lines):
            if all(q in B_lam and q not in matched_in_B for q in F):
                old_c = col_free[idx]
                col_free[idx] = lam
                modified = True
                for q in F:
                    V_q[q].remove(old_c)
                    V_q[q].add(lam)
                    matched_in_B.add(q)
    B_prime = B_lam - matched_in_B
    if len(B_prime) > m - len(L0):
        raise VerificationError(
            f"K_b counting bound failed: |B'|={len(B_prime)} > m - |L0| = {m - len(L0)}"
        )

    A_d0 = set()
    if Q_lam_big:
        d0 = m
        modified = True
        for idx, (a, B) in enumerate(big_anchored):
            if col_big[idx] == lam:
                col_big[idx] = d0
                A_d0.add(a)
                for q in B:
                    V_q[q].remove(lam)
                    V_q[q].add(d0)

    all_lines = [list(range(k))]
    all_cols = [lam]
    for F, c in zip(free_lines, col_free):
        all_lines.append([k + q for q in F])
        all_cols.append(c)
    for (a, B), c in zip(big_anchored, col_big):
        all_lines.append([a] + [k + q for q in B])
        all_cols.append(c)

    avail_Q = [q for q in Q_nodes if q not in B_prime]
    e_q = {}
    for q in avail_Q:
        cands = [c for c in range(m) if c != lam and c not in V_q[q]]
        if not cands:
            raise VerificationError(f"No available color in E\\{{lam}} at q={q}")
        e_q[q] = cands[0]

    if not Q_lam_big:
        branch_tag = "k=m-1,r=0,recolor_free" if modified else "k=m-1,r=0,fixed"
        for a, q in zip(L0, avail_Q):
            all_lines.append([a, k + q])
            all_cols.append(e_q[q])
            G_edges.remove((a, q))
        rem_col = konig_edge_coloring(L_nodes, Q_nodes, G_edges, k)
        for (a, q), c in rem_col.items():
            all_lines.append([a, k + q])
            all_cols.append(m + c)
    else:
        branch_tag = "k=m-1,r>=1"
        L_rem = [a for a in L_nodes if a not in A_d0]
        Q_rem = [q for q in Q_nodes if q not in Q_lam_big]
        L_rem_set = set(L_rem)
        Q_rem_set = set(Q_rem)
        G0_edges = {(a, q) for (a, q) in G_edges if a in L_rem_set and q in Q_rem_set}
        M0 = mendelsohn_dulmage(L_rem, Q_rem, G0_edges, L0, Q0)
        for a, q in M0:
            all_lines.append([a, k + q])
            all_cols.append(m)  # d0
            G_edges.remove((a, q))

        L0_set = set(L0)
        avail_Q_set = set(avail_Q)
        GE_edges = {(a, q) for (a, q) in G_edges if a in L0_set and q in avail_Q_set}
        M_E = mendelsohn_dulmage(L0, avail_Q, GE_edges, L0, [])
        for a, q in M_E:
            all_lines.append([a, k + q])
            all_cols.append(e_q[q])
            G_edges.remove((a, q))

        rem_col = konig_edge_coloring(L_nodes, Q_nodes, G_edges, k - 1)
        for (a, q), c in rem_col.items():
            all_lines.append([a, k + q])
            all_cols.append(m + 1 + c)

    verify_linear_space_and_coloring(n, all_lines, all_cols, max_colors=n)
    return all_lines, all_cols, branch_tag, modified


def standard_km_coloring(m):
    """Proper edge colouring of K_m into {0..m-2} (m even) or {0..m-1} (m odd)."""
    col = {}
    if m % 2 == 1:
        for i in range(m):
            for j in range(i + 1, m):
                col[(i, j)] = (i + j) % m
    else:
        for i in range(m - 1):
            col[(i, m - 1)] = i
            for t in range(1, m // 2):
                u = (i + t) % (m - 1)
                v = (i - t) % (m - 1)
                col[(min(u, v), max(u, v))] = i
    return col


def build_theorem3_obstruction(m):
    """Explicit Theorem 3(2) family for any even m >= 6, k = m - 1."""
    if m < 6 or m % 2 != 0:
        raise VerificationError(f"Theorem 3(2) requires even m >= 6, got {m}")
    k = m - 1
    col_km = standard_km_coloring(m)
    big_set = {}
    # Anchor 0 gets {0, m-1} (color 0) and {3, m-2} (color 1)
    big_set[(0, m - 1)] = 0
    big_set[(3, m - 2)] = 0
    # Anchors i-1 (i = 2..m-2) get {i, m-1} (color i)
    for i in range(2, m - 1):
        big_set[(i, m - 1)] = i - 1
    # Anchor m-2 is empty (L0 = {m-2})
    big_anchored, col_big = [], []
    free_lines, col_free = [], []
    for (u, v), c in sorted(col_km.items()):
        if (u, v) in big_set:
            big_anchored.append((big_set[(u, v)], (u, v)))
            col_big.append(c)
        else:
            free_lines.append((u, v))
            col_free.append(c)
    return big_anchored, free_lines, col_big, col_free


def check_fixed_extension_obstruction_by_counting(m, big_anchored, free_lines, col_big, col_free):
    """Elementary certificate that NO fixed-colouring extension exists:
    every color in {0..m-2} appears on a big line (blocking L) and at every q in Q,
    so any choice of c(L) forbids at least m colors on every edge at the empty anchor."""
    k = m - 1
    n = 2 * m - 1
    big_cols = set(col_big)
    used_q = [set() for _ in range(m)]
    g_a = [0] * k
    for (a, B), c in zip(big_anchored, col_big):
        g_a[a] += 1
        for q in B:
            used_q[q].add(c)
    for F, c in zip(free_lines, col_free):
        for q in F:
            used_q[q].add(c)
    empty_anchors = [a for a in range(k) if g_a[a] == 0]
    if not empty_anchors:
        raise VerificationError("Expected at least one empty anchor")
    common_q = set.intersection(*used_q)
    # Any valid color for L must avoid big_cols. If common_q <= big_cols and |common_q| >= m - 1,
    # then every edge at an empty anchor avoids common_q U {c(L)}, leaving <= n - (|common_q| + 1) colors.
    if not common_q.issubset(big_cols):
        raise VerificationError("Expected common_q subset of big_cols")
    max_avail = n - (len(common_q) + 1)
    if max_avail >= m:
        raise VerificationError("Counting obstruction did not trigger")
    raise FixedExtensionImpossibleError(
        f"Empty anchor has degree {m} but at most {max_avail} available colors for any c(L)"
    )


def fano_space_and_coloring():
    """Fano plane PG(2, 2) on {0..6} (m = 7) with proper 7-coloring."""
    lines = [
        (0, 1, 3),
        (1, 2, 4),
        (2, 3, 5),
        (3, 4, 6),
        (4, 5, 0),
        (5, 6, 1),
        (6, 0, 2),
    ]
    return [tuple(sorted(L)) for L in lines], list(range(7))


def ag23_space_and_coloring():
    """Affine plane AG(2, 3) on {0..8} (m = 9) with 4 parallel classes (4-colored)."""
    lines = [
        (0, 1, 2), (3, 4, 5), (6, 7, 8),  # class 0
        (0, 3, 6), (1, 4, 7), (2, 5, 8),  # class 1
        (0, 4, 8), (1, 5, 6), (2, 3, 7),  # class 2
        (0, 5, 7), (1, 3, 8), (2, 4, 6),  # class 3
    ]
    cols = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3]
    return lines, cols


def main():
    start_time = time.monotonic()
    rng = random.Random(20261228)
    witnesses = []
    branch_counts = {}
    log_lines = []

    def checkpoint(msg):
        elapsed = time.monotonic() - start_time
        line = f"[{elapsed:5.2f}s] {msg}"
        print(line, flush=True)
        log_lines.append(line)

    checkpoint("Starting constructive verification of Theorems 1, 2, and 3.")

    # 1. Exhaustive small-order test: ALL g_a <= 1 anchorings on m = 3 points (k = 2, 3, 4)
    small_count = 0
    # m = 3: two linear spaces on {0,1,2}: K_3 and single 3-line
    m3_spaces = [
        ([(0, 1), (0, 2), (1, 2)], [0, 1, 2]),
        ([(0, 1, 2)], [0]),
    ]
    for lines_Q, col_Q in m3_spaces:
        for k in (2, 3, 4):
            # All assignments of each line of S_Q to None (free) or an anchor in 0..k-1 (injective -> g_a <= 1)
            def rec_assign(idx, used_a, cur_big, cur_cb, cur_free, cur_cf):
                nonlocal small_count
                if idx == len(lines_Q):
                    if k == 2:
                        _, _, tag, mod = extend_theorem2(3, cur_big, cur_free, cur_cb, cur_cf)
                        if mod:
                            raise VerificationError("Theorem 3(1) violated: g_a <= 1 modified coloring!")
                    else:
                        extend_theorem1(3, k, 0, cur_big, cur_free, cur_cb, cur_cf)
                        tag = "k>=m,t=0"
                    branch_counts[tag] = branch_counts.get(tag, 0) + 1
                    small_count += 1
                    return
                rec_assign(idx + 1, used_a, cur_big, cur_cb, cur_free + [lines_Q[idx]], cur_cf + [col_Q[idx]])
                for a in range(k):
                    if a not in used_a:
                        rec_assign(
                            idx + 1,
                            used_a | {a},
                            cur_big + [(a, lines_Q[idx])],
                            cur_cb + [col_Q[idx]],
                            cur_free,
                            cur_cf,
                        )

            rec_assign(0, set(), [], [], [], [])
    checkpoint(f"Exhaustive m=3 (k=2,3,4, all g_a<=1 anchorings): {small_count} spaces passed.")

    # 2. Structured geometric spaces: Fano plane (m=7) and AG(2,3) (m=9) and n=15 frontier (m=8, k=7)!
    # 2a. n=15 frontier (m=8, k=7) with g_a <= 1 AND d(q) = 0 vertices (violating Varadarajan Thm 3.7(ii)!)
    col_k8 = standard_km_coloring(8)  # 7-colored
    # Put 5 pairs inside {2..7} at anchors 0..4, leave q=0,1 with d(q)=0 and anchors 5,6 empty
    chosen_n15 = [(2, 3), (4, 5), (6, 7), (2, 4), (3, 5)]
    big_15, cb_15, free_15, cf_15 = [], [], [], []
    for (u, v), c in sorted(col_k8.items()):
        if (u, v) in chosen_n15:
            big_15.append((chosen_n15.index((u, v)), (u, v)))
            cb_15.append(c)
        else:
            free_15.append((u, v))
            cf_15.append(c)
    lines_15, cols_15, tag_15, mod_15 = extend_theorem2(8, big_15, free_15, cb_15, cf_15)
    if mod_15:
        raise VerificationError("Expected fixed-coloring extension for g_a <= 1 at (m=8, k=7)")
    branch_counts[tag_15] = branch_counts.get(tag_15, 0) + 1
    witnesses.append({
        "name": "positive_control_n15_m8_k7_ga_le_1_with_d0",
        "theorem": "Theorem 2 + Corollary 1",
        "m": 8, "k": 7, "t": 0, "n": 15,
        "lines": lines_15, "colors": cols_15,
        "branch": tag_15, "modified": mod_15,
    })

    # 2b. Fano plane (m=7) at k=6 (Theorem 2, L0=0) and k=7 (Theorem 1, t=0)
    fano_lines, fano_cols = fano_space_and_coloring()
    for k_fano in (6, 7):
        big_f = [(a, fano_lines[a]) for a in range(k_fano)]
        cb_f = [fano_cols[a] for a in range(k_fano)]
        free_f = [fano_lines[i] for i in range(k_fano, 7)]
        cf_f = [fano_cols[i] for i in range(k_fano, 7)]
        if k_fano == 6:
            lf, cf, tag, mod = extend_theorem2(7, big_f, free_f, cb_f, cf_f)
        else:
            lf, cf = extend_theorem1(7, 7, 0, big_f, free_f, cb_f, cf_f)
            tag, mod = "k>=m,t=0", False
        branch_counts[tag] = branch_counts.get(tag, 0) + 1
        witnesses.append({
            "name": f"fano_m7_k{k_fano}",
            "theorem": "Theorem 2" if k_fano == 6 else "Theorem 1",
            "m": 7, "k": k_fano, "t": 0, "n": 7 + k_fano,
            "lines": lf, "colors": cf, "branch": tag, "modified": mod,
        })

    # 2c. AG(2,3) (m=9) packed as 4 parallel classes at 4 anchors -> 8 clashing big blocks (t = 8 repair colors),
    # k = m + t = 17 (note |L0| = 13 > m = 9, testing multi-step L0 covering in Theorem 1!)
    ag_lines, ag_cols = ag23_space_and_coloring()
    # Keep 1 line per parallel class in E={0..3}, put the other 2 per class in R={10..17} (pairwise intersecting -> 8 colors!)
    big_ag, cb_ag = [], []
    next_r = 10  # m+1 = 10
    for cls in range(4):
        for j in range(3):
            line = ag_lines[cls * 3 + j]
            if j == 0:
                big_ag.append((cls, line))
                cb_ag.append(cls)
            else:
                big_ag.append((cls, line))
                cb_ag.append(next_r)
                next_r += 1
    l_ag, c_ag = extend_theorem1(9, 17, 8, big_ag, [], cb_ag, [])
    branch_counts["k=m+t,AG23_L0>m"] = 1
    witnesses.append({
        "name": "ag23_m9_k17_t8_L0_gt_m",
        "theorem": "Theorem 1",
        "m": 9, "k": 17, "t": 8, "n": 26,
        "lines": l_ag, "colors": c_ag, "branch": "k=m+t,AG23_L0>m", "modified": False,
    })
    checkpoint("Structured geometric cases (n=15 frontier, Fano m=7, AG(2,3) m=9 t=8 |L0|=13>m) passed.")

    # 3. Explicitly engineered Theorem 2 Subcase 2b (k=m-1, L0>=1, r>=1, Z0=empty!) across m=6..10
    sub2b_count = 0
    for m in (6, 7, 8, 9, 10):
        k = m - 1
        col_km = standard_km_coloring(m)
        for trial in range(40):
            check_time(start_time, "Theorem 2 Subcase 2b stress")
            c_map = dict(col_km)
            if m % 2 == 0:
                # Recolor a random matching of size m//2 to color m-1 so ALL m colors appear
                used_v = set()
                edges_list = list(c_map.keys())
                rng.shuffle(edges_list)
                for u, v in edges_list:
                    if u not in used_v and v not in used_v:
                        c_map[(u, v)] = m - 1
                        used_v.add(u)
                        used_v.add(v)
            # Pack edges into anchors 0..k-2 (leaving anchor k-1 empty!) trying to cover ALL m colors on big lines
            active = k - 1
            anchor_pts = [set() for _ in range(active)]
            anchor_cols = [set() for _ in range(active)]
            by_col = {c: [] for c in range(m)}
            for e, c in c_map.items():
                by_col[c].append(e)
            big_a, cb_a = [], []
            used_edges = set()
            # First place at least one edge of EVERY color 0..m-1
            for c in range(m):
                edges_c = list(by_col[c])
                rng.shuffle(edges_c)
                for u, v in edges_c:
                    avail = [a for a in range(active) if u not in anchor_pts[a] and v not in anchor_pts[a] and c not in anchor_cols[a]]
                    if avail:
                        a = rng.choice(avail)
                        anchor_pts[a].add(u)
                        anchor_pts[a].add(v)
                        anchor_cols[a].add(c)
                        big_a.append((a, (u, v)))
                        cb_a.append(c)
                        used_edges.add((u, v))
                        break
            # Optionally add more big edges
            rem = [e for e in c_map if e not in used_edges]
            rng.shuffle(rem)
            for u, v in rem:
                if rng.random() < 0.35:
                    c = c_map[(u, v)]
                    avail = [a for a in range(active) if u not in anchor_pts[a] and v not in anchor_pts[a] and c not in anchor_cols[a]]
                    if avail:
                        a = rng.choice(avail)
                        anchor_pts[a].add(u)
                        anchor_pts[a].add(v)
                        anchor_cols[a].add(c)
                        big_a.append((a, (u, v)))
                        cb_a.append(c)
                        used_edges.add((u, v))
            free_a, cf_a = [], []
            for e, c in c_map.items():
                if e not in used_edges:
                    free_a.append(e)
                    cf_a.append(c)
            lines_res, cols_res, tag, mod = extend_theorem2(m, big_a, free_a, cb_a, cf_a)
            branch_counts[tag] = branch_counts.get(tag, 0) + 1
            if tag == "k=m-1,r>=1":
                sub2b_count += 1
                if sub2b_count <= 3:
                    witnesses.append({
                        "name": f"thm2_subcase2b_m{m}_k{k}_ex{sub2b_count}",
                        "theorem": "Theorem 2 (Subcase 2b)",
                        "m": m, "k": k, "t": 0, "n": m + k,
                        "lines": lines_res, "colors": cols_res,
                        "branch": tag, "modified": mod,
                    })
    if sub2b_count == 0:
        raise VerificationError("Failed to exercise Theorem 2 Subcase 2b (k=m-1, r>=1)!")
    checkpoint(f"Engineered Theorem 2 Subcase 2b stress tests passed ({sub2b_count} instances hit r>=1).")

    # 4. Random stress tests for Theorem 1 (t >= 0, k = m + t and m + t + 1) across m = 4..9
    thm1_count = 0
    thm1_L0_gt_m = 0
    for m in (4, 5, 6, 7, 8, 9):
        col_km = standard_km_coloring(m)
        for trial in range(40):
            check_time(start_time, "Theorem 1 stress")
            num_active = rng.randint(1, m)
            anchor_pts = [set() for _ in range(num_active)]
            big_by_a = [[] for _ in range(num_active)]
            free_l, cf_l = [], []
            edges_list = list(col_km.keys())
            rng.shuffle(edges_list)
            for u, v in edges_list:
                if rng.random() < 0.7:
                    avail = [a for a in range(num_active) if u not in anchor_pts[a] and v not in anchor_pts[a]]
                    if avail:
                        c0 = col_km[(u, v)]
                        clash = [a for a in avail if any(col_km[b] == c0 for b in big_by_a[a])]
                        a = rng.choice(clash) if (clash and rng.random() < 0.8) else rng.choice(avail)
                        anchor_pts[a].add(u)
                        anchor_pts[a].add(v)
                        big_by_a[a].append((u, v))
                        continue
                free_l.append((u, v))
                cf_l.append(col_km[(u, v)])
            big_a, cb_a, repaired = [], [], []
            for a in range(num_active):
                seen = set()
                for b in big_by_a[a]:
                    c = col_km[b]
                    if c not in seen:
                        seen.add(c)
                        big_a.append((a, b))
                        cb_a.append(c)
                    else:
                        repaired.append((a, b))
            rep_a = [set() for _ in range(num_active)]
            rep_q = [set() for _ in range(m)]
            t = 0
            for a, b in repaired:
                c = m + 1
                while c in rep_a[a] or any(c in rep_q[q] for q in b):
                    c += 1
                rep_a[a].add(c)
                for q in b:
                    rep_q[q].add(c)
                big_a.append((a, b))
                cb_a.append(c)
                if c - m > t:
                    t = c - m
            k = m + t + (0 if trial % 3 != 0 else 1)
            active_nonempty = sum(1 for a in range(num_active) if big_by_a[a])
            if k == m + t and k - active_nonempty > m:
                thm1_L0_gt_m += 1
            lines_res, cols_res = extend_theorem1(m, k, t, big_a, free_l, cb_a, cf_l)
            tag = f"thm1_t{t}_exact" if k == m + t else f"thm1_t{t}_slack"
            branch_counts[tag] = branch_counts.get(tag, 0) + 1
            thm1_count += 1
            if m == 6 and t >= 2 and k == m + t and len(witnesses) < 12:
                witnesses.append({
                    "name": f"thm1_m{m}_k{k}_t{t}_trial{trial}",
                    "theorem": "Theorem 1",
                    "m": m, "k": k, "t": t, "n": m + k,
                    "lines": lines_res, "colors": cols_res,
                    "branch": tag, "modified": False,
                })
    checkpoint(f"Theorem 1 stress tests passed: {thm1_count} instances (|L0|>m exercised {thm1_L0_gt_m} times).")

    # 5. Theorem 3(2) sharpness family for ALL even m = 6, 8, 10, 12, 14, 16, 18, 20
    thm3_witnesses = []
    for m in range(6, 22, 2):
        check_time(start_time, f"Theorem 3(2) m={m}")
        big_3, free_3, cb_3, cf_3 = build_theorem3_obstruction(m)
        # Negative check: fixed extension must be rejected by counting obstruction
        rejected_ok = False
        try:
            check_fixed_extension_obstruction_by_counting(m, big_3, free_3, cb_3, cf_3)
        except FixedExtensionImpossibleError:
            rejected_ok = True
        if not rejected_ok:
            raise VerificationError(f"Theorem 3(2) obstruction check failed to reject m={m}!")
        # Positive check: Theorem 2 MUST color S with 2m - 1 colors (via free-line recoloring!)
        lines_3, cols_3, tag_3, mod_3 = extend_theorem2(m, big_3, free_3, cb_3, cf_3)
        if not mod_3:
            raise VerificationError(f"Theorem 3(2) expected modification at m={m}!")
        branch_counts[tag_3] = branch_counts.get(tag_3, 0) + 1
        if m <= 12:
            thm3_witnesses.append({
                "name": f"thm3_sharpness_m{m}_k{m-1}",
                "m": m, "k": m - 1, "n": 2 * m - 1,
                "big_anchored": [[a, list(B)] for a, B in big_3],
                "col_big": cb_3,
                "free_lines": [list(F) for F in free_3],
                "col_free": cf_3,
                "repaired_lines": lines_3,
                "repaired_colors": cols_3,
            })
    checkpoint("Theorem 3(2) infinite obstruction family verified for all even m = 6..20.")

    # 6. Explicit Negative Controls (MUST fail for the exact right reason!)
    # Negative Control A: Tampered coloring (introduce a color clash at a point)
    tampered_cols = list(cols_15)
    # Find two distinct lines sharing point 0 and give them the same color
    p0_lines = [i for i, L in enumerate(lines_15) if 0 in L]
    tampered_cols[p0_lines[1]] = tampered_cols[p0_lines[0]]
    neg_a_ok = False
    try:
        verify_linear_space_and_coloring(15, lines_15, tampered_cols, max_colors=15)
    except ColorClashError:
        neg_a_ok = True
    if not neg_a_ok:
        raise VerificationError("Negative Control A failed: tampered coloring was NOT rejected!")

    # Negative Control B: Incomplete linear space (drop one crossing 2-line)
    neg_b_ok = False
    try:
        verify_linear_space_and_coloring(15, lines_15[:-1], cols_15[:-1], max_colors=15)
    except LinearSpaceError:
        neg_b_ok = True
    if not neg_b_ok:
        raise VerificationError("Negative Control B failed: incomplete linear space was NOT rejected!")

    # Negative Control C: Color range violation (using n+1 colors / color index n)
    bad_range_cols = list(cols_15)
    bad_range_cols[0] = 15
    neg_c_ok = False
    try:
        verify_linear_space_and_coloring(15, lines_15, bad_range_cols, max_colors=15)
    except ColorClashError:
        neg_c_ok = True
    if not neg_c_ok:
        raise VerificationError("Negative Control C failed: out-of-range color was NOT rejected!")

    checkpoint("All 3 negative controls rejected for the exact expected reasons.")

    # Write witness certificates and summary checkpoint
    os.makedirs("certificates", exist_ok=True)
    os.makedirs("logs", exist_ok=True)
    cert_path = os.path.join("certificates", "witnesses.json")
    payload = {
        "summary": {
            "small_exhaustive_m3": small_count,
            "thm2_subcase2b_count": sub2b_count,
            "thm1_stress_count": thm1_count,
            "thm1_L0_gt_m_count": thm1_L0_gt_m,
            "thm3_even_m_checked": list(range(6, 22, 2)),
            "branch_counts": branch_counts,
            "elapsed_seconds": round(time.monotonic() - start_time, 3),
        },
        "witnesses": witnesses,
        "theorem3_obstructions": thm3_witnesses,
    }
    with open(cert_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)

    with open(os.path.join("logs", "verify_constructive.log"), "w", encoding="utf-8") as f:
        f.write("\n".join(log_lines) + "\n")

    checkpoint(f"DONE. Wrote {len(witnesses)} coloring witnesses + {len(thm3_witnesses)} Theorem 3 obstructions to {cert_path}.")


if __name__ == "__main__":
    main()
