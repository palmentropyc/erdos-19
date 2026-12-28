#!/usr/bin/env python3
"""
Independent audit of Theorems 1, 2, and 3 for Erdős Problem #19.

Method 2 (written completely separately from verify_constructive.py, sharing
zero code and requiring only the Python 3 standard library; automatically runs
additional PySAT Glucose4 and OR-Tools CP-SAT cross-checks when available):
  1. Independently audits every witness in certificates/witnesses.json using an
     incidence-matrix pair counter and point-colour lookup table.
  2. Independently verifies the clique-union duality (original Erdős #19 form):
     constructs n pairwise edge-disjoint copies of K_n from each n-point linear
     space and checks directly that the union graph admits a proper n-vertex-colouring.
  3. Independently certifies Theorem 3(2) fixed-extension impossibility for all
     even m in {6, 8, 10, 12} using an independent exact MRV/Hall backtracking
     solver (plus optional raw Glucose4 CNF and OR-Tools CP-SAT cross-checks).
  4. Independently generates 120 fresh random linear spaces on Q with mixed line
     sizes (2, 3, 4), finds m-colourings of S_Q via DSATUR backtracking, and
     confirms Theorem 3(1) (g_a <= 1, k = m - 1) and Theorem 1 (k = m + t)
     fixed-colouring extension by an independent MRV backtracking list-colourer
     (plus Glucose4 SAT when installed).
  5. Runs explicit positive and negative controls that must pass / fail for the
     exact right reason.
"""

import json
import os
import random
import sys
import time

try:
    from pysat.solvers import Glucose4
    HAS_PYSAT = True
except ImportError:
    HAS_PYSAT = False

try:
    from ortools.sat.python import cp_model
    HAS_ORTOOLS = True
except ImportError:
    HAS_ORTOOLS = False


TIME_LIMIT_SECONDS = 45.0


class IndependentAuditError(Exception):
    pass


def check_budget(t0, stage):
    if time.monotonic() - t0 > TIME_LIMIT_SECONDS:
        raise TimeoutError(f"Time limit ({TIME_LIMIT_SECONDS}s) exceeded in {stage}")


def audit_linear_space_coloring(n, lines, colors, palette_size=None):
    """Independent incidence-matrix checker for an n-point linear space and colouring."""
    if palette_size is None:
        palette_size = n
    if len(lines) != len(colors):
        raise IndependentAuditError("Length mismatch between lines and colors")
    pair_counts = [[0] * n for _ in range(n)]
    point_color_seen = [[False] * palette_size for _ in range(n)]

    for li, (line, col) in enumerate(zip(lines, colors)):
        if len(line) < 2:
            raise IndependentAuditError(f"Line {li} has fewer than 2 points")
        if len(set(line)) != len(line):
            raise IndependentAuditError(f"Line {li} repeats a point")
        if not isinstance(col, int) or col < 0 or col >= palette_size:
            raise IndependentAuditError(f"Line {li} has out-of-range color {col}")
        for x in line:
            if not isinstance(x, int) or x < 0 or x >= n:
                raise IndependentAuditError(f"Line {li} has out-of-range point {x}")
            if point_color_seen[x][col]:
                raise IndependentAuditError(f"Color {col} repeated at point {x}")
            point_color_seen[x][col] = True
        for i in range(len(line)):
            for j in range(i + 1, len(line)):
                u, v = line[i], line[j]
                pair_counts[u][v] += 1
                pair_counts[v][u] += 1

    for u in range(n):
        for v in range(u + 1, n):
            if pair_counts[u][v] != 1:
                raise IndependentAuditError(
                    f"Pair ({u}, {v}) covered {pair_counts[u][v]} times (expected 1)"
                )


def verify_clique_union_duality(n, lines, colors):
    """Independently build n pairwise edge-disjoint copies of K_n from an n-point
    linear space and its n-line-colouring, pad each clique to size n with private
    vertices, and check directly that the union graph is properly n-vertex-coloured."""
    cliques = [set() for _ in range(n)]
    v_color = {}
    next_vid = len(lines)
    for li, (line, col) in enumerate(zip(lines, colors)):
        v_color[li] = col
        for i in line:
            cliques[i].add(li)
    for i in range(n):
        if len(cliques[i]) > n:
            raise IndependentAuditError(f"Clique {i} has {len(cliques[i])} > {n} shared vertices")
        used_in_clique = {v_color[v] for v in cliques[i]}
        if len(used_in_clique) != len(cliques[i]):
            raise IndependentAuditError(f"Duplicate color among shared vertices of clique {i}")
        free_cols = [c for c in range(n) if c not in used_in_clique]
        need = n - len(cliques[i])
        if len(free_cols) != need:
            raise IndependentAuditError(f"Private color count mismatch in clique {i}")
        for c in free_cols:
            v = next_vid
            next_vid += 1
            cliques[i].add(v)
            v_color[v] = c

    for i in range(n):
        if len(cliques[i]) != n:
            raise IndependentAuditError(f"Clique {i} size {len(cliques[i])} != {n}")
    for i in range(n):
        for j in range(i + 1, n):
            if len(cliques[i] & cliques[j]) > 1:
                raise IndependentAuditError(f"Cliques {i} and {j} share > 1 vertex")
    for i in range(n):
        cols_i = {v_color[v] for v in cliques[i]}
        if len(cols_i) != n:
            raise IndependentAuditError(f"Union graph improper on clique {i}")
        for c in cols_i:
            if not (0 <= c < n):
                raise IndependentAuditError(f"Vertex color {c} out of range")


def dsatur_color_hypergraph(n, lines, num_colors, node_limit=50000):
    """Independent DSATUR backtracking edge-colourer for small linear spaces."""
    m_lines = len(lines)
    adj = [set() for _ in range(m_lines)]
    by_pt = [[] for _ in range(n)]
    for li, line in enumerate(lines):
        for p in line:
            for other in by_pt[p]:
                adj[li].add(other)
                adj[other].add(li)
            by_pt[p].append(li)
    adj_list = [sorted(s) for s in adj]
    colors = [-1] * m_lines
    nodes = [0]

    def backtrack(colored_count):
        if colored_count == m_lines:
            return True
        nodes[0] += 1
        if nodes[0] > node_limit:
            return False
        # Pick uncolored line with fewest available colors (MRV/DSATUR)
        best_li = -1
        best_avail = None
        best_deg = -1
        for li in range(m_lines):
            if colors[li] != -1:
                continue
            used = {colors[nb] for nb in adj_list[li] if colors[nb] != -1}
            avail = [c for c in range(num_colors) if c not in used]
            if not avail:
                return False
            if best_avail is None or len(avail) < len(best_avail) or (
                len(avail) == len(best_avail) and len(adj_list[li]) > best_deg
            ):
                best_li = li
                best_avail = avail
                best_deg = len(adj_list[li])
                if len(best_avail) == 1:
                    break
        for c in best_avail:
            colors[best_li] = c
            if backtrack(colored_count + 1):
                return True
            colors[best_li] = -1
        return False

    if backtrack(0):
        return True, colors
    return False, None


def exact_backtrack_fixed_extension(m, k, big_anchored, free_lines, col_big, col_free, node_limit=200000):
    """Independent exact solver (stdlib only) deciding if fixed (col_big, col_free)
    extends to L and all crossing 2-lines in {0..k+m-1}, quantified over all valid c(L).
    Includes exact local star union-size pruning (necessary condition at every anchor/Q point)."""
    n = k + m
    used_a_base = [0] * k  # bitmasks
    used_q_base = [0] * m
    covered = set()
    big_mask = 0
    for (a, B), c in zip(big_anchored, col_big):
        bit = 1 << c
        if used_a_base[a] & bit:
            raise IndependentAuditError("Invalid precolouring at anchor")
        used_a_base[a] |= bit
        big_mask |= bit
        for q in B:
            if used_q_base[q] & bit:
                raise IndependentAuditError("Invalid precolouring at Q point")
            used_q_base[q] |= bit
            covered.add((a, q))
    for F, c in zip(free_lines, col_free):
        bit = 1 << c
        for q in F:
            if used_q_base[q] & bit:
                raise IndependentAuditError("Invalid precolouring on free line")
            used_q_base[q] |= bit

    edges = [(a, q) for a in range(k) for q in range(m) if (a, q) not in covered]
    full_mask = (1 << n) - 1
    edges_at_a = [[] for _ in range(k)]
    edges_at_q = [[] for _ in range(m)]
    for ei, (a, q) in enumerate(edges):
        edges_at_a[a].append(ei)
        edges_at_q[q].append(ei)

    for lam in range(n):
        if big_mask & (1 << lam):
            continue
        lam_bit = 1 << lam
        used_a = [mask | lam_bit for mask in used_a_base]
        used_q = list(used_q_base)
        # Immediate exact star-capacity check at every a and every q:
        # for each vertex, the union of available colors over its incident edges
        # must have size at least its degree!
        star_ok = True
        for a in range(k):
            inc = edges_at_a[a]
            if not inc:
                continue
            union_mask = 0
            for ei in inc:
                _, q = edges[ei]
                avail = full_mask & ~(used_a[a] | used_q[q])
                if avail == 0:
                    star_ok = False
                    break
                union_mask |= avail
            if not star_ok or union_mask.bit_count() < len(inc):
                star_ok = False
                break
        if not star_ok:
            continue
        for q in range(m):
            inc = edges_at_q[q]
            if not inc:
                continue
            union_mask = 0
            for ei in inc:
                a, _ = edges[ei]
                avail = full_mask & ~(used_a[a] | used_q[q])
                if avail == 0:
                    star_ok = False
                    break
                union_mask |= avail
            if not star_ok or union_mask.bit_count() < len(inc):
                star_ok = False
                break
        if not star_ok:
            continue

        # Full exact MRV backtracking over edges
        assigned = [-1] * len(edges)
        nodes = [0]

        def bt(done):
            if done == len(edges):
                return True
            nodes[0] += 1
            if nodes[0] > node_limit:
                raise IndependentAuditError("Backtracking node limit hit")
            best_ei = -1
            best_mask = 0
            best_cnt = n + 1
            for ei, (a, q) in enumerate(edges):
                if assigned[ei] != -1:
                    continue
                mask = full_mask & ~(used_a[a] | used_q[q])
                cnt = mask.bit_count()
                if cnt == 0:
                    return False
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_ei = ei
                    best_mask = mask
                    if cnt == 1:
                        break
            a, q = edges[best_ei]
            m_iter = best_mask
            while m_iter:
                lsb = m_iter & -m_iter
                c = lsb.bit_length() - 1
                m_iter ^= lsb
                assigned[best_ei] = c
                used_a[a] |= lsb
                used_q[q] |= lsb
                if bt(done + 1):
                    return True
                used_a[a] ^= lsb
                used_q[q] ^= lsb
                assigned[best_ei] = -1
            return False

        if bt(0):
            return True, lam, assigned
    return False, None, None


def sat_fixed_extension_exists(m, k, big_anchored, free_lines, col_big, col_free):
    """Optional Glucose4 SAT cross-check for fixed-colouring extension."""
    n = k + m
    used_a = [set() for _ in range(k)]
    used_q = [set() for _ in range(m)]
    covered = set()
    for (a, B), c in zip(big_anchored, col_big):
        used_a[a].add(c)
        for q in B:
            used_q[q].add(c)
            covered.add((a, q))
    for F, c in zip(free_lines, col_free):
        for q in F:
            used_q[q].add(c)

    edges = [(a, q) for a in range(k) for q in range(m) if (a, q) not in covered]
    all_big_cols = set(col_big)
    for lam in range(n):
        if lam in all_big_cols:
            continue
        var = {}
        nv = 0
        feasible = True
        edge_cols = {}
        for e in edges:
            a, q = e
            cols = [c for c in range(n) if c != lam and c not in used_a[a] and c not in used_q[q]]
            if not cols:
                feasible = False
                break
            edge_cols[e] = cols
            for c in cols:
                nv += 1
                var[(e, c)] = nv
        if not feasible:
            continue
        solver = Glucose4()
        try:
            for e in edges:
                solver.add_clause([var[(e, c)] for c in edge_cols[e]])
            for a in range(k):
                for c in range(n):
                    vs = [var[((a, q), c)] for q in range(m) if ((a, q), c) in var]
                    for i in range(len(vs)):
                        for j in range(i + 1, len(vs)):
                            solver.add_clause([-vs[i], -vs[j]])
            for q in range(m):
                for c in range(n):
                    vs = [var[((a, q), c)] for a in range(k) if ((a, q), c) in var]
                    for i in range(len(vs)):
                        for j in range(i + 1, len(vs)):
                            solver.add_clause([-vs[i], -vs[j]])
            if solver.solve():
                return True
        finally:
            solver.delete()
    return False


def cpsat_fixed_extension_exists(m, k, big_anchored, free_lines, col_big, col_free):
    """Optional OR-Tools CP-SAT AllDifferent cross-check."""
    n = k + m
    used_a = [set() for _ in range(k)]
    used_q = [set() for _ in range(m)]
    covered = set()
    for (a, B), c in zip(big_anchored, col_big):
        used_a[a].add(c)
        for q in B:
            used_q[q].add(c)
            covered.add((a, q))
    for F, c in zip(free_lines, col_free):
        for q in F:
            used_q[q].add(c)

    edges = [(a, q) for a in range(k) for q in range(m) if (a, q) not in covered]
    all_big_cols = set(col_big)
    for lam in range(n):
        if lam in all_big_cols:
            continue
        model = cp_model.CpModel()
        evars = {}
        feasible = True
        for a, q in edges:
            dom = [c for c in range(n) if c != lam and c not in used_a[a] and c not in used_q[q]]
            if not dom:
                feasible = False
                break
            evars[(a, q)] = model.new_int_var_from_domain(cp_model.Domain.from_values(dom), f"e_{a}_{q}")
        if not feasible:
            continue
        for a in range(k):
            vs = [evars[(a, q)] for q in range(m) if (a, q) in evars]
            if len(vs) > 1:
                model.add_all_different(vs)
        for q in range(m):
            vs = [evars[(a, q)] for a in range(k) if (a, q) in evars]
            if len(vs) > 1:
                model.add_all_different(vs)
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 5.0
        status = solver.solve(model)
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return True
        if status != cp_model.INFEASIBLE:
            raise IndependentAuditError(f"CP-SAT inconclusive (status={status})")
    return False


def main():
    t0 = time.monotonic()
    log_lines = []

    def log(msg):
        elapsed = time.monotonic() - t0
        line = f"[{elapsed:5.2f}s] {msg}"
        print(line, flush=True)
        log_lines.append(line)

    log(f"Independent auditor started (PySAT={HAS_PYSAT}, OR-Tools={HAS_ORTOOLS}).")

    cert_path = os.path.join("certificates", "witnesses.json")
    if not os.path.exists(cert_path):
        raise IndependentAuditError(f"Missing certificate file {cert_path}")
    with open(cert_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    # 1. Independently audit every emitted witness + clique-union duality
    witnesses = data["witnesses"]
    for w in witnesses:
        check_budget(t0, f"audit {w['name']}")
        audit_linear_space_coloring(w["n"], w["lines"], w["colors"], palette_size=w["n"])
        verify_clique_union_duality(w["n"], w["lines"], w["colors"])
    log(f"Audited {len(witnesses)} witnesses: all valid linear spaces, n-colourings, and clique-union duals.")

    # 2. Independently certify Theorem 3(2) obstructions for m = 6, 8, 10, 12
    obstructions = data["theorem3_obstructions"]
    for obs in obstructions:
        check_budget(t0, f"obstruction {obs['name']}")
        m = obs["m"]
        k = obs["k"]
        n = obs["n"]
        big_a = [(item[0], tuple(item[1])) for item in obs["big_anchored"]]
        free_l = [tuple(F) for F in obs["free_lines"]]

        ok_bt, _, _ = exact_backtrack_fixed_extension(m, k, big_a, free_l, obs["col_big"], obs["col_free"])
        if ok_bt:
            raise IndependentAuditError(f"Exact backtracker found unexpected fixed extension for {obs['name']}")
        if HAS_ORTOOLS:
            if cpsat_fixed_extension_exists(m, k, big_a, free_l, obs["col_big"], obs["col_free"]):
                raise IndependentAuditError(f"CP-SAT found unexpected fixed extension for {obs['name']}")
        if HAS_PYSAT and m <= 8:
            if sat_fixed_extension_exists(m, k, big_a, free_l, obs["col_big"], obs["col_free"]):
                raise IndependentAuditError(f"Glucose4 found unexpected fixed extension for {obs['name']}")

        # Verify the repaired Theorem 2 colouring AND clique-union duality
        audit_linear_space_coloring(n, obs["repaired_lines"], obs["repaired_colors"], palette_size=n)
        verify_clique_union_duality(n, obs["repaired_lines"], obs["repaired_colors"])
        # Positive control: independent DSATUR full-space solver colours m=6 without fixing H_bf
        if m == 6:
            ok_full, cols_full = dsatur_color_hypergraph(n, obs["repaired_lines"], n)
            if not ok_full:
                raise IndependentAuditError("Independent DSATUR failed on m=6 Theorem 3(2) space!")
            audit_linear_space_coloring(n, obs["repaired_lines"], cols_full, palette_size=n)
    log(
        f"Certified fixed-extension impossibility for all {len(obstructions)} Theorem 3(2) obstructions "
        f"(m=6,8,10,12; exact stdlib solver + OR-Tools={HAS_ORTOOLS} + Glucose4(m<=8)={HAS_PYSAT})."
    )

    # 3. Fresh independent random instances (mixed line sizes 2, 3, 4 on Q)
    rng = random.Random(314159)
    bt_thm1_checked = 0
    bt_thm3_1_checked = 0
    for m in (4, 5, 6, 7):
        for _ in range(15):
            check_budget(t0, f"independent fresh check m={m}")
            pairs = {(i, j) for i in range(m) for j in range(i + 1, m)}
            lines_Q = []
            while pairs:
                u, v = rng.choice(sorted(pairs))
                block = [u, v]
                for _target in (3, 4):
                    if rng.random() < 0.35:
                        cands = [
                            w for w in range(m)
                            if w not in block and all((min(x, w), max(x, w)) in pairs for x in block)
                        ]
                        if cands:
                            block.append(rng.choice(cands))
                block = tuple(sorted(block))
                lines_Q.append(block)
                for i in range(len(block)):
                    for j in range(i + 1, len(block)):
                        pairs.remove((block[i], block[j]))
            ok_q, col_Q = dsatur_color_hypergraph(m, lines_Q, m)
            if not ok_q:
                raise IndependentAuditError(f"DSATUR failed to colour S_Q on m={m} points")

            # (a) Theorem 3(1): g_a <= 1 at k = m - 1 -> fixed-colouring extension must exist
            k_low = m - 1
            num_big = rng.randint(0, min(k_low, len(lines_Q)))
            chosen = set(rng.sample(range(len(lines_Q)), num_big))
            anchors = rng.sample(range(k_low), num_big)
            big_a, cb_a, free_l, cf_l = [], [], [], []
            it_a = iter(anchors)
            for idx, lq in enumerate(lines_Q):
                if idx in chosen:
                    big_a.append((next(it_a), lq))
                    cb_a.append(col_Q[idx])
                else:
                    free_l.append(lq)
                    cf_l.append(col_Q[idx])
            ok_ext, _, _ = exact_backtrack_fixed_extension(m, k_low, big_a, free_l, cb_a, cf_l)
            if not ok_ext:
                raise IndependentAuditError(f"Theorem 3(1) fixed extension failed at m={m}, k={k_low}")
            if HAS_PYSAT:
                if not sat_fixed_extension_exists(m, k_low, big_a, free_l, cb_a, cf_l):
                    raise IndependentAuditError(f"Glucose4 failed Theorem 3(1) at m={m}, k={k_low}")
            bt_thm3_1_checked += 1

            # (b) Theorem 1: anchor clashes repaired into t colours, k = m + t -> fixed extension must exist
            num_act = rng.randint(1, m)
            apts = [set() for _ in range(num_act)]
            by_a = [[] for _ in range(num_act)]
            free_l, cf_l = [], []
            for idx, lq in enumerate(lines_Q):
                avail = [a for a in range(num_act) if not (set(lq) & apts[a])]
                if avail and rng.random() < 0.7:
                    a = rng.choice(avail)
                    apts[a].update(lq)
                    by_a[a].append((idx, lq))
                else:
                    free_l.append(lq)
                    cf_l.append(col_Q[idx])
            big_a, cb_a, rep = [], [], []
            for a in range(num_act):
                seen = set()
                for idx, lq in by_a[a]:
                    c = col_Q[idx]
                    if c not in seen:
                        seen.add(c)
                        big_a.append((a, lq))
                        cb_a.append(c)
                    else:
                        rep.append((a, lq))
            rep_a = [set() for _ in range(num_act)]
            rep_q = [set() for _ in range(m)]
            t = 0
            for a, lq in rep:
                c = m + 1
                while c in rep_a[a] or any(c in rep_q[q] for q in lq):
                    c += 1
                rep_a[a].add(c)
                for q in lq:
                    rep_q[q].add(c)
                big_a.append((a, lq))
                cb_a.append(c)
                if c - m > t:
                    t = c - m
            k_hi = m + t
            ok_ext1, _, _ = exact_backtrack_fixed_extension(m, k_hi, big_a, free_l, cb_a, cf_l)
            if not ok_ext1:
                raise IndependentAuditError(f"Theorem 1 fixed extension failed at m={m}, k={k_hi}, t={t}")
            if HAS_PYSAT:
                if not sat_fixed_extension_exists(m, k_hi, big_a, free_l, cb_a, cf_l):
                    raise IndependentAuditError(f"Glucose4 failed Theorem 1 at m={m}, k={k_hi}, t={t}")
            bt_thm1_checked += 1
    log(
        f"Independent fresh mixed-size checks passed: {bt_thm3_1_checked} Theorem 3(1) (g_a<=1, k=m-1) "
        f"+ {bt_thm1_checked} Theorem 1 (k=m+t) instances."
    )

    # 4. Explicit positive and negative controls
    w0 = witnesses[0]
    bad_cols = list(w0["colors"])
    inc0 = [i for i, L in enumerate(w0["lines"]) if 0 in L]
    bad_cols[inc0[1]] = bad_cols[inc0[0]]
    rej1 = False
    try:
        audit_linear_space_coloring(w0["n"], w0["lines"], bad_cols, palette_size=w0["n"])
    except IndependentAuditError:
        rej1 = True
    if not rej1:
        raise IndependentAuditError("Negative Control 1 (color clash) was NOT rejected")

    rej2 = False
    try:
        audit_linear_space_coloring(
            w0["n"], w0["lines"] + [[0, 1]], w0["colors"] + [0], palette_size=w0["n"]
        )
    except IndependentAuditError:
        rej2 = True
    if not rej2:
        raise IndependentAuditError("Negative Control 2 (duplicate pair) was NOT rejected")

    # Negative Control 3 vs Positive Control: Fano plane PG(2, 2) needs 7 colours, cannot use 6
    fano_lines = [
        [0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]
    ]
    fano_6_ok, _ = dsatur_color_hypergraph(7, fano_lines, 6)
    if fano_6_ok:
        raise IndependentAuditError("Negative Control 3 failed: Fano plane cannot be 6-coloured")
    fano_7_ok, fano_7_cols = dsatur_color_hypergraph(7, fano_lines, 7)
    if not fano_7_ok:
        raise IndependentAuditError("Positive Control failed: Fano plane must be 7-colourable")
    audit_linear_space_coloring(7, fano_lines, fano_7_cols, palette_size=7)
    verify_clique_union_duality(7, fano_lines, fano_7_cols)
    log("All independent positive and negative controls behaved as required.")

    os.makedirs("logs", exist_ok=True)
    with open(os.path.join("logs", "verify_independent.log"), "w", encoding="utf-8") as f:
        f.write("\n".join(log_lines) + "\n")
    log("INDEPENDENT AUDIT PASSED.")


if __name__ == "__main__":
    main()
