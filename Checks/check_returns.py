"""Check the two exact support paths in Table 1 of the adsorption paper.

Run with Python 3.10+ from any directory. The optional first argument is
the path to Manuscript.tex. All comparisons use rational arithmetic.
"""

from fractions import Fraction as Q
from pathlib import Path
import re
import sys


def check(value, what):
    if not value:
        raise ValueError(what)


def solve(matrix, rhs):
    """Exact Gauss-Jordan elimination on a square nonsingular system."""
    rows = [[Q(c) for c in row] + [Q(b)] for row, b in zip(matrix, rhs)]
    n = len(rows)
    for k in range(n):
        h = next(i for i in range(k, n) if rows[i][k])
        rows[k], rows[h] = rows[h], rows[k]
        rows[k] = [t / rows[k][k] for t in rows[k]]
        for i in range(n):
            if i != k:
                rows[i] = [x - rows[i][k] * y for x, y in zip(rows[i], rows[k])]
    return [a[-1] for a in rows]


def manuscript():
    if len(sys.argv) > 1:
        return Path(sys.argv[1])
    for root in Path(__file__).resolve().parents:
        for rel in ("Paper/Manuscript.tex", "Manuscript.tex"):
            if (root / rel).is_file():
                return root / rel
    raise FileNotFoundError("Pass the path to Manuscript.tex as the first argument.")


def events(tex):
    table = tex.split(r"\label{knots}", 1)[1].split(r"\end{table}", 1)[0]
    rows = re.findall(
        r"^\s*\$([\d/]+)\$\s*&\s*\$([+-][^$]+)\$\s*&&\s*"
        r"\$([\d/]+)\$\s*&\s*\$([+-][^$]+)\$",
        table,
        re.M,
    )
    check(len(rows) == 7, "expected seven positive knots for each network")
    return rows


def support_path(rows, col, n):
    active = {0}
    knots = [Q(0)]
    supports = [sorted(active)]
    for row in rows:
        k, event = row[2 * col:2 * col + 2]
        check(knots[-1] < Q(k), "non-increasing knots")
        knots.append(Q(k))
        if event[1] == "[":
            left, right = map(int, event[2:-1].split(","))
            sites = set(range(left, right + 1))
        else:
            sites = {int(event[1:])}
        check(sites and sites <= set(range(n)), "invalid site")
        if event[0] == "+":
            check(active.isdisjoint(sites), "duplicate entry")
            active |= sites
        else:
            check(sites <= active, "exit from an empty site")
            active -= sites
        supports.append(sorted(active))
    check(active == set(range(n)), "not all sites entered")
    return knots, supports


def check_path(rows, col):
    if col == 0:
        edges = [(i, i + 1, 1) for i in range(4)] + [(4, i, 1) for i in range(5, 12)]
    else:
        edges = [(i, i + 1, r) for i, r in enumerate([2, 1, 8, 3, 5])]
    n = len(edges) + 1
    v = range(n)
    knots, supports = support_path(rows, col, n)

    # Invert the Laplacian on the zero-sum subspace. Check the reconstructed
    # first-passage columns against the full Poisson equations.
    lap = [[0] * n for _ in v]
    for i, j, r in edges:
        lap[i][i] += r
        lap[j][j] += r
        lap[i][j] -= r
        lap[j][i] -= r
    lifted = [[a + Q(1, n) for a in row] for row in lap]
    green = [solve(lifted, [int(i == j) - Q(1, n) for i in v]) for j in v]
    times = [[n * (green[j][j] - green[i][j]) for j in v] for i in v]
    for i in v:
        for j in v:
            value = sum(lap[i][k] * times[k][j] for k in v)
            check(value == 1 - n * (i == j), "Poisson equation")
    avg = [n * green[i][i] for i in v]
    scale = sum(avg)
    score = [sum(times[i][j] * (times[i][j] + avg[j]) for j in v) for i in v]
    kernel = [[2 * scale * green[i][j] +
               2 * n * sum(green[i][k] * green[k][j] for k in v)
               for j in v] for i in v]

    # Check both ends of every affine piece. For the unbounded final piece
    # the second endpoint is the vector of slopes, with total slope one.
    for k, idx in enumerate(supports):
        system = [[kernel[i][u] for u in idx] + [-1] for i in idx]
        system.append([1] * len(idx) + [0])
        for j in (k, k + 1):
            slope = j == len(knots)
            mass = Q(1) if slope else knots[j]
            w = mass / n + (0 if slope else 1)
            sol = solve(system, [-w * score[i] for i in idx] + [mass])
            check(min(sol[:-1]) >= 0 and sum(sol[:-1]) == mass, "infeasible load")
            margin = [w * score[i] + sum(kernel[i][u] * a for u, a in zip(idx, sol[:-1]))
                      - sol[-1] for i in v]
            check(min(margin) == 0, "marginal cost")
            supp = {u for u, a in zip(idx, sol[:-1]) if a}
            zero = {u for u in v if margin[u] == 0}
            if j == 0:
                check(not supp and zero == {0}, "initial ray")
            elif slope:
                check(zero == supp == set(v), "final slope")
            else:
                left, right = set(supports[j - 1]), set(supports[j])
                check(supp == left & right and zero == left | right, "support at a knot")
            if k == 1:
                endpoint = ((34 - 29 * mass) / 4270 if col else (1 - 3 * mass) / 89)
                check(sol[0] == endpoint, "second-interval formula")
    expected = ((Q(1, 3), Q(133, 314)), (Q(34, 29), Q(402242, 284077)))
    check((knots[2], knots[4]) == expected[col], "zero interval endpoints")
    check([k for k, idx in enumerate(supports) if 0 not in idx] == [2, 3], "zero interval")
    if col:
        check(knots[5] < Q(9, 2) < knots[6] and supports[5] == [0, 1, 2, 4], "gap at 9/2")
    print(f"PASS: {n} sites, 8 affine pieces, 7 knots and the final slope")


if __name__ == "__main__":
    rows = events(manuscript().read_text(encoding="utf-8"))
    for col in (0, 1):
        check_path(rows, col)
