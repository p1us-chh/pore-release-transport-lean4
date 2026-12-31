"""Independent integer enumeration of rooted transmission, Wiener and leaf scores."""
from fractions import Fraction as F
import networkx as nx
import sympy as sp
from collections import Counter


def packed(n, k, x):
    return [n-1-j if j < k else x if j == k else 0 for j in range(n)]


def branched(n, k, x):
    # One stem from 0 through k. The x next labels are attached to k,
    # the remaining labels to k-1. At x=0 this includes the usual broom.
    return nx.Graph((j, j-1 if j <= k else k if j <= k+x else k-1)
                    for j in range(1, n))


def forest_data(g, r, distances):
    n = len(g)
    # Branch sizes via distances to every vertex, independent of T.
    edges = [(i, j) if distances[r][i] < distances[r][j] else (j, i)
             for i, j in g.edges]
    a = [n-1]
    for i, j in edges:
        a.append(sum(ds[j] < ds[i] for ds in distances.values())-1)
    return sorted(a, reverse=True)


def exact_scores(g, hs, w):
    n = len(g)
    A = sp.Matrix(n, n, lambda i,j: g.degree[int(i)] if i == j else -int(int(j) in g[int(i)]))
    B = (n*A+sp.ones(n)).inv()
    T = sp.Matrix(n, n, lambda i,j: n*n*(B[j,j]-B[i,j]))
    assert A*T == sp.ones(n)-n*sp.eye(n)
    assert all(T[i,i] == 0 for i in range(n))
    R = [sum(T[:,j])/n for j in range(n)]
    S = [sum(T[i,j]*(T[i,j]+R[j]) for j in range(n)) for i in range(n)]
    for i in range(n):
        if g.degree[i] == 1:
            b = next(iter(g[i]))
            assert S[i]-S[b] == 4*w-n*hs[i]-n*(n-1)


def fixed_test(max_n):
    total = rooted = 0
    for n in range(3, max_n+1):
        claim = {}
        for k in range(1, n-1):
            for x in range(n-k):
                g = branched(n, k, x)
                a = packed(n, k, x)
                h = sum(a)
                w = n*(n-1)+(n-2)*h-sum(t*t for t in a)
                assert nx.is_tree(g) and g.degree[0] == (1 if k > 1 else n-x-1)
                d = dict(nx.all_pairs_shortest_path_length(g))
                assert h == sum(d[0].values()) and 2*w == sum(map(sum, [ds.values() for ds in d.values()]))
                assert a == forest_data(g, 0, d)
                assert claim.setdefault(h, (w, a)) == (w, a)
        assert sorted(claim) == list(range(n-1, n*(n-1)//2+1))
        observed = {}
        winners = Counter()
        leaves = []
        for g in nx.nonisomorphic_trees(n):
            total += 1
            d = dict(nx.all_pairs_shortest_path_length(g))
            hs = {r: sum(ds.values()) for r, ds in d.items()}
            w = sum(hs.values())//2
            if n <= 10:
                exact_scores(g, hs, w)
            for r, h in hs.items():
                rooted += 1
                observed[h] = min(w, observed.get(h, w))
                opt, goal = claim[h]
                assert w >= opt
                if w == opt:
                    a = forest_data(g, r, d)
                    assert a == goal
                    winners[h] += 1
                if g.degree[r] == 1:
                    leaves.append((h, w, g, r))
        assert observed == {h: w for h, (w, _) in claim.items()}
        # Exhaust all breakpoints and sample each adjacent open interval.
        slopes = sorted({F(0), *(F(n, t) for t in range(1, n-2))})
        slopes += [(a+b)/2 for a, b in zip(slopes, slopes[1:])] + [F(10*n)]
        for c in slopes:
            times = {t for t in range(1, n-1)
                     if c*(t-1) <= n and (t == n-2 or c*t >= n)}
            best = min(c*w-n*h for h, (w, _) in claim.items())
            arms = {sum(packed(n, t+1, 0)) for t in times}
            assert arms == {h for h, (w, _) in claim.items() if c*w-n*h == best}
        z = min(4*w-n*h-n*(n-1) for h, w, _, _ in leaves)
        assert z == value(n)
        for h, w, g, r in leaves:
            if 4*w-n*h-n*(n-1) == z:
                assert any(h == sum(packed(n, k+1, 0)) and
                           nx.is_isomorphic(g, branched(n, k+1, 0))
                           for k in range(1, n-1) if 4*(k-1) <= n <= 4*k)
        t = (n+3)//4
        assert z == (n-2)**2 - sum((n-1-j)*(n-4*(j-1)) for j in range(2, t+1))
        print(n, len(observed), claim[(n-1) + (n-1)*(n-2)//4][0], z,
              min(winners.values()), max(winners.values()), flush=True)
    print('Free trees', total, 'marked vertices', rooted)


def value(n):
    t = (n+3)//4
    six = 6*(n-2)**2-(t-1)*(6*(n-2)*n-3*t*(5*n-8)+4*t*(2*t-1))
    assert six % 6 == 0
    return six//6


if __name__ == '__main__':
    fixed_test(14)
    for n in range(3, 10001):
        assert (value(n) < 0) == (n >= 12)
    print('Worst signed leaf gaps, n=1,2 placeholders', [0,0]+[value(n) for n in range(3,26)])

