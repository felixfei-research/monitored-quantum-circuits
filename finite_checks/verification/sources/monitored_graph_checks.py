"""Exact finite checks of the graph lemmas for monitored Haar circuits.

This checks the stated embedding, face sizes, triangulation, anchored walls,
cylinder classes, and rational convergence inequality. It is not a replacement
for the accompanying all-size proofs in monitored_graph_proof.md.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cmp_to_key
import json


def edge(a, b):
    return tuple(sorted((a, b)))


def make_graph(length, depth):
    assert length >= 4 and length % 2 == 0 and depth >= 2
    xy = {}
    real = set()
    boundary_dummy = set()
    last = [None] * length
    gates = []
    for t in range(1, depth + 1):
        for j in range((t - 1) % 2, length - 1, 2):
            v = ('g', t, j)
            gates.append(v)
            xy[v] = (2 * j + 1, 2 * t)
            for i in (j, j + 1):
                if last[i] is not None:
                    real.add(edge(last[i], v))
                last[i] = v
    outputs = [('o', 0, i) for i in range(length)]
    for i, o in enumerate(outputs):
        xy[o] = (2 * i, 2 * (depth + 1))
        real.add(edge(last[i], o))
    for a, b in zip(outputs, outputs[1:]):
        boundary_dummy.add(edge(a, b))
    first = [('g', 1, j) for j in range(0, length - 1, 2)]
    for a, b in zip(first, first[1:]):
        boundary_dummy.add(edge(a, b))
    return xy, real, boundary_dummy, gates, outputs


def faces(xy, edges):
    adj = defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    for v in adj:
        def compare(a, b):
            x1, y1 = xy[a][0] - xy[v][0], xy[a][1] - xy[v][1]
            x2, y2 = xy[b][0] - xy[v][0], xy[b][1] - xy[v][1]
            h1 = 0 if y1 > 0 or (y1 == 0 and x1 >= 0) else 1
            h2 = 0 if y2 > 0 or (y2 == 0 and x2 >= 0) else 1
            if h1 != h2:
                return -1 if h1 < h2 else 1
            cross = x1 * y2 - x2 * y1
            assert cross != 0 or x1 * x2 + y1 * y2 < 0
            return -1 if cross > 0 else 1
        adj[v].sort(key=cmp_to_key(compare))
    seen = set()
    bounded, exterior = [], []
    for a in adj:
        for b in adj[a]:
            if (a, b) in seen:
                continue
            walk = []
            u, v = a, b
            while (u, v) not in seen:
                seen.add((u, v))
                walk.append(u)
                index = adj[v].index(u)
                u, v = v, adj[v][(index - 1) % len(adj[v])]
            assert (u, v) == (a, b)
            area = sum(xy[u][0] * xy[v][1] - xy[v][0] * xy[u][1]
                       for u, v in zip(walk, walk[1:] + walk[:1]))
            (bounded if area > 0 else exterior).append(walk)
    assert len(exterior) == 1
    assert len(xy) - len(edges) + len(bounded) == 1
    return bounded, exterior[0]


def triangulate(xy, real, boundary_dummy):
    original = real | boundary_dummy
    fs, outer = faces(xy, original)
    assert all(3 <= len(f) <= 5 for f in fs)
    added = set()
    triangles = []
    for f in fs:
        for i in range(1, len(f) - 1):
            triangles.append((f[0], f[i], f[i + 1]))
        for i in range(2, len(f) - 1):
            d = edge(f[0], f[i])
            assert d not in original and d not in added
            added.add(d)
    tf, outer2 = faces(xy, original | added)
    assert len(tf) == len(triangles) and all(len(f) == 3 for f in tf)
    assert set(outer) == set(outer2)
    incidence = defaultdict(list)
    for k, tr in enumerate(triangles):
        for a, b in zip(tr, tr[1:] + tr[:1]):
            incidence[edge(a, b)].append(k)
    assert all(1 <= len(v) <= 2 for v in incidence.values())
    return original | added, triangles, incidence


def check_walls(length, depth):
    xy, real, bd, gates, outputs = make_graph(length, depth)
    edges, triangles, inc = triangulate(xy, real, bd)
    n = length // 2
    anchor = edge(outputs[n - 1], outputs[n])
    group = {}
    count = defaultdict(int)
    minima = 10**9
    for mask in range(1 << len(gates)):
        spin = {v: (mask >> k) & 1 for k, v in enumerate(gates)}
        spin.update({o: int(i >= n) for i, o in enumerate(outputs)})
        crossed = [anchor]
        face = inc[anchor][0]
        seen = set()
        while True:
            assert face not in seen
            seen.add(face)
            tr = triangles[face]
            mixed = [edge(a, b) for a, b in zip(tr, tr[1:] + tr[:1])
                     if spin[a] != spin[b]]
            assert len(mixed) == 2 and crossed[-1] in mixed
            ex = mixed[0] if mixed[1] == crossed[-1] else mixed[1]
            crossed.append(ex)
            if len(inc[ex]) == 1:
                break
            face = next(i for i in inc[ex] if i != face)
        assert len(crossed) == len(set(crossed))
        assert crossed[-1] not in bd or not all(v[0] == 'o' for v in crossed[-1])
        remaining = edges - set(crossed)
        adj = defaultdict(list)
        for a, b in remaining:
            adj[a].append(b)
            adj[b].append(a)
        reached = {outputs[0]}
        queue = [outputs[0]]
        for v in queue:
            for w in adj[v]:
                if w not in reached:
                    reached.add(w)
                    queue.append(w)
        assert all(o in reached for o in outputs[:n])
        assert not any(o in reached for o in outputs[n:])
        requirements = {}
        for a, b in crossed:
            assert (a in reached) != (b in reached)
            minus, plus = (a, b) if a in reached else (b, a)
            assert spin[minus] == 0 and spin[plus] == 1
            for v, s in [(minus, 0), (plus, 1)]:
                if v in requirements:
                    assert requirements[v] == s
                requirements[v] = s
        r = sum(e in real for e in crossed)
        ell = len(crossed)
        minus_gates = sum(v[0] == 'g' and s == 0 for v, s in requirements.items())
        assert ell <= 3 * r + 4
        assert minus_gates <= ell
        if depth >= n:
            assert r >= n
        minima = min(minima, r)
        key = tuple(crossed)
        gate_requirements = tuple(sorted((v, s) for v, s in requirements.items() if v[0] == 'g'))
        if key in group:
            assert group[key] == gate_requirements
        group[key] = gate_requirements
        count[key] += 1
    for key in group:
        assert count[key] == 1 << (len(gates) - len(group[key]))
    return dict(L=length, T=depth, gate_count=len(gates),
                spin_assignments=1 << len(gates), wall_classes=len(group),
                minimum_real_crossings=minima, every_class_is_exact_cylinder=True)


def main():
    configurations = 0
    sizes = set()
    for length in range(4, 22, 2):
        for depth in range(2, 22):
            xy, real, bd, _, _ = make_graph(length, depth)
            fs, _ = faces(xy, real | bd)
            sizes.update(map(len, fs))
            triangulate(xy, real, bd)
            configurations += 1
    q = 256
    tau = Fraction(47, 512)
    gamma2 = Fraction(q**4, q**4 - 1)
    theta2 = (8 * tau)**2 * gamma2**3
    assert theta2 < Fraction(9, 16)
    assert 64 * gamma2**2 < 65
    out = dict(planar_graphs_checked=configurations,
               original_bounded_face_sizes=sorted(sizes),
               exhaustive_walls=[check_walls(4, 4), check_walls(6, 3), check_walls(6, 4)],
               theta_squared_exact=str(theta2),
               theta_less_than_three_quarters=True,
               prefactor_16_gamma4_over_1_minus_theta_less_than_65=True)
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
