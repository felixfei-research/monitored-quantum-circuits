#!/usr/bin/env python3
"""Independent finite diagnostics of reference-to-output temporal geometry.

All graph coordinates, incidence, spin tests, and max-flow certificates are
integer exact. The previously supplied rotation-system face walker is reused
after inspection; the temporal graph, path enumerator, component enumerator,
family checks, and max-flow implementation are new. Finite checks are
diagnostics, not a substitute for the analytic argument.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations
import importlib.util
import json
from pathlib import Path

BASE = Path(__file__).parent
SOURCE = BASE / 'baseline_face_walker.py'
spec = importlib.util.spec_from_file_location('old_face_walk', SOURCE)
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
edge = lambda u, v: frozenset((u, v))


def graph(length, depth):
    assert length >= 4 and length % 2 == 0 and depth >= 2
    refs = [(0, j) for j in range(length)]
    coords = {v: (2*j, 0) for j, v in enumerate(refs)}
    gates = []
    real = set()
    last = list(refs)
    for t in range(1, depth+1):
        for j in range((t-1) % 2, length-1, 2):
            v = (t, j)
            coords[v] = (2*j+1, 2*t)
            gates.append(v)
            for site in (j, j+1):
                real.add(edge(last[site], v))
                last[site] = v
    outputs = [(depth+1, j) for j in range(length)]
    for j, v in enumerate(outputs):
        coords[v] = (2*j, 2*(depth+1))
        real.add(edge(last[j], v))
    dummy = {edge(u, v) for chain in (refs, outputs)
             for u, v in zip(chain, chain[1:])}
    assert len(real) == 2*len(gates)+length
    faces, outer = old.face_cycles(coords, real | dummy)
    assert all(3 <= len(f) <= 5 for f in faces)
    fine = real | dummy
    triangles = []
    for face in faces:
        i = face.index(min(face))
        face = face[i:]+face[:i]
        for j in range(1, len(face)-1):
            tri = (face[0], face[j], face[j+1])
            triangles.append(tri)
            fine.update(edge(u, v) for u, v in zip(tri, tri[1:]+tri[:1]))
    refined_faces, refined_outer = old.face_cycles(coords, fine)
    assert all(len(f) == 3 for f in refined_faces)
    assert set(refined_outer) == set(outer)
    incidence = defaultdict(list)
    for i, tri in enumerate(triangles):
        for e in tri_edges(tri):
            incidence[e].append(i)
    boundary = {e for e, ids in incidence.items() if len(ids) == 1}
    side = boundary - dummy
    left = {e for e in side if max(coords[v][0] for v in e) <= 1}
    right = side - left
    assert all(min(coords[v][0] for v in e) >= 2*length-3 for e in right)
    assert len(left) == len(right) == (depth+1)//2+1
    assert all(len(ids) in (1, 2) for ids in incidence.values())
    return dict(L=length, T=depth, refs=refs, out=outputs, gates=gates,
                coords=coords, real=real, dummy=dummy, fine=fine,
                faces=faces, triangles=triangles, inc=incidence,
                left=left, right=right)


def tri_edges(tri):
    return [edge(u, v) for u, v in zip(tri, tri[1:]+tri[:1])]


def trace_component(g, spins, anchor):
    inc, triangles = g['inc'], g['triangles']
    enter = anchor
    face = inc[anchor][0]
    path = [anchor]
    visited = set()
    while True:
        assert face not in visited
        visited.add(face)
        mixed = [e for e in tri_edges(triangles[face])
                 if len({spins[v] for v in e}) == 2]
        assert len(mixed) == 2 and enter in mixed
        ex = next(e for e in mixed if e != enter)
        path.append(ex)
        if len(inc[ex]) == 1:
            break
        face, enter = next(i for i in inc[ex] if i != face), ex
    return tuple(path), frozenset(visited)


def positive_start(g, spins, e):
    lo, hi = sorted(e, key=lambda v: g['coords'][v][1])
    return spins[lo] == 0 and spins[hi] == 1


def enumerate_paths(g):
    fixed = {v: 0 for v in g['refs']} | {v: 1 for v in g['out']}
    gate_set = set(g['gates'])
    paths = {}
    inc, triangles = g['inc'], g['triangles']
    for anchor in g['left']:
        lo, hi = sorted(anchor, key=lambda v: g['coords'][v][1])
        req = dict(fixed)
        if (lo in req and req[lo] != 0) or (hi in req and req[hi] != 1):
            continue
        req[lo], req[hi] = 0, 1

        def visit(enter, face, path, visited):
            assert face not in visited
            tri = triangles[face]
            third = next(v for v in tri if v not in enter)
            previous = req.get(third)
            for s in ((previous,) if previous is not None else (0, 1)):
                req[third] = s
                mixed = [e for e in tri_edges(tri)
                         if len({req[v] for v in e}) == 2]
                assert len(mixed) == 2 and enter in mixed
                ex = next(e for e in mixed if e != enter)
                if ex in path:
                    continue
                next_path = path+(ex,)
                if len(inc[ex]) == 1:
                    if ex in g['right']:
                        assert next_path not in paths
                        paths[next_path] = (
                            {v: s for v, s in req.items() if v in gate_set},
                            frozenset(visited | {face}))
                else:
                    nxt = next(i for i in inc[ex] if i != face)
                    if nxt not in visited:
                        visit(ex, nxt, next_path, visited | {face})
            if previous is None:
                del req[third]
            else:
                req[third] = previous

        visit(anchor, inc[anchor][0], (anchor,), set())
    return paths


def sides(g, path):
    adj = defaultdict(list)
    for e in g['fine'] - set(path):
        u, v = tuple(e)
        adj[u].append(v)
        adj[v].append(u)
    bottom = {g['refs'][0]}
    q = deque(bottom)
    while q:
        for v in adj[q.popleft()]:
            if v not in bottom:
                bottom.add(v)
                q.append(v)
    assert all(v in bottom for v in g['refs'])
    assert all(v not in bottom for v in g['out'])
    assert all(sum(v in bottom for v in e) == 1 for e in path)
    return bottom


def cylinders(length, depth):
    g = graph(length, depth)
    paths = enumerate_paths(g)
    keys = list(paths)
    ids = {path: i for i, path in enumerate(keys)}
    real_histogram = Counter()
    for path, (req, visited) in paths.items():
        bottom = sides(g, path)
        assert all((v in bottom) == (s == 0) for v, s in req.items())
        r = sum(e in g['real'] for e in path)
        assert r >= length
        assert len(path) <= 3*r+4
        assert sum(s == 0 for s in req.values()) <= len(path)
        assert len(set(path) & g['real']) == r
        real_histogram[r] += 1
    assert all(n < 16*len(g['left'])*8**r for r, n in real_histogram.items())

    fixed = {v: 0 for v in g['refs']} | {v: 1 for v in g['out']}
    frequencies = Counter()
    pair_frequencies = Counter()
    family_frequencies = Counter()
    positive_counts = Counter()
    net_orientations = Counter()
    for mask in range(1 << len(g['gates'])):
        spins = dict(fixed)
        spins.update((v, (mask >> i) & 1) for i, v in enumerate(g['gates']))
        positive = []
        negative = []
        for anchor in g['left']:
            if len({spins[v] for v in anchor}) == 1:
                continue
            path, visited = trace_component(g, spins, anchor)
            if path[-1] not in g['right']:
                continue
            if positive_start(g, spins, anchor):
                assert path in paths
                req, expected_visited = paths[path]
                assert visited == expected_visited
                assert all(spins[v] == s for v, s in req.items())
                positive.append(ids[path])
            else:
                negative.append(path)
        assert positive
        assert len(positive)-len(negative) == 1
        net_orientations[len(positive)-len(negative)] += 1
        positive_counts[len(positive)] += 1
        frequencies.update(positive)
        pair_frequencies.update(combinations(sorted(positive), 2))
        for size in range(1, len(positive)+1):
            family_frequencies.update(combinations(sorted(positive), size))
        # The exact inclusion-exclusion coefficient is 1 for every assignment.
        assert sum((-1)**(s+1)*__import__('math').comb(len(positive), s)
                   for s in range(1, len(positive)+1)) == 1
        for i, j in combinations(positive, 2):
            assert not (paths[keys[i]][1] & paths[keys[j]][1])
            assert not (set(keys[i]) & set(keys[j]))

    assert len(frequencies) == len(paths)
    for i, path in enumerate(keys):
        req, _ = paths[path]
        assert frequencies[i] == 1 << (len(g['gates'])-len(req))
    compatible_pairs = 0
    same_sign_shared_vertices = 0
    compatible_neighbours = defaultdict(set)
    for i, j in combinations(range(len(keys)), 2):
        req_i, faces_i = paths[keys[i]]
        req_j, faces_j = paths[keys[j]]
        compatible = all(req_i[v] == req_j[v] for v in req_i.keys() & req_j.keys())
        if not compatible:
            assert not pair_frequencies[i, j]
            continue
        compatible_pairs += 1
        compatible_neighbours[i].add(j)
        compatible_neighbours[j].add(i)
        same_sign_shared_vertices += bool(req_i.keys() & req_j.keys())
        assert pair_frequencies[i, j] == 1 << (len(g['gates'])-len(req_i | req_j))
        assert not (faces_i & faces_j)
        assert not (set(keys[i]) & set(keys[j]))
    # Enumerate every clique in the independently built compatibility graph.
    # Vertexwise spin constraints imply pairwise compatibility is sufficient.
    all_families = set()
    def extend(prefix, candidates):
        for i in sorted(candidates):
            family = prefix+(i,)
            all_families.add(family)
            merged = {}
            for j in family:
                merged.update(paths[keys[j]][0])
            assert family_frequencies[family] == 1 << (len(g['gates'])-len(merged))
            extend(family, {j for j in candidates & compatible_neighbours[i] if j > i})
    extend((), set(range(len(keys))))
    assert all_families == set(family_frequencies)
    return dict(L=length, T=depth, gates=len(g['gates']),
                spin_assignments=1 << len(g['gates']),
                positive_lr_cylinders=len(paths),
                real_crossing_histogram=dict(sorted(real_histogram.items())),
                positive_components_per_assignment=dict(sorted(positive_counts.items())),
                signed_component_excess=dict(net_orientations),
                compatible_pairs=compatible_pairs,
                compatible_pairs_sharing_same_sign_vertices=same_sign_shared_vertices,
                compatible_nonempty_families=len(all_families),
                maximum_compatible_family_size=max(map(len, all_families)),
                exact_cylinder_masses=True, exact_pair_intersection_masses=True,
                exact_all_family_intersection_masses=True,
                compatible_components_have_disjoint_crossed_edges_and_triangles=True,
                inclusion_exclusion_coefficient_one=True)


def mincut(g):
    residual = defaultdict(dict)
    for e in g['real'] | g['dummy']:
        u, v = tuple(e)
        residual[u][v] = residual[v][u] = int(e in g['real'])
    cap = g['L']+1
    for v in g['refs']:
        residual['source'][v] = cap
        residual[v]['source'] = 0
    for v in g['out']:
        residual[v]['sink'] = cap
        residual['sink'][v] = 0
    value = 0
    while True:
        parent = {'source': None}
        q = deque(['source'])
        while q and 'sink' not in parent:
            u = q.popleft()
            for v, c in residual[u].items():
                if c > 0 and v not in parent:
                    parent[v] = u
                    q.append(v)
        if 'sink' not in parent:
            break
        aug = cap
        v = 'sink'
        while parent[v] is not None:
            u = parent[v]
            aug = min(aug, residual[u][v])
            v = u
        v = 'sink'
        while parent[v] is not None:
            u = parent[v]
            residual[u][v] -= aug
            residual[v][u] += aug
            v = u
        value += aug
    dual = sum(sum(v in parent for v in e) == 1 for e in g['real'])
    assert value == dual == g['L']
    return value


def main():
    geometry_cases = []
    size_histogram = Counter()
    for length in range(4, 42, 2):
        for depth in (2, 3, 4, 5, length, length+1, 3*length):
            g = graph(length, depth)
            size_histogram.update(map(len, g['faces']))
            value = mincut(g)
            geometry_cases.append(dict(L=length, T=depth,
                                       faces=len(g['faces']),
                                       max_face_size=max(map(len, g['faces'])),
                                       left_ports=len(g['left']), mincut=value))
    cases = []
    for length, depth in ((4,2), (4,3), (4,4), (4,5), (4,6), (4,8), (6,2), (6,3), (6,4), (8,3)):
        cases.append(cylinders(length, depth))
    result = dict(status='All exact finite temporal-geometry diagnostics passed.',
                  limits='Finite diagnostics do not prove the all-size assertions.',
                  geometry_and_maxflow_cases=len(geometry_cases),
                  tested_lengths=[4, 40],
                  face_size_histogram=dict(sorted(size_histogram.items())),
                  cases=cases, geometry_cases=geometry_cases)
    (BASE/'temporal_geometry_results.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'geometry_cases'}, indent=2))


if __name__ == '__main__':
    main()
