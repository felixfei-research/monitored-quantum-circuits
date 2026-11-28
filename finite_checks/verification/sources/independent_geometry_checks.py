#!/usr/bin/env python3
"""Independent finite certificates for the two candidate boundary completions.

This implementation does not import the supplied verification programs.
It enumerates compatible dual paths first, independently of enumerating spin
assignments. It checks exact cylinder masses, all cuts, and both start parities.
All geometric tests and counts use integers. Only the standard library is used.
Finite diagnostics do not replace the analytic all-size arguments.
"""

from collections import Counter, defaultdict, deque
from functools import cmp_to_key
from itertools import product
import json
import platform


def edge(u, v):
    return frozenset((u, v))


def graph(length, depth, shifted=False, bottom_chain=False):
    coords = {}
    gates = []
    wires = set()
    last = [None] * length
    for t in range(1, depth + 1):
        for j in range((t - 1 + int(shifted)) % 2, length - 1, 2):
            v = (t, j)
            coords[v] = (2*j+1, 2*t)
            gates.append(v)
            for site in (j, j+1):
                if last[site] is not None:
                    wires.add(edge(last[site], v))
                last[site] = v
    out = [(depth+1, j) for j in range(length)]
    for j, v in enumerate(out):
        coords[v] = (2*j, 2*(depth+1))
        assert last[j] is not None
        wires.add(edge(last[j], v))
    dummy = {edge(u, v) for u, v in zip(out, out[1:])}
    if bottom_chain:
        assert not shifted
        row = [(1, j) for j in range(0, length-1, 2)]
        dummy.update(edge(u, v) for u, v in zip(row, row[1:]))
    assert len(wires) == 2*len(gates)
    return coords, gates, out, wires, dummy


def face_cycles(coords, edges):
    adjacent = defaultdict(list)
    for e in edges:
        u, v = tuple(e)
        adjacent[u].append(v)
        adjacent[v].append(u)
    rotations = {}
    for origin, neighbours in adjacent.items():
        def compare(u, v):
            dx, dy = coords[u][0]-coords[origin][0], coords[u][1]-coords[origin][1]
            ex, ey = coords[v][0]-coords[origin][0], coords[v][1]-coords[origin][1]
            h = (dy < 0 or (dy == 0 and dx < 0))
            k = (ey < 0 or (ey == 0 and ex < 0))
            if h != k:
                return 1 if h else -1
            cross = dx*ey-dy*ex
            assert cross or dx*ex+dy*ey < 0
            return -1 if cross > 0 else 1
        rotations[origin] = sorted(neighbours, key=cmp_to_key(compare))
    seen = set()
    inside = []
    outside = []
    for u in sorted(adjacent):
        for v in rotations[u]:
            if (u, v) in seen:
                continue
            cycle = []
            start = (u, v)
            while (u, v) not in seen:
                seen.add((u, v))
                cycle.append(u)
                fan = rotations[v]
                u, v = v, fan[(fan.index(u)-1) % len(fan)]
            assert (u, v) == start
            area = sum(coords[u][0]*coords[v][1]-coords[v][0]*coords[u][1]
                       for u, v in zip(cycle, cycle[1:]+cycle[:1]))
            (inside if area > 0 else outside).append(cycle)
    assert len(outside) == 1 and len(outside[0]) == len(set(outside[0]))
    assert len(coords)-len(edges)+len(inside) == 1
    return inside, outside[0]


def completed_graph(length, depth, shifted=False, bottom_chain=False):
    coords, gates, out, real, dummy = graph(length, depth, shifted, bottom_chain)
    original = real | dummy
    faces, outer = face_cycles(coords, original)
    assert all(3 <= len(face) <= 5 for face in faces)
    fine = set(original)
    triangles = []
    for face in faces:
        # A deterministic fan chosen independently from the supplied program.
        i = face.index(min(face))
        face = face[i:]+face[:i]
        for j in range(1, len(face)-1):
            tri = (face[0], face[j], face[j+1])
            triangles.append(tri)
            fine.update(edge(u, v) for u, v in zip(tri, tri[1:]+tri[:1]))
    f, exterior = face_cycles(coords, fine)
    assert all(len(face) == 3 for face in f)
    assert set(exterior) == set(outer)
    incidence = defaultdict(list)
    for i, tri in enumerate(triangles):
        for e in [edge(tri[0],tri[1]), edge(tri[1],tri[2]), edge(tri[2],tri[0])]:
            incidence[e].append(i)
    assert all(len(v) in (1,2) for v in incidence.values())
    return coords, gates, out, real, dummy, fine, triangles, incidence, faces


def enumerate_contours(length, depth, shifted=False, bottom_chain=False):
    coords, gates, out, real, dummy, fine, triangles, inc, faces = completed_graph(
        length, depth, shifted, bottom_chain)
    n = length//2
    fixed = {v: int(i >= n) for i,v in enumerate(out)}
    anchor = edge(out[n-1], out[n])
    assert len(inc[anchor]) == 1
    paths = {}
    requirements = dict(fixed)
    gate_set = set(gates)
    top_edges = {edge(u,v) for u,v in zip(out,out[1:])}

    def visit(enter, face, path, visited):
        assert face not in visited
        tri = triangles[face]
        third = next(v for v in tri if v not in enter)
        old = requirements.get(third)
        for s in ((old,) if old is not None else (0,1)):
            requirements[third] = s
            mixed = [edge(u,v) for u,v in zip(tri,tri[1:]+tri[:1])
                     if requirements[u] != requirements[v]]
            assert len(mixed) == 2 and enter in mixed
            ex = next(e for e in mixed if e != enter)
            if ex in path:
                continue
            next_path = path+(ex,)
            if len(inc[ex]) == 1:
                assert ex not in top_edges
                key = tuple(next_path)
                assert key not in paths
                req = {v:s for v,s in requirements.items() if v in gate_set}
                paths[key] = req
            else:
                following = next(i for i in inc[ex] if i != face)
                if following not in visited:
                    visit(ex, following, next_path, visited | {face})
        if old is None:
            del requirements[third]
        else:
            requirements[third] = old

    visit(anchor, inc[anchor][0], (anchor,), set())
    assert sum(1 << (len(gates)-len(req)) for req in paths.values()) == 1 << len(gates)
    bins = Counter()
    worst_length_slack = 0
    for path, req in paths.items():
        real_count = sum(e in real for e in path)
        bins[real_count] += 1
        assert len(path) <= 3*real_count+4
        if not bottom_chain:
            assert len(path) <= 3*real_count+1
        b = sum(s == 0 for s in req.values())
        assert b <= len(path)
        assert b <= (3*real_count+4 if bottom_chain else 3*real_count+3)
        adj = defaultdict(list)
        for e in fine - set(path):
            u,v = tuple(e)
            adj[u].append(v)
            adj[v].append(u)
        seen = {out[0]}
        queue = deque(seen)
        while queue:
            for v in adj[queue.popleft()]:
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        assert all(o in seen for o in out[:n])
        assert all(o not in seen for o in out[n:])
        for e in path:
            u,v = tuple(e)
            assert (u in seen) != (v in seen)
        assert all((v in seen) == (s == 0) for v,s in req.items())
        if depth >= n + int(shifted):
            assert real_count >= n
        worst_length_slack = max(worst_length_slack, len(path)-3*real_count)
    for m,count in bins.items():
        assert count < 16*8**m
        if not bottom_chain:
            assert count <= 4**m

    # Exhaustively trace every gate assignment, separately from the path-first
    # enumeration, and compare the complete cylinder membership counts.
    frequencies = Counter()
    for mask in range(1 << len(gates)):
        spins = dict(fixed)
        spins.update((v,(mask>>i)&1) for i,v in enumerate(gates))
        enter = anchor
        face = inc[anchor][0]
        path = [anchor]
        while True:
            tri = triangles[face]
            mixed = [edge(u,v) for u,v in zip(tri,tri[1:]+tri[:1]) if spins[u]!=spins[v]]
            assert len(mixed) == 2
            ex = next(e for e in mixed if e != enter)
            path.append(ex)
            if len(inc[ex]) == 1:
                break
            face,enter = next(i for i in inc[ex] if i!=face),ex
        frequencies[tuple(path)] += 1
    assert set(frequencies) == set(paths)
    assert all(frequencies[p] == 1 << (len(gates)-len(r)) for p,r in paths.items())
    return dict(L=length,T=depth,shifted_first=shifted,bottom_dummy_chain=bottom_chain,
                gate_count=len(gates),spin_assignments=1<<len(gates),
                compatible_contours=len(paths),real_crossing_histogram=dict(sorted(bins.items())),
                exact_cylinder_partition=True,all_cut_sides_correct=True,
                maximum_length_minus_three_times_real=worst_length_slack)


def mincut_check(length, depth, shifted, bottom_chain):
    coords,gates,out,real,dummy = graph(length,depth,shifted,bottom_chain)
    residual = defaultdict(dict)
    for e in real | dummy:
        u,v = tuple(e)
        cap = int(e in real)
        residual[u][v] = cap
        residual[v][u] = cap
    for i,v in enumerate(out):
        if i < length//2:
            residual['source'][v] = length+1
            residual[v]['source'] = 0
        else:
            residual[v]['sink'] = length+1
            residual['sink'][v] = 0
    # Integer Edmonds--Karp. The residual reachable set also gives a cut
    # certificate, so the returned value is checked on both sides of duality.
    value = 0
    while True:
        parent = {'source':None}
        queue = deque(['source'])
        while queue and 'sink' not in parent:
            u=queue.popleft()
            for v,capacity in residual[u].items():
                if capacity > 0 and v not in parent:
                    parent[v]=u
                    queue.append(v)
        if 'sink' not in parent:
            break
        v='sink'
        aug=length+1
        while parent[v] is not None:
            u=parent[v]
            aug=min(aug,residual[u][v])
            v=u
        v='sink'
        while parent[v] is not None:
            u=parent[v]
            residual[u][v]-=aug
            residual[v][u]+=aug
            v=u
        value+=aug
    cut_value=sum(sum(v in parent for v in e)==1 for e in real)
    assert all(v in parent for v in out[:length//2])
    assert all(v not in parent for v in out[length//2:])
    assert cut_value == value
    assert value == length//2
    return value


def bell_swap_check(length, shifted):
    n=length//2
    prepare=2 if shifted else 1
    labels=list(range(length))
    for t in range(prepare+1,prepare+n):
        start=(t-1+int(shifted))%2
        for j in range(start,length-1,2):
            labels[j],labels[j+1]=labels[j+1],labels[j]
    positions={lab:i for i,lab in enumerate(labels)}
    for j in range(n):
        e=2*j
        expected=e-(n-1) if e>=n-1 else n-e-2
        assert positions[e] == expected
        assert positions[e] < n <= positions[e+1]


def main():
    geometry_counts=Counter()
    face_sizes=defaultdict(set)
    for length in range(4,42,2):
        for depth in (length,length+1,3*length):
            for shifted,bottom in ((False,True),(False,False),(True,False)):
                *_,faces = completed_graph(length,depth,shifted,bottom)
                name='A' if bottom else ('B_shifted' if shifted else 'B_full')
                geometry_counts[name]+=1
                face_sizes[name].update(map(len,faces))
    cases=[]
    for length,depth in ((4,4),(4,5),(6,4),(6,6),(8,3)):
        for shifted in (False,True):
            cases.append(enumerate_contours(length,depth,shifted,False))
    for length,depth in ((4,4),(6,4),(6,6),(8,3)):
        cases.append(enumerate_contours(length,depth,False,True))
    mincuts=0
    for length in range(4,42,2):
        for depth in (length,length+1,3*length):
            for shifted,bottom in ((False,True),(False,False),(True,False)):
                mincut_check(length,depth,shifted,bottom)
                mincuts+=1
    for length in range(2,514,2):
        for shifted in (False,True):
            bell_swap_check(length,shifted)
    print(json.dumps(dict(
        status='All finite diagnostics passed; no all-size theorem is certified by computation alone.',
        python=platform.python_version(),dependencies='Python standard library only',
        geometry_counts=dict(geometry_counts),
        original_bounded_face_sizes={k:sorted(v) for k,v in face_sizes.items()},
        contour_cases=cases,total_exhaustive_spin_assignments=sum(c['spin_assignments'] for c in cases),
        exact_integer_min_cut_instances=mincuts,
        min_cut_value='L/2 in every tested graph',
        bell_swap_lengths='Every even L from 2 to 512; both first-layer parities'),indent=2))


if __name__=='__main__':
    main()
