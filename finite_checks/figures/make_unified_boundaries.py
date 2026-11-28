#!/usr/bin/env python3
"""Exact two-panel spatial/temporal figure for the final Letter.

Uses unchanged, audited graph constructors. The displayed interfaces are
traced from complete spin assignments, not sketched or optimized curves.
All topology and crossing assertions are integer/combinatorial exact.
PDF and SVG are vector graphics; PNG is the preview.
"""

from collections import deque
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import sys

sys.dont_write_bytecode = True

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verification" / "sources"))
sys.path.insert(0, str(ROOT / "verification" / "temporal"))
from independent_geometry_checks import completed_graph, edge
import temporal_geometry_check as temporal

L, T = 8, 4
raw = completed_graph(L, T, bottom_chain=True)
spatial = dict(zip(
    ("coords", "gates", "out", "real", "dummy", "fine", "triangles", "inc", "faces"),
    raw,
))
spatial["refs"] = []
spatial_spins = {v: int(spatial["coords"][v][0] >= L - 1) for v in spatial["gates"]}
spatial_spins.update({v: int(i >= L // 2) for i, v in enumerate(spatial["out"])})
spatial_anchor = edge(spatial["out"][L // 2 - 1], spatial["out"][L // 2])
spatial_path, spatial_triangles = temporal.trace_component(spatial, spatial_spins, spatial_anchor)

time_graph = temporal.graph(L, T)
temporal_spins = {v: int(v[0] >= 3) for v in time_graph["gates"]}
temporal_spins.update({v: 0 for v in time_graph["refs"]})
temporal_spins.update({v: 1 for v in time_graph["out"]})
starts = sorted(
    (e for e in time_graph["left"] if temporal.positive_start(time_graph, temporal_spins, e)),
    key=lambda e: sorted(e),
)
assert len(starts) == 1
temporal_path, temporal_triangles = temporal.trace_component(time_graph, temporal_spins, starts[0])
assert temporal_path[-1] in time_graph["right"]
temporal.sides(time_graph, temporal_path)


def certify_cut(g, path, left, right, required):
    assert len(path) == len(set(path))
    assert all(e in g["fine"] for e in path)
    r = sum(e in g["real"] for e in path)
    assert r >= required
    adjacency = {v: [] for v in g["coords"]}
    for e in g["fine"] - set(path):
        u, v = tuple(e)
        adjacency[u].append(v)
        adjacency[v].append(u)
    reached = {left[0]}
    queue = deque(reached)
    while queue:
        for v in adjacency[queue.popleft()]:
            if v not in reached:
                reached.add(v)
                queue.append(v)
    assert all(v in reached for v in left)
    assert all(v not in reached for v in right)
    assert all(sum(v in reached for v in e) == 1 for e in path)
    return r


spatial_r = certify_cut(spatial, spatial_path, spatial["out"][:4], spatial["out"][4:], 4)
temporal_r = certify_cut(time_graph, temporal_path, time_graph["refs"], time_graph["out"], 8)
assert spatial_r == 4 and temporal_r == 8
gate_chain = {edge((1, j), (1, j + 2)) for j in range(0, L - 2, 2)}
reference_chain = {edge((0, j), (0, j + 1)) for j in range(L - 1)}
assert gate_chain <= spatial["dummy"]
assert not gate_chain & time_graph["dummy"]
assert reference_chain <= time_graph["dummy"]


def dual_points(g, path):
    """Exact midpoint/triangle-center representation in physical coordinates."""
    def mean(vertices):
        vertices = list(vertices)
        return tuple(Fraction(sum(g["coords"][v][a] for v in vertices), 2 * len(vertices))
                     for a in (0, 1))
    points = [mean(path[0])]
    face = g["inc"][path[0]][0]
    for index, exit_edge in enumerate(path[1:]):
        assert exit_edge in temporal.tri_edges(g["triangles"][face])
        points.extend((mean(g["triangles"][face]), mean(exit_edge)))
        if index < len(path) - 2:
            face = next(i for i in g["inc"][exit_edge] if i != face)
    return points


def edge_json(edges):
    return [[list(v) for v in sorted(e)] for e in sorted(edges, key=lambda e: sorted(e))]


def panel_metadata(g, spins, path, r, boundary_description):
    return {
        "boundary_description": boundary_description,
        "gate_vertices": len(g["gates"]),
        "reference_vertices": len(g["refs"]),
        "output_vertices": len(g["out"]),
        "real_edges": len(g["real"]),
        "boundary_dummy_edges": len(g["dummy"]),
        "original_faces": len(g["faces"]),
        "triangles": len(g["triangles"]),
        "real_crossings": r,
        "all_crossings": len(path),
        "minus_gate_vertices_adjacent_to_interface": sum(
            spins[v] == 0 and any(v in e for e in path) for v in g["gates"]
        ),
        "vertices": [
            {"id": list(v), "doubled_coordinates": list(g["coords"][v]), "spin": spins[v],
             "kind": "reference" if v in g["refs"] else "output" if v in g["out"] else "gate"}
            for v in sorted(g["coords"])
        ],
        "real_edge_list": edge_json(g["real"]),
        "dummy_edge_list": edge_json(g["dummy"]),
        "triangulation_edge_list": edge_json(g["fine"] - g["real"] - g["dummy"]),
        "ordered_crossed_edges": [[list(v) for v in sorted(e)] for e in path],
        "exact_dual_points": [[str(z) for z in point] for point in dual_points(g, path)],
        "separating_cut_assertions_passed": True,
    }


plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "mathtext.fontset": "stix",
    "font.size": 8.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "svg.fonttype": "none",
})
blue, orange, red = "#276A8A", "#B96C27", "#B32445"
real_color, dummy_color, fan_color = "#4D555C", "#79838B", "#C1CAD0"
fig, axes = plt.subplots(1, 2, figsize=(7.1, 3.0))


def draw(g, spins, path, ax):
    xy = {v: np.array(p, dtype=float) / 2 for v, p in g["coords"].items()}
    for edges, color, style, width in (
        (g["fine"] - g["real"] - g["dummy"], fan_color, ":", 0.65),
        (g["real"], real_color, "-", 0.8),
        (g["dummy"], dummy_color, (0, (3.2, 2.4)), 1.0),
    ):
        for e in sorted(edges, key=lambda e: sorted(e)):
            u, v = sorted(e)
            p = np.array([xy[u], xy[v]])
            ax.plot(p[:, 0], p[:, 1], color=color, ls=style, lw=width, zorder=1)
    p = np.array(dual_points(g, path), dtype=float)
    ax.plot(p[:, 0], p[:, 1], color=red, lw=1.85, zorder=3, solid_capstyle="round")
    for v in g["coords"]:
        terminal = v in g["out"] or v in g["refs"]
        ax.scatter(*xy[v], s=36 if terminal else 28,
                   marker="s" if terminal else "o", c=blue if spins[v] == 0 else orange,
                   edgecolors="white", linewidths=0.5, zorder=5)
    ax.set_xlim(-0.6, 7.6)
    ax.set_ylim(-0.55, 5.75)
    ax.set_aspect("equal")
    ax.axis("off")
    return xy


draw(spatial, spatial_spins, spatial_path, axes[0])
draw(time_graph, temporal_spins, temporal_path, axes[1])
for a, b, label, color in ((0, 3, "A", blue), (4, 7, "C", orange)):
    axes[0].plot([a, b], [5.35, 5.35], lw=1.1, color=color)
    axes[0].text((a + b) / 2, 5.43, f"${label}$", color=color, ha="center", va="bottom", fontsize=9)
axes[0].scatter(3.5, 5, s=25, marker="D", c=red, edgecolors="white", linewidths=0.45, zorder=6)
axes[0].text(3.5, 5.18, r"$e_\ast$", color=red, ha="center", va="bottom", fontsize=8.5)
axes[0].text(3.5, 0.55, "Bottom gate chain", ha="center", va="center", color=real_color, fontsize=8)
axes[0].text(3.5, 0.08, "Local product inputs", ha="center", va="center", color=real_color, fontsize=8)

axes[1].plot([0, 7], [5.35, 5.35], lw=1.1, color=orange)
axes[1].text(3.5, 5.43, "$Q$", color=orange, ha="center", va="bottom", fontsize=9)
axes[1].text(3.5, -0.38, "$R$  reference chain", color=blue, ha="center", va="center", fontsize=8.5)
for t in range(1, 5):
    axes[0].text(-0.25, t, str(t), ha="right", va="center", color="#68737B", fontsize=8)
axes[0].text(-0.25, 4.45, "$t$", ha="right", va="center", color="#68737B", fontsize=8.5)

fig.text(0.25, 0.963, "(a) Spatial boundary", ha="center", va="top", fontsize=9.5, fontweight="bold")
fig.text(0.75, 0.963, "(b) Temporal boundary", ha="center", va="top", fontsize=9.5, fontweight="bold")
fig.text(0.25, 0.898, r"Anchored interface: $r=4=L/2$", ha="center", va="top", fontsize=8.5)
fig.text(0.75, 0.898, r"Separating interface: $r=8=L$", ha="center", va="top", fontsize=8.5)
handles = [
    Line2D([0], [0], color=real_color, lw=0.9, label="real wire"),
    Line2D([0], [0], color=dummy_color, lw=1, ls=(0, (3.2, 2.4)), label="boundary (dim. 1)"),
    Line2D([0], [0], color=fan_color, lw=0.9, ls=":", label="fan (dim. 1)"),
    Line2D([0], [0], color=red, lw=1.8, label="interface"),
    Line2D([0], [0], color=blue, marker="o", lw=0, ms=4.5, label="$-$ spin"),
    Line2D([0], [0], color=orange, marker="o", lw=0, ms=4.5, label="$+$ spin"),
]
fig.legend(handles=handles, loc="lower center", ncol=6, frameon=False,
           bbox_to_anchor=(0.5, 0.018), fontsize=8, handlelength=1.4,
           handletextpad=0.45, columnspacing=0.95, borderaxespad=0)
fig.subplots_adjust(left=0.025, right=0.985, bottom=0.16, top=0.835, wspace=0.08)

dest = Path(__file__).resolve().parent
for ext in ("pdf", "svg", "png"):
    fig.savefig(dest / f"unified_boundaries.{ext}", dpi=300,
                metadata={"Creator": "Exact graph construction and AI-assisted figure production"} if ext == "pdf" else None)
plt.close(fig)

source_paths = [
    ROOT / "verification/sources/independent_geometry_checks.py",
    ROOT / "verification/temporal/temporal_geometry_check.py",
    ROOT / "verification/temporal/baseline_face_walker.py",
    Path(__file__).resolve(),
]
metadata = {
    "L": L, "T": T,
    "figure_inches": [7.1, 3.0],
    "minimum_label_font_points": 8,
    "interpretation": "Exact selected finite graphs and occurring interfaces; an illustration, not an all-size proof.",
    "sources": [{"path": str(p.relative_to(ROOT)), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in source_paths],
    "spatial": panel_metadata(spatial, spatial_spins, spatial_path, spatial_r,
                              "Product inputs; dummy top output chain and bottom first-gate chain."),
    "temporal": panel_metadata(time_graph, temporal_spins, temporal_path, temporal_r,
                               "Input reference Bell bonds; dummy reference and output chains; no bottom gate chain."),
}
(dest / "unified_boundaries_geometry.json").write_text(json.dumps(metadata, indent=2) + "\n")
print(json.dumps({"created": [f"unified_boundaries.{ext}" for ext in ("pdf", "svg", "png")],
                  "spatial_real_crossings": spatial_r, "temporal_real_crossings": temporal_r,
                  "spatial_all_crossings": len(spatial_path), "temporal_all_crossings": len(temporal_path)}, indent=2))
