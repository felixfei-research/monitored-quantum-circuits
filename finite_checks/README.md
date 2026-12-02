# Finite checks and figures

These programs check local identities, physical Born contractions, finite circuit geometry, interface counting, and the graph used in the paper's figure.

## Run

Use Python 3.12. From this directory in a fresh checkout:

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 replay_checks.py
python3 figures/make_unified_boundaries.py
```

The dependencies are pinned in [requirements.txt](requirements.txt). The replay checks the input hashes in [source_manifest.json](source_manifest.json), runs all five programs, and saves new results and logs in `results/current/`. It stops on a failed program, nonempty stderr, invalid JSON, or changed imported input. The figure command regenerates the unified PDF, SVG, PNG, and geometry record in `figures/`.

Both commands replace generated files in those directories. A fresh checkout preserves the supplied result and figure records in the original copy. No network access is used after dependency installation.

## Programs

| Program | Check |
| --- | --- |
| [monitored_graph_checks.py](verification/sources/monitored_graph_checks.py) | Spatial graph, faces, interfaces, and explicit constants |
| [monitored_born_entropy_checks.py](verification/sources/monitored_born_entropy_checks.py) | Direct physical and resource contractions, Born normalization, repeated records, and final measurements |
| [independent_exact_checks.py](verification/sources/independent_exact_checks.py) | Exact Choi moments, compression covariance, and spin partitions |
| [independent_geometry_checks.py](verification/sources/independent_geometry_checks.py) | Independent graph construction, cylinders, cuts, and Bell–SWAP permutations |
| [temporal_geometry_check.py](verification/temporal/temporal_geometry_check.py) | Temporal cuts, compatible walls, and inclusion–exclusion |

The [recorded run summary](results/current/run_summary.json) links to each supplied output and log. The [figure geometry](figures/unified_boundaries_geometry.json) contains the vertices, edges, spins, and traced interfaces for both boundary conditions.

These are finite diagnostics supporting the analytical argument. The all-size Haar theorems are checked by the separate [Lean project](../lean/README.md).
