#!/usr/bin/env python3
"""Replay the four current spatial checks and the original temporal check.

Imported source files and original_results/ are never changed. The temporal
program writes next to its own source, so it runs from a temporary copy. This
runner captures its full result separately from its shorter console summary.
"""

from pathlib import Path
import datetime
import hashlib
import importlib.metadata
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parent
CURRENT = ROOT / "results" / "current"
LOGS = CURRENT / "logs"
CURRENT.mkdir(parents=True, exist_ok=True)
LOGS.mkdir(exist_ok=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


manifest = json.loads((ROOT / "source_manifest.json").read_text())
for item in manifest["files"]:
    assert digest(ROOT / item["path"]) == item["sha256"], item["path"]

env = os.environ.copy()
env["PYTHONHASHSEED"] = "0"
summary = {
    "purpose": "Final-publication replay of existing checks from unchanged copies",
    "started_utc": utc_now(),
    "python_executable": sys.executable,
    "python": sys.version,
    "platform": platform.platform(),
    "dependencies": {
        name: importlib.metadata.version(name)
        for name in ("numpy", "sympy", "matplotlib")
    },
    "pythonhashseed": "0",
    "runner_sha256": digest(Path(__file__).resolve()),
    "interpretation": "Finite diagnostics support the analytic proofs; they do not prove all-size theorems.",
    "original_results_preserved": True,
    "runs": [],
}


def save_summary():
    (CURRENT / "run_summary.json").write_text(json.dumps(summary, indent=2) + "\n")


def run_one(name, source, execution_script=None, extra_artifact=None):
    script = execution_script or source
    started = time.monotonic()
    proc = subprocess.run(
        [sys.executable, str(script)],
        cwd=script.parent,
        env=env,
        capture_output=True,
        text=True,
    )
    stdout = CURRENT / f"{name}.json"
    stderr = LOGS / f"{name}.stderr.txt"
    stdout.write_text(proc.stdout)
    stderr.write_text(proc.stderr)
    entry = {
        "name": name,
        "source": str(source.relative_to(ROOT)),
        "source_sha256": digest(source),
        "exit_code": proc.returncode,
        "elapsed_seconds": round(time.monotonic() - started, 6),
        "stdout": str(stdout.relative_to(ROOT)),
        "stdout_sha256": digest(stdout),
        "stderr": str(stderr.relative_to(ROOT)),
        "stderr_bytes": stderr.stat().st_size,
    }
    if extra_artifact and extra_artifact.exists():
        full = CURRENT / "temporal_geometry_full.json"
        shutil.copyfile(extra_artifact, full)
        json.loads(full.read_text())
        entry["full_result"] = str(full.relative_to(ROOT))
        entry["full_result_sha256"] = digest(full)
    summary["runs"].append(entry)
    save_summary()
    print(f"{name}: exit={proc.returncode}, seconds={entry['elapsed_seconds']}", flush=True)
    if proc.returncode:
        print(proc.stderr, file=sys.stderr)
        raise SystemExit(proc.returncode)
    json.loads(proc.stdout)
    assert not proc.stderr, f"Unexpected stderr from {name}; inspect {stderr}"


for name, filename in (
    ("supplied_graph", "monitored_graph_checks.py"),
    ("supplied_born_entropy", "monitored_born_entropy_checks.py"),
    ("independent_exact", "independent_exact_checks.py"),
    ("independent_geometry", "independent_geometry_checks.py"),
):
    run_one(name, ROOT / "verification" / "sources" / filename)

with tempfile.TemporaryDirectory(prefix="monitored_temporal_") as temporary:
    work = Path(temporary)
    temporal = ROOT / "verification" / "temporal"
    for filename in ("temporal_geometry_check.py", "baseline_face_walker.py"):
        shutil.copyfile(temporal / filename, work / filename)
    run_one(
        "temporal_geometry",
        temporal / "temporal_geometry_check.py",
        work / "temporal_geometry_check.py",
        work / "temporal_geometry_results.json",
    )

# Verify that execution left every imported original byte unchanged.
for item in manifest["files"]:
    assert digest(ROOT / item["path"]) == item["sha256"], item["path"]
summary["completed_utc"] = utc_now()
summary["all_passed"] = True
save_summary()
print("All five current verification programs passed; original results unchanged.")
