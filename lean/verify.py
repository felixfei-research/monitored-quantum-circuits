#!/usr/bin/env python3
"""Rebuild the circuit proof snapshot and audit each public theorem's axioms."""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / "logs"
LOGS.mkdir(exist_ok=True)
EXPECTED_MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
command_results: list[dict[str, object]] = []
os.environ.setdefault("LEAN_NUM_THREADS", "2")


def without_lean_comments(text: str) -> str:
    """Keep declaration scanning out of line and nested block comments."""
    out: list[str] = []
    i, depth = 0, 0
    in_string = False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < len(text):
                out.append(text[i + 1])
                i += 2
            else:
                if text[i] == '"':
                    in_string = False
                i += 1
        elif pair == "/-":
            out.append(" ")
            depth = 1
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            in_string = text[i] == '"'
            i += 1
    if depth:
        raise RuntimeError("Unclosed Lean block comment")
    return "".join(out)


def run(args: list[str], log: str) -> str:
    path = LOGS / log
    start = time.monotonic()
    print("START " + " ".join(args), flush=True)
    with path.open("w", encoding="utf-8") as stream:
        stream.write("$ " + " ".join(args) + "\n")
        stream.flush()
        process = subprocess.Popen(args, cwd=ROOT, text=True, stdout=stream, stderr=subprocess.STDOUT)
        while process.poll() is None:
            try:
                process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                print(f"RUNNING {log} elapsed_seconds={int(time.monotonic() - start)}", flush=True)
        stream.write(f"\nEXIT_CODE={process.returncode}\n")
    output = path.read_text(encoding="utf-8")
    elapsed = time.monotonic() - start
    command_results.append({"command": args, "log": "logs/" + log,
                            "exit_code": process.returncode, "elapsed_seconds": round(elapsed, 3)})
    print(f"FINISH {log} exit={process.returncode} elapsed_seconds={elapsed:.2f}", flush=True)
    if process.returncode:
        raise RuntimeError(f"{args!r} failed; see logs/{log}")
    # A recovered elaborator panic can still accompany exit status zero.
    # Such a run is not accepted as a clean verification result.
    diagnostic = re.search(
        r"^(?:PANIC\b|uncaught exception\b|(?:error|warning):|"
        r".*?:\d+:\d+:\s*(?:error|warning)\b)",
        output, re.M | re.I,
    )
    if diagnostic:
        raise RuntimeError(f"Lean diagnostic in successful process; see logs/{log}")
    return "\n".join(output.splitlines()[1:-2])


theorems: list[str] = []
sources: list[dict[str, str]] = []
for source in sorted((ROOT / "Research").glob("*.lean")):
    content = source.read_text(encoding="utf-8")
    # This project deliberately uses no such tokens, including in comments.
    banned = re.findall(
        r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b|skipKernelTC|implemented_by",
        content,
    )
    if banned:
        raise RuntimeError(f"Forbidden proof escape in {source.name}: {banned}")
    code = without_lean_comments(content)
    namespace = re.search(r"^namespace\s+([\w.]+)\s*$", code, re.M)
    if not namespace:
        raise RuntimeError(f"Missing namespace in {source.name}")
    theorems.extend(
        namespace.group(1) + "." + name
        for name in re.findall(
            r"^(?:@\[[^\n]*?\]\s*)*(?:protected\s+)?(?:theorem|lemma)\s+([^\s:(]+)",
            code, re.M,
        )
    )
    sources.append({
        "file": str(source.relative_to(ROOT)),
        "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    })

# The aggregate must import every audited source. This prevents a stale
# historical aggregate from silently excluding the new circuit endpoints.
module_names = [Path(source["file"]).stem for source in sources]
(ROOT / "Research.lean").write_text(
    "\n".join("import Research." + name for name in module_names) + "\n", encoding="utf-8"
)
circuit_module_names = [name for name in module_names if not name.startswith("HF")]
(ROOT / "CircuitVerification.lean").write_text(
    "\n".join("import Research." + name for name in circuit_module_names) + "\n", encoding="utf-8"
)

audit_source = "import Research\n\n" + "\n".join(
    "#print axioms " + name for name in theorems
) + "\n"
(ROOT / "Audit.lean").write_text(audit_source, encoding="utf-8")

version = run(["lake", "env", "lean", "--version"], "lean_version.log").strip()
if "version 4.24.0" not in version:
    raise RuntimeError("Unexpected Lean version: " + version)
mathlib_path = ROOT / ".lake" / "packages" / "mathlib"
mathlib_revision = run(["git", "-C", str(mathlib_path), "rev-parse", "HEAD"],
                       "mathlib_revision.log").strip()
if mathlib_revision != EXPECTED_MATHLIB:
    raise RuntimeError("Mathlib revision does not match the pinned revision")
mathlib_status = run(["git", "-C", str(mathlib_path), "status", "--short", "--untracked-files=no"],
                     "mathlib_source_status.log").strip()
if mathlib_status:
    raise RuntimeError("Tracked Mathlib sources have local modifications")
run(["lake", "--wfail", "build"], "lake_build.log")
run(["lake", "env", "lean", "CircuitVerification.lean"], "circuit_joint_compile.log")
audit = run(["lake", "env", "lean", "Audit.lean"], "axioms.log")
run(["lake", "env", "lean", "CoreStatements.lean"], "core_statements.log")

dependencies: dict[str, list[str]] = {}
for name, axioms in re.findall(
    r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit
):
    dependencies[name] = [x.strip() for x in axioms.split(",") if x.strip()]
for name in re.findall(r"'([^']+)' does not depend on any axioms", audit):
    dependencies[name] = []

standard = {"propext", "Classical.choice", "Quot.sound"}
for name in theorems:
    if name not in dependencies:
        raise RuntimeError(f"No axiom-audit output for {name}")
    unexpected = set(dependencies[name]) - standard
    if unexpected:
        raise RuntimeError(f"Unexpected axioms for {name}: {unexpected}")

after_sources = [
    {"file": str(source.relative_to(ROOT)), "sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
    for source in sorted((ROOT / "Research").glob("*.lean"))
]
if after_sources != sources:
    raise RuntimeError("Source snapshot changed during verification; freeze it and rerun")

report = {
    "verified_at_utc": datetime.now(timezone.utc).isoformat(),
    "lean_version": version,
    "mathlib_revision": mathlib_revision,
    "mathlib_tracked_sources_clean": True,
    "build_exit_code": 0,
    "circuit_joint_compile_exit_code": 0,
    "axiom_audit_exit_code": 0,
    "core_statement_check_exit_code": 0,
    "named_theorem_count": len(theorems),
    "proof_escape_tokens_found": [],
    "fatal_diagnostics_found": [],
    "theorem_axioms": dependencies,
    "sources": sources,
    "circuit_module_names": circuit_module_names,
    "source_snapshot_unchanged_during_verification": True,
    "commands": command_results,
    "lean_num_threads": os.environ["LEAN_NUM_THREADS"],
    "scope": "Monitored quantum circuit dependency verification, circuit-only publication export. Main-paper certification is linked by the manuscript-equivalence audit.",
}
(ROOT / "verification_report.json").write_text(
    json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
)
print(json.dumps({
    "build": "PASS",
    "axiom_audit": "PASS",
    "named_theorems": len(theorems),
    "lean_version": version,
    "report": "verification_report.json",
}, ensure_ascii=False))
