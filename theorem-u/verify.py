"""Clean build and independent proof replay. Run with Python 3.9+ and elan."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
TARGETS = ["UnarySharp." + name for name in ("theorem_U", "optimal", "word_cutoff")]
FILES = [ROOT / name for name in (
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "UnarySharp.lean", "Audit.lean"
)] + sorted((ROOT / "UnarySharp").glob("*.lean"))


def verify(work, log):
    def report(s):
        print(s, flush=True)
        print(s, file=log, flush=True)

    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    report("Theorem U | clean build from source | SHA-256")
    for path in FILES:
        name = path.relative_to(ROOT)
        data = path.read_bytes()
        report(hashlib.sha256(data).hexdigest() + "  " + name.as_posix())
        if path.suffix == ".lean" and re.search(
                rb"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", data):
            raise ValueError(f"Review required in {name}")
        (work / name).parent.mkdir(exist_ok=True)
        (work / name).write_bytes(data)

    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=work, env=env,
                                     encoding="utf-8").strip()
    binaries = Path(prefix) / "bin"
    env["PATH"] = str(binaries) + os.pathsep + env["PATH"]

    def run(tool, *args, output=None):
        report("\n$ " + " ".join((tool,) + args))
        exe = binaries / (tool + (".exe" if os.name == "nt" else ""))
        p = subprocess.run([str(exe), *args], cwd=work, env=env,
                           stdout=output or subprocess.PIPE, stderr=subprocess.STDOUT if
                           output is None else subprocess.PIPE)
        msg = (p.stdout or p.stderr or b"").decode("utf-8", "replace").strip()
        if msg:
            report(msg)
        p.check_returncode()
        return msg

    version = run("lean", "--version")
    pinned = (work / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {pinned}," not in version:
        raise RuntimeError("Lean version differs from lean-toolchain")
    run("lake", "build")
    env["LEAN_PATH"] = str(work / ".lake/build/lib/lean")
    replay = run("leanchecker", "-v", "UnarySharp")
    modules = {"UnarySharp"} | {"UnarySharp." + p.stem for p in (work / "UnarySharp").glob("*.lean")}
    if set(re.findall(r"replaying (\S+)", replay)) != modules:
        raise RuntimeError("Incomplete module replay")
    audit = run("lean", "--trust=0", "-DwarningAsError=true", "Audit.lean")
    results = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit))
    expected = set(re.findall(r"#print axioms (\S+)", (work / "Audit.lean").read_text(encoding="utf-8")))
    if not set(TARGETS) <= expected or set(results) != expected:
        raise RuntimeError("Incomplete axiom audit")
    for name, used in results.items():
        if not set(used.split(", ")) <= set(AXIOMS):
            raise RuntimeError(f"Unexpected axiom in {name}")
    with (work / "U.export").open("wb") as export:
        run("leanexport", "UnarySharp", "--", *TARGETS, output=export)
    run("leanchecker", "--from-export", "U.export")
    config = dict(export_file_path="U.export", permitted_axioms=AXIOMS,
                  unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                  print_success_message=True, pp_declars=TARGETS, pp_options={"proofs": False},
                  pp_to_stdout=True)
    (work / "nanoda.json").write_text(json.dumps(config), encoding="utf-8")
    external = run("nanoda_bin", "nanoda.json")
    if not all("theorem " + target in external for target in TARGETS):
        raise RuntimeError("External checker did not print every requested theorem")
    report("\nPASS | clean build, module replay, axiom audit, export replay and Nanoda")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="unary-sharp-") as tmp:
        with (ROOT / "verification.log").open("w", encoding="utf-8") as log:
            verify(Path(tmp), log)
