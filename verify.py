"""Check the log-convexity theorem, its strict version and the disproof of the second conjecture using a local Mathlib build."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
LEAN = "leanprover/lean4:v4.33.1"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
HASHES = {
    "Statement.lean": "52fc8283a9fbc5c53eb3fc1e358a534f0eb6874842b395897f5a36cb35e45738",
    "Proof.lean": "cfea6d3a73a4c47bb389da1abb8f9e619128a7e4f78c944e56edae62f80c4e3d",
    "Strict.lean": "a3c5b6959604f1b11c2ea31367a484a7bf036e9d14b1213f1e0268f4a1f4f918",
    "Second.lean": "f2ccdb553e8781d17593dd15b67918c282b5935b8e97180bc5b43f2e6fa4abfc",
}
GUARD = """import Strict
example : type_of% @_root_.OMA.S_mo_107534.main := _root_.OMA.solution
"""
RESULTS = ["OMA.solution"] + ["PowerSumRatio." + name for name in (
    "strict_log_convexity", "alzer_jagers_slope", "alzer_jagers", "gao_bennett", "all_lengths",
    "second_conjecture_false")]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    args = [a for a in sys.argv[1:] if a != "--replay"]
    require(len(args) == 1, "Usage: python verify.py [--replay] PATH_TO_MATHLIB")
    lib = Path(args[0]).resolve()
    require((lib / ".lake/build/lib/lean/Mathlib.olean").is_file(),
            "Build the Mathlib cache first. See VERIFY.md.")
    rev = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"]).decode().strip()
    require(rev == MATHLIB, "Unexpected Mathlib revision")
    for name, digest in HASHES.items():
        data = (ROOT / "lean" / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, "Changed input: " + name)
    # A Mathlib checkout may be standalone or a Lake dependency.
    deps = lib.parent if lib.parent.name == "packages" else lib / ".lake/packages"
    builds = [lib / ".lake/build/lib/lean"]
    packages = json.loads((lib / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    for pkg in packages:
        path = deps / pkg["name"] / ".lake/build/lib/lean"
        if path.is_dir():
            builds.append(path)
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="powersum-") as temp:
        work = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *builds])),
                   ELAN_TOOLCHAIN=LEAN)
        def run(*args, tool="lean"):
            p = subprocess.run([tool, *args], cwd=work, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            output = p.stdout.decode("utf-8", errors="replace")
            if p.returncode:
                print(output[-5000:])
                raise SystemExit(p.returncode)
            return output
        version = run("--version").strip()
        require("version 4.33.1" in version, version)
        print(version, "\nMathlib", rev, flush=True)
        target = work / "OMAStatements/S_mo_107534.lean"
        target.parent.mkdir()
        shutil.copyfile(ROOT / "lean/Statement.lean", target)
        for name in ("Proof.lean", "Strict.lean", "Second.lean"):
            shutil.copyfile(ROOT / "lean" / name, work / name)
        run("-j4", "-R", ".", "-o", "OMAStatements/S_mo_107534.olean", "OMAStatements/S_mo_107534.lean")
        print("Compiled the target in a fresh directory.", flush=True)
        output = run("-j4", "-R", ".", "-o", "Proof.olean", "Proof.lean")
        print("Compiled Proof.lean after", round(time.monotonic() - started), "s,",
              output.count(": warning:"), "warnings", flush=True)
        output = run("-j4", "-R", ".", "-o", "Strict.olean", "Strict.lean")
        print("Compiled Strict.lean after", round(time.monotonic() - started), "s. Lean's report:")
        print(output.strip(), flush=True)
        second = run("-j4", "-R", ".", "-o", "Second.olean", "Second.lean")
        print("Compiled Second.lean after", round(time.monotonic() - started), "s. Lean's report:")
        print(second.strip(), flush=True)
        output += second
        (work / "Guard.lean").write_bytes(GUARD.encode("utf-8"))
        run("-j4", "Guard.lean")
        print("OMA.solution matches the target.")
        for name in RESULTS:
            matches = re.findall("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
            require(len(matches) == 1, output[-1500:])
            axioms = {x.strip() for x in matches[0].split(",")}
            require(axioms == {"propext", "Classical.choice", "Quot.sound"}, name + " " + repr(axioms))
            print(name + ":", ", ".join(sorted(axioms)))
        if "--replay" in sys.argv:
            # The kernel checks every declaration again from the compiled files.
            print(run("-v", "Proof", "Strict", "Second", tool="leanchecker").strip())
            print("Replayed Proof, Strict and Second in the kernel.")
        print("Elapsed seconds:", round(time.monotonic() - started))


if __name__ == "__main__":
    main()
