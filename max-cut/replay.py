"""Replay the Lean proof. Invoke via lake env python replay.py."""
from __future__ import annotations
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "build65"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3, help="parallel interval checks")
    parser.add_argument("--interpreted", action="store_true",
                        help="skip the Lean-generated shared library, still use native_decide")
    args = parser.parse_args()
    if not 1 <= args.jobs <= 18:
        parser.error("--jobs must be between 1 and 18")
    os.chdir(ROOT)
    OUT.mkdir(exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(OUT), env.get("LEAN_PATH", "")])
    env["LEAN_NUM_THREADS"] = "2"
    start = time.perf_counter()

    def execute(cmd):
        result = subprocess.run([str(x) for x in cmd], env=env, text=True, encoding="utf-8",
                                errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            print(result.stdout, flush=True)
            raise RuntimeError("Failed " + " ".join(map(str, cmd)))
        return result.stdout

    print(execute(["lean", "--version"]).strip(), flush=True)
    ext = {"win32": ".dll", "darwin": ".dylib"}.get(sys.platform, ".so")
    lib = OUT / ("Machine65" + ext)
    generated = OUT / "Machine65.c"
    plugin = [] if args.interpreted else ["--plugin=" + str(lib)]

    def check(name, extra=()):
        then = time.perf_counter()
        cmd = ["lean", "-DwarningAsError=true", *extra, "-o", OUT / (name + ".olean"),
               "./" + name + ".lean"]
        report = execute(cmd)
        if "sorryAx" in report:
            raise RuntimeError("Unexpected dependency on sorryAx")
        if report:
            print(report.rstrip(), flush=True)
        print("PASS", name, round(time.perf_counter() - then, 2), "s", flush=True)

    check("Machine65", [] if args.interpreted else ["-c", str(generated)])
    if not args.interpreted:
        # This is the standard Lean compiler output, without changes or external code.
        execute(["leanc", "-O3", "-shared", "-o", lib, generated])
    check("OrdinalMaxCut")
    check("Verifier65")
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(lambda i: check(f"Band{i:02d}", plugin),
                      [17,16,15,12,13,7,14,6,11,8,9,10,5,4,3,2,1,0]))
    check("VerifiedMaxCut")
    print("All Lean modules passed in", round(time.perf_counter()-start, 2), "seconds.")

if __name__ == "__main__":
    main()
