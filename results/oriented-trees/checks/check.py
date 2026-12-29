"""Run the three finite tests with assertions enabled."""

import runpy

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE to enable assertions.")

print("Checking sync", flush=True)
runpy.run_module("sync", run_name="__main__")
print("Checking algebra", flush=True)
runpy.run_module("algebra", run_name="__main__")
print("Checking walks", flush=True)
runpy.run_module("walks", run_name="__main__")
