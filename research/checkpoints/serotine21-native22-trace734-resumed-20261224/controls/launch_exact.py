#!/usr/bin/env python3
"""Enter the one fixed controller after successful, byte-exact restoration."""
from pathlib import Path
import json
import os
import sys

control = Path(__file__).resolve().parent
work = Path(os.environ['P196_CI_WORK']).resolve()
env = dict(os.environ)
env.pop('GH_TOKEN', None)
env.pop('GITHUB_TOKEN', None)
values = json.loads((work / 'gate_env.json').read_text())
assert set(values) == {'P196_R21_GATE_ROOT', 'P196_R21_TOOLCHAIN', 'P196_R21_CHECKER', 'LEAN_SYSROOT', 'LD_LIBRARY_PATH'}
assert Path(values['P196_R21_GATE_ROOT']) == work / 'gate'
assert Path(values['P196_R21_TOOLCHAIN']) == work / 'restored_runtime/runtime/toolchain'
assert Path(values['P196_R21_CHECKER']) == work / 'restored_runtime/runtime/checker/.lake/build/bin/lean4checker'
env.update(values)
os.execve(sys.executable, [sys.executable, str(control / 'check_trace_hosted.py'), '--module',
    'P196.FoldedDFAMonitor.Native22Refutation.SavedRup19528_19591OriginalTrace'], env)
