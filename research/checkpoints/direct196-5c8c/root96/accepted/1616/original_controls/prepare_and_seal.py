#!/usr/bin/env python3
"""Pure preparation, read-only preflight and seal; no native invocation."""
from pathlib import Path
import runpy,sys
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
for name in ('prepare_recovery.py','preflight.py','seal_controls.py'):
    runpy.run_path(str(root/name),run_name='__main__')
