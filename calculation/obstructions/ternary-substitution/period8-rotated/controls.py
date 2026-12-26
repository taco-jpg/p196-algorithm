#!/usr/bin/env python3
"""Positive b9/b13 controls, reproduced from an existing committed checker."""

# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[4]

from pathlib import Path
import runpy
runpy.run_path(str(_p196_migration_root / 'calculation/obstructions/ternary-substitution/period8/controls.py'),run_name='__main__')
