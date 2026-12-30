#!/usr/bin/env python3
"""Mandatory existing base-9 and base-13 controls, from committed repository."""

# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[4]

from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
src=(_p196_migration_root / 'calculation/obstructions/ternary-substitution/overflow-step/independent.py')
spec=spec_from_file_location('a13_existing_controls',src)
m=module_from_spec(spec);spec.loader.exec_module(m)
m.published_controls()
print('MANDATORY EXISTING BASE-9 AND BASE-13 CONTROLS PASS')
