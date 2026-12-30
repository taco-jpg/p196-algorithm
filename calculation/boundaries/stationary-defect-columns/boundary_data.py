#!/usr/bin/env python3
"""Reproduce agent-2's rec0 periodic-lattice boundary table without external Python packages.

Usage from repository root:
  python3 calculation/boundaries/stationary-defect-columns/boundary_data.py
This writes 20 rec0 spatial rows then 39 transient rows to stdout. Redirect
that output to a local file and pass it to boundary_transfer.cpp.
"""

# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[3]

import re
from pathlib import Path

ROOT = (_p196_migration_root)
SOURCE = (_p196_migration_root / 'calculation/periodic/lattice-formats/p8_scc.txt')


def rows(path=SOURCE):
    line = next(l for l in path.read_text().splitlines() if l.startswith('SCC'))
    def blocks(string):
        return [list(map(int, x.split(','))) for x in re.findall(r'\[([^]\n]+)\]', string)]
    prefix, cycle = line.split(' cyc=', 1)
    pathpart = prefix.split(' path=', 1)[1]
    w, b = blocks(cycle), blocks(pathpart)
    assert (len(w), len(b)) == (20, 39)
    assert all(len(row) == 8 and all(0 <= v <= 18 for v in row) for row in w + b)
    return w + b


if __name__ == '__main__':
    for row in rows():
        print(*row)