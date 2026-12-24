"""fixture.json = the three coefficient tables of lean/P196/Boundaries/Seam76/AssemblyMod11/Data.lean.

    python3 extract_fixture.py           # (re)write fixture.json from Data.lean
    python3 extract_fixture.py --check   # fail unless fixture.json equals the tables in Data.lean
"""
import json, os, re, sys
from pathlib import Path

here = os.path.dirname(os.path.abspath(__file__))
src = open(str((next(p for p in Path(__file__).resolve().parents if (p / "AGENTS.md").is_file() and (p / "lean").is_dir())) / 'lean' / 'P196' / 'Boundaries' / 'Seam76' / 'AssemblyMod11' / 'Data.lean'), encoding='utf-8').read()


def table(name):
    i = src.index('def %s : List (List Nat) :=' % name)
    body = src[i:].split('\n\n', 1)[0]
    return [[int(x) for x in row.split(',')] for row in re.findall(r'\[([0-9, ]+)\]', body)]


fx = {k: table(k) for k in ('rootHeads', 'outerBands', 'innerBands')}
assert [len(fx['rootHeads']), len(fx['outerBands']), len(fx['innerBands'])] == [8, 8, 6]
assert {len(r) for r in fx['rootHeads']} == {39} and {len(r) for r in fx['outerBands']} == {20} and {len(r) for r in fx['innerBands']} == {3}
out = os.path.join(here, 'fixture.json')
if '--check' in sys.argv:
    assert json.load(open(out)) == fx, 'fixture.json differs from Data.lean'
    print('fixture.json matches Data.lean')
else:
    json.dump(fx, open(out, 'w'))
