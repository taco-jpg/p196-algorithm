#!/usr/bin/env python3
"""Finite functional regression for tsat.py's omitted-target guard.

From the repository root:
  python3 calculation/boundaries/periodic-lattice-centres/sat-windows/omitted_target_guard/regression.py

The complete assignments are recorded physical trajectories, not solver output.
Only small controls are encoded. The T160 checks construct rooted prefixes but
do not build their formulas. No SAT solver is imported or called.
"""

# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[5]

import argparse
import ast
import importlib.util
import json
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]


def read_json(name):
    return json.loads((HERE / name).read_text())


def assignment(name):
    model = read_json(name)
    assert {abs(v) for v in model} == set(range(1, len(model) + 1))
    return {abs(v): v > 0 for v in model}


def satisfies(clauses, truth):
    return all(any(truth[abs(v)] == (v > 0) for v in clause)
               for clause in clauses)


def ordinary_step(word):
    value = sum(v * 10**i for i, v in enumerate(word))
    digits = list(map(int, str(value)[::-1]))
    result = [digits[i] + digits[-1-i] for i in range(len(digits))]
    assert sum(v * 10**i for i, v in enumerate(result)) == (
        value + int(str(value)[::-1]))
    return result


def check_lean_data(cnf, negative, positive, truth):
    directory = REPO / 'lean/P196/Obstructions/EncodingCounterexamples/OmittedTargetGuard'
    text = (directory / 'CNFControl.lean').read_text()
    blocks = re.findall(
        r'^def controlBlock\d+ : List \(List Int\) := (.+)$', text, re.M)
    assert [c for block in blocks for c in ast.literal_eval(block)] == cnf
    match = re.search(r'^def positiveVars : List Nat := (.+)$', text, re.M)
    assert ast.literal_eval(match.group(1)) == [v for v, yes in truth.items() if yes]
    text = (directory / 'Controls.lean').read_text()
    for name, expected in [
        ('source', negative['source']), ('actual', negative['actual']),
        ('target', negative['target']), ('badCentre', negative['cS']),
        ('positiveTarget', positive['target']), ('positiveCentre', positive['cS']),
    ]:
        match = re.search(r'^def ' + name + r' : List Nat := (.+)$', text, re.M)
        assert ast.literal_eval(match.group(1)) == expected, name


def check_equality_channels(tsat, source):
    tree = ast.parse(source.read_text())
    inst = next(n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == 'Inst')
    build = next(n for n in inst.body if isinstance(n, ast.FunctionDef) and n.name == 'build')
    eqv = next(n for n in build.body if isinstance(n, ast.FunctionDef) and n.name == 'eqv')
    encoder = tsat.Enc(keep=True)
    u, v = encoder.new(19), encoder.new(19)
    env = {'E': encoder, 'D': 19}
    module = ast.fix_missing_locations(ast.Module(body=[eqv], type_ignores=[]))
    exec(compile(module, str(source) + ':eqv', 'exec'), env)
    env['eqv'](u, v)
    assert len(encoder.cl.keep) == 38
    for a in range(19):
        for b in range(19):
            truth = {**{x: i == a for i, x in enumerate(u)},
                     **{x: i == b for i, x in enumerate(v)}}
            assert satisfies(encoder.cl.keep, truth) == (a == b), (a, b)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tsat', type=Path, default=HERE.parent / 'tsat.py')
    args = parser.parse_args()
    source = args.tsat.resolve()
    # Preserve the repository's existing rec0 data loader when --tsat is a copy.
    sys.path.insert(0, str(HERE.parent))
    _p196_migration_sys.path.insert(0, str(_p196_migration_root / 'calculation/boundaries/periodic-lattice-centres/sat-windows')); import tsat as data_loader
    lattice = data_loader.load_lattice('rec0')
    spec = importlib.util.spec_from_file_location('candidate_tsat', source)
    tsat = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tsat)

    negative = read_json('missing_prefix_guard_control.json')
    positive = read_json('valid_long_centre_control.json')
    old_cnf = read_json('missing_prefix_guard_cnf.json')
    truth = assignment('missing_prefix_guard_model.json')
    truth8 = assignment('valid_long_centre_model.json')
    half = lattice.B[0] + lattice.W[0]
    source_word = half + [0, 0] + half[::-1]
    actual = ordinary_step(source_word)
    assert source_word == negative['source'] == positive['source']
    assert actual == negative['actual']
    assert len(old_cnf) == 2538 and len(truth) == 241
    assert satisfies(old_cnf, truth)
    check_lean_data(old_cnf, negative, positive, truth)

    def negative_instance(**kwargs):
        inst = tsat.Inst(lattice, 1, 1, -1, [0, 0], negative['cS'])
        encoder = inst.build(keep=True, **kwargs)
        assert encoder.nv == 241
        return inst, encoder

    inst, encoder = negative_instance()
    assert not inst.final_prefix_ok and not inst.final_phase_ok
    assert inst.wordS({}) == negative['target'] != actual
    assert actual[0] == 8 and inst.wordS({})[0] == 17
    assert [] in encoder.cl.keep, 'missing omitted-prefix rejection'
    assert sum(not clause for clause in encoder.cl.keep) == 38
    assert [clause for clause in encoder.cl.keep if clause] == old_cnf

    _, prefix = negative_instance(prefix_k=1)
    assert sum(not clause for clause in prefix.cl.keep) == 1
    _, no_units = negative_instance(units=False)
    assert [] in no_units.cl.keep
    for kwargs in ({'prefix_k': 0}, {'planted': actual[:61]},
                   {'planted': actual[:61], 'units': False}):
        _, encoder = negative_instance(**kwargs)
        assert satisfies(encoder.cl.keep, truth), kwargs
    planted_wrong = actual[:61]
    planted_wrong[0] = 17
    _, encoder = negative_instance(planted=planted_wrong)
    assert [] in encoder.cl.keep

    actual8 = source_word
    for _ in range(8):
        actual8 = ordinary_step(actual8)
    assert actual8 == positive['target']
    inst8 = tsat.Inst(lattice, 1, 8, -1, [0, 0], positive['cS'])
    assert not inst8.final_prefix_ok and inst8.final_phase_ok
    assert len(inst8.R[8]) == 55 > inst8.H1 == 39
    assert inst8.wordS({}) == actual8
    encoder8 = inst8.build(keep=True)
    assert encoder8.nv == len(truth8) == 2513
    assert len(encoder8.cl.keep) == 28096
    assert satisfies(encoder8.cl.keep, truth8)

    # The omitted target also supports don't-care and shared free symbols.
    for entry in (None, ('v', 'omitted')):
        centre = positive['cS'].copy()
        centre[0] = centre[-1] = entry
        inst = tsat.Inst(lattice, 1, 8, -1, [0, 0], centre)
        encoder = inst.build(keep=True)
        extended = dict(truth8)
        if entry is not None:
            ids = inst.free['omitted']
            extended.update({v: i == 17 for i, v in enumerate(ids)})
            assert [ids[17]] in encoder.cl.keep
            assert inst.decode_free([v if yes else -v for v, yes in extended.items()]) == {'omitted': 17}
        assert encoder.nv == len(extended)
        assert satisfies(encoder.cl.keep, extended)
    inst = tsat.Inst(lattice, 1, 8, -1, [0, 0], centre)
    encoder = inst.build(keep=True, fixvals={'omitted': 18})
    ids = inst.free['omitted']
    assert [ids[17]] in encoder.cl.keep and [ids[18]] in encoder.cl.keep
    assert [-ids[17], -ids[18]] in encoder.cl.keep

    # Cheap constructor-only checks: every newly checked constant already agrees
    # for the existing q8 and q160 T160/C50 formulas. No formula is constructed.
    for q, expected_count in ((8, 67), (160, 3107)):
        centre = tsat.fixed_centre_specs(50)
        inst = tsat.Inst(lattice, q, 160, 2, centre, centre)
        assert inst.final_prefix_ok and inst.final_phase_ok
        assert inst.a[160] == expected_count < inst.H1
        assert inst.R[160][:expected_count] == inst.half1[:expected_count]
    check_equality_channels(tsat, source)
    print('PASS: exact recorded CNF/model; rejected wrong target; preserved valid '
          'long-centre, planted, partial, free and unspecified targets; all 19 '
          'equality channels; q8/q160 omitted constants agree.')


if __name__ == '__main__':
    main()
