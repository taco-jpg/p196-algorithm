"""Independent literal-first-N comparison for the cycle prefilter."""
import argparse
from array import array
import hashlib
import json
from pathlib import Path
import random
import re
import sys
import tempfile
from matrix_guard import FORCED, PREFIX, FAMILIES, FORK_LEFT, FORK_RIGHT
from matrix_guard import preflight, run, load_matrix

HERE = Path(__file__).resolve().parent

def literal(table):
    positive = {(run(table, p), c) for _, p, c in FORCED}
    for j in range(len(table) // 19):
        for _, suffix, center, _ in FAMILIES:
            if (run(table, PREFIX + (0,) * j + suffix), center) in positive:
                return j
    return None

def prefix_fixture():
    nodes = [{}]
    for word in [p for _, p, _ in FORCED] + [PREFIX, FORK_LEFT, FORK_RIGHT]:
        q = 0
        for x in word:
            if x not in nodes[q]:
                nodes[q][x] = len(nodes)
                nodes.append({})
            q = nodes[q][x]
    dead = len(nodes)
    table = array('I', (dead for _ in range(19 * (dead + 1))))
    for q, row in enumerate(nodes):
        for x, dest in row.items():
            table[19*q+x] = dest
    q = run(table, PREFIX)
    table[19*q] = q
    return table

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--padded-source', type=Path, required=True)
    args = parser.parse_args()
    rng = random.Random(529)
    cases = exclusions = 0
    for n in range(1, 65):
        for _ in range(20):
            table = array('I', (rng.randrange(n) for _ in range(19*n)))
            expected = literal(table)
            result = preflight(table, check_fork=False)
            assert (result['status'] == 'REFUTED') == (expected is not None)
            if expected is not None:
                assert result['padding'] == expected
                assert result['positive_trace'][-1] == result['negative_trace'][-1]
                exclusions += 1
            cases += 1
    survivor = prefix_fixture()
    assert literal(survivor) is None
    alive = preflight(survivor)
    assert alive['status'] == 'NECESSARY_GUARDS_SURVIVE'
    assert (alive['cycle_start'], alive['cycle_length']) == (0, 1)
    with tempfile.TemporaryDirectory() as directory:
        p = Path(directory) / 'matrix.bin'
        payload = array('I', survivor)
        if sys.byteorder != 'little':
            payload.byteswap()
        p.write_bytes(payload.tobytes())
        assert load_matrix(p) == survivor
        p.write_bytes(b'bad')
        try:
            load_matrix(p)
        except ValueError:
            pass
        else:
            raise AssertionError('Invalid byte count was accepted')
    for invalid in ([], [0]*18, [-1]*19, [1]*19):
        try:
            preflight(invalid)
        except ValueError:
            pass
        else:
            raise AssertionError('Invalid transition domain was accepted')
    source = args.padded_source.read_text()
    for time, pairs, center in FORCED:
        match = re.search(r'def w' + str(time) + r' : Word := ⟨(\[[^\]]*\]),some (\d+)⟩', source)
        assert match and tuple(json.loads(match[1])) == pairs and int(match[2]) == center
    report = dict(status='PASS', random_tables=cases, literal_padding_exclusions=exclusions,
                  survivor_fixture=alive, source_literal_bindings=5,
                  scope='Implementation checks only; no new arithmetic query or positive certificate',
                  code_sha256=hashlib.sha256((HERE/'matrix_guard.py').read_bytes()).hexdigest())
    (HERE/'IMPLEMENTATION_CHECK.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))

if __name__ == '__main__':
    main()
