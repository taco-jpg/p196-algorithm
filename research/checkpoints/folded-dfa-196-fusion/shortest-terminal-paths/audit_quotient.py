"""Replay shortest-path data independently using ordinary decimal integers."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / 'power-refinement'))
sys.path.insert(0, str(root / 'terminal-saturation'))
from audit_models import fold, ordinary, run, step
from audit import normalize


def audit(models, archived, native=None):
    actual = [196]
    for _ in range(125):
        actual.append(step(actual[-1]))
    actual = list(map(fold, actual))
    old = {
        normalize(row['transition'])
        for folder in archived
        for path in Path(folder).glob('*/*.json')
        if 'transition' in (row := json.loads(path.read_text()))
    }
    counts, paths, costs = Counter(), Counter(), Counter()
    seen = set()
    closure_failures = 0
    for path in sorted(Path(models).glob('k*p*/*.json')):
        n, positives = map(int, path.parent.name[1:].split('p'))
        data = json.loads(path.read_text())
        table, mask = data['transition'], data['terminal']
        assert len(table) == len(mask) == n
        assert all(len(row) == 19 and all(type(q) is int and 0 <= q < n for q in row)
                   for row in table)
        assert all(len(row) == 11 and all(type(bit) is bool for bit in row) for row in mask)
        identity = normalize(table)
        assert identity not in old and identity not in seen
        seen.add(identity)

        def accepts(word):
            q, z = run(table, word)
            return mask[q][z]

        assert all(accepts(w) for w in actual[:positives])
        assert len(data['counterexamples']) == 28
        for u, v in data['counterexamples']:
            assert accepts(u) and not accepts(v)
            assert fold(step(ordinary(u))) == v
            closure_failures += 1

        report = path.with_suffix('.quotient').read_text()
        header, *traces = report.splitlines()
        a, product, b, arcs, c, blocked, d, complete = header.split()
        assert (a, b, c, d, complete) == ('product', 'arcs', 'blocked', 'complete', '1')
        assert 0 < int(product) <= min(160*n*n, 1000000)
        assert 0 < int(arcs) <= (11*n)**2 and 0 < int(blocked) <= 11*n
        seed_max = 0 if positives == 72 else 125
        assert traces
        for line in traces:
            kind, t, score, *route = line.split()
            t, score = int(t), int(score)
            assert 0 <= t <= seed_max and route
            assert len(route) - 1 < 11*n
            assert kind in ('edges', 'symbols')
            assert score == (len(route)-1 if kind == 'edges' else sum(map(len, route)))
            u = actual[t]
            for w in route:
                assert run(table, w) == run(table, u)
                u = fold(step(ordinary(w)))
            pal = str(step(ordinary(route[-1])))
            assert pal == pal[::-1]
            paths[n, positives, kind] += 1
            costs[kind, len(route)-1] += 1
        if native is not None:
            payload = [str(n)] + ['0 ' + ' '.join(map(str, row)) for row in table]
            actual_report = subprocess.run([native, '1000000', str(seed_max)],
                                           input='\n'.join(payload)+'\n', check=True,
                                           text=True, capture_output=True).stdout
            assert actual_report == report, str(path)
        counts[n, positives] += 1
    print('Distinct tables by (states, positives):', sorted(counts.items()))
    print('Paths by (states, positives, objective):', sorted(paths.items()))
    print('Path lengths by objective:', sorted(costs.items()))
    print(f'PASS: {sum(counts.values())} tables, {sum(paths.values())} arithmetic paths, '
          f'{closure_failures} literal closure failures.')


if __name__ == '__main__':
    models, lower, *args = sys.argv[1:]
    archived = [lower, *(root / name / 'models' for name in
                        ('fifth-state', 'power-refinement', 'transition-images', 'terminal-saturation'))]
    audit(models, archived, args[0] if args else None)
