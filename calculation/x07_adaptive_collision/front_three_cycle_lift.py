"""Exact third-cell lift test for the existing 27-edge two-cell cycle.

This is a finite coefficient/carry calculation, not a decimal-orbit proof.
The local formula is separately tested against complete symmetric word
normalization for every bounded triple and both inlet/overflow bits.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent


def third_step(g, p, f, t, u):
    e = (t + u) // 10
    c = (f + e) // 10
    b = (p + c) // 10
    right_f = p // 10
    right_t = (f + right_f) // 10
    if g == 0:
        if b == 1:
            return (1, (p + c) % 10 + p % 10,
                    (f + e) % 10 + (f + right_f) % 10)
        return ((p + c) % 10 + p % 10,
                (f + e) % 10 + (f + right_f) % 10,
                (t + u) % 10 + (t + right_t) % 10)
    return (p % 10 + b,
            (p + c) % 10 + (f + right_f) % 10,
            (f + e) % 10 + (t + right_t) % 10)


def normalize(q):
    digits, c = [], 0
    for a in q:
        digits.append((a + c) % 10)
        c = (a + c) // 10
    if c:
        digits.append(c)
    return [a + b for a, b in zip(digits, reversed(digits))], c


def validate_complete_words():
    count = 0
    for g in (0, 1):
        for p in range(19):
            for f in range(19):
                for t in range(19):
                    for u in (0, 1):
                        outer = 1 if g == 0 else 10
                        q = [outer, 10*u, t, f, p, 0, 0,
                             p, f, t, 10*u, outer]
                        nxt, actual_g = normalize(q)
                        assert actual_g == g
                        e = (t+u)//10
                        b = (p+(f+e)//10)//10
                        lo = 5 + (b if g == 0 else 1)
                        actual = (nxt[lo-1], nxt[lo-2], nxt[lo-3])
                        assert actual == third_step(g, p, f, t, u), (
                            q, g, u, actual, third_step(g, p, f, t, u))
                        count += 1
    return count


def main():
    inp = ROOT/'front_pair_potential_search.json'
    cycle = json.loads(inp.read_text())['critical_cycle']
    relations = []
    for edge in cycle:
        _, p, f = edge['source']
        e = edge['front_control']
        g = edge['growth']
        target_pair = tuple(edge['target'][1:])
        rel = []
        for t in range(19):
            for u in (0, 1):
                if (t+u)//10 != e:
                    continue
                target = third_step(g, p, f, t, u)
                assert target[:2] == target_pair
                rel.append([t, u, target[2]])
        relations.append(rel)
    # Exact monodromy relation, retaining a witness for every endpoint pair.
    mono, witnesses, earliest_empty = {}, {}, {}
    for start in range(19):
        current = {start: []}
        for i, rel in enumerate(relations):
            nxt = {}
            for old, u, new in rel:
                if old in current and new not in nxt:
                    nxt[new] = current[old] + [[old, u, new]]
            current = nxt
            if not current:
                earliest_empty[start] = i+1
                break
        mono[start] = sorted(current)
        witnesses[start] = current
    # Remove vertices with no successor until stable. Every possible
    # periodic multi-traversal lift would survive this deletion process.
    alive = set(range(19))
    deletion_rounds = []
    while True:
        removed = sorted(a for a in alive if not any(b in alive for b in mono[a]))
        if not removed:
            break
        deletion_rounds.append(removed)
        alive.difference_update(removed)
    # Also retain a direct stepwise domain trace from unrestricted thirds.
    domains = [list(range(19))]
    for rel in relations:
        domains.append(sorted({c for a, _, c in rel if a in domains[-1]}))
    report = {
        'status': 'EXACT COMPUTATION; Lean proof and generic physical adapter pending',
        'source_input': str(inp),
        'source_input_sha256': hashlib.sha256(inp.read_bytes()).hexdigest(),
        'generator_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'cycle_edges': len(cycle),
        'complete_word_formula_cases': validate_complete_words(),
        'relations': relations,
        'unrestricted_domains': domains,
        'monodromy': mono,
        'earliest_empty': earliest_empty,
        'deletion_rounds': deletion_rounds,
        'surviving_monodromy_vertices': sorted(alive),
        'monodromy_witnesses': witnesses,
        'scope': 'One retained third outside coefficient and one binary deeper inlet; actual source span and orientation still require a generic Lean adapter.'
    }
    (ROOT/'front_three_cycle_lift.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: report[k] for k in (
        'status','cycle_edges','complete_word_formula_cases',
        'unrestricted_domains','monodromy','deletion_rounds',
        'surviving_monodromy_vertices')}))


if __name__ == '__main__':
    main()
