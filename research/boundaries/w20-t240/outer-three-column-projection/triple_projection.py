#!/usr/bin/env python3
"""Coherent three-column necessary relaxation of the original W20 T240 checker.

Width >= 4 only. Source and target triples are shared across the exact 240
edges, including 239 -> 0. On a moving edge, the fourth source coefficient
and the carry from its deeper suffix are edge-local existential witnesses.
The full low exit, deeper temporal sharing, scalar boundary, and full cap
equations are deliberately not certified by this necessary projection.
"""
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
UPSTREAM = ROOT / 'provenance'
sys.path.insert(0, str(UPSTREAM))
from head_projection import ports, norm

PAIR_BYTES = (ROOT / 'pair_support_input.json').read_bytes()
PAIR_DATA = json.loads(PAIR_BYTES)
PAIR_DOMAINS = [set(map(tuple, xs)) for xs in PAIR_DATA['domains']]
HORIZON = 240
assert len(PAIR_DOMAINS) == HORIZON

def edge_candidates(t, src):
    """Exact normalized-prefix relation, with coupled low/high carries."""
    p = ports(t)
    target_pairs = PAIR_DOMAINS[(t + 1) % HORIZON]
    out = []
    if p['advance']:
        assert p['clock'] == 1
        for fourth in range(19):
            coeffs = list(src) + [fourth]
            low, _ = norm(coeffs, p['low'])
            if low[0] + p['preceding'] != p['target']:
                continue
            for deeper in range(2):
                high_rev, high_exit = norm(coeffs[::-1], deeper)
                if high_exit != p['high']:
                    continue
                high = high_rev[::-1]
                dst = (low[1] + high[0], low[2] + high[1], low[3] + high[2])
                if dst[:2] not in target_pairs:
                    continue
                assert all(x <= 18 for x in dst)
                out.append(dict(target=dst, fourth=fourth, deeper=deeper,
                                tail_carry=(fourth + deeper) // 10))
    else:
        low, _ = norm(list(src), p['low'])
        for tail_carry in range(2):
            high_rev, high_exit = norm(list(src)[::-1], tail_carry)
            if high_exit != p['high']:
                continue
            high = high_rev[::-1]
            if p['clock'] == 0:
                dst = tuple(low[j] + high[j] for j in range(3))
            else:
                dst = (low[0] + p['preceding'], low[1] + high[0], low[2] + high[1])
            if dst[:2] not in target_pairs:
                continue
            assert all(x <= 18 for x in dst)
            out.append(dict(target=dst, fourth=None, deeper=None, tail_carry=tail_carry))
    return out

def build_layers():
    layers = []
    for t in range(HORIZON):
        graph = {}
        for pair in sorted(PAIR_DOMAINS[t]):
            for z in range(19):
                src = pair + (z,)
                es = edge_candidates(t, src)
                if es:
                    graph[src] = es
        layers.append(graph)
    return layers

def defect_mask(t, src):
    if t % 80 == 45 and src[0] == 9:
        return 1 << (t // 80)
    return 0

def reconstruct(hist, start, final_mask):
    key = (start, final_mask)
    rows = []
    for t in range(HORIZON - 1, -1, -1):
        previous, witness = hist[t + 1][key]
        rows.append(dict(t=t, source=previous[0], target=key[0],
                         **{k:v for k,v in witness.items() if k != 'target'}))
        key = previous
    rows.reverse()
    assert key == (start, 0)
    assert all(tuple(r['target']) == tuple(rows[(t+1) % HORIZON]['source'])
               for t, r in enumerate(rows))
    return rows

def find_profiles(layers):
    found = {}
    explored = 0
    for pair in sorted(PAIR_DOMAINS[0]):
        for z in range(19):
            start = pair + (z,)
            explored += 1
            hist = [{(start, 0):None}]
            for t in range(HORIZON):
                nxt = {}
                for key in hist[-1]:
                    src, mask = key
                    mask2 = mask | defect_mask(t, src)
                    for edge in layers[t].get(src, []):
                        target_key = (edge['target'], mask2)
                        if target_key not in nxt:
                            nxt[target_key] = (key, edge)
                hist.append(nxt)
                if not nxt:
                    break
            if len(hist) == HORIZON + 1:
                for mask in range(8):
                    if mask not in found and (start, mask) in hist[-1]:
                        found[mask] = reconstruct(hist, start, mask)
            if len(found) == 8:
                return found, explored
    return found, explored

def cycle_support(layers):
    support = [set() for _ in range(HORIZON)]
    returning = []
    graphs = [{s:{e['target'] for e in es} for s,es in g.items()} for g in layers]
    for pair in sorted(PAIR_DOMAINS[0]):
        for z in range(19):
            start = pair + (z,)
            fwd = [{start}]
            for t in range(HORIZON):
                fwd.append({u for s in fwd[-1] for u in graphs[t].get(s, set())})
            if start not in fwd[-1]:
                continue
            returning.append(start)
            live = {start}
            for t in range(HORIZON - 1, -1, -1):
                live = {s for s in fwd[t] if graphs[t].get(s, set()) & live}
                support[t] |= live
    return returning, support

def main():
    begun = time.monotonic()
    layers = build_layers()
    profiles, explored = find_profiles(layers)
    returning, support = cycle_support(layers)
    report = dict(
        status='COMPUTED_NOT_LEAN_VERIFIED',
        scope='Necessary width>=4 three-column relaxation; not a capsB witness.',
        source_commit='a351479a348b329da35aec31b55f87ca101a9594',
        upstream_pair_sha256=hashlib.sha256(PAIR_BYTES).hexdigest(),
        horizon=HORIZON, time_rows_identified_only_by_exact_wrap=True,
        candidate_states=sum(19*len(ps) for ps in PAIR_DOMAINS),
        active_sources=[len(g) for g in layers],
        edge_counts=[sum(len(es) for es in g.values()) for g in layers],
        starts_explored_for_profiles=explored,
        surviving_masks=sorted(profiles),
        defects_by_mask={str(m):[45+80*j for j in range(3) if m & (1<<j)]
                         for m in profiles},
        returning_starts=returning,
        support_counts=[len(ss) for ss in support],
        support=[sorted(ss) for ss in support],
        seconds=time.monotonic()-begun)
    (ROOT / 'triple_summary.json').write_text(json.dumps(report, indent=2)+'\n')
    for mask, rows in profiles.items():
        witness = dict(status='COMPUTED_NOT_LEAN_VERIFIED',
                       scope=report['scope'], horizon=HORIZON,
                       defect_mask=mask, rows=rows)
        (ROOT / f'triple_witness_mask{mask}.json').write_text(json.dumps(witness, indent=2)+'\n')
    (ROOT / 'pair_support_input.json').write_bytes(PAIR_BYTES)
    print(json.dumps({k:v for k,v in report.items()
                      if k not in {'active_sources','edge_counts','support','support_counts'}}))
    print(json.dumps(dict(max_support=max(report['support_counts']),
                          total_edges=sum(report['edge_counts']),
                          phase45_support={str(t):sorted(support[t]) for t in [45,125,205]})))

if __name__ == '__main__':
    main()
