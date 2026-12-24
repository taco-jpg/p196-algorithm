"""Once-only necessary-prefix discovery for the seven remaining fifths.

Preparation reads prior artifacts and checked literal families only. Execution
journals every new transition before and after evaluation. It never imports
the original CSP, constructs a model, queries a solver, or enables a live cut.
Any mathematical claim still requires an actual Lean certificate and replay.
"""
from pathlib import Path
import argparse
import ast
import hashlib
import json
import os
import re
import resource
import subprocess
import time

ROOT = Path('/workspace/scratch/d64b00a14a2d')
HERE = Path(__file__).resolve().parent
HELPER = ROOT / 'carry_invariant/prefix_certificate_search.py'
HELPER_SHA = '4322623131fb180c80dc0257c05491ac91ff0b3a2b7566d77e7a6c886c60c7a0'
TABLE = Path('/workspace/scratch/3bf3583add39/p196_work/P196/N76WidthFourExclusion/WidthFourFrames.lean')
TABLE_SHA = '99940b2a6cf8f2b5749e566831636d5972abd2850480583ab5f40466d73f7911'
SEEDS = [[17, 4, 13, 14, fifth] for fifth in range(11, 18)]
ALIASES_FOR_DEDUP_ONLY = [[17, 4, 13, 5, fifth - 9] for fifth in range(11, 18)]
NAMES = ['174132', '174133', '174134', '1741359', '174139']
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()


def save_new(path, value):
    data = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with path.open('xb') as f:
        f.write(data); f.flush(); os.fsync(f.fileno())
    fd = os.open(path.parent, os.O_RDONLY)
    os.fsync(fd); os.close(fd)


def append(f, record):
    f.write((json.dumps(record, sort_keys=True) + '\n').encode())
    f.flush(); os.fsync(f.fileno())


def known_families():
    result, bindings = {}, []
    for name in NAMES:
        base = ROOT / ('carry_invariant/P196/N228RootPrefix' + name)
        if name == '174139':
            base = ROOT / 'carry_invariant/remote_ci174139/source/lean/P196/N228RootPrefix174139'
        tables = {}
        for path in sorted(base.glob('*.lean')):
            text = path.read_text()
            found = re.findall(r'def prefixes(\d+)\s*:\s*List \(List Nat\)\s*:=\s*(\[.*\])', text)
            if not found:
                continue
            bindings.append({'path': str(path), 'sha256': sha(path), 'namespace': 'N228RootPrefix' + name})
            for phase, literal in found:
                rows = ast.literal_eval(literal)
                assert all(isinstance(row, list) and all(type(x) is int for x in row) for row in rows)
                assert phase not in tables or tables[phase] == rows
                tables[phase] = rows
        result[name] = tables
    assert all(result[name] for name in NAMES)
    return result, bindings


def prepare():
    assert not (HERE / 'dedup_audit.json').exists(), 'Existing preparation must be read rather than replaced.'
    assert sha(HELPER) == HELPER_SHA and sha(TABLE) == TABLE_SHA
    dirs = [ROOT / x for x in ['carry_invariant', 'head17', 'closure_audit', 'entry_construction']]
    names = subprocess.run(['rg', '--files', '-g', '*.json', *map(str, dirs)],
                           check=True, capture_output=True, text=True).stdout.splitlines()
    fields = {'initial', 'initial_prefix', 'initial_prefixes', 'seeds', 'initial_rows'}
    matches, records, unreadable, oversized = [], [], [], []
    def integer_lists(value):
        if isinstance(value, list):
            if value and all(type(x) is int for x in value):
                yield value
            else:
                for child in value:
                    yield from integer_lists(child)
    def initial_records(value):
        if isinstance(value, dict):
            for key, child in value.items():
                if key in fields:
                    for row in integer_lists(child):
                        yield key, row
                elif isinstance(child, (dict, list)):
                    yield from initial_records(child)
        elif isinstance(value, list):
            for child in value:
                if isinstance(child, (dict, list)):
                    yield from initial_records(child)
    for name in names:
        path = Path(name)
        if HERE in path.parents or not any(x in path.name.lower() for x in ['prefix', 'probe', 'states', 'result', 'summary', 'extraction']):
            continue
        try:
            raw = path.read_bytes()
        except OSError as error:
            unreadable.append({'path': name, 'error': str(error)}); continue
        if len(raw) > 20 * 1024**2:
            oversized.append({'path': name, 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()})
            continue
        try:
            found = list(initial_records(json.loads(raw)))
        except (ValueError, UnicodeError):
            continue
        if found:
            records.append({'path': name, 'sha256': hashlib.sha256(raw).hexdigest(), 'initial_records': len(found)})
        for field, row in found:
            for target in SEEDS + ALIASES_FOR_DEDUP_ONLY:
                if len(row) >= len(target) and row[:len(target)] == target:
                    matches.append({'path': name, 'field': field, 'seed': row, 'matched_target': target})
    families, bindings = known_families()
    # This is literal prefix comparison, not a transition evaluation.
    phase1_candidates = [[12, 12, 8, 9, fifth - 4] for fifth in range(11, 18)]
    phase1_direct_reuse = {}
    for fifth, candidate in zip(range(11, 18), phase1_candidates):
        phase1_direct_reuse[str(fifth)] = [name for name, tables in families.items()
            if any(candidate[:len(row)] == row for row in tables.get('1', []))]
    audit = {'schema': 'p196-new-prefix-family-dedup-v1',
             'status': 'NO_PRIOR_EXACT_OR_PHASE0_ALIAS_SEED_FOUND' if not matches else 'PRIOR_MATCH_REUSE_REQUIRED',
             'initial_prefixes': SEEDS, 'phase0_aliases_checked_for_prior_probe_only': ALIASES_FOR_DEDUP_ONLY,
             'matches': matches, 'prior_initial_artifacts': records,
             'unreadable_json': unreadable, 'oversized_json_not_parsed': oversized,
             'checked_family_source_bindings': bindings, 'proposed_phase1_words': phase1_candidates,
             'phase1_direct_literal_reuse': phase1_direct_reuse,
             'existing_whole5_relaxation': {'path': str(ROOT / 'carry_invariant/pair174_cursor3732_prefix_probe/prefix4.json'),
                                          'sha256': 'a06febcf2c0392d9792767777a697a5e95c3d8a385f8858c74361a89635bcd4b',
                                          'status': 'PREFIX_TOO_SHORT_not_an_exclusion'},
             'coordination': {'parent_scope': 'Whole fourth14, especially fifth11..17.',
                              'closure_confirmation': 'No new fourteen probe; closure owns only checked14/fifth18 and new fourth15.',
                              'whole_root_equivalence_not_claimed': True},
             'producer_sha256': sha(__file__), 'helper_sha256': HELPER_SHA, 'frame_source_sha256': TABLE_SHA,
             'original_queries': 0, 'transition_evaluations': 0, 'compiler_invocations': 0,
             'qualification': 'Retained local initial-seed inventory and owner coordination; no claim of exhaustive unavailable remote research.'}
    save_new(HERE / 'known_families.json', {'families': families, 'source_bindings': bindings})
    save_new(HERE / 'dedup_audit.json', audit)
    assert not matches, 'Existing exact or phase0-alias seed must be reused.'
    assert not any(phase1_direct_reuse.values()), 'Use a checked suffix chain directly instead of probing.'
    print(json.dumps({'status': audit['status'], 'audit_sha256': sha(HERE / 'dedup_audit.json'),
                      'source_sha256': sha(__file__), 'known_families_sha256': sha(HERE / 'known_families.json'),
                      'prior_artifacts': len(records), 'unreadable': len(unreadable), 'oversized': len(oversized),
                      'transition_evaluations': 0, 'original_queries': 0}))


def probe(expected_audit, expected_source):
    assert sha(__file__) == expected_source and sha(HERE / 'dedup_audit.json') == expected_audit
    assert not (HERE / 'intent.json').exists(), 'Prior intent forbids a repeat; reconcile its journal.'
    assert not (HERE / 'result.json').exists()
    audit = json.loads((HERE / 'dedup_audit.json').read_bytes())
    assert audit['status'] == 'NO_PRIOR_EXACT_OR_PHASE0_ALIAS_SEED_FOUND' and not audit['matches']
    assert not audit['unreadable_json'] and not audit['oversized_json_not_parsed'], 'Uninspected prior artifacts require reconciliation.'
    assert sha(HELPER) == HELPER_SHA and sha(TABLE) == TABLE_SHA
    known = json.loads((HERE / 'known_families.json').read_bytes())
    for binding in known['source_bindings']:
        assert sha(binding['path']) == binding['sha256']
    frames = [{key: json.loads(value) for key, value in re.findall(r'(\w+) := (\[[^\]]*\]|true|false|\d+)', line)}
              for line in TABLE.read_text().splitlines() if line.strip().startswith('{ lowIn :=')]
    assert len(frames) == 76
    parsed = ast.parse(HELPER.read_text())
    funcs = [node for node in parsed.body if isinstance(node, ast.FunctionDef) and node.name in ('norm', 'step')]
    assert [node.name for node in funcs] == ['norm', 'step']
    env = {}; exec(compile(ast.Module(body=funcs, type_ignores=[]), str(HELPER), 'exec'), env)
    step = env['step']
    resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    if 4 in os.sched_getaffinity(0):
        os.sched_setaffinity(0, {4})
    intent = {'status': 'STARTED_ONCE_NECESSARY_PREFIX_DISCOVERY', 'initial_prefixes': SEEDS,
              'producer_sha256': expected_source, 'dedup_audit_sha256': expected_audit,
              'helper_sha256': HELPER_SHA, 'frame_source_sha256': TABLE_SHA,
              'known_families_sha256': sha(HERE / 'known_families.json'),
              'max_edges': 76, 'max_states': 8192, 'per_transition_intent_and_completion': True,
              'original_queries': 0, 'compiler_invocations': 0, 'live_cut_enabled': False}
    save_new(HERE / 'intent.json', intent)
    current = {tuple(seed): 1 << i for i, seed in enumerate(SEEDS)}
    states = [[{'prefix': list(p), 'origins': bits} for p, bits in sorted(current.items())]]
    certificates, active, evaluations = {}, 127, 0
    started = time.monotonic(); status = 'REQUESTED_EDGES_SURVIVE'
    with (HERE / 'transition_journal.jsonl').open('xb') as journal:
        for phase in range(76):
            next_rows = {}; too_short = False
            for prefix, bits in sorted(current.items()):
                for incoming in (0, 1):
                    key = [phase, list(prefix), incoming]
                    append(journal, {'status': 'INTENT', 'sequence': evaluations + 1, 'key': key, 'origins': bits})
                    value = step(frames[phase], prefix, incoming)
                    evaluations += 1
                    encoded = {'kind': 'TOO_SHORT'} if value is None else ({'kind': 'REJECTED'} if value is False else {'kind': 'PREFIX', 'prefix': list(value)})
                    append(journal, {'status': 'COMPLETED', 'sequence': evaluations, 'key': key, 'origins': bits, 'result': encoded})
                    if value is None:
                        too_short = True
                    elif value is not False:
                        next_rows[value] = next_rows.get(value, 0) | bits
            if too_short:
                status = 'PREFIX_TOO_SHORT'; break
            current = next_rows
            states.append([{'prefix': list(p), 'origins': bits} for p, bits in sorted(current.items())])
            for index, seed in enumerate(SEEDS):
                bit = 1 << index
                if not active & bit:
                    continue
                rows = [p for p, bits in current.items() if bits & bit]
                if not rows:
                    certificates[str(seed[-1])] = {'kind': 'EMPTY_NECESSARY_PREFIX_FAMILY', 'phase': phase + 1}
                    active &= ~bit
                    continue
                for name, tables in known['families'].items():
                    target = tables.get(str(phase + 1), [])
                    mapping = [next((j for j, old in enumerate(target) if list(p[:len(old)]) == old), None) for p in rows]
                    if target and all(j is not None for j in mapping):
                        certificates[str(seed[-1])] = {'kind': 'EXISTING_CHECKED_SUFFIX_CHAIN_COVER', 'phase': phase + 1,
                                                      'namespace': 'N228RootPrefix' + name,
                                                      'source_prefixes': [list(p) for p in rows], 'target_indices': mapping}
                        active &= ~bit
                        break
            save_new(HERE / ('phase_%02d.json' % (phase + 1)),
                     {'completed_edges': phase + 1, 'family': states[-1], 'active_origin_mask': active,
                      'proposed_certificates': certificates, 'evaluations': evaluations,
                      'formal_exclusion': False, 'original_queries': 0})
            if not active:
                status = 'ALL_SEVEN_HAVE_DISCOVERY_CERTIFICATES'; break
            current = {p: bits & active for p, bits in current.items() if bits & active}
            if len(current) > 8192:
                status = 'STATE_LIMIT'; break
    result = {'schema': 'p196-once-journaled-necessary-prefix-family-v1', 'status': status,
              'initial_prefixes': SEEDS, 'states': states, 'counts': [len(layer) for layer in states],
              'proposed_certificates': certificates, 'active_origin_mask': active,
              'transition_evaluations': evaluations, 'elapsed_seconds': time.monotonic() - started,
              'producer_sha256': expected_source, 'dedup_audit_sha256': expected_audit,
              'helper_sha256': HELPER_SHA, 'frame_source_sha256': TABLE_SHA,
              'transition_journal_sha256': sha(HERE / 'transition_journal.jsonl'),
              'original_queries': 0, 'compiler_invocations': 0,
              'arbitrary_remaining_suffix': True, 'live_cut_enabled': False,
              'formal_status': 'DISCOVERY_ONLY_ACTUAL_LEAN_CERTIFICATE_AND_REPLAY_REQUIRED'}
    save_new(HERE / 'result.json', result)
    print(json.dumps({key: value for key, value in result.items() if key not in ('states', 'proposed_certificates')}))
    print(json.dumps({'proposed_certificate_stops': {key: {'kind': value['kind'], 'phase': value['phase'], 'namespace': value.get('namespace')}
                     for key, value in certificates.items()}}))


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--prepare', action='store_true')
    ap.add_argument('--run', action='store_true')
    ap.add_argument('--audit-sha')
    ap.add_argument('--source-sha')
    args = ap.parse_args()
    assert args.prepare != args.run
    if args.prepare:
        prepare()
    else:
        assert args.audit_sha and args.source_sha
        probe(args.audit_sha, args.source_sha)
