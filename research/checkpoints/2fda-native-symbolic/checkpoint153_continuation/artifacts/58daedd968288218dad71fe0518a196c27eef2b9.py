#!/usr/bin/env python3
"""Build the complete source-bound author packet without invoking Lean.

The two existing import objects and the new result are read only for identity.
No proof object is decoded, rebuilt, or exported by this script.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
MODULE = 'P196.Actual196OneGrowthFirstHitNine'
NAMESPACE = 'Actual196OneGrowthFirstHitNine'
OUT = BASE / 'packet'


def pin(data):
    return {
        'blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
        'sha256': hashlib.sha256(data).hexdigest(),
        'bytes': len(data),
    }


def encode(obj):
    return (json.dumps(obj, indent=2, ensure_ascii=False) + '\n').encode()


def input_paths():
    paths = {
        'source': BASE / 'sources/P196/Actual196OneGrowthFirstHitNine.lean',
        'source_frozen_at_strict_start': BASE / 'attempt001/Actual196OneGrowthFirstHitNine.lean',
        'closure': BASE / 'reports/import-closure.json',
        'endpoints': BASE / 'reports/current-endpoints.json',
        'driver': BASE / 'run_candidate.py',
        'plan': BASE / 'attempt001/plan.json',
        'result': BASE / 'attempt001/result.json',
        'strict_receipt': BASE / 'attempt001/strict.json',
        'strict_log': BASE / 'attempt001/strict.log',
        'replay_receipt': BASE / 'attempt001/official-replay.json',
        'replay_log': BASE / 'attempt001/official-replay.log',
        'imported_receipt': BASE / 'attempt001/imported-axioms.json',
        'imported_log': BASE / 'attempt001/imported-axioms.log',
        'imported_audit_source': BASE / 'attempt001/ImportedAudit.lean',
        'raw_new_object': BASE / 'attempt001/candidate.olean',
        'existing_global_reuse_report': BASE.parent / 'orbit-global-frontier002/reports/existing-global-frontier-review.json',
        'global_gap_report': BASE.parent / 'orbit-global-frontier002/reports/global-obligations.md',
    }
    closure = json.loads(paths['closure'].read_text())
    for row in closure['rows']:
        paths['accepted_source:' + row['module']] = Path(row['source_path'])
        paths['accepted_object:' + row['module']] = Path(row['object_path'])
    return paths


def declarations(text):
    pattern = re.compile(r'^(?:(private)\s+)?(def|theorem|structure)\s+([A-Za-z0-9_]+)\b', re.M)
    matches = list(pattern.finditer(text))
    rows = []
    last_end = text.index('\n#print axioms ')
    for i, match in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else last_end
        complete = text[match.start():end]
        delimiter = ' where' if match.group(2) == 'structure' else ' :='
        header_end = complete.index(delimiter)
        header = complete[:header_end]
        rows.append({
            'name': match.group(3),
            'qualified_name': NAMESPACE + '.' + match.group(3),
            'kind': match.group(2),
            'visibility': 'private' if match.group(1) else 'public',
            'start_character': match.start(),
            'end_character': end,
            'start_byte': len(text[:match.start()].encode()),
            'end_byte': len(text[:end].encode()),
            'complete_header': header,
            'complete_span': complete,
            'header_identity': pin(header.encode()),
            'span_identity': pin(complete.encode()),
        })
    return rows


def build(raw):
    text = raw['source'].decode()
    closure = json.loads(raw['closure'])
    result = json.loads(raw['result'])
    plan = json.loads(raw['plan'])
    endpoints = json.loads(raw['endpoints'])
    inputs = {role: pin(body) for role, body in raw.items()}
    decls = declarations(text)
    by_name = {r['name']: r for r in decls}
    checks = []

    def ck(name, ok):
        checks.append({'check': name, 'status': 'PASS' if ok else 'FAIL'})

    ck('new source exactly equals frozen strict input', raw['source'] == raw['source_frozen_at_strict_start'])
    ck('complete new source bound by native plan', inputs['source'] == plan['source'])
    ck('complete new source bound by native result', inputs['source'] == result['source'])
    ck('new proof object equals strict/replay/audit identity', inputs['raw_new_object'] == result['object'])
    ck('exact complete native result status', result['status'] == 'PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT')
    ck('same-object gate is explicit', result['same_object_unchanged'] is True)
    ck('all existing inputs unchanged', result['inputs_unchanged'] is True)
    ck('only two accepted import modules', len(closure['rows']) == result['input_modules'] == 2)
    ck('accepted proof rebuild count is zero', result['accepted_rebuilds'] == closure['accepted_rebuilds'] == 0)
    ck('no historical proof replay', plan['historical_proof_replays'] == 0)
    ck('no input object decoding', closure['new_decodes'] == 0)
    ck('conjecture is not claimed resolved', result['actual196_resolved'] is False)
    ck('one direct project import', re.findall(r'^import (\S+)$', text, re.M) == ['P196.Agent104P620Witness.PalindromeBridge'])
    ck('complete imported project edge is unchanged', closure['project_edges'] == [['P196.Agent104P620Witness.PalindromeBridge', 'P196.Foundations.LychrelDigitSums']])
    ck('complete Std edge is unchanged', closure['standard_edges'] == [['P196.Foundations.LychrelDigitSums', 'Std']])
    ck('no prohibited proof mechanism', not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b', text, re.M))
    ck('six exact printed endpoints', endpoints == [NAMESPACE + '.' + x for x in re.findall(r'^#print axioms (\w+)$', text, re.M)] and len(endpoints) == 6)
    ck('eleven complete declarations', len(decls) == 11)
    ck('two private helper declarations', sum(r['visibility'] == 'private' for r in decls) == 2)
    ck('six public theorem declarations', sum(r['visibility'] == 'public' and r['kind'] == 'theorem' for r in decls) == 6)
    ck('two complete context/result structures', sum(r['kind'] == 'structure' for r in decls) == 2)
    ck('one exact whole-output predicate', sum(r['kind'] == 'def' for r in decls) == 1)
    ck('driver matches final native receipt', inputs['driver'] == result['driver'])
    ck('input closure matches native plan', inputs['closure'] == plan['input_closure'])
    ck('native result binds exact complete plan', inputs['plan'] == result['plan'])
    ck('strict/imported endpoint maps exact', result['strict_axioms'] == result['imported_axioms'] and list(result['strict_axioms']) == endpoints)

    for row in closure['rows']:
        for kind in ['source', 'object']:
            ck('accepted ' + kind + ' exact: ' + row['module'], inputs['accepted_' + kind + ':' + row['module']] == row[kind])
    for endpoint, axioms in result['imported_axioms'].items():
        ck('axiom policy: ' + endpoint, len(axioms) == len(set(axioms)) and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'})
    stage_roles = [('strict', 'strict_receipt', 'strict_log'), ('official-replay', 'replay_receipt', 'replay_log'), ('imported-axioms', 'imported_receipt', 'imported_log')]
    for i, (name, receipt_role, log_role) in enumerate(stage_roles):
        receipt = json.loads(raw[receipt_role])
        ck(name + ' entire receipt unchanged in result', receipt == result['stages'][i])
        ck(name + ' successful bounded execution', receipt['status'] == 'PASS' and receipt['exit_code'] == 0 and receipt['wall_timeout'] is False)
        ck(name + ' complete log identity', inputs[log_role] == receipt['log_pin'])
        ck(name + ' exact approved limits', receipt['limits'] == closure['limits'])
    for row in decls:
        span = raw['source'][row['start_byte']:row['end_byte']]
        ck('whole span: ' + row['qualified_name'], span.decode() == row['complete_span'] and pin(span) == row['span_identity'])
        ck('whole header: ' + row['qualified_name'], row['complete_span'].startswith(row['complete_header']) and pin(row['complete_header'].encode()) == row['header_identity'])

    semantic_dispositions = [
        {'endpoint': endpoints[0], 'disposition': 'The original growing carry and low output at position zero force source head at least ten; coefficient nine would emit ten.'},
        {'endpoint': endpoints[1], 'disposition': 'An asymmetric nine propagates to the actual finite-word boundary; symmetry and the proved head bound contradict it. Reflection handles the opposite orientation.'},
        {'endpoint': endpoints[2], 'disposition': 'The same calculated ports give exactly the retained zero-port zero-neighbor case or the one-port at-least-nine-neighbor case, with both interior bounds.'},
        {'endpoint': endpoints[3], 'disposition': 'Both retained nine cases contradict a high left neighbor and low right neighbor. No other local configuration is excluded.'},
        {'endpoint': endpoints[4], 'disposition': 'Canonical uniqueness identifies the complete growing output with the supplied actual final source. The no-overflow palindrome criterion gives every low output column. The exact original FirstHitSegment is returned as a field.'},
        {'endpoint': endpoints[5], 'disposition': 'The whole-word obstruction is applied to the original supplied incoming canonical row; no alternate row, clock, width, or carry witness is introduced.'},
    ]
    scope = {
        'actual_author': '/root/orbit_route',
        'independent_source_peer': None,
        'root_canonical_adoption': None,
        'global_frontier': 'Existing checked FullProfiledFrontier is reused only as relevance context; no duplicate frontier is compiled.',
        'actual_k1_segment': 'The supplied first-hit record has the growing source at t-1, final nongrowing source at t, and first palindrome at t+1. All fields are retained.',
        'complete_case_exclusion': False,
        'actual_fourteen_entrance': False,
        'decimal196_resolved': False,
        'existence_of_surviving_cases': 'Not asserted.',
        'finite_orbit_experiment': 'None.',
        'inverse_census': 'None.',
        'object_export': 'The new raw object is local and hash-bound only; no transport encoding or publication is performed by this packet builder.',
        'closed_parent_replays': 'None; both exact accepted imports are reused.',
        'separate_conditional_adapter': 'The source-only Actual196FourteenFrontierBridge is not compiled or counted as a result.',
    }
    source_api = {
        'schema': 'p196.orbit.global-k1-nine.complete-target-api.v1',
        'module': MODULE,
        'source_identity': inputs['source'],
        'complete_source_text': text,
        'complete_declarations': decls,
        'complete_print_endpoints': endpoints,
        'native_axiom_map': result['imported_axioms'],
        'complete_accepted_defining_sources': [
            {'module': row['module'], 'source_identity': row['source'], 'complete_source_text': raw['accepted_source:' + row['module']].decode(), 'object_identity': row['object'], 'imports': row['imports']}
            for row in closure['rows']
        ],
        'complete_import_closure': closure,
        'scope': scope,
    }
    contract = {
        'schema': 'p196.orbit.global-k1-nine.complete-current-contract.v1',
        'author': '/root/orbit_route',
        'source': inputs['source'],
        'object': inputs['raw_new_object'],
        'complete_source_api': pin(encode(source_api)),
        'complete_native_result': result,
        'complete_first_hit_segment': by_name['FirstHitSegment'],
        'complete_returned_constraints': by_name['EntryRestrictions'],
        'complete_public_endpoint_headers': [r for r in decls if r['kind'] == 'theorem' and r['visibility'] == 'public'],
        'mathematical_dispositions': semantic_dispositions,
        'scope': scope,
        'original_global_reuse_report': inputs['existing_global_reuse_report'],
        'global_gap_report': inputs['global_gap_report'],
    }
    audit = {
        'schema': 'p196.orbit.global-k1-nine.author-identity-and-scope-audit.v1',
        'status': 'PASS' if all(c['status'] == 'PASS' for c in checks) else 'FAIL',
        'checks': checks,
        'counts': {'data': len(checks), 'failed': sum(c['status'] != 'PASS' for c in checks), 'mathematical_dispositions': len(semantic_dispositions), 'complete_input_roles': len(raw)},
        'candidate_findings': [],
        'candidate_changes_after_strict_start': [],
        'source_api': pin(encode(source_api)),
        'complete_contract': pin(encode(contract)),
        'scope': scope,
    }
    return {'source-api.json': encode(source_api), 'mathematical-contract.json': encode(contract), 'author-audit.json': encode(audit)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--reproduce', action='store_true')
    args = ap.parse_args()
    paths = input_paths()
    raw = {role: path.read_bytes() for role, path in paths.items()}
    objects = build(raw)
    OUT.mkdir(exist_ok=True)
    if not args.reproduce:
        for name, body in objects.items():
            path = OUT / name
            if path.exists():
                assert path.read_bytes() == body, ('immutable existing output differs', name)
            else:
                path.write_bytes(body)
        manifest = {'schema': 'p196.orbit.global-k1-nine.complete-author-input-index.v1', 'inputs': {r: {'path': str(paths[r]), **pin(b)} for r, b in raw.items()}, 'outputs': {n: pin(b) for n, b in objects.items()}, 'builder': pin(Path(__file__).read_bytes())}
        (OUT / 'full-inputs.json').write_bytes(encode(manifest))
        audit = json.loads(objects['author-audit.json'])
        assert audit['status'] == 'PASS', audit['checks']
        print(json.dumps({'status': audit['status'], 'counts': audit['counts'], 'outputs': manifest['outputs']}))
    else:
        index = json.loads((OUT / 'full-inputs.json').read_bytes())
        checks = [{'check': 'input exact: ' + role, 'status': 'PASS' if pin(body) == {k: index['inputs'][role][k] for k in ['blob', 'sha256', 'bytes']} else 'FAIL'} for role, body in raw.items()]
        for name, body in objects.items():
            checks.append({'check': 'whole output exact: ' + name, 'status': 'PASS' if body == (OUT / name).read_bytes() and pin(body) == index['outputs'][name] else 'FAIL'})
        checks.append({'check': 'builder identity exact', 'status': 'PASS' if pin(Path(__file__).read_bytes()) == index['builder'] else 'FAIL'})
        report = {'schema': 'p196.orbit.global-k1-nine.standalone-author-reproduction.v1', 'status': 'PASS' if all(c['status'] == 'PASS' for c in checks) else 'FAIL', 'inputs': len(raw), 'whole_outputs': len(objects), 'checks': checks, 'check_count': len(checks), 'proof_invocations': 0, 'object_decodes': 0, 'object_exports': 0}
        (OUT / 'reproduction.json').write_bytes(encode(report))
        assert report['status'] == 'PASS', report
        print(json.dumps({k: report[k] for k in ['status', 'inputs', 'whole_outputs', 'check_count']}))


if __name__ == '__main__':
    main()
