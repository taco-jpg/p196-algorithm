#!/usr/bin/env python3
"""Static Word40 source review; no Lean, subprocess, network, or source mutation."""
import argparse
import hashlib
import json
import re
from pathlib import Path

PINS = {
    'ImportedAudit.corrected.lean.txt': 'ee93e8a6593a4c6c1708dcfc2b0d0726783fcc75cd1811a7b64ff3520346eed0',
    'original-artifact/ImportedAudit.lean.txt': '40dffb200e0742be1c25b7d1bfb2a698f0579acd7b99ce02650b9d5bf2d5331e',
    'WordImportedTypeAudit.lean.txt': '8e8793f1919810476d9db0489ff226451bdc45f0e50123f8b77f24c9c2fe931d',
    'WORD_AUDIT_BINDING.json': 'eddfc27ee5173632539f84b77d612d437f94eb41ecaae81ae98b73ffcf6e8410',
    'manifest.json': '81e49440549406777e86f0d0971f16c0f0ff9331daf3251926deeb8c1b1531ee',
    'independent_original_type_ledger.json': 'c796f701588b1703ff897b8afbb14cf4850e5db7a729c046445b68f656ca36a3',
    'original_diagnostic_correspondence.json': 'cb3a70fb75385e5873a1e0589a867e28f7c619fb0cda4b53c8fc6819ed838409',
    'sources/P196/K1WindowRetention/Support.lean.txt': 'e64776dabcc69795e052045aa1422905882371ba006f2023d1878acce404cb2c',
    'sources/P196/K1WindowRetention/WordScans.lean.txt': '1a039e9dafd3262bbf75fec438670c8da2e275bcffc134b6234a4a323e14e871',
    'sources/P196/K1WindowRetention/WordStep.lean.txt': '04f8318cdc3f89fdf9656e7f8bf3c49a336192cdb3a1ebdf1a0b6c87ac49e8e8',
    'sources/P196/K1WindowRetention/WordHorizon.lean.txt': 'df712b5036ed549ac571aaf9f36a7ef43e8ed576744a32d15cac834b33e0708e',
    'corrected_word_horizon_review.json': 'e69f1df3933369e36552f944c62fc4a1a0cdaea6e7f4175730c781e7b24df20e',
}
NS = 'P196.K1WindowRetention.'
PAIRS = {'(': ')', '[': ']', '{': '}'}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\Z")

def require(condition, message):
    if not condition:
        raise AssertionError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(name, raw):
    return {'file': name, 'bytes': len(raw), 'sha256': sha(raw),
            'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def tokens(s):
    return re.findall(r'\w+|[^\w\s]', s, re.UNICODE)

def top_separator(s, separator):
    stack = []
    for i, c in enumerate(s):
        if not stack and s.startswith(separator, i):
            return i
        if c in PAIRS:
            stack.append(PAIRS[c])
        elif c in PAIRS.values():
            require(stack and stack.pop() == c, 'Unbalanced brackets')
    require(not stack, 'Unclosed brackets')
    return -1

def split_top(s, separator):
    i = top_separator(s, separator)
    require(i >= 0, 'Missing outer separator '+separator)
    return s[:i].strip(), s[i+len(separator):].strip()

def binder_groups(s):
    result = []
    rest = s.strip()
    while rest:
        c = rest[0]
        if c in PAIRS:
            stack, end = [], None
            for i, c2 in enumerate(rest):
                if c2 in PAIRS:
                    stack.append(PAIRS[c2])
                elif c2 in PAIRS.values():
                    require(stack and stack.pop() == c2, 'Bad binder brackets')
                    if not stack:
                        end = i
                        break
            require(end is not None, 'Unclosed binder')
            inside, rest = rest[1:end], rest[end+1:].strip()
            kind = {'(': 'explicit', '{': 'implicit', '[': 'instance'}[c]
        else:
            inside, rest, kind = rest, '', 'explicit'
        colon = top_separator(inside, ':')
        names, typ = (inside.strip(), None) if colon < 0 else (inside[:colon].strip(), inside[colon+1:].strip())
        for name in names.split():
            require(bool(IDENT.fullmatch(name)), 'Unsupported binder name '+name)
            result.append({'name': name, 'kind': kind, 'type': typ})
    return result

def flatten_pi(s, endpoint):
    binders, rest = [], s.strip()
    while True:
        if rest.startswith('∀'):
            params, rest = split_top(rest[1:], ',')
            binders.extend(binder_groups(params))
        else:
            arrow = top_separator(rest, '→')
            if arrow < 0:
                break
            require(not rest.startswith('∃'), 'Unsupported existential implication')
            binders.append({'name': None, 'kind': 'explicit', 'type': rest[:arrow].strip()})
            rest = rest[arrow+1:].strip()
    for binder in binders:
        if binder['type'] is None:
            require(endpoint in {NS+'upMaskCarry32_toNat', NS+'upMaskCarry32_le_three'}
                    and binder['name'] == 'i', 'Unexpected inferred binder')
            binder['type'] = 'Nat'
            binder['original_type_elided'] = True
    return binders, rest

def close_header(s):
    params, result = split_top(s, ':')
    return '∀ '+params+', '+result if params else result

def examples(s):
    result = []
    for marker in re.finditer(r'(?m)^-- Endpoint (\d+): (\S+)\n', s):
        after = s[marker.end():]
        query = re.search(r'(?m)^#print axioms (\S+)\s*$', after)
        require(query is not None, 'Missing axiom query')
        raw = after[:query.start()]
        block = raw.strip()
        require(block.startswith('example'), 'Missing example declaration')
        header, rhs = split_top(block[len('example'):], ':=')
        endpoint = marker.group(2)
        require(query.group(1) == endpoint, 'Axiom endpoint mismatch')
        start = marker.end()+len(raw)-len(raw.lstrip())
        result.append({'index': int(marker.group(1)), 'endpoint': endpoint,
                       'header': header, 'closed_type': close_header(header), 'rhs': rhs,
                       'block': block, 'start': start, 'stop': start+len(block),
                       'line': s[:start].count('\n')+1})
    require([r['index'] for r in result] == list(range(1, 41)), 'Wrong example count/order')
    return result

def strip_comments(s):
    result, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith('/-', i):
            depth += 1
            result.extend('  ')
            i += 2
        elif depth and s.startswith('-/', i):
            depth -= 1
            result.extend('  ')
            i += 2
        elif not depth and s.startswith('--', i):
            end = s.find('\n', i)
            end = len(s) if end < 0 else end
            result.extend(' '*(end-i))
            i = end
        else:
            result.append(s[i] if not depth or s[i] == '\n' else ' ')
            i += 1
    require(depth == 0, 'Unclosed comment')
    return ''.join(result)

def outside_examples(s, parsed):
    for item in reversed(parsed):
        s = s[:item['start']]+'EXAMPLE'+s[item['stop']:]
    return tokens(strip_comments(s))

def location(s, offset):
    return {'line': s[:offset].count('\n')+1,
            'column_zero_based': offset-(s.rfind('\n', 0, offset)+1)}

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--base', type=Path, default=Path(__file__).resolve().parent)
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    root = args.base
    output = args.output or root/'independent_corrected_audit_review.json'
    data = {name: (root/name).read_bytes() for name in PINS}
    for name, digest in PINS.items():
        require(sha(data[name]) == digest, 'Input SHA mismatch: '+name)
    texts = {name: raw.decode() for name, raw in data.items()}
    corrected = texts['ImportedAudit.corrected.lean.txt']
    executed = texts['original-artifact/ImportedAudit.lean.txt']
    contract = texts['WordImportedTypeAudit.lean.txt']
    manifest = json.loads(texts['manifest.json'])
    binding = json.loads(texts['WORD_AUDIT_BINDING.json'])
    old_ledger = json.loads(texts['independent_original_type_ledger.json'])
    diagnostics = json.loads(texts['original_diagnostic_correspondence.json'])
    endpoints = manifest['endpoints']
    require(len(endpoints) == len(set(endpoints)) == 40, 'Wrong endpoint count')
    ce, ee, oe = [examples(s) for s in (corrected, executed, contract)]
    for parsed in (ce, ee, oe):
        require([r['endpoint'] for r in parsed] == endpoints, 'Endpoint order changed')
    require(executed.startswith(contract), 'Original contract bytes changed in executed audit')
    tail = executed[len(contract):]
    require(tokens(tail) == tokens('\n'.join('#check @'+e for e in endpoints)), 'Unexpected executed suffix')
    imports = [t['module'] for t in manifest['targets']]
    for s in (corrected, executed, contract):
        require(re.findall(r'(?m)^import (\S+)\s*$', s) == imports, 'Imports changed')
        require(re.findall(r'(?m)^#print axioms (\S+)\s*$', s) == endpoints, 'Axiom queries changed')
        require(re.findall(r'(?m)^set_option (.+)$', s) == ['autoImplicit false', 'Elab.async false'], 'Options changed')
    for s in (corrected, executed):
        require(re.findall(r'(?m)^#check @(\S+)\s*$', s) == endpoints, 'Check commands changed')
    require(outside_examples(corrected, ce) == outside_examples(executed, ee), 'Non-example Lean code changed')
    clean = strip_comments(corrected)
    require('linter' not in clean, 'Linter suppression introduced')
    require(not re.search(r'\b(sorry|admit|axiom|opaque|unsafe|native_decide)\b', clean), 'Proof escape introduced')
    require(identity('', data['ImportedAudit.corrected.lean.txt'])['git_blob'] == 'ee571694d3673791272fc662e13caf57f2b60e0e', 'Corrected Git identity')
    scans = texts['sources/P196/K1WindowRetention/WordScans.lean.txt']
    require(re.search(r'(?m)^def upMaskCarry32 .*: Nat → UInt32$', scans) is not None, 'Nat-index API missing')
    old_comments = re.findall(r'/\-.*?\-/', executed, re.DOTALL)
    new_comments = re.findall(r'/\-.*?\-/', corrected, re.DOTALL)
    require(new_comments == [c.replace('Each closed example', 'Each explicit example') for c in old_comments], 'Unexpected block-comment change')

    rows, declarations = [], {}
    for pos, current in enumerate(ce):
        endpoint, index = current['endpoint'], pos+1
        target = next(t for t in manifest['targets'] if endpoint in t['endpoints'])
        source = texts[target['source_path']]
        short = endpoint.rsplit('.', 1)[1]
        found = list(re.finditer(r'(?m)^theorem '+re.escape(short)+r'\b', source))
        require(len(found) == 1, 'Ambiguous source declaration')
        source_header = source[found[0].end():].split(':=', 1)[0].strip()
        source_type = close_header(source_header)
        require(tokens(source_type) == tokens(oe[pos]['closed_type']) == tokens(ee[pos]['closed_type']), 'Original full type changed')
        require(tokens(source_type) == tokens(binding['mapping'][pos]['expected_type']), 'Author expected type changed')
        require(tokens(source_type) == tokens(old_ledger['ledger'][pos]['closed_producer_type']), 'Original independent type ledger differs')
        require(oe[pos]['rhs'] == ee[pos]['rhs'] == endpoint, 'Original RHS differs')
        old_binders, old_result = flatten_pi(source_type, endpoint)
        new_binders, new_result = flatten_pi(current['closed_type'], endpoint)
        require(tokens(old_result) == tokens(new_result), 'Conclusion changed: '+endpoint)
        require(len(old_binders) == len(new_binders), 'Binder count changed: '+endpoint)
        presentations = []
        for arg_pos, (old, new) in enumerate(zip(old_binders, new_binders), 1):
            require(old['kind'] == new['kind'], 'Binder implicitness changed')
            require(tokens(old['type']) == tokens(new['type']), 'Binder type changed')
            if old['name'] is not None:
                require(old['name'] == new['name'], 'Original named binder renamed')
            else:
                expected_name = {14: 'hb', 16: 'hi'}.get(index)
                require(new['name'] == expected_name, 'Unexpected anonymous-premise name')
                presentations.append({'kind': 'NAME_PREVIOUSLY_ANONYMOUS_ARROW_PREMISE',
                                      'argument_position': arg_pos, 'new_name': new['name'], 'type': old['type']})
            if old.get('original_type_elided'):
                presentations.append({'kind': 'MAKE_INFERRED_NAT_INDEX_TYPE_EXPLICIT',
                                      'argument_position': arg_pos, 'name': old['name'], 'type': 'Nat',
                                      'api_basis': 'upMaskCarry32 has index domain Nat; endpoint16 additionally bounds i ≤ K with K : Nat.'})
        application = re.fullmatch(r'@([A-Za-z0-9_.]+)\s+(.+)', current['rhs'], re.DOTALL)
        require(application is not None and application.group(1) == endpoint, 'RHS endpoint differs')
        arguments = application.group(2).split()
        names = [b['name'] for b in new_binders]
        require(len(names) == len(set(names)), 'Outer binder shadowing')
        require(arguments == names, 'Explicit RHS argument order/multiplicity differs')
        require(all(IDENT.fullmatch(n) and n != '_' for n in arguments), 'Non-explicit RHS argument')
        row = {
            'index': index, 'endpoint': endpoint, 'module': target['module'], 'status': 'SOURCE_REVIEW_ONLY',
            'corrected_example_line': current['line'], 'original_full_type': source_type,
            'corrected_closed_type': current['closed_type'], 'corrected_example_block': current['block'],
            'binders_in_application_order': new_binders, 'explicit_rhs_arguments': arguments,
            'original_named_binders_unchanged': True, 'binder_types_order_and_implicitness_unchanged': True,
            'full_type_agreement_after_recorded_pi_presentations': True, 'complete_conclusion_unchanged': True,
            'rhs_uses_every_binder_once_in_declared_order': True, 'pi_presentation_details': presentations,
            'original_diagnostic_binders_now_used': [], 'mathematical_or_specification_difference': None,
        }
        rows.append(row)
        declarations[endpoint] = (current, new_binders, row)

    require(diagnostics['error_count'] == len(diagnostics['diagnostics']) == 120, 'Wrong diagnostic count')
    require(diagnostics['all_errors_are_unused_binders'], 'Unexpected original diagnostic class')
    require(diagnostics['all120_positions_match_exact_original_source'], 'Original diagnostic position mapping failed')
    old_lines, uses, seen = executed.splitlines(), [], set()
    for d in diagnostics['diagnostics']:
        name, endpoint = d['binder'], d['endpoint']
        require((endpoint, name) not in seen, 'Duplicate warning binder')
        seen.add((endpoint, name))
        old_line, old_col = d['source_line'], d['source_column_zero_based']
        require(old_lines[old_line-1][old_col:old_col+len(name)] == name, 'Original source position mismatch')
        current, binders, row = declarations[endpoint]
        names = [b['name'] for b in binders]
        require(names.count(name) == 1, 'Original warning binder not preserved')
        rhs_start = current['start']+current['block'].index(':=')+2
        rhs_raw = corrected[rhs_start:current['stop']]
        matches = list(re.finditer(r'\b'+re.escape(name)+r'\b', rhs_raw))
        require(len(matches) == 1, 'Original warning binder not used exactly once in RHS')
        uses.append({'endpoint': endpoint, 'binder': name,
                     'original_source_line': old_line, 'original_source_column_zero_based': old_col,
                     'original_diagnostic': d['diagnostic'],
                     'corrected_rhs_argument_position_one_based': names.index(name)+1,
                     'corrected_rhs_occurrence': location(corrected, rhs_start+matches[0].start()),
                     'same_named_binder_preserved': True, 'used_as_explicit_theorem_argument': True})
        row['original_diagnostic_binders_now_used'].append(name)
    require(len(uses) == 120, 'Incomplete original-warning coverage')
    require(sum(bool(r['original_diagnostic_binders_now_used']) for r in rows) == 38, 'Wrong diagnostic endpoint coverage')

    source_comparisons = []
    for target in manifest['targets']:
        name = target['source_path']
        require((root/'original-artifact'/name).read_bytes() == data[name], 'Producer source differs from original artifact')
        require(target['sha256'] == sha(data[name]) and target['bytes'] == len(data[name]), 'Producer manifest pin differs')
        source_comparisons.append({'file': name, 'sha256': sha(data[name]), 'bytes': len(data[name]),
                                   'matches_original_artifact_and_manifest': True})
    require(all((root/name).read_bytes() == raw for name, raw in data.items()), 'An input changed during review')
    result = {
        'schema': 'p196.word40.independent_corrected_audit_review.v1', 'status': 'SOURCE_REVIEW_ONLY',
        'conclusion': 'PASS_40_FULL_TYPES_40_EXPLICIT_APPLICATIONS_120_ORIGINAL_WARNING_SITE_USES',
        'reviewer': 'root77/bridge_review', 'source_and_repair_owner': 88,
        'corrected_author_commit': '3413904e329f19dee3ff3b41a9fff1394f28b4e1',
        'corrected_author_path': 'research/checkpoints/serotine88-k1-source/word40-audit/ImportedAudit.explicit.lean.txt',
        'original_run': 51667777737, 'original_job': 159712362464,
        'original_source_commit': '1d0ecb7a8bf3e6c5631b97e5eb3b858a16c6e674',
        'summary': {
            'exact_full_types': 40, 'exact_explicit_rhs_applications': 40,
            'total_outer_binders_passed_explicitly': sum(len(r['explicit_rhs_arguments']) for r in rows),
            'original_named_warning_binders_preserved_and_used': 120, 'endpoints_with_original_warning_sites': 38,
            'unchanged_axiom_queries': 40, 'unchanged_check_commands': 40,
            'unchanged_imports': 4, 'unchanged_producer_sources': 4, 'premises_dropped_or_added': 0,
            'original_named_binders_renamed': 0, 'implicitness_changes': 0,
            'suppression_settings_added': 0, 'mathematical_or_specification_differences': 0,
        },
        'precise_change_summary': [
            'Forty examples declare original theorem parameters directly, then apply the same fully qualified endpoint using @ with every argument in its declared position.',
            'Every originally named binder retains its name. Endpoint14 names its formerly anonymous b ≤ 32 arrow premise hb. Endpoint16 names its formerly anonymous i ≤ K arrow premise hi.',
            'Returned universal indices become explicit Nat example parameters in endpoints16/19; the existing upMaskCarry32 API fixes the original index domain as Nat.',
            'The original executed audit is the byte-identical original contract plus forty check commands. Those commands, forty axiom queries, imports, namespace, options, plus remaining Lean code retain the same tokens.',
            'The header comment changes closed example to explicit example. Formatting changes around examples do not change their types.',
            'Each of the120 source-position-bound original unused-variable names occurs once as a direct RHS argument in its corresponding corrected example. No underscore rename or linter suppression is used.',
        ],
        'method': {
            'checks': 'Exact input hashing; balanced-bracket signature parsing; binder telescope comparison; source/contract/executed/binding/ledger type comparison; positional argument equality; command order; original source position to new RHS mapping.',
            'allowed_presentation_changes': 'Closing declaration parameters; flattening leading forall/arrow telescopes without reordering; naming two anonymous proof premises; making two inferred Nat index annotations explicit.',
            'kernel_elaboration_or_definitional_equality_checked': False,
            'original_diagnostic_inventory': 'Root77 original_diagnostic_correspondence.json. Raw diagnostic extraction is not repeated. Every listed original coordinate is checked against original-artifact/ImportedAudit.lean.txt.',
            'lint_scope': 'Explicit syntactic use of all120 reported original warning binders is verified; no claim of absence of every possible future Lean diagnostic.',
            'script': identity('verify_corrected_audit.py', Path(__file__).read_bytes()),
            'command': 'python3 /tmp/p196_r77_word40_review/verify_corrected_audit.py',
        },
        'secondary_review': identity('corrected_word_horizon_review.json', data['corrected_word_horizon_review.json']),
        'original_failed_audit_preserved': True, 'original_final_audit_status': 'FAILED',
        'corrected_native_audit_status': 'NOT_EXECUTED_BY_THIS_REVIEW',
        'compiled_acceptance_or_new_axiom_acceptance_claimed': False,
        'file_bindings': [identity(name, raw) for name, raw in data.items()],
        'producer_source_comparisons': source_comparisons, 'ledger': rows,
        'original_warning_site_usage_ledger': uses,
        'operations': {'lean_compiler_calls': 0, 'checker_calls': 0, 'native_proof_calls': 0,
                       'github_calls': 0, 'source_or_audit_edits': 0},
    }
    raw = (json.dumps(result, ensure_ascii=False, indent=2)+'\n').encode()
    output.write_bytes(raw)
    print(json.dumps({'report': str(output), 'bytes': len(raw), 'sha256': sha(raw),
                      'status': result['status'], 'summary': result['summary']}, indent=2))

if __name__ == '__main__':
    main()
