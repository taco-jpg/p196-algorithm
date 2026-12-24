#!/usr/bin/env python3
"""Format existing accepted textual evidence; no prover, object read, or network."""
from pathlib import Path
import hashlib
import json
import re
import zipfile

ROOT = Path('/workspace/scratch/472fcb6ef11b/rup_batch')
OUT = ROOT / 'canonical_intake_four_modules'
OLD = ROOT / 'hosted_trace_734/resumed21/actual_run51670065127'
NEW = ROOT / 'resumed836/actual_run51674846975'
CONTROLS = ROOT / 'resumed836/hosted_preparation_recovery_v2/controls'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
REPO = 'taco-jpg/p196-algorithm'
OLD_COMMIT = '57983078fd7ff2be7931f952fcf4ce0b8709d7c2'
OLD_PREFIX = 'research/checkpoints/serotine21-native22-trace734-resumed-20261224/actual_run51670065127'
NEW_SOURCE_COMMIT = 'bd147863e7a66b2b19ed810e34f17e8cfc31d076'
NEW_SOURCE_PREFIX = 'research/checkpoints/serotine21-native22-20104-20167-hosted-20261224/controls'
NEW_EVIDENCE_COMMIT = '2841231d3e4d957113cd161dec3c132b53a17f10'
NEW_EVIDENCE_PREFIX = 'research/checkpoints/serotine21-native22-20104-20167-hosted-20261224/actual_run51674846975'
PINS = {
 'SavedRup19528_19591OriginalTrace': (734, '03af4f1ee39a41dfc309c9069df7563af035829800da4d4887ddae794d2a791d', 625861, '1d8c61ad1197e8f1995cce14338836efbb4890db'),
 'SavedRup20104_20167Local': (256, '7d9cb933c9b0f2684ad41adc74343b9b89e28376b617162142a984e43296e994', 197635, '3da3d224f32cc5fecff35f516f63e74a8d7ca04e'),
 'SavedRup20104_20167GlobalBindings': (515, '730d42b340d285f5c309b168b91386a50ef5dbf0ef485c891daa3407cfec58ef', 277200, '778f0109d7109ee64797c55e96472269f0de957b'),
 'SavedRup20104_20167Global': (65, 'b424f597405608e41a05cbd5341c66bdb869212ce5eb43b5ddeb9b1d1109e4a4', 47859, '0d6b60b7cc950c24248e7e826724675a7f49aadc'),
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def identity(data):
    return {'bytes': len(data), 'sha256': sha(data), 'git_blob_sha1': blob(data)}

def write_bytes(rel, data):
    p = OUT / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(data)
    return {'path': rel, **identity(data)}

def write_json(rel, value):
    return write_bytes(rel, (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode())

def commit_file(commit, path):
    return {'repository': REPO, 'commit': commit, 'path': path,
            'url': f'https://github.com/{REPO}/blob/{commit}/{path}'}

def git_blob_locator(value):
    return {'repository': REPO, 'git_blob_sha1': value,
            'api_url': f'https://api.github.com/repos/{REPO}/git/blobs/{value}'}

def printed_types(log, names):
    """Preserve actual text, including Lean's proof-argument abbreviation."""
    heads = list(re.finditer(r'(?m)^(Agent104(?:\.[A-Za-z0-9_\']+)+)(?=\s|:)', log))
    assert [m.group(1) for m in heads] == names
    entries = []
    for i, m in enumerate(heads):
        end = heads[i + 1].start() if i + 1 < len(heads) else len(log)
        section = log[m.start():end]
        marker = "\n'" + names[i] + "' "
        assert section.count(marker) == 1
        typed, axiom = section.split(marker, 1)
        assert ':' in typed[len(names[i]):]
        axiom = "'" + names[i] + "' " + axiom.strip()
        entries.append((typed.rstrip(), axiom))
    return entries

def source_headers(source, names):
    matches = list(re.finditer(r'(?m)^theorem ([A-Za-z0-9_\']+)\b', source))
    assert len(matches) == len(names)
    rows = []
    for name, m in zip(names, matches):
        assert name.endswith('.' + m.group(1))
        assignment = source.index(':=', m.end())
        header = source[m.start():assignment]
        rows.append({'name': name, 'source_line': source.count('\n', 0, m.start()) + 1,
                     'declaration_header_before_assignment': header,
                     'header_sha256': sha(header.encode())})
    return rows

def member_locator(artifact, member, **metadata):
    return {'artifact_git_blob_sha1': artifact['git_blob_sha1'],
            'artifact_sha256': artifact['sha256'], 'member': member, **metadata}

def main():
    old_report_bytes = (OLD / 'independent_report.json').read_bytes()
    new_report_bytes = (NEW / 'independent_report.json').read_bytes()
    old = json.loads(old_report_bytes)
    new = json.loads(new_report_bytes)
    assert blob(old_report_bytes) == 'f3235f4223399a2b356857561f21ed0dc013ffe0'
    assert sha(new_report_bytes) == 'c6e8fe6276f821b9d88c727a63c99b99939e5d11addd7137abc961ea0ba8cb22'
    assert old['status'] == 'PASS_ACTUAL_STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED734_AUDIT'
    assert new['status'] == 'PASS_ALL_THREE_MODULES_836_ENDPOINTS'
    assert new['acceptance_confirmed'] is True
    reports = {
        '734': write_bytes('evidence/original734_independent_report.json', old_report_bytes),
        '836': write_bytes('evidence/original836_independent_report.json', new_report_bytes),
    }
    artifacts = {
      '734': {
        'artifact_id': old['artifact']['id'],
        **old['artifact']['original_zip'],
        'publication': commit_file(OLD_COMMIT, OLD_PREFIX + '/original_artifact.zip'),
      },
      '836': {
        'artifact_id': new['artifact']['artifact_id'],
        'bytes': new['artifact']['bytes'], 'sha256': new['artifact']['sha256'],
        'git_blob_sha1': new['artifact']['confirmed_remote_git_blob'],
        'immutable_carrier': git_blob_locator(new['artifact']['confirmed_remote_git_blob']),
        'publication_commit': NEW_EVIDENCE_COMMIT,
        'publication': commit_file(NEW_EVIDENCE_COMMIT, NEW_EVIDENCE_PREFIX + '/original_artifact.zip'),
        'publication_note': 'Accepted original artifact retained byte-exact at the immutable evidence commit; parent confirmed publication readback and finite-ref retirement.',
      },
    }
    reports['734']['publication'] = commit_file(OLD_COMMIT, OLD_PREFIX + '/independent_report.json')
    reports['836']['publication'] = commit_file(NEW_EVIDENCE_COMMIT, NEW_EVIDENCE_PREFIX + '/independent_report.json')
    gate = json.loads((NEW / 'extracted/GATE_RESULT.json').read_text())
    acceptance = json.loads((NEW / 'extracted/NEW_TARGET_ACCEPTANCE.json').read_text())
    assert gate['accepted'] is True and gate['new_endpoint_count'] == 836
    for name in ['GATE_RESULT.json', 'NEW_TARGET_ACCEPTANCE.json']:
        data = (NEW / 'extracted' / name).read_bytes()
        assert sha(data) == new['primary_receipts'][name]['sha256']
        write_bytes('evidence/original836_' + name, data)
    new_names_bytes = (CONTROLS / 'endpoint_names.json').read_bytes()
    new_names = json.loads(new_names_bytes)
    new_headers_bytes = (CONTROLS / 'original_declarations.json').read_bytes()
    new_headers = json.loads(new_headers_bytes)
    assert sha(new_names_bytes) == new['controls']['endpoint_names_sha256']
    assert sha(new_headers_bytes) == '38bd647198cc984833c7d5873fea26c17eca08e11c89dfcead3e6f6fc40c5b31'
    inventories = {}
    modules = []
    all_names = []
    # Only these textual ZIP members are read. No .olean member is opened.
    with zipfile.ZipFile(OLD / 'original_artifact.zip') as z:
        old_source = z.read('sources/SavedRup19528_19591OriginalTrace.lean.txt')
        old_names_bytes = z.read('controls/endpoint_names.json')
        old_audit = z.read('controls/audit734.lean.txt')
        old_log = z.read('logs/SavedRup19528_19591OriginalTrace/audit.log')
    old_names = json.loads(old_names_bytes)
    assert sha(old_names_bytes) == old['audit']['names_sha256']
    assert sha(old_audit) == old['audit']['audit_source_sha256']
    assert sha(old_log) == old['stages']['audit']['log']['sha256']
    new_rows = {m['module']: m for m in new['modules']}
    for short, (count, source_pin, source_bytes, source_blob) in PINS.items():
        module = PREFIX + short
        is_old = count == 734
        group = '734' if is_old else '836'
        artifact = artifacts[group]
        if is_old:
            source_data, names, audit_data, log_data = old_source, old_names, old_audit, old_log
            headers = source_headers(source_data.decode(), names)
            object_info = dict(old['object'])
            object_info['member'] = object_info.pop('path').removeprefix('artifact/')
            stages = []
            for stage in ['compile', 'replay', 'audit']:
                s = old['stages'][stage]
                receipt = dict(s['receipt']); receipt['member'] = receipt.pop('path').removeprefix('artifact/')
                log = dict(s['log']); log['member'] = log.pop('path').removeprefix('artifact/')
                stages.append({'stage': stage, 'status': s['status'], 'returncode': s['returncode'],
                               'seconds': s['seconds'], 'receipt': receipt, 'log': log})
            original_names_info = {'sha256': sha(old_names_bytes), 'git_blob_sha1': blob(old_names_bytes),
                                   'member': 'controls/endpoint_names.json'}
            source_locator = member_locator(artifact, 'sources/' + short + '.lean.txt')
            closure = {'accepted_source_object_pairs': 99, 'exact_map_sha256': old['original_inputs']['accepted_import_map_sha256'],
                       'original_inputs': old['original_inputs']}
            scope = {'saved_action_ids_inclusive': [19528, 19591], 'learned_ordinals_lower_inclusive': 65,
                     'learned_ordinals_upper_exclusive': 129, 'claim': old['mathematical_scope']}
        else:
            row = new_rows[module]
            source_data = (NEW / 'extracted' / row['source']['member']).read_bytes()
            names = new_names[module]
            audit_data = (CONTROLS / 'audits' / (short + '.lean.txt')).read_bytes()
            log_data = (NEW / 'extracted/logs' / short / 'audit.log').read_bytes()
            headers = [h for h in new_headers if h['module'] == module]
            object_info = dict(row['object'])
            assert acceptance[module]['source_sha256'] == source_pin
            assert acceptance[module]['object_sha256'] == object_info['sha256']
            assert gate['modules'][module]['accepted'] is True
            stages = []
            for s in row['stages']:
                stage = s['stage']
                receipt = {'member': s['receipt_member'], 'sha256': s['receipt_sha256']}
                log = {'member': 'logs/' + short + '/' + stage + '.log', 'sha256': s['log_sha256'], 'bytes': s['log_bytes']}
                assert acceptance[module]['receipt_sha256'][stage] == receipt['sha256']
                stages.append({'stage': stage, 'status': s['status'], 'returncode': s['exit_code'],
                               'seconds': s['seconds'], 'receipt': receipt, 'log': log})
            assert sha(log_data) == next(s['log']['sha256'] for s in stages if s['stage'] == 'audit')
            assert sha(audit_data) == row['audit_sha256']
            original_names_info = {'sha256': sha(new_names_bytes), 'git_blob_sha1': blob(new_names_bytes),
                                   'member': 'controls/endpoint_names.json', 'module_key': module}
            source_locator = commit_file(NEW_SOURCE_COMMIT, NEW_SOURCE_PREFIX + '/sources/' + short + '.lean.txt')
            closure = {'protected_source_object_pairs': 107, 'exact_map_sha256': new['accepted_inputs']['canonical107_map_sha256'],
                       'accepted_closure_count': {'SavedRup20104_20167Local': 9, 'SavedRup20104_20167GlobalBindings': 31,
                                                  'SavedRup20104_20167Global': 39}[short],
                       'new_accepted_prerequisites': [PREFIX + 'SavedRup20104_20167Local', PREFIX + 'SavedRup20104_20167GlobalBindings'] if short.endswith('Global') else [],
                       'accepted_inputs': new['accepted_inputs']}
            scope = {'saved_action_ids_inclusive': [20104, 20167], 'learned_ordinals_lower_inclusive': 641,
                     'learned_ordinals_upper_exclusive': 705,
                     'claim': {'SavedRup20104_20167Local': 'Exact saved local formulas: signed transport, clause permutation, local UNSAT, clause entailment.',
                               'SavedRup20104_20167GlobalBindings': 'Exact original initial-clause, action, learned-clause, ordered-hint-formula bindings.',
                               'SavedRup20104_20167Global': '64 exact original-global local-UNSAT consumers plus the bounded owned_local_claims aggregate.'}[short]}
        assert len(source_data) == source_bytes and sha(source_data) == source_pin and blob(source_data) == source_blob
        assert len(names) == count and len(set(names)) == count
        assert [h['name'] for h in headers] == names
        assert len(headers) == count
        printed = printed_types(log_data.decode(), names)
        signatures = []
        for h, (typed, axiom) in zip(headers, printed):
            assert sha(h['declaration_header_before_assignment'].encode()) == h['header_sha256']
            signatures.append({'name': h['name'], 'source_line': h['source_line'],
                               'source_declaration_header_before_assignment': h['declaration_header_before_assignment'],
                               'source_header_sha256': h['header_sha256'],
                               'original_imported_check_output': typed,
                               'original_imported_axiom_output': axiom})
        sig_file = write_json('signatures/' + short + '.json', {
            'module': module, 'source_sha256': source_pin, 'endpoint_count': count,
            'signature_semantics': 'Complete original source declaration headers plus unchanged original imported #check output. Lean pretty-printing may abbreviate proof arguments; no replacement or expanded type was invented.',
            'original_audit_log_sha256': sha(log_data), 'declarations': signatures})
        names_file = write_json('inventories/' + short + '.json', names)
        audit_file = write_bytes('audits/' + short + '.lean.txt', audit_data)
        source_info = {'sha256': source_pin, 'bytes': source_bytes, 'git_blob_sha1': source_blob,
                       'original_module': module, 'original_source_path': module.replace('.', '/') + '.lean',
                       'immutable_locator': source_locator,
                       'accepted_artifact_member': 'sources/' + short + '.lean.txt'}
        for s in stages:
            s['receipt']['immutable_locator'] = member_locator(artifact, s['receipt']['member'], sha256=s['receipt']['sha256'])
            s['log']['immutable_locator'] = member_locator(artifact, s['log']['member'], sha256=s['log']['sha256'])
        modules.append({'module': module, 'short_name': short, 'status': 'ACCEPTED_ORIGINAL_THREE_STAGE_GATE',
                        'endpoint_count': count, 'source': source_info,
                        'object': {**object_info, 'immutable_locator': member_locator(artifact, object_info['member'], sha256=object_info['sha256'])},
                        'run': old['run'] if is_old else new['run'], 'original_artifact_group': group,
                        'stages': stages, 'observed_axioms': ['Quot.sound', 'propext'],
                        'ordered_audit_inventory': names_file, 'original_names_inventory': original_names_info,
                        'unchanged_audit_source': audit_file, 'whole_theorem_signatures': sig_file,
                        'scope': scope, 'dependency_identity': closure,
                        'active_canonical_integration_performed_by_this_handoff': False})
        inventories[module] = names
        all_names.extend(names)
    assert len(all_names) == 1570 and len(set(all_names)) == 1570
    write_json('ordered_endpoint_names.json', inventories)
    aggregate_rows = []
    for m in modules:
        rows = json.loads((OUT / m['whole_theorem_signatures']['path']).read_text())['declarations']
        for r in rows:
            if r['name'].endswith('.owned_local_claims') or r['name'].endswith('.owned_hints_prior'):
                aggregate_rows.append({'module': m['module'], **r})
    write_json('aggregate_signatures.json', aggregate_rows)
    manifest = {
        'schema': 'p196-r21-four-accepted-modules-canonical-intake-v1',
        'status': 'FOUR_ORIGINAL_MODULES_ACCEPTED_CANONICAL_INTEGRATION_NOT_PERFORMED',
        'intended_maintainers': [28, 99, 105], 'accepted_modules': 4,
        'accepted_endpoints': 1570, 'accepted_original_stages': 12,
        'original_acceptance_reports': reports, 'original_artifacts': artifacts, 'modules': modules,
        'canonical_integration': {
            'status': 'NOT_PERFORMED_BY_THIS_HANDOFF',
            'main_or_registry_mutations': 0, 'workflow_or_ref_mutations': 0,
            'policy': 'Preserve exact original module/source/object/receipt identities. Checkpoint ancestry or retired finite-branch retention alone does not establish active canonical integration. Maintainers own any active source layout, registry/catalog entries, dependency reconciliation, and canonical acceptance.',
            'source_or_module_relabeling': 'No relabeling performed; inherited original-object acceptance is not asserted for changed source or module identities.',
        },
        'scope_limits': {'full_compactCore_refutation': False, 'Decimal196Conjecture_verdict': None,
                         'new_mathematical_theorems_in_this_handoff': 0},
        'handoff_activity': {'native_invocations': 0, 'compiler_invocations': 0, 'official_checker_invocations': 0,
                            'object_reads': 0, 'object_downloads': 0, 'remote_writes': 0,
                            'description': 'Text-only formatting of previously accepted reports, exact source headers, audit inventories, and original imported type logs.'},
    }
    write_json('canonical_intake.json', manifest)
    readme = '''# Four accepted modules: canonical-intake handoff

All four original modules passed strict compilation, official replay of the same regular object, 和 the ordered imported declaration/axiom audit. Total: **1570 declarations across 12 successful stages**. This packet formats existing evidence; it grants no new canonical repository acceptance.

| Original module suffix | Accepted declarations | Original run | Scope |
| --- | ---: | ---: | --- |
| `SavedRup19528_19591OriginalTrace` | 734 | 51670065127 | Actions 19528–19591; `65 ≤ j.val < 129` |
| `SavedRup20104_20167Local` | 256 | 51674846975 | Exact local formulas for actions 20104–20167 |
| `SavedRup20104_20167GlobalBindings` | 515 | 51674846975 | Exact original-global bindings for those 64 actions |
| `SavedRup20104_20167Global` | 65 | 51674846975 | 64 original-global consumers 和 `641 ≤ j.val < 705` aggregate |

All modules retain prefix `P196.FoldedDFAMonitor.Native22Refutation.`. Every source SHA256, Git blob identity, original object SHA256/size, ordered audit source, stage receipt, log, original artifact member, immutable carrier, 和 run identity appears in `canonical_intake.json`. The whole theorem signatures are in `signatures/`, with unchanged complete source declaration headers 和 the actual imported `#check` output. The original output can abbreviate proof arguments; the complete source headers remain available alongside it. `aggregate_signatures.json` gives the three bounded aggregate interfaces without abbreviation of their source headers.

The 734 result uses 99 accepted dependency pairs. The 836 result protects 107 accepted pairs; Local uses a 9-module accepted closure, GlobalBindings uses 31, 和 Global uses 39 accepted modules plus the two newly accepted prerequisites. The 836 targets do not import the 734 target. No accepted dependency was rebuilt or replayed during either original target gate. The observed axiom union is exactly `propext` 和 `Quot.sound`.

## Canonical integration boundary

Maintainers 28/99/105 own the active canonical source layout, registry/catalog intake, 和 dependency reconciliation. Original checkpoint retention, commit ancestry, or a retired finite CI branch does not itself make these modules active canonical imports. This handoff changes no source, module name, main branch, registry, workflow, or ref. No replacement module identity or altered source inherits an original-object claim automatically.

The exact immutable 734 evidence commit is `57983078fd7ff2be7931f952fcf4ce0b8709d7c2`. The original 836 artifact is retained as Git blob `0b5753fbe586332254123a92f232c467b5ab3eb7` at permanent evidence commit `2841231d3e4d957113cd161dec3c132b53a17f10`, prefix `research/checkpoints/serotine21-native22-20104-20167-hosted-20261224/actual_run51674846975/`. Both original reports 和 artifacts now have immutable published locators. All four modules are accepted, with no pending proof gate.

These results establish the stated saved-action interfaces. They do not establish a full `compactCore` refutation or a verdict for `Decimal196Conjecture`.

## Packet provenance

`evidence/` preserves both original independent reports 和 the original 836 aggregate acceptance records byte-exact. `inventories/`, `audits/`, 和 `ordered_endpoint_names.json` preserve the exact ordered declarations. `build_handoff.py` performs text metadata formatting only; it opens no `.olean` member, invokes no native tool, 和 makes no network request. File identities appear in `FILE_MANIFEST.json`.
'''
    write_bytes('README.md', readme.encode())
    files = []
    for p in sorted(OUT.rglob('*')):
        if p.is_file() and p.name != 'FILE_MANIFEST.json':
            data = p.read_bytes()
            files.append({'path': str(p.relative_to(OUT)), **identity(data)})
    fm = write_json('FILE_MANIFEST.json', {'schema': 'p196-r21-four-module-handoff-file-manifest-v1',
                                        'files': files, 'file_count_excluding_this_manifest': len(files),
                                        'payload_bytes': sum(f['bytes'] for f in files)})
    print(json.dumps({'status': manifest['status'], 'output': str(OUT), 'manifest': identity((OUT/'canonical_intake.json').read_bytes()),
                      'file_manifest': fm, 'files': len(files), 'payload_bytes': sum(f['bytes'] for f in files),
                      'modules': 4, 'endpoints': len(all_names), 'aggregate_interfaces': len(aggregate_rows)}))

if __name__ == '__main__':
    main()
