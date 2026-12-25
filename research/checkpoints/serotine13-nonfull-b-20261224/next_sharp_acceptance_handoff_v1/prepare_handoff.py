#!/usr/bin/env python3
"""Bind retained acceptance bytes and a separate pending source supplement."""
from pathlib import Path
import hashlib
import json
import re
import zipfile

ROOT = Path('/workspace/scratch/4b38b451f007')
OUT = Path(__file__).resolve().parent
OLD = ROOT / 'nonfull_b_thirteenth_canonical_run51687877016'
EV = OLD / 'evidence'
INV = ROOT / 'p196_next_sharp_sources_inventory_v1'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def record(path):
    raw = path.read_bytes()
    return {'path': str(path), 'bytes': len(raw), 'sha256': sha(raw)}


def write_json(name, value):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + '\n')
    return record(path)


def parse_axioms(text):
    regex = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    assert not regex.sub('', text).strip(), 'unrecognized original axiom output'
    result = {}
    for m in regex.finditer(text):
        assert m[1] not in result
        result[m[1]] = [s.strip() for s in (m[2] or '').split(',') if s.strip()]
    return result


def imports(text):
    return [s for line in re.findall(r'^import\s+([^\n]+)', text, re.M) for s in line.split()]


def main():
    tuples = json.loads((OLD / 'accepted_tuples.json').read_text())
    receipt = json.loads((EV / 'receipt.json').read_text())
    pins = json.loads((EV / 'pins.json').read_text())
    carrier = tuples['artifact_pin']
    assert record(EV / 'receipt.json')['sha256'] == carrier['receipt_sha256']
    assert record(EV / 'pins.json')['sha256'] == carrier['pins_sha256']
    original_zip = OLD / 'artifact17808889374.zip'
    assert record(original_zip)['sha256'] == carrier['zip_sha256']
    rows = []
    with zipfile.ZipFile(original_zip) as z:
        for name in ['P196Research13.BTwelfthGrowthLargeControl',
                     'P196Research13.BThirteenthFixedWordObstruction']:
            accepted = next(x for x in tuples['modules'] if x['module'] == name)
            state = next(x for x in receipt['modules'] if x['module'] == name)
            pin = next(x for x in pins['modules'] if x['module'] == name)
            assert state['status'] == accepted['module_status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
            paths = {}
            for key in ['source', 'object', 'audit']:
                member = accepted[key + '_file_in_artifact']
                path = EV / member
                raw = path.read_bytes()
                assert raw == z.read(member)
                assert sha(raw) == accepted[key + '_sha256']
                assert len(raw) == accepted[key + '_bytes']
                paths[key] = {**record(path), 'original_artifact_member': member,
                              'checked_against_retained_original_zip': True}
            assert imports((EV / accepted['source_file_in_artifact']).read_text()) == pin['imports']
            assert state['same_object'] is True
            for key in ['object_sha256_before_replay', 'object_sha256_after_replay',
                        'object_sha256_after_audit']:
                assert state[key] == accepted['object_sha256']
            steps = []
            for step in accepted['original_steps']:
                assert step['status'] == 'PASSED' and step['exit'] == 0
                original = next(x for x in receipt['steps'] if x['label'] == step['label'])
                assert original == step
                member = 'logs/' + step['label'] + '.log'
                log = EV / member
                assert log.read_bytes() == z.read(member)
                assert record(log)['sha256'] == step['log_sha256']
                steps.append({'original_stage': step, 'log': record(log),
                              'original_artifact_member': member})
            assert len(steps) == 3
            findings = parse_axioms(Path(steps[2]['log']['path']).read_text())
            assert findings == state['axioms'] == accepted['axioms']
            assert set(findings) == set(pin['audited_endpoints'])
            rows.append({
                'module': name, 'module_status': state['status'],
                'original_aggregate_status': receipt['status'],
                'artifact_pin': carrier, 'local_original_zip': record(original_zip),
                'original_receipt': record(EV / 'receipt.json'),
                'original_pins': record(EV / 'pins.json'),
                'source': paths['source'], 'object': paths['object'], 'audit': paths['audit'],
                'imports': pin['imports'], 'audit_format': accepted['audit_format'],
                'audited_endpoints': pin['audited_endpoints'], 'axioms': findings,
                'original_three_stages': steps, 'original_same_object_state': state,
                'current_native_stages': 0, 'objects_restored_or_recompiled': 0,
            })

        # Genuine earlier BNine acceptance is carried as provenance in this ZIP.
        name = 'P196Research13.BNineClockControl'
        prefix = 'original_research_evidence/accepted_nine_control/'
        prov = OUT / 'bnine_retained_provenance'
        prov.mkdir(exist_ok=True)
        bp = pins['accepted_research_artifacts']['accepted_nine_control']
        for local in ['receipt.json', 'pins.json', 'runner.py']:
            data = z.read(prefix + local)
            assert sha(data) == bp[{'receipt.json': 'receipt_sha256', 'pins.json': 'pins_sha256',
                                    'runner.py': 'runner_sha256'}[local]]
            (prov / local).write_bytes(data)
        br = json.loads((prov / 'receipt.json').read_text())
        bpin = json.loads((prov / 'pins.json').read_text())
        assert br['status'] == 'BNINE_CONTROL_CORRECTED_GATE_PASSED'
        assert br['all_requested_module_gates_passed'] is True
        assert br['workflow_run'] == '51659490376'
        assert br['workflow_commit'] == bp['source_commit']
        state = next(x for x in br['modules'] if x['module'] == name)
        pin = next(x for x in bpin['modules'] if x['module'] == name)
        accepted = next(x for x in pins['accepted_research_modules'] if x['module'] == name)
        reused = next(x for x in receipt['accepted_research_objects'] if x['module'] == name)
        assert state['status'] == accepted['module_status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
        assert state['same_object'] is True
        for key in ['object_sha256_before_replay', 'object_sha256_after_replay',
                    'object_sha256_after_audit']:
            assert state[key] == accepted['object_sha256'] == reused['object_sha256']
        source_path = EV / 'frozen_packet' / accepted['source_file']
        assert record(source_path)['sha256'] == accepted['source_sha256'] == pin['source_sha256']
        assert imports(source_path.read_text()) == pin['imports']
        stages = []
        for step in br['steps']:
            assert step['status'] == 'PASSED' and step['exit'] == 0
            member = prefix + 'logs/' + step['label'] + '.log'
            data = z.read(member)
            assert sha(data) == step['log_sha256']
            path = prov / 'logs' / (step['label'] + '.log')
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
            stages.append({'original_stage': step, 'log': record(path),
                           'retained_carrier_member': member})
        assert len(stages) == 3
        findings = parse_axioms(Path(stages[2]['log']['path']).read_text())
        assert findings == state['axioms']
        assert set(findings) == set(pin['audited_endpoints'])
        # Materialize the deterministic textual harness; do not claim copied bytes.
        audit = ('import ' + name + '\n' + ''.join('#print axioms ' + e + '\n'
                 for e in pin['audited_endpoints'])).encode()
        assert sha(audit) == bpin['prepared_files'][pin['audit_file']]
        audit_path = prov / 'BNineClockControl.original_import_only_audit.lean.txt'
        audit_path.write_bytes(audit)
        rows.append({
            'module': name, 'module_status': state['status'],
            'original_aggregate_status': br['status'], 'artifact_pin': bp,
            'original_receipt': record(prov / 'receipt.json'),
            'original_pins': record(prov / 'pins.json'),
            'original_runner': record(prov / 'runner.py'),
            'retained_provenance_carrier': {'artifact_pin': carrier,
                                          'local_original_zip': record(original_zip),
                                          'member_prefix': prefix},
            'permanent_carrier_reported_by_control_review': {
                'repository': 'taco-jpg/p196-algorithm',
                'path': 'research/checkpoints/serotine13-nonfull-b-20261224/bnine_control_verified/run51659490376',
                'tree_sha': '64f1bfb7b7084bcb57ab9c6b1288599c3296879f',
                'original_zip_path': 'artifact17798565726.zip',
                'original_zip_git_blob': 'dc40a251370c3187f678c2181413593ba8ff8421',
                'object_path': 'objects/BNineClockControl.olean',
                'object_git_blob': '49f4874b1f582ef02651da99d759c6c253d1d9ab',
                'control_review_action': 'read-only remote tree lookup; no object download or current rehash'},
            'source': {**record(source_path), 'original_artifact_member':
                       accepted['source_file_in_artifact']},
            'object': {'sha256': accepted['object_sha256'], 'bytes': accepted['object_bytes'],
                       'original_artifact_member': accepted['object_file_in_artifact'],
                       'local_original_object_available': False,
                       'current_local_object_rehash': False,
                       'identity_basis': 'Original passed same-object receipt plus genuine later accepted-object validation; no object bytes reconstructed.'},
            'audit': {**record(audit_path), 'original_artifact_member': 'frozen_packet/' + pin['audit_file'],
                      'materialization': 'Reconstructed textual import/#print recipe; exact original prepared-file SHA256 matched; no native rerun.'},
            'audit_format': 'LEGACY_IMPORT_ONLY_PRINT_AXIOMS_NO_FULL_TYPED_EXAMPLES',
            'imports': pin['imports'], 'audited_endpoints': pin['audited_endpoints'],
            'axioms': findings, 'original_three_stages': stages,
            'original_same_object_state': state, 'later_genuine_reuse_validation': reused,
            'current_native_stages': 0, 'objects_restored_or_recompiled': 0,
        })

    assert record(INV / 'inventory.json')['sha256'] == '1882f2a32f1b9dd0cbd8aea30a7d4d51c666e7472b0a058e51132219a87acf82'
    assert record(INV / 'packet/MANIFEST.json')['sha256'] == 'b5c88d818beec19721cd56b4aa904bad41e6cefe96bcd1b19316de208cd55ba0'
    old_inv = json.loads((INV / 'inventory.json').read_text())
    core = ROOT / 'p196_thirteenth_saved_residue24'
    stem = 'BThirteenthSavedWidth22Core'
    source = core / (stem + '.lean.txt')
    audit = core / (stem + '.ImportedAudit.lean.txt')
    assert record(source)['sha256'] == 'c69d090b8a039bd860dd03276f9ad5fd992dc3018ec245c1935d6a2958616265'
    assert record(audit)['sha256'] == '55af896b2127c5dc3bf355bb81bdf9a85613fcaa782c59f22f06293f6bdb3596'
    endpoints = re.findall(r'^#print axioms (\S+)\s*$', audit.read_text(), re.M)
    assert len(endpoints) == len(re.findall(r'^example\b', audit.read_text(), re.M)) == 4
    assert imports(source.read_text()) == ['P196Research13.BThirteenthLargeWidthSearchSpec']
    supplement = {
        'module': 'P196Research13.' + stem,
        'status': 'INDEPENDENT_SOURCE_REVIEW_PASSED_NATIVE_PENDING',
        'source': record(source), 'audit': record(audit),
        'imports': imports(source.read_text()), 'typed_examples': 4,
        'audited_endpoints': endpoints,
        'independent_review': record(core / 'independent_core_source_review.json'),
        'rank_data': record(core / 'result/rank_certificate.json'),
        'scope': 'Only walks in the explicitly displayed finite core; no graph-extraction/completeness or original196 exclusion theorem.',
    }
    handoff = {
        'status': 'THREE_EXISTING_ACCEPTED_INPUTS_BOUND_NO_NATIVE_RERUN',
        'accepted_input_count': 3, 'modules': rows,
        'new_native_processes': 0, 'new_downloads': 0, 'object_restorations': 0,
        'mathematical_queries': 0, 'current21_changes': 0, 'ref_changes': 0,
        'bnine_limitation': 'Original BNine object/ZIP bytes are not in the located local retained files. Exact object identity, permanent carrier coordinates, genuine original three-stage records, and subsequent accepted validation are bound; no current local object rehash is claimed.',
    }
    handoff_file = write_json('accepted_controls_handoff.json', handoff)
    supplement_file = write_json('saved_core_supplement.json', supplement)
    prospective = {
        'status': 'PROSPECTIVE_SOURCE_SCOPE_ONLY_NOT_A_FROZEN_CONTROLLER',
        'base_inventory_commit': '61dbe516061991813dee3bdb4cc79894b14c7a79',
        'base_inventory': record(INV / 'inventory.json'),
        'base_manifest': record(INV / 'packet/MANIFEST.json'),
        'base_new_modules': 11, 'base_new_endpoints': 46,
        'supplement': supplement_file, 'prospective_new_modules': 12,
        'prospective_new_endpoints': 50, 'exact_total_source_closure_modules': 195,
        'new_module_order': old_inv['new_module_topological_order'] + [supplement['module']],
        'required_conditionally_pending_current21': old_inv['required_conditionally_pending_current21'],
        'required_accepted_controls_handoff': handoff_file,
        'base_inventory_unchanged': True, 'current21_unchanged': True,
        'new_native_processes': 0, 'new_workflow_or_ref_actions': 0,
    }
    prospective_file = write_json('prospective_twelve_scope.json', prospective)
    print(json.dumps({'handoff': handoff_file, 'supplement': supplement_file,
                      'prospective': prospective_file, 'native': 0, 'downloads': 0}, indent=2))


if __name__ == '__main__':
    main()
