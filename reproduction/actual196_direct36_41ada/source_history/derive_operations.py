#!/usr/bin/env python3
"""Derive inert36 operational wrappers from the completed original37 sources."""
from pathlib import Path
import argparse, ast, difflib, hashlib, json

HERE = Path(__file__).resolve().parent
BASE = HERE / 'original37/operations'
OUT = HERE / 'operations'
PARENT_MANIFEST = 'f8b73d9b75894de5412b802593e8aa1ba4acf67d09c51ebd880f2f4bd3ff554b'
PARENT_PREPARATION = '93e5985d7ab3317e3ecd9a9711f83c58ba4c2a39d580bd90882bc9cb44ad25e2'
PARENT_REVIEW = '72e3bec00e1475234f0f3952cbe6ed6382935d90f07c2461d093591dd170e742'
PREDECESSOR = 'edbe0442996443146c20429421edf769b6c2d4a0d3a25fe9d45f3303aadaf7e1'
ADAPTER = '0e2f956ae6d87209153718dd79996bb477f2d2a771ed89a0c19199b8fee405b4'
ORDER = 'anchor20-symbol19-reachable-prefix-first-occurrence'
SPECS = {
    'prepare.py': '5ffd253275ed51723bfbf8c65690ca243d8991175791093f5df465780b32a55e',
    'launch.py': '0458681442e8fd8eb721e59981722267ea9c264c40ee351e94202386c2512f5b',
    'intake_preparation.py': '5d700cb1fe7d930d968374ed37a9aa93e75d66cefeafb6903cea8b98a9055b82',
    'research-41ada-direct36-prepare.yml': 'db74296480d9bae811aeee4694ad1ed5f3553afbbc4e0a20c9c248286c2150d2',
    'research-41ada-direct36-construct.yml': 'e52d4f1de678e5e344cda4d7593011eb7a304ef90eefb4488a1bdcdd7cac403e',
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def encode(value):
    return (json.dumps(value, indent=2) + '\n').encode()


def collect_pins(value):
    rows = {}
    def collect(node):
        if type(node) is dict:
            if {'path', 'bytes', 'sha256'} <= set(node):
                row = {k: node[k] for k in ('path', 'bytes', 'sha256')}
                need(row['path'] not in rows or canonical(rows[row['path']]) == canonical(row),
                     'Conflicting proof payload')
                rows[row['path']] = row
            else:
                for child in node.values():
                    collect(child)
        elif type(node) is list:
            for child in node:
                collect(child)
    collect(value)
    return rows


class Editing:
    def __init__(self, name):
        self.name = name
        self.original = (BASE / name.replace('direct36', 'direct37')).read_bytes()
        need(sha(self.original) == SPECS[name], 'Original37 wrapper changed: ' + name)
        self.text = self.original.decode()
        self.edits = []
    def replace(self, before, after, label, count=1):
        n = self.text.count(before)
        need(n == count and n > 0, 'Edit count differs: ' + self.name + '/' + label)
        cursor = 0
        for _ in range(n):
            i = self.text.index(before, cursor)
            self.edits.append(dict(label=label, offset=i, before=before, after=after))
            self.text = self.text[:i] + after + self.text[i+len(before):]
            cursor = i + len(after)
    def all(self, before, after, label):
        self.replace(before, after, label, self.text.count(before))
    def result(self):
        recovered = self.text
        for row in reversed(self.edits):
            i = row['offset']
            need(recovered[i:i+len(row['after'])] == row['after'], 'Inverse offset differs')
            recovered = recovered[:i] + row['before'] + recovered[i+len(row['after']):]
        need(recovered.encode() == self.original, 'Original37 inverse differs')
        if self.name.endswith('.py'):
            ast.parse(self.text, filename=self.name)
        return {'path': self.name, 'bytes': len(self.text.encode()),
                'sha256': sha(self.text.encode()), 'original_sha256': sha(self.original),
                'inverse_recovery': 'EXACT_ORIGINAL_BYTES', 'edits': self.edits}


def prepare_source(c):
    p = Editing('prepare.py')
    p.all('direct37', 'direct36', 'current_owned_paths')
    p.all('DIRECT37', 'DIRECT36', 'current_status_names')
    p.replace('Prepare distinct37 with inherited9/62 closure and separate accepted4/16 ordering.',
              'Prepare distinct36 with inherited9/62 and4/16 plus accepted reachable4/10.', 'doc_scope')
    for old, new, name in [
        ('099ce08ed6525865d015ab9ee9e1198c46dbc010663beb114d32dbce9c8e19ba', PARENT_MANIFEST, 'parent_manifest'),
        ('c66dab82166c2b12ff6d60e55ce15b9ec2b8d9823b0b4793bc60b9a9252bd51c', PARENT_PREPARATION, 'parent_preparation'),
        ('aaac06aea091f8b3f9fb998a9b9bdcdc9cd4427cdfd182429166900724c0cf40', PARENT_REVIEW, 'parent_review'),
        ('96451bb564cddc9ab17260e3f2262d4609f3ec73eb89b2219c8016d6545b4ba6', PREDECESSOR, 'completed_predecessor'),
        ('CLOSURE=1+310*37**3+605*37**2', 'CLOSURE=1+310*36**3+605*36**2', 'closure_formula'),
        ('SAFETY=75*37**2+12*37+1', 'SAFETY=75*36**2+12*36+1', 'safety_formula'),
        ('ANCHOR_CLAUSES=25477', 'ANCHOR_CLAUSES=23956', 'anchor_clauses'),
        ('ANCHOR_VARIABLES=6477', 'ANCHOR_VARIABLES=6096', 'anchor_variables'),
    ]:
        p.replace(old, new, name)
    p.replace('def sha(raw):',
        'REACHABLE_ORDER='+repr(ORDER)+'\nREACHABLE_GUARD='+repr(c['guard_sha'])+
        '\nREACHABLE_ADAPTER='+repr(ADAPTER)+'\nREACHABLE_IDENTITY_SHA='+repr(c['identity_sha'])+
        '\n\ndef sha(raw):', 'new_accepted_proof_constants')
    p.replace('manifest["states"]==37 and manifest["parent_states"]==38',
              'manifest["states"]==36 and manifest["parent_states"]==37', 'states')
    p.replace('manifest["anchored_new_variables"]==ANCHOR_VARIABLES,',
        'manifest["anchored_new_variables"]==ANCHOR_VARIABLES and\n'
        '         manifest["reachable_cutoff_order"] is True and\n'
        '         manifest["reachable_cutoff_lean_status"]=="FULL_PASS_4_SOURCE_10_ENDPOINTS" and\n'
        '         manifest["reachable_clauses"]==12951 and manifest["reachable_new_variables"]==16 and\n'
        '         manifest["reachable_literals"]==2460166 and manifest["reachable_maximum_clause_length"]==685,',
        'new_reachable_scope')
    p.all('actual196_direct38_41ada', 'actual196_direct37_41ada', 'actual_parent_path')
    p.all('PASS_DIRECT38_INCOMING_PROFILE_RUNTIME_PREPARATION',
          'PASS_DIRECT37_ANCHORED_SUCCESSOR_RUNTIME_PREPARATION', 'actual_parent_status')
    p.all('PASS_DIRECT38_CONSTRUCTION_SOURCE_REVIEW', 'PASS_DIRECT37_CONSTRUCTION_SOURCE_REVIEW',
          'actual_parent_review_status')
    p.all('Accepted38 preparation', 'Accepted37 preparation', 'parent_description')
    for a, b, label in [
        ('51677262012', '51686311290', 'actual_predecessor_run'),
        ('ea01db9befe4a29563e740044cfa6a0e9fb59403', '8d91d3b8cb0c5ff5a715035e8bdcfba575d3b26a', 'actual_predecessor_source'),
        ('1fbce1790d8c04b22d91a29ae0fad9c28f061b9f6dc9713f47bb5a0e9b32ed39', 'ab6403e07efe57268351965b7996150d5a513550c45e1d556d352a3ce338e6c0', 'actual_predecessor_query'),
        ('Completed38 original-query', 'Completed37 original-query', 'predecessor_description'),
    ]:
        p.all(a, b, label)
    p.replace('len(manifest["files"])==107',
              'len(manifest["files"])=='+str(c['source_files']), 'exact_payload_count')
    p.replace('"anchored_successor_gate.py","anchored_successor_adapter.py")}',
        '"anchored_successor_gate.py","anchored_successor_adapter.py",\n'
        '         "reachable_cutoff_gate.py","reachable_cutoff_adapter.py")}', 'new_required_sources')
    p.replace('derivation["states"]==37 and derivation["predecessor_states"]==38',
              'derivation["states"]==36 and derivation["predecessor_states"]==37', 'derivation_scope')
    for a, b in [('prefix_exclusion_direct38.py','prefix_exclusion_direct37.py'),
                 ('direct38_records.py','direct37_records.py'),
                 ('run_actual196_direct38.py','run_actual196_direct37.py'),
                 ('direct38_binding.json','direct37_binding.json')]:
        p.all(a, b, 'inverse_parent_'+a)
    p.replace('    expected.update(states=37,anchored_successor_order=ORDER,\n'
              '                    anchored_successor_gate=binding["anchored_successor_gate"],\n'
              '                    predecessor_construction=binding["predecessor_construction"])',
              '    expected.update(states=36,reachable_cutoff_order=REACHABLE_ORDER,\n'
              '                    reachable_cutoff_gate=binding["reachable_cutoff_gate"],\n'
              '                    predecessor_construction=binding["predecessor_construction"])',
              'new_binding_fields_only')
    p.replace('binding["anchored_successor_gate"]["endpoint_count"]==16,',
        'binding["anchored_successor_gate"]["endpoint_count"]==16 and\n'
        '         binding["reachable_cutoff_gate"]["status"]=="FULL_KERNEL_PASS" and\n'
        '         binding["reachable_cutoff_gate"]["project"]=="AnchoredReachableOrder" and\n'
        '         binding["reachable_cutoff_gate"]["module_count"]==4 and\n'
        '         binding["reachable_cutoff_gate"]["endpoint_count"]==10,', 'add_accepted4_10_scope')
    p.replace('    changed=derivation["files"]',
        '    collect(binding["reachable_cutoff_gate"])\n'
        '    need(len(pins)=='+str(c['proof_union_count'])+',"Incomplete combined old4/16 and new4/10 proof payload")\n'
        '    for name,row in pins.items():\n'
        '        need(name in new and len(new[name])==row["bytes"] and sha(new[name])==row["sha256"],\n'
        '             "Bound combined proof payload differs: "+name)\n'
        '    changed=derivation["files"]', 'complete_new_proof_payload_without_removing_old_checks')
    p.all('Declared37 source differs', 'Declared36 source differs', 'current_delta_description')
    p.replace('    return manifest,manifest_raw,old,new',
        '    need(sha(new["dfa196_search/reachable_cutoff_gate.py"])==REACHABLE_GUARD and\n'
        '         sha(new["dfa196_search/reachable_cutoff_adapter.py"])==REACHABLE_ADAPTER,\n'
        '         "Reviewed reachable guard/adapter changed")\n'
        '    return manifest,manifest_raw,old,new', 'reviewed_reachable_sources')
    p.replace('    anchored=groups["anchored_successor_lean_gate"]',
        '    anchored=groups["anchored_successor_lean_gate"]\n'
        '    reachable=groups["reachable_cutoff_lean_gate"]', 'new_runtime_proof_identity')
    p.replace('need(len(groups)==30', 'need(len(groups)==33', 'source_group_count')
    p.replace('anchored["whole_repository_verification"] is False,',
        'anchored["whole_repository_verification"] is False and\n'
        '         same_json(anchored,old_gate["anchored_successor_gate"]) and\n'
        '         reachable["modules"]==4 and reachable["endpoints"]==10 and\n'
        '         sha(json.dumps(reachable,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==REACHABLE_IDENTITY_SHA,',
        'same_old_identity_and_exact_new_identity')
    p.all('PASS_DIRECT36_ANCHORED_SUCCESSOR_RUNTIME_PREPARATION',
          'PASS_DIRECT36_REACHABLE_CUTOFF_RUNTIME_PREPARATION', 'new_runtime_status')
    p.replace('"source_sha256":manifest["files"],"states":37,"parent_states":38,',
              '"source_sha256":manifest["files"],"states":36,"parent_states":37,', 'receipt_states')
    p.replace('      "reused_preparation_receipt_sha256":PARENT_PREPARATION,',
        '      "reachable_cutoff_gate":reachable,"reachable_cutoff_order":REACHABLE_ORDER,\n'
        '      "reachable_cutoff_lean_status":"FULL_PASS_4_SOURCE_10_ENDPOINTS",\n'
        '      "reachable_clauses":12951,"reachable_new_variables":16,\n'
        '      "reachable_literals":2460166,"reachable_maximum_clause_length":685,\n'
        '      "reused_preparation_receipt_sha256":PARENT_PREPARATION,', 'receipt_new_scope')
    return p


def launch_source(c):
    p = Editing('launch.py')
    for a, b in [('direct37','direct36'), ('DIRECT37','DIRECT36'),
                 ('reviewed37','reviewed36'), ('first37','first36')]:
        p.all(a, b, 'owned_'+a)
    p.replace('"research/41ada-actual196-direct36"',
              '"research/41ada-actual196-direct36-reachable"', 'reserved_launch_branch')
    p.replace('p196-reviewed-anchored-successor-direct36-dispatch-v1',
              'p196-reviewed-reachable-cutoff-direct36-dispatch-v1', 'dispatch_schema')
    p.replace('PASS_DIRECT36_ANCHORED_SUCCESSOR_RUNTIME_PREPARATION',
              'PASS_DIRECT36_REACHABLE_CUTOFF_RUNTIME_PREPARATION', 'preparation_status')
    p.replace('LAUNCHING_ONE_REVIEWED37_ANCHORED_SUCCESSOR_QUERY',
              'LAUNCHING_ONE_REVIEWED36_REACHABLE_CUTOFF_QUERY', 'launch_status')
    p.all('== 37', '== 36', 'new_state_checks')
    p.replace('gate["parent_states"] == 38', 'gate["parent_states"] == 37', 'parent_state')
    p.replace('gate["source_groups"] == 30', 'gate["source_groups"] == 33', 'source_group_count')
    for a, b, label in [('16530676','15247441','closure_count'),
                        ('103120','97633','safety_count'),
                        ('25477','23956','anchor_clause_count'),
                        ('6477','6096','anchor_variable_count')]:
        p.all(a, b, label)
    p.replace('"--run-dir", str(run_dir), "--states", "37"',
              '"--run-dir", str(run_dir), "--states", "36"', 'native_state_argument')
    p.replace('def sha(raw):', 'REACHABLE_IDENTITY_SHA = '+repr(c['identity_sha'])+
              '\n\ndef sha(raw):', 'actual_reachable_identity_pin')
    p.replace('manifest["anchored_new_variables"] == 6096,',
        'manifest["anchored_new_variables"] == 6096 and\n'
        '         manifest["reachable_cutoff_order"] is True and\n'
        '         manifest["reachable_cutoff_lean_status"] == "FULL_PASS_4_SOURCE_10_ENDPOINTS" and\n'
        '         manifest["reachable_clauses"] == 12951 and manifest["reachable_new_variables"] == 16 and\n'
        '         manifest["reachable_literals"] == 2460166 and manifest["reachable_maximum_clause_length"] == 685,',
        'manifest_reachable_scope')
    p.replace('gate["anchored_new_variables"] == 6096,',
        'gate["anchored_new_variables"] == 6096 and\n'
        '         gate["reachable_cutoff_gate"]["modules"] == 4 and gate["reachable_cutoff_gate"]["endpoints"] == 10 and\n'
        '         sha(json.dumps(gate["reachable_cutoff_gate"], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == REACHABLE_IDENTITY_SHA and\n'
        '         gate["reachable_cutoff_order"] == '+repr(ORDER)+' and\n'
        '         gate["reachable_cutoff_lean_status"] == "FULL_PASS_4_SOURCE_10_ENDPOINTS" and\n'
        '         gate["reachable_clauses"] == 12951 and gate["reachable_new_variables"] == 16 and\n'
        '         gate["reachable_literals"] == 2460166 and gate["reachable_maximum_clause_length"] == 685,',
        'actual_preparation_reachable_identity')
    p.replace('         materialization["anchored_successor_order"] == gate["anchored_successor_order"] and',
        '         materialization["anchored_successor_order"] == gate["anchored_successor_order"] and\n'
        '         same_json(materialization["reachable_cutoff_gate"], gate["reachable_cutoff_gate"]) and\n'
        '         materialization["reachable_cutoff_order"] == gate["reachable_cutoff_order"] and',
        'all_three_materialized_proof_identities')
    p.replace('        "anchored_successor_order": materialization["anchored_successor_order"],',
        '        "anchored_successor_order": materialization["anchored_successor_order"],\n'
        '        "reachable_cutoff_gate": materialization["reachable_cutoff_gate"],\n'
        '        "reachable_cutoff_order": materialization["reachable_cutoff_order"],', 'dispatch_new_proof_evidence')
    return p


def intake_source(c):
    p = Editing('intake_preparation.py')
    for a, b in [('First37','First36'), ('first37','first36'),
                 ('direct37','direct36'), ('DIRECT37','DIRECT36')]:
        p.all(a, b, 'owned_'+a)
    p.replace('"research/41ada-actual196-direct36"',
              '"research/41ada-actual196-direct36-reachable"', 'reserved_intake_branch')
    p.replace('PARENT_PREPARATION = "c66dab82166c2b12ff6d60e55ce15b9ec2b8d9823b0b4793bc60b9a9252bd51c"',
        'PARENT_PREPARATION = '+repr(PARENT_PREPARATION)+'\n'
        'REACHABLE_READBACK = '+repr(c['readback_sha'])+'\n'
        'REACHABLE_PIN = '+repr(c['pin_sha'])+'\n'
        'REACHABLE_PIN_CANONICAL_SHA = '+repr(c['pin_canonical_sha'])+'\n'
        'REACHABLE_GUARD = '+repr(c['guard_sha'])+'\n'
        'REACHABLE_ORDER = '+repr(ORDER)+'\n'
        'REACHABLE_IDENTITY_SHA = '+repr(c['identity_sha']), 'actual_new_proof_constants')
    p.replace('def check_packet(package, proof_raw, anchored_raw):',
              'def check_packet(package, proof_raw, anchored_raw, reachable_raw):', 'new_readback_parameter')
    p.replace('p196-anchored-successor-direct36-v1', 'p196-reachable-cutoff-direct36-v1', 'manifest_schema')
    p.all('"states": 37, "parent_states": 38', '"states": 36, "parent_states": 37', 'new_and_parent_states')
    p.all('"states": 37', '"states": 36', 'binding_state')
    for a, b, label in [('16530676','15247441','closure_count'), ('103120','97633','safety_count'),
                        ('25477','23956','anchor_clauses'), ('6477','6096','anchor_variables')]:
        p.all(a, b, label)
    before = '        "anchored_clauses": 23956, "anchored_new_variables": 6096,\n'
    p.replace(before, before +
        '        "reachable_cutoff_lean_status": "FULL_PASS_4_SOURCE_10_ENDPOINTS",\n'
        '        "reachable_clauses": 12951, "reachable_new_variables": 16,\n'
        '        "reachable_literals": 2460166, "reachable_maximum_clause_length": 685,\n',
        'manifest_and_receipt_new_proof_scope', 2)
    p.replace('        "anchored_successor_order": True,',
        '        "anchored_successor_order": True,\n        "reachable_cutoff_order": True,',
        'manifest_reachable_boolean')
    p.replace('        "anchored_successor_order": ORDER,',
        '        "anchored_successor_order": ORDER,\n        "reachable_cutoff_order": REACHABLE_ORDER,',
        'receipt_reachable_order')
    p.all('len(rows) == 107', 'len(rows) == '+str(c['source_files']), 'source_payload_count')
    p.all('Exactly 107 frozen', 'Exactly '+str(c['source_files'])+' frozen', 'source_payload_description')
    p.replace('         "Reviewed anchored proof guard differs")',
        '         "Reviewed anchored proof guard differs")\n'
        '    need(bindings["dfa196_search/reachable_cutoff_gate.py"]["sha256"] == REACHABLE_GUARD,\n'
        '         "Reviewed reachable proof guard differs")', 'additional_guard_identity')
    before = '    binding = strict_json(package_file(package, "source/dfa196_search/direct36_binding.json"))'
    block = ('    need(digest(reachable_raw) == REACHABLE_READBACK, "Actual4/10 readback differs")\n'
        '    reachable = strict_json(reachable_raw)\n'
        '    compare_fields(reachable, {"status": '+repr(c['readback_status'])+',\n'
        '        "pin_sha256": REACHABLE_PIN, "guard_sha256": REACHABLE_GUARD,\n'
        '        "module_count": 4, "endpoint_count": 10, "source_file_count": 57, "copied_file_count": 59,\n'
        '        "original_inputs_unchanged": True, "checker_calls": 0, "compile_calls": 0,\n'
        '        "proof_replays": 0, "solver_calls": 0, "old_controls": 0}, "Actual4/10 evidence")\n'
        '    need(digest(json.dumps(reachable["identity"], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == REACHABLE_IDENTITY_SHA,\n'
        '         "Actual reachable identity differs")\n'
        '    reach_files = reachable.get("source_files")\n'
        '    need(isinstance(reach_files, dict) and len(reach_files) == '+str(c['proof_rows'])+',\n'
        '         "Incomplete4/10 copied proof payload")\n'
        '    for name, entry in reach_files.items():\n'
        '        need(same_json(bindings.get(name), {"path": name, **entry}), "Reachable proof file differs")\n')
    p.replace(before, block + before, 'actual_reachable_payload_readback')
    p.replace('    return manifest_raw, manifest, prepare_sha, proof, anchored, binding',
        '    need(binding.get("reachable_cutoff_order") == REACHABLE_ORDER and\n'
        '         digest(json.dumps(binding.get("reachable_cutoff_gate"), sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == REACHABLE_PIN_CANONICAL_SHA,\n'
        '         "Actual reachable binding differs")\n'
        '    return manifest_raw, manifest, prepare_sha, proof, anchored, reachable, binding',
        'exact_bound_pin_and_seven_result_values')
    p.replace('def check_receipts(payloads, manifest_raw, manifest, prepare_sha, proof, anchored, binding, source):',
        'def check_receipts(payloads, manifest_raw, manifest, prepare_sha, proof, anchored, reachable, binding, source):',
        'new_receipt_readback_parameter')
    p.all('PASS_DIRECT36_ANCHORED_SUCCESSOR_RUNTIME_PREPARATION',
        'PASS_DIRECT36_REACHABLE_CUTOFF_RUNTIME_PREPARATION', 'new_preparation_status')
    p.replace('"source_groups": 30', '"source_groups": 33', 'new_source_groups')
    p.all('all 107 exact ordered file entries', 'all '+str(c['source_files'])+' exact ordered file entries',
        'full_payload_description')
    p.replace('         "Preparation does not contain the exact separate4/16 proof identity")',
        '         "Preparation does not contain the exact separate4/16 proof identity")\n'
        '    need(same_json(preparation.get("reachable_cutoff_gate"), reachable["identity"]),\n'
        '         "Preparation does not contain the exact separate4/10 proof identity")',
        'new_preparation_identity_check')
    p.replace('    parser.add_argument("--anchored-proof-readback", required=True, type=Path)',
        '    parser.add_argument("--anchored-proof-readback", required=True, type=Path)\n'
        '    parser.add_argument("--reachable-proof-readback", required=True, type=Path)', 'new_cli_argument')
    p.replace('    manifest_raw, manifest, prepare_sha, proof, anchored, binding = check_packet(args.package, proof_raw, anchored_raw)',
        '    reachable_raw = bounded_file(args.reachable_proof_readback)\n'
        '    manifest_raw, manifest, prepare_sha, proof, anchored, reachable, binding = check_packet(args.package, proof_raw, anchored_raw, reachable_raw)',
        'new_actual_readback_input')
    p.replace('                                     proof, anchored, binding, args.source_commit)',
        '                                     proof, anchored, reachable, binding, args.source_commit)', 'new_receipt_call')
    p.all('"source_files": 107', '"source_files": '+str(c['source_files']), 'output_payload_count')
    p.replace('        "anchored_successor_gate": anchored["identity"],',
        '        "anchored_successor_gate": anchored["identity"],\n'
        '        "reachable_proof_readback_sha256": digest(reachable_raw),\n'
        '        "reachable_cutoff_gate": reachable["identity"],', 'retained_actual_proof_identity')
    p.replace('    write_new(args.output / "anchored_proof_readback.json", anchored_raw)',
        '    write_new(args.output / "anchored_proof_readback.json", anchored_raw)\n'
        '    write_new(args.output / "reachable_proof_readback.json", reachable_raw)', 'retained_actual_readback')
    return p


def workflow_source(name):
    p = Editing(name)
    p.all('direct37', 'direct36', 'current_owned_workflow_paths')
    p.replace('branches: [research/41ada-actual196-direct36]',
        'branches: [research/41ada-actual196-direct36-reachable]', 'reserved_preparation_branch')
    p.replace('            reproduction/actual196_direct36_41ada\n',
        '            reproduction/actual196_direct37_41ada\n'
        '            reproduction/actual196_direct36_41ada\n', 'retain_actual_parent_checkout')
    if name.endswith('-prepare.yml'):
        p.replace('Validate inherited9/62 closure and separate4/16 ordering with exact inputs',
            'Validate inherited9/62 and4/16 plus reachable4/10 with exact inputs', 'new_proof_scope_label')
    else:
        p.replace('Launch one reviewed37-state query with accepted anchored ordering',
            'Launch one reviewed36-state query with accepted reachable-cutoff ordering', 'new_query_label')
    return p


def context(args):
    pin_raw, readback_raw, guard_raw = args.pin.read_bytes(), args.proof_readback.read_bytes(), args.guard.read_bytes()
    for raw, expected, name in [(pin_raw,args.pin_sha256,'pin'),
                               (readback_raw,args.readback_sha256,'readback'),
                               (guard_raw,args.guard_sha256,'guard')]:
        need(len(expected)==64 and sha(raw)==expected, 'Exact actual4/10 '+name+' identity differs')
    pin, readback = json.loads(pin_raw), json.loads(readback_raw)
    need(pin['schema']=='p196-reachable-cutoff-proof-pin-v1' and
         pin['status']=='FULL_KERNEL_PASS' and pin['project']=='AnchoredReachableOrder' and
         type(pin['module_count']) is int and pin['module_count']==4 and
         type(pin['endpoint_count']) is int and pin['endpoint_count']==10, 'Actual accepted4/10 pin required')
    need(readback['pin_sha256']==sha(pin_raw) and readback['guard_sha256']==sha(guard_raw) and
         type(readback['status']) is str and readback['status'].startswith('PASS'), 'Actual bound proof readback required')
    identity=readback['identity']
    need(identity['project']=='AnchoredReachableOrder' and type(identity['modules']) is int and
         identity['modules']==4 and type(identity['endpoints']) is int and identity['endpoints']==10 and
         identity['lean_replayed_here'] is False and type(identity['constructor_queries']) is int and
         identity['constructor_queries']==0 and identity['whole_repository_verification'] is False,
         'Separate actual4/10 identity required')
    need(readback['status']=='PASS_ACTUAL_REACHABLE_CUTOFF_COPY_READBACK' and
         readback['schema']=='p196-reachable-cutoff-native-actual-readback-v1' and
         readback['original_inputs_unchanged'] is True and
         all(type(readback[k]) is int and readback[k]==0 for k in
             ('checker_calls','compile_calls','proof_replays','solver_calls','old_controls')),
         'Original metadata-only proof transport receipt required')
    need(type(readback['source_files']) is dict and len(readback['source_files'])==57 and
         type(readback['copied_files']) is dict and len(readback['copied_files'])==59,
         'Exact57-source/59-run-copy inventory required')
    rows=[{'path':k,**v} for k,v in readback['source_files'].items()]; copied={}
    for row in rows:
        need(type(row) is dict and set(row)=={'path','bytes','sha256'} and
             type(row['path']) is str and row['path'].startswith('dfa196_search/') and
             '..' not in Path(row['path']).parts and row['path'] not in copied and
             type(row['bytes']) is int and row['bytes']>0, 'Exact unique constructor evidence rows required')
        copied[row['path']]=row
    pins=collect_pins(pin)
    need(pins and set(pins)==set(copied) and all(canonical(v)==canonical(copied[k]) for k,v in pins.items()),
         'Actual readback must cover every new proof-pin payload')
    need(all(canonical(readback['copied_files'][k])==canonical(v) for k,v in readback['source_files'].items()) and
         set(readback['copied_files'])-set(readback['source_files'])==
             {'reachable_cutoff_gate_identity.json','reachable_cutoff_gate_pin.json'} and
         readback['copied_files']['reachable_cutoff_gate_pin.json']=={'bytes':len(pin_raw),'sha256':sha(pin_raw)},
         'Copied source payload and original proof pin differ')
    old_manifest_raw=args.parent_manifest.read_bytes()
    need(sha(old_manifest_raw)==PARENT_MANIFEST, 'Exact original37 manifest required')
    old_manifest=json.loads(old_manifest_raw)
    old_binding=json.loads((HERE/'original37/dfa196_search/direct37_binding.json').read_bytes())
    old_anchor=collect_pins(old_binding['anchored_successor_gate'])
    combined=dict(old_anchor)
    for k,v in pins.items():
        need(k not in combined or canonical(combined[k])==canonical(v), 'Inherited proof payload conflict')
        combined[k]=v
    source_paths={r['path'] for r in old_manifest['files']}
    need(len(source_paths)==107, 'Exact107 inherited source payloads required')
    source_paths-={'dfa196_search/'+n for n in ('direct37_binding.json','prefix_exclusion_direct37.py',
                                             'direct37_records.py','run_actual196_direct37.py')}
    source_paths|={'dfa196_search/'+n for n in ('direct36_binding.json','prefix_exclusion_direct36.py',
                    'direct36_records.py','run_actual196_direct36.py','reachable_cutoff_gate.py','reachable_cutoff_adapter.py')}
    source_paths|=set(copied)
    return dict(guard_sha=sha(guard_raw),pin_sha=sha(pin_raw),pin_canonical_sha=sha(canonical(pin)),
                readback_sha=sha(readback_raw),readback_status=readback['status'],identity_sha=sha(canonical(identity)),
                files_key='source_files',proof_rows=len(rows),proof_union_count=len(combined),source_files=len(source_paths),
                source_paths=sorted(source_paths),actual_identity=identity)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pin',required=True,type=Path)
    parser.add_argument('--pin-sha256',required=True)
    parser.add_argument('--guard',required=True,type=Path)
    parser.add_argument('--guard-sha256',required=True)
    parser.add_argument('--proof-readback',required=True,type=Path)
    parser.add_argument('--readback-sha256',required=True)
    parser.add_argument('--parent-manifest',required=True,type=Path)
    args=parser.parse_args()
    need(not OUT.exists(), 'Preserve the prior operations derivation; output already exists')
    c=context(args)
    edits=[prepare_source(c),launch_source(c),intake_source(c),
           workflow_source('research-41ada-direct36-prepare.yml'),
           workflow_source('research-41ada-direct36-construct.yml')]
    rows=[p.result() for p in edits]
    # Everything above is source text, immutable file identity, and syntax checking only.
    OUT.mkdir(parents=True,exist_ok=False)
    for p in edits:
        (OUT/p.name).write_text(p.text)
        (OUT/(p.name+'.diff')).write_text(''.join(difflib.unified_diff(
            p.original.decode().splitlines(True),p.text.splitlines(True),
            fromfile='original37/'+p.name.replace('direct36','direct37'),tofile='direct36/'+p.name)))
    metadata={'schema':'p196-direct36-operational-source-derivation-v1',
        'status':'SOURCE_ONLY_NOT_EXECUTED','generator_sha256':sha(Path(__file__).read_bytes()),
        'parent_manifest_sha256':PARENT_MANIFEST,'parent_preparation_sha256':PARENT_PREPARATION,
        'parent_source_review_sha256':PARENT_REVIEW,'predecessor_original_readback_sha256':PREDECESSOR,
        'reachable_proof_context':c,'files':rows,'resources':{'memory_mb':6144,'total_wall_seconds':1800,
        'solver_seconds':1500,'reserve_mb':512},'source_manifest_groups':33,
        'artifact_intake_api':{'check_packet_results':7,'new_argument':'--reachable-proof-readback'},
        'preparation_executions':0,'launch_executions':0,'artifact_intake_executions':0,
        'guard_executions':0,'solver_queries':0,'Lean_calls':0,'old_control_replays':0,'ref_mutations':0}
    (OUT/'source_derivation.json').write_bytes(encode(metadata))
    write_requirements(c,rows)
    print(json.dumps({'status':metadata['status'],'output':str(OUT),
        'files':[{k:r[k]for k in ('path','bytes','sha256')}for r in rows],
        'source_files':c['source_files'],'proof_payload_union':c['proof_union_count'],'wrapper_executions':0}))


def write_requirements(c,rows):
    requirements={'schema':'p196-reachable-cutoff-direct36-v1','status':'SOURCE_READY_FOR_RUNTIME_PREPARATION',
        'states':36,'parent_states':37,'closure_clauses':15247441,'global_safety_clauses':97633,
        'anchored_successor_order':True,'anchored_order_lean_status':'FULL_PASS_4_SOURCE_16_ENDPOINTS',
        'anchored_clauses':23956,'anchored_new_variables':6096,'reachable_cutoff_order':True,
        'reachable_cutoff_lean_status':'FULL_PASS_4_SOURCE_10_ENDPOINTS','reachable_clauses':12951,
        'reachable_new_variables':16,'reachable_literals':2460166,'reachable_maximum_clause_length':685,
        'prepare_source_sha256':rows[0]['sha256'],'expected_source_paths':c['source_paths'],
        'required_source_files':c['source_files'],'source_manifest_groups':33,
        'branch':'research/41ada-actual196-direct36-reachable',
        'note':'Merge these fields into the complete original manifest. This requirements file is not an executable package manifest or a preparation acceptance.'}
    (OUT/'manifest_requirements.json').write_bytes(encode(requirements))
    (OUT/'README.md').write_text('# Distinct36 operational sources\n\n'
        'These files preserve the completed37 operational bodies through exact reversible text edits. '
        'They add one separately accepted4/10 reachable-cutoff identity while retaining the existing9/62 and4/16 bindings. '
        'The source preparation, launch, artifact intake, proof guards, solver, Lean, and old controls have not been executed here.\n\n'
        'Preparation remains a zero-query source/runtime check. Launch requires the actual original36 preparation artifact, '
        'the reviewed dispatch child and workflow, exact source ancestry, and attempt1. The resource envelope remains6144MiB,1800 total seconds,1500 solver seconds,512MiB reserve. '
        'No dispatch file or fabricated run/artifact identity is produced. Root owns packet assembly and the sole future activation.\n')


if __name__=='__main__':
    main()
