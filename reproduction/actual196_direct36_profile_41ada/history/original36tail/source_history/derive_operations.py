#!/usr/bin/env python3
"""Derive inert same-N36 tail operations from the completed original36 packet.

Read exact source and completed proof-data receipts only. No constructor,
adapter, proof guard, solver or previous control is imported or executed.
"""
from pathlib import Path
import argparse
import ast
import difflib
import hashlib
import json

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
BASE = WORK / 'first36_reachable_constructor/operations'
PARENT = WORK / 'first36_reachable_constructor/packet'
OUT = HERE / 'operations'
BRANCH = 'research/41ada-actual196-direct36-tail'
ORDER = 'anchor20-symbol19-slot11-inactive-tail-reset-start0'
PARENT_MANIFEST = '0d253896ddfdc4992c07b608e0967794cf70fac4904b1dc758dc3d73b439088c'
PARENT_PREPARATION = 'c99dc88e8f36c31268e988c92a62f2c9c6f83e257570260618350b3e0c720a08'
PARENT_REVIEW = 'd6132c9bec7d28e8cfb507f9f050b6029aa4c7c056c009d3aa9082790146f0c5'
PREDECESSOR = '76f0c8ce22bc674bd188ceac920e2dd8420f98a677d49ba80cb72a84de0d085f'
ADAPTER = 'd07ccce00a604868d498fed1dcb8329560d6a81189b1b4405cb7943a64ba6db9'
CONTROLS = 'ca5738384612861ff0c0068ff9a28c3597adaa8513c4aa1717d764629f150739'
SPECS = {
    'prepare.py': 'a7d9831b2bbc39cadf4b9a5cf084f237b59b4a8cd0a627211acf9a0f935f934c',
    'launch.py': 'fa9b43cb1ce6bf640bae79b9a1ef9e275d54bf706be72c5042329c6b8ec7faec',
    'intake_preparation.py': '958a778b0a46ad208f9d839ed000498c6b398e2fd74fbd53843ff5894398123a',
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

def bound(path, digest):
    raw = path.read_bytes()
    need(sha(raw) == digest, 'Pinned source differs: ' + str(path))
    return raw

def retain(path, raw):
    need(not path.is_symlink(), 'Symlink destination')
    need(not path.exists() or path.read_bytes() == raw, 'Different frozen output: ' + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists():
        path.write_bytes(raw)

def collect_pins(value):
    result = {}
    def visit(node):
        if type(node) is dict:
            if {'path', 'bytes', 'sha256'} <= set(node):
                row = {k: node[k] for k in ('path', 'bytes', 'sha256')}
                need(row['path'] not in result or canonical(result[row['path']]) == canonical(row),
                     'Conflicting proof payload')
                result[row['path']] = row
            else:
                for child in node.values():
                    visit(child)
        elif type(node) is list:
            for child in node:
                visit(child)
    visit(value)
    return result

class Editing:
    def __init__(self, name, original_name=None, original_sha=None):
        self.name = name
        self.original_name = original_name or name
        self.original = (BASE / self.original_name).read_bytes()
        expected = original_sha or SPECS[self.original_name]
        need(sha(self.original) == expected, 'Original36 wrapper changed: ' + self.original_name)
        self.text = self.original.decode()
        self.edits = []

    def replace(self, before, after, label, count=1):
        n = self.text.count(before)
        need(n == count and n > 0, 'Edit count differs: ' + self.name + '/' + label)
        cursor = 0
        for _ in range(n):
            i = self.text.index(before, cursor)
            self.edits.append(dict(label=label, offset=i, before=before, after=after))
            self.text = self.text[:i] + after + self.text[i + len(before):]
            cursor = i + len(after)

    def all(self, before, after, label):
        self.replace(before, after, label, self.text.count(before))

    def result(self):
        recovered = self.text
        for row in reversed(self.edits):
            i = row['offset']
            need(recovered[i:i+len(row['after'])] == row['after'], 'Inverse offset differs')
            recovered = recovered[:i] + row['before'] + recovered[i+len(row['after']):]
        need(recovered.encode() == self.original, 'Original36 inverse differs')
        if self.name.endswith('.py'):
            ast.parse(self.text, filename=self.name)
        return {'path': self.name, 'bytes': len(self.text.encode()),
                'sha256': sha(self.text.encode()), 'original_name': self.original_name,
                'original_sha256': sha(self.original), 'inverse_recovery': 'EXACT_ORIGINAL_BYTES',
                'edits': self.edits}

def owned_python(p):
    p.all('direct36', 'direct36_tail', 'owned_file_paths')
    p.all('DIRECT36', 'DIRECT36_TAIL', 'owned_status_names')
    if p.name != 'launch.py':
        p.all('p196-direct36_tail-', 'p196-direct36-tail-', 'schema_and_artifact_spelling')

def prepare_source(c):
    p = Editing('prepare.py')
    owned_python(p)
    p.replace('Prepare distinct36 with inherited9/62 and4/16 plus accepted reachable4/10.',
              'Prepare same-size36 tail reset with inherited9/62,4/16,4/10 and separate2/19.', 'doc_scope')
    for old, new, name in [
        ('f8b73d9b75894de5412b802593e8aa1ba4acf67d09c51ebd880f2f4bd3ff554b', PARENT_MANIFEST, 'parent_manifest'),
        ('93e5985d7ab3317e3ecd9a9711f83c58ba4c2a39d580bd90882bc9cb44ad25e2', PARENT_PREPARATION, 'parent_preparation'),
        ('72e3bec00e1475234f0f3952cbe6ed6382935d90f07c2461d093591dd170e742', PARENT_REVIEW, 'parent_review'),
        ('edbe0442996443146c20429421edf769b6c2d4a0d3a25fe9d45f3303aadaf7e1', PREDECESSOR, 'completed_original36'),
    ]:
        p.replace(old, new, name)
    p.replace('def sha(raw):',
        'INACTIVE_ORDER='+repr(ORDER)+'\nINACTIVE_GUARD='+repr(c['guard_sha'])+
        '\nINACTIVE_ADAPTER='+repr(ADAPTER)+'\nINACTIVE_IDENTITY_SHA='+repr(c['identity_sha'])+
        '\nINACTIVE_CONTROLS='+repr(CONTROLS)+'\n\ndef sha(raw):', 'separate_actual2_19_constants')
    p.replace('manifest["states"]==36 and manifest["parent_states"]==37',
              'manifest["states"]==36 and manifest["parent_states"]==36', 'same_size_structural_predecessor')
    p.replace('manifest["reachable_literals"]==2460166 and manifest["reachable_maximum_clause_length"]==685,',
        'manifest["reachable_literals"]==2460166 and manifest["reachable_maximum_clause_length"]==685 and\n'
        '         manifest["inactive_tail_order"] is True and\n'
        '         manifest["inactive_tail_lean_status"]=="FULL_PASS_2_SOURCE_19_ENDPOINTS" and\n'
        '         manifest["inactive_tail_clauses"]==480 and manifest["inactive_tail_new_variables"]==0 and\n'
        '         manifest["inactive_tail_literals"]==960 and manifest["inactive_tail_maximum_clause_length"]==2 and\n'
        '         manifest["cutoff_fixed_in_advance"] is False,', 'new_tail_scope')
    p.all('actual196_direct37_41ada', 'actual196_direct36_41ada', 'actual_parent_package')
    p.all('PASS_DIRECT37_ANCHORED_SUCCESSOR_RUNTIME_PREPARATION',
          'PASS_DIRECT36_REACHABLE_CUTOFF_RUNTIME_PREPARATION', 'actual_parent_preparation_status')
    p.all('PASS_DIRECT37_CONSTRUCTION_SOURCE_REVIEW', 'PASS_DIRECT36_CONSTRUCTION_SOURCE_REVIEW', 'actual_parent_review_status')
    p.all('Accepted37 preparation', 'Accepted36 preparation', 'parent_description')
    for old, new, label in [
        ('51686311290', '51697895953', 'actual_predecessor_run'),
        ('8d91d3b8cb0c5ff5a715035e8bdcfba575d3b26a', 'bb2fb5349218c4476f2b090e7eac25bdb41f401b', 'actual_predecessor_source'),
        ('ab6403e07efe57268351965b7996150d5a513550c45e1d556d352a3ce338e6c0', '4818d8d439afdc67220e76a725f47fc1ce8e68c4970ffe24c0c01acc492acca2', 'actual_predecessor_query'),
        ('Completed37 original-query', 'Completed36 original-query', 'predecessor_description'),
    ]:
        p.all(old, new, label)
    p.replace('len(manifest["files"])==165', 'len(manifest["files"])=='+str(c['source_files']), 'exact_source_payload_count')
    p.replace('"reachable_cutoff_gate.py","reachable_cutoff_adapter.py")}',
        '"reachable_cutoff_gate.py","reachable_cutoff_adapter.py",\n'
        '         "inactive_tail_gate.py","inactive_tail_adapter.py")}', 'new_required_sources')
    p.replace('derivation["states"]==36 and derivation["predecessor_states"]==37',
              'derivation["states"]==36 and derivation["predecessor_states"]==36', 'same_size_derivation_scope')
    for a, b in [('prefix_exclusion_direct37.py','prefix_exclusion_direct36.py'),
                 ('direct37_records.py','direct36_records.py'),
                 ('run_actual196_direct37.py','run_actual196_direct36.py'),
                 ('direct37_binding.json','direct36_binding.json')]:
        p.all(a, b, 'inverse_parent_'+a)
    p.replace('    expected.update(states=36,reachable_cutoff_order=REACHABLE_ORDER,\n'
              '                    reachable_cutoff_gate=binding["reachable_cutoff_gate"],\n'
              '                    predecessor_construction=binding["predecessor_construction"])',
              '    expected.update(inactive_tail_order=INACTIVE_ORDER,\n'
              '                    inactive_tail_gate=binding["inactive_tail_gate"],\n'
              '                    predecessor_construction=binding["predecessor_construction"])',
              'only_new_binding_fields')
    p.replace('binding["reachable_cutoff_gate"]["endpoint_count"]==10,',
        'binding["reachable_cutoff_gate"]["endpoint_count"]==10 and\n'
        '         binding["inactive_tail_gate"]["schema"]=="p196-inactive-tail-proof-pin-v1" and\n'
        '         binding["inactive_tail_gate"]["status"]=="FULL_KERNEL_PASS" and\n'
        '         type(binding["inactive_tail_gate"]["module_count"]) is int and\n'
        '         binding["inactive_tail_gate"]["module_count"]==2 and\n'
        '         type(binding["inactive_tail_gate"]["endpoint_count"]) is int and\n'
        '         binding["inactive_tail_gate"]["endpoint_count"]==19,', 'separate_actual2_19_scope')
    p.replace('predecessor["new_refinements"]==0 and',
        'predecessor["new_refinements"]==0 and\n'
        '         predecessor["structural_predecessor_only"] is True and\n'
        '         predecessor["result_commit"]=="a91570104cb3329ddc9214723996f745bd10fc13" and',
        'structural_predecessor_does_not_replace_sample_probe_lineage')
    p.replace('    changed=derivation["files"]',
        '    collect(binding["inactive_tail_gate"])\n'
        '    need(len(pins)=='+str(c['proof_union_count'])+',"Incomplete combined inherited and inactive-tail proof payload")\n'
        '    for name,row in pins.items():\n'
        '        need(name in new and len(new[name])==row["bytes"] and sha(new[name])==row["sha256"],\n'
        '             "Bound combined proof payload differs: "+name)\n'
        '    changed=derivation["files"]', 'complete_new_proof_payload')
    p.all('Declared36 source differs', 'Declared36-tail source differs', 'delta_description')
    p.replace('    return manifest,manifest_raw,old,new',
        '    need(sha(new["dfa196_search/inactive_tail_gate.py"])==INACTIVE_GUARD and\n'
        '         sha(new["dfa196_search/inactive_tail_adapter.py"])==INACTIVE_ADAPTER,\n'
        '         "Reviewed inactive-tail guard/adapter changed")\n'
        '    controls=json.loads(bound(package/"inactive_tail_controls/result.json",INACTIVE_CONTROLS))\n'
        '    need(controls["status"]=="PASS_NEW_ADAPTER_FUNCTIONAL_CONTROLS" and\n'
        '         controls["adapter_sha256"]==INACTIVE_ADAPTER and\n'
        '         controls["solver_calls"]==controls["native_queries"]==controls["Lean_calls"]==0 and\n'
        '         controls["old_controls_repeated"]==0, "Original sole inactive-tail control receipt differs")\n'
        '    return manifest,manifest_raw,old,new', 'exact_tail_sources_and_retained_controls')
    p.replace('    reachable=groups["reachable_cutoff_lean_gate"]',
        '    reachable=groups["reachable_cutoff_lean_gate"]\n'
        '    inactive=groups["inactive_tail_lean_gate"]', 'runtime_new_proof_identity')
    p.replace('need(len(groups)==33', 'need(len(groups)==36', 'source_group_count')
    p.replace('allow_nan=False).encode())==REACHABLE_IDENTITY_SHA,',
        'allow_nan=False).encode())==REACHABLE_IDENTITY_SHA and\n'
        '         same_json(reachable,old_gate["reachable_cutoff_gate"]) and\n'
        '         type(inactive["modules"]) is int and inactive["modules"]==2 and\n'
        '         type(inactive["endpoints"]) is int and inactive["endpoints"]==19 and\n'
        '         sha(json.dumps(inactive,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==INACTIVE_IDENTITY_SHA,',
        'retain_old_identity_and_exact_new_identity')
    p.all('PASS_DIRECT36_TAIL_REACHABLE_CUTOFF_RUNTIME_PREPARATION',
          'PASS_DIRECT36_TAIL_RUNTIME_PREPARATION', 'current_preparation_status')
    p.replace('"source_sha256":manifest["files"],"states":36,"parent_states":37,',
              '"source_sha256":manifest["files"],"states":36,"parent_states":36,', 'receipt_parent_state')
    p.replace('      "reused_preparation_receipt_sha256":PARENT_PREPARATION,',
        '      "inactive_tail_gate":inactive,"inactive_tail_order":INACTIVE_ORDER,\n'
        '      "inactive_tail_lean_status":"FULL_PASS_2_SOURCE_19_ENDPOINTS",\n'
        '      "inactive_tail_clauses":480,"inactive_tail_new_variables":0,\n'
        '      "inactive_tail_literals":960,"inactive_tail_maximum_clause_length":2,\n'
        '      "cutoff_fixed_in_advance":False,\n'
        '      "reused_preparation_receipt_sha256":PARENT_PREPARATION,', 'receipt_new_scope')
    return p

def launch_source(c):
    p = Editing('launch.py')
    owned_python(p)
    p.all('research-41ada-direct36_tail-', 'research-41ada-direct36-tail-', 'workflow_spelling')
    p.replace('research/41ada-actual196-direct36_tail-reachable', BRANCH, 'owned_branch')
    p.replace('p196-reviewed-reachable-cutoff-direct36_tail-dispatch-v1',
              'p196-reviewed-inactive-tail-direct36-dispatch-v1', 'dispatch_schema')
    p.replace('PASS_DIRECT36_TAIL_REACHABLE_CUTOFF_RUNTIME_PREPARATION',
              'PASS_DIRECT36_TAIL_RUNTIME_PREPARATION', 'preparation_status')
    p.replace('LAUNCHING_ONE_REVIEWED36_REACHABLE_CUTOFF_QUERY',
              'LAUNCHING_ONE_REVIEWED36_INACTIVE_TAIL_QUERY', 'launch_status')
    p.replace('Not the reviewed first36 query', 'Not the reviewed distinct36-tail query', 'distinct_query_description')
    p.replace('gate["parent_states"] == 37', 'gate["parent_states"] == 36', 'same_size_parent')
    p.replace('gate["source_groups"] == 33', 'gate["source_groups"] == 36', 'source_group_count')
    p.replace('def sha(raw):', 'INACTIVE_IDENTITY_SHA = '+repr(c['identity_sha'])+
              '\n\ndef sha(raw):', 'actual_tail_identity')
    p.replace('manifest["reachable_literals"] == 2460166 and manifest["reachable_maximum_clause_length"] == 685,',
        'manifest["reachable_literals"] == 2460166 and manifest["reachable_maximum_clause_length"] == 685 and\n'
        '         manifest["inactive_tail_order"] is True and\n'
        '         manifest["inactive_tail_lean_status"] == "FULL_PASS_2_SOURCE_19_ENDPOINTS" and\n'
        '         manifest["inactive_tail_clauses"] == 480 and manifest["inactive_tail_new_variables"] == 0 and\n'
        '         manifest["inactive_tail_literals"] == 960 and manifest["inactive_tail_maximum_clause_length"] == 2 and\n'
        '         manifest["cutoff_fixed_in_advance"] is False,', 'manifest_new_scope')
    p.replace('gate["reachable_literals"] == 2460166 and gate["reachable_maximum_clause_length"] == 685,',
        'gate["reachable_literals"] == 2460166 and gate["reachable_maximum_clause_length"] == 685 and\n'
        '         gate["inactive_tail_gate"]["modules"] == 2 and gate["inactive_tail_gate"]["endpoints"] == 19 and\n'
        '         sha(json.dumps(gate["inactive_tail_gate"], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == INACTIVE_IDENTITY_SHA and\n'
        '         gate["inactive_tail_order"] == '+repr(ORDER)+' and\n'
        '         gate["inactive_tail_lean_status"] == "FULL_PASS_2_SOURCE_19_ENDPOINTS" and\n'
        '         gate["inactive_tail_clauses"] == 480 and gate["inactive_tail_new_variables"] == 0 and\n'
        '         gate["inactive_tail_literals"] == 960 and gate["inactive_tail_maximum_clause_length"] == 2 and\n'
        '         gate["cutoff_fixed_in_advance"] is False,', 'actual_preparation_new_scope')
    p.replace('         materialization["reachable_cutoff_order"] == gate["reachable_cutoff_order"] and',
        '         materialization["reachable_cutoff_order"] == gate["reachable_cutoff_order"] and\n'
        '         same_json(materialization["inactive_tail_gate"], gate["inactive_tail_gate"]) and\n'
        '         materialization["inactive_tail_order"] == gate["inactive_tail_order"] and', 'materialization_new_identity')
    p.replace('        "reachable_cutoff_order": materialization["reachable_cutoff_order"],',
        '        "reachable_cutoff_order": materialization["reachable_cutoff_order"],\n'
        '        "inactive_tail_gate": materialization["inactive_tail_gate"],\n'
        '        "inactive_tail_order": materialization["inactive_tail_order"],', 'dispatch_new_identity')
    return p

def intake_source(c):
    p = Editing('intake_preparation.py')
    owned_python(p)
    p.all('First36', 'First36-tail', 'new_artifact_description')
    p.all('research-41ada-direct36_tail-', 'research-41ada-direct36-tail-', 'workflow_spelling')
    p.replace('research/41ada-actual196-direct36_tail-reachable', BRANCH, 'owned_branch')
    p.replace('p196-reachable-cutoff-direct36_tail-v1', 'p196-inactive-tail-direct36-v1', 'manifest_schema')
    p.replace('p196-original-first36-preparation-artifact-readback-v1',
              'p196-original-direct36-tail-preparation-artifact-readback-v1', 'readback_schema')
    p.all('PASS_DIRECT36_TAIL_REACHABLE_CUTOFF_RUNTIME_PREPARATION',
          'PASS_DIRECT36_TAIL_RUNTIME_PREPARATION', 'preparation_status')
    p.replace('93e5985d7ab3317e3ecd9a9711f83c58ba4c2a39d580bd90882bc9cb44ad25e2',
              PARENT_PREPARATION, 'actual_parent_preparation')
    p.replace('def need(ok, message):',
        'INACTIVE_READBACK = '+repr(c['readback_sha'])+'\n'
        'INACTIVE_PIN = '+repr(c['pin_sha'])+'\n'
        'INACTIVE_PIN_CANONICAL_SHA = '+repr(c['pin_canonical_sha'])+'\n'
        'INACTIVE_GUARD = '+repr(c['guard_sha'])+'\n'
        'INACTIVE_ORDER = '+repr(ORDER)+'\n'
        'INACTIVE_IDENTITY_SHA = '+repr(c['identity_sha'])+'\n\n\n'
        'def need(ok, message):', 'actual_new_proof_constants')
    p.replace('def check_packet(package, proof_raw, anchored_raw, reachable_raw):',
              'def check_packet(package, proof_raw, anchored_raw, reachable_raw, inactive_raw):', 'new_proof_input')
    p.all('"states": 36, "parent_states": 37', '"states": 36, "parent_states": 36', 'same_size_parent')
    tail_fields=(
        '        "inactive_tail_order": True,\n'
        '        "inactive_tail_lean_status": "FULL_PASS_2_SOURCE_19_ENDPOINTS",\n'
        '        "inactive_tail_clauses": 480, "inactive_tail_new_variables": 0,\n'
        '        "inactive_tail_literals": 960, "inactive_tail_maximum_clause_length": 2,\n'
        '        "cutoff_fixed_in_advance": False,\n')
    p.replace('    }, "Frozen First36-tail package")', tail_fields+'    }, "Frozen First36-tail package")', 'manifest_tail_scope')
    p.replace('len(rows) == 165', 'len(rows) == '+str(c['source_files']), 'payload_count')
    p.replace('Exactly 165 frozen', 'Exactly '+str(c['source_files'])+' frozen', 'payload_description')
    p.replace('    need(digest(proof_raw) == PROOF_READBACK,',
        '    need(bindings["dfa196_search/inactive_tail_gate.py"]["sha256"] == INACTIVE_GUARD,\n'
        '         "Reviewed inactive-tail proof guard differs")\n'
        '    need(digest(package_file(package, "inactive_tail_pin.json")) == INACTIVE_PIN,\n'
        '         "Original inactive-tail pin bytes differ")\n'
        '    need(digest(proof_raw) == PROOF_READBACK,', 'new_guard_and_raw_pin_bindings')
    before='    binding = strict_json(package_file(package, "source/dfa196_search/direct36_tail_binding.json"))'
    after=(
        '    need(digest(inactive_raw) == INACTIVE_READBACK, "Actual2/19 readback differs")\n'
        '    inactive = strict_json(inactive_raw)\n'
        '    compare_fields(inactive, {"status": '+repr(c['readback_status'])+',\n'
        '        "pin_sha256": INACTIVE_PIN, "guard_sha256": INACTIVE_GUARD,\n'
        '        "module_count": 2, "endpoint_count": 19, "source_file_count": '+str(c['proof_source_count'])+',\n'
        '        "copied_file_count": '+str(c['proof_copied_count'])+', "original_inputs_unchanged": True,\n'
        '        "checker_calls": 0, "compile_calls": 0, "proof_replays": 0,\n'
        '        "solver_calls": 0, "old_controls": 0}, "Actual separate2/19 evidence")\n'
        '    need(digest(json.dumps(inactive["identity"], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == INACTIVE_IDENTITY_SHA,\n'
        '         "Actual inactive-tail identity differs")\n'
        '    inactive_files = inactive.get("source_files")\n'
        '    need(isinstance(inactive_files, dict) and len(inactive_files) == '+str(c['proof_source_count'])+',\n'
        '         "Incomplete2/19 original proof payload")\n'
        '    for name, entry in inactive_files.items():\n'
        '        need(same_json(bindings.get(name), {"path": name, **entry}), "Inactive-tail proof file differs")\n'+before)
    p.replace(before, after, 'bind_actual_readback_and_original_source_files')
    p.replace('    return manifest_raw, manifest, prepare_sha, proof, anchored, reachable, binding',
        '    need(binding.get("inactive_tail_order") == INACTIVE_ORDER and\n'
        '         digest(json.dumps(binding.get("inactive_tail_gate"), sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == INACTIVE_PIN_CANONICAL_SHA,\n'
        '         "Actual inactive-tail binding differs")\n'
        '    return manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, binding', 'new_binding_and_return_value')
    p.replace('def check_receipts(payloads, manifest_raw, manifest, prepare_sha, proof, anchored, reachable, binding, source):',
        'def check_receipts(payloads, manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, binding, source):', 'new_receipt_argument')
    p.replace('"source_groups": 33,', '"source_groups": 36,', 'complete_source_groups')
    p.replace('    }, "Original First36-tail preparation receipt")',
        tail_fields.replace('"inactive_tail_order": True', '"inactive_tail_order": INACTIVE_ORDER')+
        '    }, "Original First36-tail preparation receipt")', 'receipt_tail_scope')
    p.replace('all 165 exact ordered file entries', 'all '+str(c['source_files'])+' exact ordered file entries', 'ordered_payload_description')
    p.replace('    base = strict_json(payloads["materialization_receipt.json"][1])',
        '    need(same_json(preparation.get("inactive_tail_gate"), inactive["identity"]),\n'
        '         "Preparation does not contain the exact separate2/19 proof identity")\n'
        '    base = strict_json(payloads["materialization_receipt.json"][1])', 'receipt_exact_new_identity')
    p.replace('    parser.add_argument("--reachable-proof-readback", required=True, type=Path)',
        '    parser.add_argument("--reachable-proof-readback", required=True, type=Path)\n'
        '    parser.add_argument("--inactive-proof-readback", required=True, type=Path)', 'new_cli_input')
    p.replace('    manifest_raw, manifest, prepare_sha, proof, anchored, reachable, binding = check_packet(args.package, proof_raw, anchored_raw, reachable_raw)',
        '    inactive_raw = bounded_file(args.inactive_proof_readback)\n'
        '    manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, binding = check_packet(args.package, proof_raw, anchored_raw, reachable_raw, inactive_raw)', 'read_actual_new_evidence')
    p.replace('                                     proof, anchored, reachable, binding, args.source_commit)',
              '                                     proof, anchored, reachable, inactive, binding, args.source_commit)', 'pass_actual_new_identity')
    p.all('"source_files": 165', '"source_files": '+str(c['source_files']), 'readback_source_count')
    p.replace('        "reachable_cutoff_gate": reachable["identity"],',
        '        "reachable_cutoff_gate": reachable["identity"],\n'
        '        "inactive_proof_readback_sha256": digest(inactive_raw),\n'
        '        "inactive_tail_gate": inactive["identity"],', 'readback_new_identity')
    p.replace('    write_new(args.output / "reachable_proof_readback.json", reachable_raw)',
        '    write_new(args.output / "reachable_proof_readback.json", reachable_raw)\n'
        '    write_new(args.output / "inactive_proof_readback.json", inactive_raw)', 'retain_new_evidence_raw_bytes')
    return p

def workflow_source(kind):
    old_name = 'research-41ada-direct36-'+kind+'.yml'
    new_name = 'research-41ada-direct36-tail-'+kind+'.yml'
    hashes = {
        'prepare': '5d6031188242e518ef87c53a8f2a06068c25df475142e869b1d405ce2713e781',
        'construct': '39a9e057ae5d3d308cc290281b8cb63d42457398e20c30919d7c1dd485da4bd2',
    }
    p = Editing(new_name, old_name, hashes[kind])
    p.all('direct36', 'direct36_tail', 'owned_paths')
    p.all('research-41ada-direct36_tail-', 'research-41ada-direct36-tail-', 'workflow_names')
    p.all('p196-direct36_tail-', 'p196-direct36-tail-', 'artifact_names')
    p.replace('research/41ada-actual196-direct36_tail-reachable', BRANCH, 'owned_ci_branch')
    p.replace('            reproduction/actual196_direct36_tail_41ada\n',
        '            reproduction/actual196_direct36_41ada\n'
        '            reproduction/actual196_direct36_tail_41ada\n', 'retain_completed_original36_checkout')
    if kind == 'prepare':
        p.replace('Validate inherited9/62 and4/16 plus reachable4/10 with exact inputs',
            'Validate inherited9/62,4/16,4/10 and separate inactive-tail2/19 with exact inputs', 'proof_scope_description')
    else:
        p.replace('Launch one reviewed36-state query with accepted reachable-cutoff ordering',
            'Launch one distinct36-tail query with accepted reachable ordering and inactive-tail reset', 'new_query_description')
    return p

def context(args):
    pin_raw = bound(args.pin, args.pin_sha256)
    guard = bound(args.guard, args.guard_sha256)
    readback_raw = bound(args.proof_readback, args.proof_readback_sha256)
    pin = json.loads(pin_raw)
    rb = json.loads(readback_raw)
    need(pin['schema'] == 'p196-inactive-tail-proof-pin-v1' and pin['status'] == 'FULL_KERNEL_PASS'
         and type(pin['module_count']) is int and pin['module_count'] == 2
         and type(pin['endpoint_count']) is int and pin['endpoint_count'] == 19,
         'Genuine accepted separate2/19 pin required')
    need(rb['pin_sha256'] == sha(pin_raw) and rb['guard_sha256'] == sha(guard)
         and rb['module_count'] == 2 and rb['endpoint_count'] == 19
         and rb['original_inputs_unchanged'] is True
         and all(type(rb[k]) is int and rb[k] == 0 for k in
                 ['checker_calls', 'compile_calls', 'proof_replays', 'solver_calls', 'old_controls']),
         'Actual completed proof-data readback required')
    need(type(rb['identity']['modules']) is int and rb['identity']['modules'] == 2
         and type(rb['identity']['endpoints']) is int and rb['identity']['endpoints'] == 19
         and rb['identity']['status'] == 'PASS_BOUND_INACTIVE_TAIL_NORMALIZATION',
         'Actual separate2/19 identity differs')
    need(type(rb['source_files']) is dict and rb['source_file_count'] == len(rb['source_files']) == 38
         and type(rb['copied_files']) is dict and rb['copied_file_count'] == len(rb['copied_files']) == 40,
         'Complete source/copy evidence inventories required')
    old = json.loads(bound(PARENT/'manifest.json', PARENT_MANIFEST))
    delta = json.loads((HERE/'packet/source_derivation.json').read_bytes())
    binding = json.loads((HERE/'packet/source/dfa196_search/direct36_tail_binding.json').read_bytes())
    need(canonical(binding['inactive_tail_gate']) == canonical(pin)
         and delta['inactive_tail_pin_sha256'] == sha(pin_raw)
         and delta['inactive_tail_guard_sha256'] == sha(guard)
         and delta['inactive_tail_proof_readback_sha256'] == sha(readback_raw),
         'Source derivative is not bound to this actual proof packet')
    pins = collect_pins([binding['anchored_successor_gate'], binding['reachable_cutoff_gate'], pin])
    proof_pins = collect_pins(pin)
    need(len(proof_pins) == 38 and all(canonical(proof_pins[k]) == canonical({'path':k, **v})
         for k,v in rb['source_files'].items()), 'Actual source inventory disagrees with the final pin')
    replaced = {'dfa196_search/'+n for n in ['run_actual196_direct36.py','direct36_records.py',
                                           'direct36_binding.json','prefix_exclusion_direct36.py']}
    source_set = ({r['path'] for r in old['files']} - replaced) | {r['path'] for r in delta['files']} | set(proof_pins)
    need(len(source_set) == 204 and len(pins) == 155, 'Exact inherited/new proof overlay differs')
    return {'pin_sha':sha(pin_raw), 'pin_canonical_sha':sha(canonical(pin)),
            'guard_sha':sha(guard), 'identity_sha':sha(canonical(rb['identity'])),
            'readback_sha':sha(readback_raw), 'readback_status':rb['status'],
            'proof_source_count':len(proof_pins), 'proof_copied_count':len(rb['copied_files']),
            'source_files':len(source_set), 'proof_union_count':len(pins),
            'source_readback_inventory':'source_files', 'copied_inventory_retained':'copied_files',
            'source_derivation_sha256':sha((HERE/'packet/source_derivation.json').read_bytes()),
            'source_groups':36, 'parent_manifest_sha256':PARENT_MANIFEST,
            'parent_preparation_sha256':PARENT_PREPARATION, 'parent_review_sha256':PARENT_REVIEW,
            'structural_predecessor_readback_sha256':PREDECESSOR}

def main():
    parser = argparse.ArgumentParser()
    for name in ('pin', 'guard', 'proof-readback'):
        parser.add_argument('--'+name, required=True, type=Path)
        parser.add_argument('--'+name+'-sha256', required=True)
    args = parser.parse_args()
    c = context(args)
    builders = [prepare_source(c), launch_source(c), intake_source(c),
                workflow_source('prepare'), workflow_source('construct')]
    rows = []
    for p in builders:
        row = p.result()
        rows.append(row)
    # Validate all transformations before creating any output.
    for p in builders:
        retain(OUT/p.name, p.text.encode())
        retain(HERE/'original36/operations'/p.original_name, p.original)
        delta = ''.join(difflib.unified_diff(p.original.decode().splitlines(True),
                    p.text.splitlines(True), fromfile='original36/'+p.original_name,
                    tofile='direct36_tail/'+p.name)).encode()
        retain(OUT/(p.name+'.diff'), delta)
    receipt = {'schema':'p196-direct36-tail-operational-source-derivation-v1',
        'status':'SOURCE_ONLY_NOT_EXECUTED', 'generator_sha256':sha(Path(__file__).read_bytes()),
        'actual_tail_proof_context':c, 'files':rows,
        'structural_predecessor_is_not_sample_probe_lineage':True,
        'new_branch':BRANCH, 'repository_prefix':'reproduction/actual196_direct36_tail_41ada',
        'states':36, 'parent_states':36, 'native_queries':0, 'solver_calls':0,
        'Lean_calls':0, 'guard_calls':0, 'control_replays':0, 'preparation_executions':0,
        'resources_unchanged':{'memory_mib':6144,'total_seconds':1800,
                               'solve_seconds':1500,'storage_reserve_mib':512}}
    retain(OUT/'source_derivation.json', encode(receipt))
    print(json.dumps({'status':receipt['status'], 'files':len(rows),
                     'operations_sha256':sha(encode(receipt)), 'source_files':c['source_files']}))

if __name__ == '__main__':
    main()
