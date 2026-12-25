"""Prepare only the fixed ten-module source context; all new objects remain pending."""
from pathlib import Path
from datetime import datetime, timezone
import difflib, hashlib, json, re
W = Path('/workspace/scratch/4b38b451f007')
B = W / 'nonfull_b_backward_context_v1'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
read = lambda path: json.loads(path.read_text())

def put(relative, raw):
    path = B / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, relative
    else:
        path.write_bytes(raw)
    return dict(path=relative, bytes=len(raw), sha256=sha(raw))

base = W / 'p196_backward_pending_inventory_v1/inventory.json'
addition = W / 'p196_backward_pending_addendum_v1/inventory_addendum.json'
assert sha(base.read_bytes()) == '83610f2592e5421af4ef6dbcd3dae526a136dae49ab87c22abbe66bc604c9fe0'
assert sha(addition.read_bytes()) == '48ef2ce2518ee6c99b6e6bb5854ea8cc73ec7c2e04fa46a3662494255457e70f'
a, b = read(base), read(addition)
sources = {row['module']: row for row in a['new_modules'] + b['addition_modules']}
assert len(sources) == 10
rows, audit_changes = [], []
for module in b['combined_new_module_order']:
    row = sources[module]
    assert row['object_sha256'] is None and row['object_acceptance_claim'] is False
    copied = {}
    for kind in ['source', 'audit']:
        item = row[kind]
        raw = (W / item['path']).read_bytes()
        assert len(raw) == item['bytes'] and sha(raw) == item['sha256']
        copied[kind] = dict(put(kind + 's/' + module + '.lean.txt', raw), original=item)
    audit = (B / copied['audit']['path']).read_text()
    printed = re.findall(r'^[ \t]*#print[ \t]+axioms[ \t]+(\S+)[ \t]*$', audit, re.M)
    resolved = [name if '.' in name else row['namespace'] + '.' + name for name in printed]
    assert resolved == row['audited_endpoints']
    assert len(re.findall(r'^\s*example\b', audit, re.M)) == row['typed_examples'] == len(resolved)
    if printed != resolved:
        pairs = dict(zip(printed, resolved))
        assert len(pairs) == len(printed)
        qualified = re.sub(r'^([ \t]*#print[ \t]+axioms[ \t]+)(\S+)([ \t]*)$',
            lambda match: match[1] + pairs[match[2]] + match[3], audit, flags=re.M)
        assert re.findall(r'^[ \t]*#print[ \t]+axioms[ \t]+(\S+)[ \t]*$', qualified, re.M) == resolved
        unchanged = lambda text: [line for line in text.splitlines(keepends=True)
                                  if not re.match(r'^[ \t]*#print[ \t]+axioms[ \t]+', line)]
        assert unchanged(audit) == unchanged(qualified)
        new = put('qualified_audits/' + module + '.lean.txt', qualified.encode())
        diff = ''.join(difflib.unified_diff(audit.splitlines(keepends=True),
            qualified.splitlines(keepends=True), fromfile='original/' + module,
            tofile='qualified/' + module))
        diff_row = put('audit_diffs/' + module + '.diff', diff.encode())
        audit_changes.append(dict(module=module, namespace=row['namespace'],
            original=copied['audit'], qualified=new, diff=diff_row,
            exact_command_replacements=dict(zip(printed, resolved)),
            all_complete_type_examples_byte_identical=True, theorem_source_byte_identical=True))
        copied['audit'] = dict(new, original=copied['audit'])
    rows.append(dict(module=module, namespace=row['namespace'], imports=row['imports'], **copied,
        audited_endpoints=row['audited_endpoints'], typed_examples=row['typed_examples'],
        object_sha256=None, object_acceptance_claim=False))
assert sum(row['typed_examples'] for row in rows) == 26
assert len(audit_changes) == 4 and sum(len(row['exact_command_replacements']) for row in audit_changes) == 7
current = read(W / 'nonfull_b_sharp_controls_release_v1/gate/pins.json')
current_rows = {row['module']: row for row in current['modules']}
pending = []
for row in a['five_pending_prerequisites_from_unchanged_fixed12_packet']:
    pinned = current_rows[row['module']]
    assert pinned['source_sha256'] == row['source']['sha256'] and pinned['audit_sha256'] == row['audit']['sha256']
    pending.append(dict(module=row['module'], source_sha256=pinned['source_sha256'], audit_sha256=pinned['audit_sha256'],
        current_actual_run_id=51705308456, current_actual_source='be7afc82b3140a1742ed58f67edf11231b4c1ec1',
        object_sha256=None, acceptance_receipt_sha256=None,
        acceptance_status='AWAITING_GENUINE_ORIGINAL_NATIVE_OUTCOME'))
assert len(pending) == 5
result = dict(status='SOURCE_CONTEXT_ONLY_NOT_A_GATE_OR_RELEASE', prepared_at_utc=datetime.now(timezone.utc).isoformat(),
    base_commit='e06a7af43d0c1b2df76d4fa58dd05912f9360135',
    addendum_commit='e0c543a4ee013cfc1504ce87e583e97f09f9cb1d',
    source_context_scope=[10, 26], rows=rows, external_accepted_identity_count=181,
    pending_actual_prerequisites=pending, complete_source_closure_count=196,
    audit_command_qualification=audit_changes, other_pending_source_additions_included=False,
    new_native_processes=0, object_copies=0, workflow_or_ref_changes=0)
out = B / 'source_context.json'
out.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
qualification = dict(status='AUDIT_COMMAND_QUALIFICATION_ONLY_NATIVE_PENDING',
    reason='Four original audits used open namespaces and seven unqualified print commands; the exercised preflight binds exact fully qualified targets.',
    original_source_inventory_sha256=sha(base.read_bytes()), original_addendum_sha256=sha(addition.read_bytes()),
    changes=audit_changes, changed_proof_sources=0, changed_complete_type_examples=0,
    new_native_processes=0, current_twelve_packet_changes=0, ref_mutations=0)
(B / 'audit_qualification_receipt.json').write_text(json.dumps(qualification, indent=2, sort_keys=True) + '\n')
print(json.dumps(dict(path=str(out), sha256=sha(out.read_bytes()), modules=10, endpoints=26,
    pending_current_proofs=5, qualified_audits=4, qualified_print_commands=7, native_processes=0)))
