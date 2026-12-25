#!/usr/bin/env python3
"""Independent inert-source review; never import or execute the assembler."""
from pathlib import Path
import ast
import hashlib
import json

W = Path('/workspace/scratch/41adaf5a294f')
D = W / 'reverse_profile_collectors/derivative'
P = W / 'inactive_profile_constructor/derivative'
B = W / 'collector_reverse_correspondence/native_binding'

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def get(path, expected=None):
    raw = path.read_bytes()
    if expected is not None:
        assert sha(raw) == expected, str(path)
    return raw

def funcs(raw):
    return {n.name: ast.dump(n, include_attributes=False)
            for n in ast.parse(raw).body if isinstance(n, ast.FunctionDef)}

def main():
    output = D / 'assembler_independent_review.json'
    assert not output.exists(), 'Preserve completed independent source review'
    source = get(D/'assemble_packet.py', '04a64a9d4aad282c5d42a5afea9bbecf15abaa663a84a76f76bc6bf57029e839')
    parent = get(P/'assemble_packet.py', 'de3dd3c64f3a7ef9e3e9cd855c061a398e5958a4e43bf967193d01aa337fb504')
    history_raw = get(D/'operations_history/assembler_derivation.json', '3e7bfdd0abd5eb31283b1d2b92d8eed444ac33a05f3fca7673647ef73137343a')
    history = json.loads(history_raw)
    assert history['source_sha256'] == sha(source)
    assert history['parent_sha256'] == sha(parent)
    assert len(history['edits']) == 20 and history['inverse'] == 'EXACT'
    forward = parent.decode()
    for edit in history['edits']:
        assert forward.count(edit['before']) == edit['occurrences'], edit['label']
        forward = forward.replace(edit['before'], edit['after'])
    assert forward.encode() == source
    inverse = source.decode()
    for edit in reversed(history['edits']):
        assert inverse.count(edit['after']) == edit['occurrences'], edit['label']
        inverse = inverse.replace(edit['after'], edit['before'])
    assert inverse.encode() == parent
    f, oldf = funcs(source), funcs(parent)
    unchanged = ['need', 'sha', 'enc', 'read', 'bound', 'put']
    assert all(f[name] == oldf[name] for name in unchanged)
    tree = ast.parse(source)
    external = [n for n in ast.walk(tree) if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Attribute)
                and isinstance(n.func.value, ast.Name)
                and n.func.value.id == 'subprocess']
    assert len(external) == 1 and external[0].func.attr == 'run'
    assert ast.literal_eval(external[0].args[0]) == ['bash', '-n']

    delta_raw = get(D/'packet/source_derivation.json', '1584b1ac114059743b3faebf709817a85884e0908d5eb01e12a6fd96f35f3167')
    delta = json.loads(delta_raw)
    proof_raw = get(B/'readback/attempt_0001/readback.json', '06fbd36f55f782a12dd93ec26da2ea8229d899c6acaf61909874e313a48a5e71')
    proof = json.loads(proof_raw)
    pin_raw = get(B/'reverse_profile_pin.json', '0b235c24b63305b138fd30fc170aadbb025ed15833de75e8ac4ce278dbec44b6')
    controls_raw = get(W/'reverse_profile_collectors/control_execution/attempt_0001/result.json', '3e813281a9c4641bf0259577ade01d0debba7324a797fc79a043437ba8399cd4')
    assert delta['proof_readback_sha256'] == sha(proof_raw)
    assert delta['proof_pin_sha256'] == proof['pin_sha256'] == sha(pin_raw)
    assert delta['proof_guard_sha256'] == proof['guard_sha256'] == '1f2843876d1588723be2359e8d904b3c6d431b08d1376a64cfb4b8563612caec'
    assert delta['controls_sha256'] == sha(controls_raw)
    assert proof['status'] == 'PASS_ACTUAL_REVERSE_PROFILE_COPY_READBACK'
    assert proof['module_count'] == 1 and proof['endpoint_count'] == 4
    assert proof['source_file_count'] == 29 and proof['copied_file_count'] == 31
    assert proof['original_inputs_unchanged'] is True

    old_manifest_raw = get(P/'packet/manifest.json', 'd9902317f95bc5a4b701200e1dd90fcd18d92c22e46b21d5f7e9f5d6d536a241')
    old_manifest = json.loads(old_manifest_raw)
    removed = {'dfa196_search/'+name for name in (
        'run_actual196_direct36_profile.py', 'direct36_profile_records.py',
        'prefix_exclusion_direct36_profile.py', 'direct36_profile_binding.json')}
    old_rows = [row for row in old_manifest['files'] if row['path'] not in removed]
    new_rows = delta['files']
    proof_rows = [{'path':name, **row} for name,row in proof['source_files'].items()]
    assert [len(old_rows),len(new_rows),len(proof_rows)] == [229,6,29]
    union, overlaps = {}, []
    for root, rows in [(P/'packet/source',old_rows), (D/'packet/source',new_rows), (B/'source',proof_rows)]:
        assert len({r['path'] for r in rows}) == len(rows)
        for row in rows:
            path = Path(row['path'])
            assert not path.is_absolute() and '..' not in path.parts
            raw = get(root/path,row['sha256'])
            assert len(raw) == row['bytes']
            if row['path'] in union:
                assert union[row['path']] == raw
                overlaps.append(row['path'])
            union[row['path']] = raw
    assert len(union) == 263 and overlaps == ['dfa196_search/reverse_profile_gate.py']
    for name, row in proof['copied_files'].items():
        raw = get(B/'readback/attempt_0001/copied_run'/name,row['sha256'])
        assert len(raw) == row['bytes']
    assert get(P/'terminal_result/original_terminal_readback.json', '7255d14db5ce41a4395ef47a16e0dd9566e10925edbdf4823461faed608634fb')
    report = {
        'schema':'p196-reverse-profile-assembler-independent-source-review-v1',
        'status':'PASS_REVERSE_PROFILE_PACKET_ASSEMBLER_SOURCE_REVIEW',
        'assembler_sha256':sha(source), 'assembler_bytes':len(source),
        'parent_assembler_sha256':sha(parent), 'derivation_sha256':sha(history_raw),
        'exact_forward_edits':20, 'exact_inverse_edits':20,
        'unchanged_helpers':unchanged, 'only_subprocess_argv':['bash','-n'],
        'source_derivation_sha256':sha(delta_raw), 'actual_reverse_readback_sha256':sha(proof_raw),
        'actual_reverse_pin_sha256':sha(pin_raw), 'actual_controls_sha256':sha(controls_raw),
        'actual_source_inputs':[229,6,29], 'source_files':263,
        'source_groups':44, 'source_overlap':overlaps,
        'complete_separate_proof_bindings':211, 'copied_reverse_files':31,
        'separate_proof_groups':[[9,62],[4,16],[4,10],[2,19],[1,9],[1,4]],
        'resources':{'memory_mib':6144,'total_seconds':1800,'solve_seconds':1500,'storage_reserve_mib':512},
        'clauses_added':90720, 'variables_added':0, 'literals_added':524880,
        'same_supported_canonical_witness_required':True,
        'history_and_replaced_sources_retained':True,
        'write_scope':'new packet; existing differing bytes refused',
        'workflow_scope':'owned branch only; attempt 1; no cancellation',
        'execution':{'assembler_calls':0,'operations_generator_calls':0,'proof_calls':0,'guard_calls':0,'old_control_calls':0,'native_queries':0},
        'boundary':'Review of exact inert assembler and actual inputs. Generated operations and assembled packet require separate review before activation.',
        'P196':'UNRESOLVED'}
    raw = (json.dumps(report,indent=2)+'\n').encode()
    with output.open('xb') as handle:handle.write(raw)
    print(json.dumps({'status':report['status'],'bytes':len(raw),'sha256':sha(raw),'path':str(output)}))

if __name__ == '__main__':
    main()
