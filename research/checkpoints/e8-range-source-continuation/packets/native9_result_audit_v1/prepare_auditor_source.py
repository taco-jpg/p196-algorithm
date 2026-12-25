#!/usr/bin/env python3
"""Prepare, but never invoke, the native9 original-evidence auditor."""
from pathlib import Path
import ast
import difflib
import hashlib
import json

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT = ROOT/'tooling/native9_result_audit_v1'
OLD = ROOT/'tooling/native8_result_audit_v1'
BASE_SHA = '202048a8bc1aa5b24812826f1ee565c10a4cff3d35294f7bbeaf83dac4a84e04'
PLAN_SHA = 'a569a0c9d534558e5f684df8a459d20b6ed85a4f0ec3c54c07d3d11bf30dadfc'

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def put(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw)
    assert path.read_bytes() == raw

def json_bytes(value):
    return (json.dumps(value,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()

def main():
    if not __debug__:
        raise RuntimeError('Optimized Python is unsupported')
    base_raw=(OLD/'audit_original_result.py').read_bytes()
    assert sha(base_raw)==BASE_SHA
    old_expected=(OLD/'EXPECTED_BINDINGS.json').read_bytes()
    assert sha(old_expected)=='b4c8753237afb931f33b26f703bb6d9a2c97379ad0631a7091cc84369db32520'
    plan_raw=(ROOT/'repo/research/ci/e8_prefix_certificate_recovery/native9_source_pins.json').read_bytes()
    assert sha(plan_raw)==PLAN_SHA and len(plan_raw)==450256
    plan=json.loads(plan_raw)
    freeze_raw=(ROOT/'source-freezes/e8-native-0009/freeze_receipt.json').read_bytes()
    assert sha(freeze_raw)=='bfcce5ecc35739bb6c09516e827f1a1ca0b202f696c5ecd8977e3b6f93ed8115'
    freeze=json.loads(freeze_raw)
    targets=[]
    for i,name in enumerate(plan['target_order']):
        b=plan['modules'][name]
        assert b['range']['depth']==2 and b['range']['kind']=='source'
        targets.append({'index':i,'module':name,'source_sha256':b['sha256'],
            'source_bytes':b['bytes'],'source_path':b['path'],'imports':b['imports'],
            'endpoints':b['endpoints'],'range':b['range'],'private_intervals':b['private_intervals'],
            'actual_outcome':'AWAITING_ORIGINAL_RECEIPT'})
    assert len(targets)==200 and sum(x['range']['count'] for x in targets)==202400
    assert sum(len(x['private_intervals']) for x in targets)==793
    expected={'schema':'e8-native9-independent-result-audit-expectations-v1',
        'status':'AWAITING_ORIGINAL_TERMINAL_ARTIFACT_NO_RESULT_ASSUMED',
        'run_id':51683027811,'job_id':159762819859,'run_attempt':1,
        'workflow_source_commit':'f656df641a3ac774213c07ae742d928c9f52dd0b',
        'source_commit':freeze['source_commit'],'source_tree':freeze['source_tree'],
        'source_plan_sha256':PLAN_SHA,'source_bundle_sha256':freeze['bundle_sha256'],
        'actual_original_input':plan['native_input'],'target_count':200,
        'public_endpoint_count':200,'stages_if_all_targets_pass':600,
        'targets':targets,'baseline_D2_accepted_indices':17088,
        'maximum_additional_D2_indices':202400,'maximum_D2_total_if_all_pass':219488,
        'D3_accepted_indices_unchanged':576,'new_D3_targets':0,
        'original_artifact_binding':None,'result_observed':False,
        'scope':'Read original new-target evidence only. No inherited-object rescan, proof, intake, predicate, graph or download call.'}
    expected_raw=json_bytes(expected);expected_sha=sha(expected_raw)
    s=base_raw.decode();edits=[]
    def change(before,after,count=None):
        nonlocal s
        observed=s.count(before)
        assert observed>0 and (count is None or observed==count),before[:100]
        s=s.replace(before,after)
        edits.append({'before':before,'after':after,'count':observed})
    change('native8','native9')
    change('51676832276','51683027811')
    change('e8-native-0008','e8-native-0009')
    change('import hashlib\n','import argparse\nimport hashlib\n',1)
    change('b4c8753237afb931f33b26f703bb6d9a2c97379ad0631a7091cc84369db32520',expected_sha,1)
    change("MASTER_SHA = '8dad429d9a251b95f5e41b3e065da905d017397fedfa3e12787ad8a1659a689a'\nMANIFEST_SHA = '8fcef4d28bbd8e241873ed69461a8bffe11de23ccc99608aa0775f73eb9167e9'\n","ACTUAL_BINDINGS_SCHEMA = 'e8-native9-original-artifact-audit-bindings-v1'\n",1)
    change("    global manifest\n",'''    global manifest
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--actual-bindings', required=True)
    parser.add_argument('--actual-bindings-sha256', required=True)
    args = parser.parse_args()
    binding_path = Path(args.actual_bindings).absolute()
    assert binding_path == binding_path.resolve() and binding_path.is_file() and not binding_path.is_symlink()
    binding_bytes = binding_path.read_bytes()
    assert re.fullmatch('[0-9a-f]{64}', args.actual_bindings_sha256)
    assert sha(binding_bytes) == args.actual_bindings_sha256
    actual = json.loads(binding_bytes)
    assert actual['schema'] == ACTUAL_BINDINGS_SCHEMA
    assert actual['status'] == 'ORIGINAL_ARTIFACT_RECOVERED'
    assert (actual['run_id'],actual['job_id'],actual['run_attempt']) == (51683027811,159762819859,1)
    assert actual['workflow_source_commit'] == 'f656df641a3ac774213c07ae742d928c9f52dd0b'
    assert actual['gate_directory'] == str(GATE)
    for name in ['master_sha256','gate_manifest_sha256','original_artifact_sha256']:
        assert re.fullmatch('[0-9a-f]{64}', actual[name])
    for name in ['gate_manifest_entries','original_artifact_id','original_artifact_bytes']:
        assert type(actual[name]) is int and actual[name] > 0
    MASTER_SHA, MANIFEST_SHA = actual['master_sha256'], actual['gate_manifest_sha256']
''',1)
    change('len(manifest) == 1142',"len(manifest) == actual['gate_manifest_entries']",1)
    change('len(inputs) == 282','len(inputs) == 316',1)
    change("summary['reused_source_object_pairs'] == 282","summary['reused_source_object_pairs'] == 316",1)
    change('bbd115e872a7a995b03e450bc2b8b9eaf0d57ad006edc74eb51f9eefc9ddd954',freeze['bundle_sha256'],1)
    marker="    assert master['status'] == master['proof_gate_status'] == summary['status'] == summary['proof_gate_status'] == 'passed'\n"
    change(marker,'''    if master.get('status') != 'passed' or master.get('proof_gate_status') != 'passed':
        # Preserve a terminal nonpass observation; this path grants no acceptance.
        # Detailed partial-prefix acceptance remains the original intake's task.
        observed = {'schema':'e8-native9-original-nonpass-observation-v1',
            'status':'NONPASS_OBSERVED_REQUIRES_SEPARATE_EVIDENCE_REVIEW',
            'actual_artifact_binding':actual,'master_sha256':MASTER_SHA,
            'manifest_sha256':MANIFEST_SHA,'original_terminal_status':master.get('status'),
            'proof_gate_status':master.get('proof_gate_status'),
            'completed_targets_reported_only':master.get('completed_targets'),
            'original_target_summary':summary,'acceptance_inferred_by_reader':False,
            'eligible_next_intake_count':None,'compiler_checker_or_intake_invoked':False}
        dest=OUT/'ORIGINAL_NONPASS_OBSERVATION.json'
        assert not dest.exists()
        dest.write_bytes((json.dumps(observed,indent=2,ensure_ascii=False)+'\\n').encode())
        raise RuntimeError('Original native9 gate was not passed; no success audit issued')
'''+marker,1)
    change('len(summary[\'targets\']) == 34',"len(summary['targets']) == 200",1)
    change("len(master['actions']) == 102","len(master['actions']) == 600",1)
    change("master['new_endpoint_count'] == 34","master['new_endpoint_count'] == 200",1)
    begin=s.index('        if i < 32:\n')
    end=s.index("        for flag in ['source_unchanged'",begin)
    change(s[begin:end],'''        assert pb['range'] == exp['range'] and pb['private_intervals'] == exp['private_intervals']
        assert exp['range']['depth'] == 2 and exp['range']['kind'] == 'source'
        assert f'theorem valid : ValidRange sourceCheck {start} {count}' in source
        private = exp['private_intervals']
        assert 1 <= len(private) <= 4 and count <= 1024
        cursor = start
        for part in private:
            assert part['start'] == cursor and 0 < part['count'] <= 256
            cursor += part['count']
        assert cursor == start + count
        printed_checks = [(int(a),int(b)) for a,b in re.findall(
            r'rangeCheck sourceCheck (\\d+) (\\d+)=true', source)]
        assert printed_checks == [(x['start'],x['count']) for x in private]
        assert source.count('decide +kernel') == len(private)
''',1)
    begin=s.index('    assert len(base2) == 45')
    end=s.index('    report = {',begin)
    change(s[begin:end],'''    assert len(base2) == 77 and disjoint(base2,219488) == 17088
    assert len(new2) == 200 and disjoint(new2,219488) == 202400
    assert disjoint(base2+new2,219488) == 219488
    assert len(base3) == 3 and disjoint(base3,78964) == 576
    assert new3 == []
    assert sum(len(x['private_intervals']) for x in expected['targets']) == 793
''',1)
    change('PASS_ORIGINAL_34_TARGET_102_STAGE_EVIDENCE_AUDIT_NO_EXECUTION','PASS_ORIGINAL_200_TARGET_600_STAGE_EVIDENCE_AUDIT_NO_EXECUTION',1)
    change("'gate_manifest_entries':1142","'gate_manifest_entries':len(manifest),'actual_artifact_binding':actual,'actual_binding_sha256':args.actual_bindings_sha256",1)
    change("'accepted_new_modules':34,'accepted_new_endpoints':34,'successful_stages':102","'accepted_new_modules':200,'accepted_new_endpoints':200,'successful_stages':600",1)
    change("'prior_input_pairs':282,'eligible_pairs_for_separate_root_intake':316","'prior_input_pairs':316,'eligible_pairs_for_separate_root_intake':516",1)
    begin=s.index("      'coverage':{")
    end=s.index("      'targets':results",begin)
    change(s[begin:end],'''      'coverage':{'D2_domain_count':219488,'D2_prior_intervals':base2,'D2_prior_indices':17088,
        'D2_new_intervals':new2,'D2_new_indices':202400,'D2_accepted_distinct_intervals':277,
        'D2_accepted_distinct_indices':219488,'D2_remaining_indices':0,
        'D2_full_range_assembly_not_inferred':True,'D2_new_private_decisions':793,
        'D3_domain_count':78964,'D3_prior_intervals':base3,'D3_new_intervals':[],
        'D3_accepted_distinct_indices':576,'D3_remaining_indices':78388},
''',1)
    change('Inherited 282 object bytes','Inherited 316 object bytes',1)
    begin=s.index("      'reviewer_observations':[")
    end=s.index("      'compiler_checker_intake_predicate_graph_or_download_invoked'",begin)
    change(s[begin:end],'''      'reviewer_observations':['This source-prepared reader grants a full success audit only after all original200 receipts and600 stages pass every retained check. A nonpass observation grants no acceptance.'],
''',1)
    change("      'D3':[{'module':r['module'],'object_sha256':r['object_sha256'],'receipt_sha256':r['receipt_sha256'],'seconds':{k:v['seconds'] for k,v in r['stages'].items()}} for r in results[32:]]},indent=2))",
        "      'accepted_new_modules':200,'successful_stages':600,'D2_accepted_distinct_indices':219488,'D3_new_targets':0},indent=2))",1)
    inverse=s
    for edit in reversed(edits):
        assert inverse.count(edit['after'])==edit['count']
        inverse=inverse.replace(edit['after'],edit['before'])
    assert inverse.encode()==base_raw
    tree=ast.parse(s)
    old_tree=ast.parse(base_raw.decode())
    funcs=lambda text,t:{x.name:ast.get_source_segment(text,x) for x in t.body if isinstance(x,ast.FunctionDef)}
    a,b=funcs(s,tree),funcs(base_raw.decode(),old_tree)
    unchanged=[name for name in b if name!='main']
    assert len(unchanged)==8 and all(a[name]==b[name] for name in unchanged)
    put(OUT/'history/audit_original_result.native8.202048.py',base_raw)
    put(OUT/'history/EXPECTED_BINDINGS.native8.b4c875.json',old_expected)
    put(OUT/'references/native9_source_pins.a569.json',plan_raw)
    put(OUT/'references/native9_source_freeze.bfcce5.json',freeze_raw)
    put(OUT/'EXPECTED_BINDINGS.json',expected_raw)
    put(OUT/'audit_original_result.py',s.encode())
    put(OUT/'native8_to_native9.diff',''.join(difflib.unified_diff(base_raw.decode().splitlines(True),s.splitlines(True),fromfile='native8/audit_original_result.py',tofile='native9/audit_original_result.py')).encode())
    put(OUT/'EXACT_INVERSE.json',json_bytes({'schema':'e8-native9-auditor-source-inverse-v1',
        'status':'SOURCE_AND_AST_ONLY_AUDITOR_NOT_RUN','baseline_sha256':BASE_SHA,
        'source_sha256':sha(s.encode()),'source_bytes':len(s.encode()),'edits':edits,
        'inverse_byte_exact':True,'unchanged_helpers':unchanged,'AST_ONLY_PASS':True}))
    put(OUT/'REQUIRED_ACTUAL_BINDINGS.json',json_bytes({
        'schema':'e8-native9-result-auditor-required-inputs-v1',
        'status':'FIELD_REQUIREMENTS_ONLY_NOT_ACTUAL_ARTIFACT_BINDINGS',
        'CLI':['python3','audit_original_result.py','--actual-bindings','ACTUAL_CLOSED_JSON','--actual-bindings-sha256','ACTUAL_JSON_SHA256'],
        'required_fields':{'schema':'e8-native9-original-artifact-audit-bindings-v1','status':'ORIGINAL_ARTIFACT_RECOVERED',
          'run_id':51683027811,'job_id':159762819859,'run_attempt':1,
          'workflow_source_commit':'f656df641a3ac774213c07ae742d928c9f52dd0b',
          'gate_directory':str(ROOT/'recovery/hosted_native9_51683027811/original_output/history/e8-native-0009-51683027811'),
          'master_sha256':'ACTUAL_REQUIRED','gate_manifest_sha256':'ACTUAL_REQUIRED',
          'gate_manifest_entries':'ACTUAL_POSITIVE_INTEGER_REQUIRED',
          'original_artifact_id':'ACTUAL_POSITIVE_INTEGER_REQUIRED',
          'original_artifact_sha256':'ACTUAL_REQUIRED','original_artifact_bytes':'ACTUAL_POSITIVE_INTEGER_REQUIRED'},
        'artifact_hash_boundary':'Whole original artifact identity is supplied by the independently closed recovery record. This auditor verifies original gate metadata 和 all new-target source/object/receipt/stage/log bytes; it does not redownload or rescan the complete archive.',
        'nonpass_policy':'A nonpassed master produces a pinned original summary observation 和 an audit failure. No partial accepted count is inferred; original b00 acceptance rules remain separate.'}))
    put(OUT/'CONTRACT.json',json_bytes({'schema':'e8-native9-result-auditor-source-contract-v1',
        'status':'SOURCE_ONLY_AWAITING_INDEPENDENT_REVIEW_AND_ORIGINAL_ARTIFACT',
        'baseline_sha256':BASE_SHA,'source_sha256':sha(s.encode()),'source_bytes':len(s.encode()),
        'expected_bindings_sha256':expected_sha,'original_artifact_hashes_invented':False,
        'scope':{'parent_pairs':316,'new_D2_targets':200,'new_public_endpoints':200,'stages_if_full_pass':600,
                 'new_D2_indices':202400,'D2_total_after_full_pass':219488,'new_D3_targets':0},
        'unchanged_checks':['All original source/object/target/master/summary bindings','Strict build, official same-object replay 和 imported endpoint audit commands','Original stage receipt/log hashes, standard axioms, limits, runtime 和 predecessor object maps','No parent object rescan or accepted-proof repeat'],
        'changed_checks':['Actual artifact pins are mandatory caller-supplied closed metadata, not invented constants','Exact frozen200 composite metadata requires all793 bounded private decision intervals, without evaluation','D2 distinct coverage77+200=277 intervals; no assembled full-range theorem or HeadRigid7 conclusion','Nonpass preserves an original observation 和 refuses a success report'],
        'execution':{'auditor_invocations':0,'compiler_or_checker_calls':0,'intake_calls':0,'predicate_or_graph_queries':0,'downloads':0,'proof_repo_mutations':0}}))
    files=[]
    for p in sorted(OUT.rglob('*')):
        if p.is_file():files.append({'path':str(p.relative_to(OUT)),'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())})
    put(OUT/'SOURCE_PACKET.json',json_bytes({'schema':'e8-native9-result-auditor-source-packet-v1',
        'status':'SOURCE_PREPARED_NOT_RUN','source_sha256':sha(s.encode()),
        'expected_bindings_sha256':expected_sha,'files':files,'auditor_invocations':0}))
    print(json.dumps({'status':'SOURCE_PREPARED_NOT_RUN','source_sha256':sha(s.encode()),
        'source_bytes':len(s.encode()),'expected_bindings_sha256':expected_sha,
        'source_packet_sha256':sha((OUT/'SOURCE_PACKET.json').read_bytes()),'edit_groups':len(edits)}))

if __name__ == '__main__':
    main()
