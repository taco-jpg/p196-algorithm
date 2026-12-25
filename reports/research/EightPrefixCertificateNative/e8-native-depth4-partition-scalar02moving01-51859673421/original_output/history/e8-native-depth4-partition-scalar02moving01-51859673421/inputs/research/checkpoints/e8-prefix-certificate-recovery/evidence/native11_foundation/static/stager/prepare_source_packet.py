#!/usr/bin/env python3
"""Prepare source text and static evidence only; never load the staging helper."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import traceback

N = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT = N/'tooling/native11_foundation_staging_v1'
BASE = N/'tooling/native_d4_cohort_staging_v1/source/stage_native_d4_cohorts.py'
C2 = N/'tooling/native11_depth4_literal_control_v2'
INPUT = N/'recovery/hosted_prefix_intake_51722919020/original_output/prefix_intake'
GATE = N/'recovery/hosted_native10_51700350288/original_output/history/e8-native-0010-51700350288'
BASE_SHA = 'a19a753e3ef46e01f5564e876ffca43795267f590528d48ce80a4711f4ff463f'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def write(relative, data):
    path = OUT/relative
    path.parent.mkdir(parents=True, exist_ok=True)
    if isinstance(data, str):
        data = data.encode('utf-8')
    assert not path.exists(), str(path)
    with path.open('xb') as stream:
        stream.write(data)
    assert path.read_bytes() == data
    return {'path':relative,'sha256':sha(data),'bytes':len(data)}

def save(relative, value):
    return write(relative,json.dumps(value,indent=2,ensure_ascii=False)+'\n')

def whole_function(source, name):
    tree = ast.parse(source)
    node = next(x for x in tree.body if isinstance(x, ast.FunctionDef) and x.name == name)
    return ''.join(source.splitlines(keepends=True)[node.lineno-1:node.end_lineno])

def main():
    baseline_bytes = BASE.read_bytes()
    assert sha(baseline_bytes) == BASE_SHA
    baseline = baseline_bytes.decode('utf-8')
    old_header = baseline[:baseline.index('def digest(')]
    constants = {
        'LITERAL':'EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL',
        'NEW_GATE_SHA':'12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664',
        'NEW_GATE_PATH':'research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py',
        'RESULT_INTAKE_SHA':'ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556',
        'RESULT_INTAKE_PATH':'research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py',
        'CONTROL_REVIEW_SHA':'6cea43c4812f477e989e475c4489d0051f0d4cb82c46c7442f6998663432a8b3',
        'CONTROL_PACKET_SHA':'45957d3486ee23334fecaceb7234b61b140c3e21d3412389429ac472b51c1312',
        'PROFILE_SHA':'420f87c59d810c93ee1151a98917c083d69365586995498754c1eefa31a470e6',
        'CANDIDATES_SHA':'642051117a35152b37b6eb1cb36602ebc1fa4302c5093b42f6537031c1426885',
        'EMITTED_FILES_SHA':'ca757eee2da43c4f613269af0958c3759791db7dd5276271f8577edf5ef5f3a0',
        'ORIGINAL_DATA4_SHA':'f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a',
        'FACADE_SHA':'e8a010e959f5c64dc5e26dcc1561ef003364e8eb0a3a1b06461e1f926b31243f',
        'DATA4':'P196.NeutralNineCap.RankDataRecovered.Depth4',
        'CHUNKS':'P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.',
        'TREE4':'P196.NeutralNineCap.RetainedTreeRecovered.Depth4',
        'TREE4_SHA':'090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f',
        'PARTITION_EVIDENCE_PREFIX':'research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/',
        'INPUT_PLAN_SHA':'becd910aacde9e42e8d50095a0ea4f68c898116790cd6d4de2e0d62292279a70',
        'INPUT_RECEIPT_SHA':'a5429fb6976d464acd6d594f43f53a466dbb45988b36e272b10069d09992d48e',
        'INPUT_MODULES_SHA':'5924819c47e00376677b0a242f183a72d2ab2a03f645a00d88ba8cbaf2b8f6ae',
        'NATIVE10_MASTER_SHA':'c90d510cfc54c244e3a36908902c0cf62e638ce382e589be83452e1cae2ea57a',
        'NATIVE10_MANIFEST_SHA':'c1faa0e4db3cc30610ef12356cc772049af81db7480224e348167a1b891aed7e',
        'NATIVE10_FAILED_RECEIPT_SHA':'db0d4e2cd8e1499e32713320d998834b5a4f989f88ae5f57cac42980682604dc'
    }
    original_doc = '"""Stage explicit D3-summary/D4-source cohorts after real native10 acceptance.\nSource-only staging: no helper import, intake, assembler, predicate or proof.\nAll cohorts retain b9/b00/3207 and one actual parent; root freezes sources later.\n"""'
    new_doc = '"""Stage the fixed native11 literal foundation from original actual615 inputs.\nSource-only staging: no helper import, intake, assembler, predicate or proof.\nPreserve original99 acceptance and failed f298; use reviewed12a/ded with b00 input.\n"""'
    assert old_header.count(original_doc) == 1
    new_header = old_header.replace(original_doc,new_doc).replace(
        'ORIGINAL_STAGER_SHA = "ce4460905aa00fb7790b7a4662e98efef07a4caa452e5ccf87ac7f337a5fd0e5"',
        'ORIGINAL_STAGER_SHA = "'+BASE_SHA+'"')
    new_header += ''.join(k+' = '+json.dumps(v)+'\n' for k,v in constants.items())
    new_header += 'LITERAL_OPTIONS = ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000"]\n\n\n'
    anchor = (OUT/'preparation/native10_anchor.py.source').read_text()
    literal = (OUT/'preparation/literal_records.py.source').read_text()
    main_text = (OUT/'preparation/main.py.source').read_text()
    old_main = whole_function(baseline,'main')
    old_ast = ast.parse(baseline)
    scope_node = next(x for x in ast.walk(old_ast) if isinstance(x,ast.FunctionDef) and x.name == 'scoped_endpoints')
    scope_text = ''.join(baseline.splitlines(keepends=True)[scope_node.lineno-1:scope_node.end_lineno])
    assert main_text.count('    # __ORIGINAL_SCOPED_ENDPOINTS__') == 1
    main_text = main_text.replace('    # __ORIGINAL_SCOPED_ENDPOINTS__',scope_text.rstrip('\n'))
    groups = [
        {'name':'module_header_and_fixed_actual_bindings','old':old_header,'new':new_header},
        {'name':'native10_complete_failed_prefix_anchor','old':whole_function(baseline,'native10_anchor'),'new':anchor.rstrip('\n')},
        {'name':'fixed23_literal_and_two_unchanged_dependencies','old':whole_function(baseline,'d4_records'),'new':literal.rstrip('\n')},
        {'name':'single_foundation_staging_and_exact_failed_source_replacement','old':old_main,'new':main_text.rstrip('\n')}
    ]
    candidate = baseline
    for g in groups:
        assert candidate.count(g['old']) == 1,g['name']
        candidate = candidate.replace(g['old'],g['new'],1)
    inverse = candidate
    for g in reversed(groups):
        assert inverse.count(g['new']) == 1,g['name']
        inverse = inverse.replace(g['new'],g['old'],1)
    assert inverse == baseline
    tree = ast.parse(candidate)
    unchanged = ['digest','relpath','at','checked_file','read_json','atomic_json','git','status','imports','printed_endpoints','assembly_records']
    comparisons = []
    for name in unchanged:
        old = whole_function(baseline,name)
        new = whole_function(candidate,name)
        assert old == new,name
        comparisons.append({'name':name,'sha256':sha(old.encode()),'bytes':len(old.encode()),'byte_identical':True})
    new_scope_node = next(x for x in ast.walk(tree) if isinstance(x,ast.FunctionDef) and x.name == 'scoped_endpoints')
    new_scope = ''.join(candidate.splitlines(keepends=True)[new_scope_node.lineno-1:new_scope_node.end_lineno])
    assert new_scope == scope_text
    assert not any(isinstance(x,(ast.Import,ast.ImportFrom)) and any(a.name.startswith(('importlib','runpy')) for a in x.names) for x in ast.walk(tree))
    assert 'exec(' not in candidate and 'eval(' not in candidate
    originals = [
        ('actual615_source_pins.json',INPUT/'source_pins.json',constants['INPUT_PLAN_SHA'],47666),
        ('actual615_intake_receipt.json',INPUT/'intake_receipt.json',constants['INPUT_RECEIPT_SHA'],488785),
        ('actual615_modules.json',INPUT/'modules.json',constants['INPUT_MODULES_SHA'],1788830),
        ('original_native10_execution.json',GATE/'execution.json',constants['NATIVE10_MASTER_SHA'],3854002),
        ('original_native10_artifact_files.json',GATE/'artifact_files.json',constants['NATIVE10_MANIFEST_SHA'],345767),
        ('original_native10_failed_target99.json',GATE/'target-99.json',constants['NATIVE10_FAILED_RECEIPT_SHA'],24373),
        ('control_pair_SOURCE_PACKET.json',C2/'SOURCE_PACKET.json',constants['CONTROL_PACKET_SHA'],14744),
        ('fixed_literal_profile.json',C2/'FIXED_LITERAL_PROFILE.json',constants['PROFILE_SHA'],2333),
        ('control_pair_review.json',N/'tooling/native11_depth4_literal_control_v2_review_v1/source_review.frontier_audit.json',constants['CONTROL_REVIEW_SHA'],3530)
    ]
    original_bindings=[]
    for name,path,h,b in originals:
        data=path.read_bytes()
        assert (sha(data),len(data)) == (h,b),str(path)
        original_bindings.append({'logical_name':name,'original_path':str(path),'sha256':h,'bytes':b})
    code_pin=write('source/stage_native11_foundation.py',candidate)
    write('history/stage_native_d4_cohorts.a19a.py',baseline_bytes)
    save('EXACT_REPLACEMENTS.json',{'schema':'e8-source-exact-replacement-record-v1','baseline_sha256':BASE_SHA,'candidate_sha256':code_pin['sha256'],'groups':groups})
    write('source.diff',''.join(difflib.unified_diff(baseline.splitlines(True),candidate.splitlines(True),fromfile='a19a/stage_native_d4_cohorts.py',tofile='native11/stage_native11_foundation.py')))
    save('SOURCE_RECONCILIATION.json',{'schema':'e8-native11-foundation-source-reconciliation-v1','status':'AST_AND_SOURCE_TEXT_ONLY_HELPER_NOT_IMPORTED_OR_INVOKED','baseline':{'path':str(BASE),'sha256':BASE_SHA,'bytes':len(baseline_bytes)},'source':code_pin,'exact_inverse_groups':4,'inverse_byte_identical':True,'unchanged_functions':comparisons,'unchanged_nested_scoped_endpoints':{'sha256':sha(scope_text.encode()),'bytes':len(scope_text.encode())},'stager_invocations':0,'compiler_checker_intake_assembler_predicate_calls':0,'git_or_checkout_mutations':0})
    save('ACTUAL_REFERENCE_BINDINGS.json',{'schema':'e8-native11-stager-actual-reference-bindings-v1','status':'EXACT_EXISTING_METADATA_READ_ONLY_NO_INTAKE_OR_OBJECT_SCAN','files':original_bindings,'accepted_pairs':615,'new_accepted_native10_prefix':99,'inherited_native10_inputs':516,'original_master_status':'failed','failed_module':constants['DATA4'],'blocked_modules':[constants['TREE4'],'P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4'],'new_stager_invoked':False})
    contract={
        'schema':'e8-native11-foundation-stager-contract-v1','status':'SOURCE_ONLY_INDEPENDENT_REVIEW_REQUIRED_NOT_INVOKED',
        'source':code_pin,'baseline_sha256':BASE_SHA,'source_changes':[
            'Use the exact actual615 original-b00 plan/receipt/map and failed-native10 complete99 prefix instead of requiring all102 targets.',
            'Select the fixed23 constructor-partition literal modules, unchanged Tree4/Production4, and optionally six actual original-bba/87ff D3 assembly sources.',
            'Install reviewed12a native gate and reviewed ded result intake under distinct fresh paths; proof input stays originalb00 and utility3207.',
            'Preserve exact originalf298 source as evidence before replacing only its never-accepted checkpoint working-tree path atomically with the reviewed e8a facade.',
            'Preserve actual original failure master/manifest/target receipt and every inherited source/control/evidence byte; old master outcome is not rewritten.'
        ],
        'target_variants':[{'include_d3_assembly':False,'modules':25,'literal_modules':23,'proof_modules':2,'endpoints':7},{'include_d3_assembly':True,'modules':31,'literal_modules':23,'proof_modules':8,'endpoints':14}],
        'target_order':'22 chunks in fixed rank/keep/kept order, original-name facade, unchanged Tree4, unchanged Production4, then optional five D3 groups and final summary in original87ff order.',
        'd4_source_leaf_targets':0,'native10_anchor':{'source_commit':'daff4c8869d7e5b08a2a485dac6af5411666ae6c','source_tree':'17ff1810635afe75b270c3bfdd1bf8fa20f89205','source_plan_sha256':'bc9288f6ef2522e5672ebb4e11ad4350bde30eb3befd80664254080687169f4d','completed_count':99,'planned_count':102,'master_status':'failed'},
        'actual_input':{'pairs':615,'source_plan_sha256':constants['INPUT_PLAN_SHA'],'intake_receipt_sha256':constants['INPUT_RECEIPT_SHA'],'modules_sha256':constants['INPUT_MODULES_SHA'],'helper_sha256':'b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d'},
        'control_pair':{'runner_path':constants['NEW_GATE_PATH'],'runner_sha256':constants['NEW_GATE_SHA'],'result_intake_path':constants['RESULT_INTAKE_PATH'],'result_intake_sha256':constants['RESULT_INTAKE_SHA'],'source_packet_sha256':constants['CONTROL_PACKET_SHA'],'review_sha256':constants['CONTROL_REVIEW_SHA'],'input_helper_is_original_b00':True},
        'unchanged_api':{'cli':['--repo','--bundle','--specification-sha256','--intake','--intake-receipt-relative','--payload-relative','--input-plan-sha256','--intake-receipt-sha256','--modules-sha256','--runner-relative','--out'],'generic_functions':unchanged,'nested_scoped_endpoints':'byte-identical','assembly_records':'byte-identical'},
        'mutation_contract':{'ownership':'Exclusive clean daff checkout; metadata bundle and restored615 intake remain immutable. No source Git index/ref change.','fresh_paths':'All added source/support/evidence/specification/plan paths must not exist, except an exact untracked accepted-input plan copy.','single_tracked_replacement':{'module':constants['DATA4'],'old_sha256':constants['ORIGINAL_DATA4_SHA'],'new_sha256':constants['FACADE_SHA'],'requires_absent_from_actual_accepted_map':True,'backup_before_replacement':True,'temporary_name':'Depth4.lean.partition-v2.new','method':'fresh xb/fsync, exact old/new checks, atomic os.replace, unchanged historical backup'},'unchanged_dependency_files':'Tree4/Production4 are byte-compared with original blocked sources and reused without writing.','all_accepted_sources_preserved':True,'failure_behavior':'Fresh STAGING_STARTED receipt before writes; append actual writes; preserve failure/traceback/partial files; no automatic retry.'},
        'caller_sequence':['Restore exact original615 full bytes in a fresh hosted metadata job; do not run b00.main again to alter its original receipt.','Perform original b00.recovered as required by the reviewed hosted restoration contract.','If including D3, run only the independently reviewed bba/87ff metadata assembly stage, preserving all actual outputs and receipts.','Bind a complete actual source bundle/specification to this reviewed stager; invoke staging once.','Root-owned source maintenance, freezer, transport, wrapper and eventual proof gate are separately reviewed actions.'],
        'unmodified_semantics':['Original runtime, resource limits, toolchain, original input helper and utility, inherited historical_attempts and old evidence/support hashes.','All mathematical definitions/options/endpoints and predicates in the23 emitted literals and unchanged dependencies.','Original full D3 universal D2Inverse, complete78964 interval coverage, original80 leaf provenance and generated predecessor checks.'],
        'not_performed':['No actual executable specification or proof plan created by this preparation.','No stager/import/intake/assembler/gate/compiler/checker/predicate/query execution.','No full615 local restoration, accepted-object scan, root-checkout mutation, catalog run, source freeze, workflow or ref activation.','No new mathematical acceptance; all25/31 selected target sources remain pending strict gates.']
    }
    save('CONTRACT.json',contract)
    required={
        'schema':'e8-native11-foundation-required-spec-fields-v1','status':'INTERFACE_DESCRIPTION_ONLY_NOT_AN_EXECUTABLE_SPECIFICATION',
        'specification_schema':'e8-native11-foundation-source-staging-inputs-v1','source_sha256':code_pin['sha256'],
        'required_top_level':['schema','stager_sha256','exclusive_checkout_ownership','immutable_inputs_during_staging','expected_repo_head','expected_repo_tree','batch_id','control_paths','output_plan_path','branch','base_plan','controls','files','control_source_packet','control_packet_prefix','runner_source','result_intake_source','accepted_input','expected_reused_pairs','native10_anchor','native10_passed_inputs','source_prefix','evidence_prefix','literal_partition','control_pair_review','include_d3_assembly','assembly','expected_target_count','expected_endpoint_count','target_order'],
        'fixed_identity':{'batch_id':'native11_foundation','branch':'e8-native-source/e8-native-0011','expected_repo_head':contract['native10_anchor']['source_commit'],'expected_repo_tree':contract['native10_anchor']['source_tree'],'output_plan_path':'research/ci/e8_prefix_certificate_recovery/native11_source_pins.json','control_paths':{'stager':'research/ci/e8_prefix_certificate_recovery/native11_stage_sources.py','specification':'research/ci/e8_prefix_certificate_recovery/native11_staging_inputs.json','accepted_input':'research/ci/e8_prefix_certificate_recovery/native11_accepted_input_source_pins.json'}},
        'files':'List of exactly {path,sha256,bytes}; complete physical bundle inventory except specification.json, with safe relative paths and no symlink components. All later path fields refer to listed files.',
        'controls':'runner_path/runner_sha256 fixed12a; result_intake_path/result_intake_sha256 fixed ded; intake_path/intake_sha256/utility_path/utility_sha256/runtime/limits exactly originalbc928.',
        'control_packet':'control_packet_prefix/SOURCE_PACKET.json must be exact45957 and all54 declared original member bytes must be listed; runner_source and result_intake_source must be its exact source paths. control_pair_review must be exact6cea.',
        'native10_anchor':'{input_plan,receipt,modules,execution,gate_manifest,failed_target_receipt}: the fixed actual615 three original files plus originalc90 master/c1 manifest/db0 target99; absolute original source paths and hashes remain preserved in their bytes.',
        'literal_partition':'{fixed_profile,profile_evidence_files,emitted_files,emitted_prefix}; fixed_profile is exact420f. profile_evidence_files maps all eight fixed filenames to their listed originals. emitted_files is originalca757 FILES.json. Emitted source/dependency paths are emitted_prefix + original candidate6420 path.',
        'assembly_when_false':'assembly must be null; target count25/endpoints7; no guessed D3 manifests or sources.',
        'assembly_when_true':{'required_fields':['assembler_source','manifest_builder_source','expected_leaves','input_manifest','source_manifest','manifest_build_receipt','sources_prefix'],'semantics':'Exact original87ff, bba and1ce sources; actual bba input_manifest and manifest-build receipt, actual87ff source_manifest and six source files. All bind the actual615 input tuple and original80 accepted leaves. No future hash placeholders.','source_root':'sources_prefix + generated_modules[module].source.path; source_manifest is the actual assembly output manifest.','target_count':31,'endpoint_count':14},
        'actual_input':contract['actual_input'],'not_guessed':['No future assembly output identity','No future source commit/tree/bundle','No future gate result or new accepted count'],'caller_arguments':'All CLI strings refer to the actual fresh hosted job paths; input SHA arguments are the three fixed original615 hashes; --runner-relative is the new12a source path; --out must be fresh and outside repo/bundle/intake.'
    }
    save('REQUIRED_SPEC_FIELDS.json',required)
    save('PREPARATION_OBSERVATIONS.json',{'status':'SOURCE_PREPARATION_ONLY','observations':['Read-only tool calls without an explicit workdir failed before process creation because the inherited default cwd was absent; subsequent explicit-owned-directory reads succeeded.','One native10_anchor source patch was aborted before dispatch by an incoming peer message; no write occurred, and the identical patch was submitted once afterward.'],'stager_or_proof_execution':False})
    members=[]
    for path in sorted(OUT.rglob('*')):
        if path.is_file() and path.name not in ('SOURCE_PACKET.json','PREPARATION_FAILURE.json'):
            raw=path.read_bytes();members.append({'path':path.relative_to(OUT).as_posix(),'sha256':sha(raw),'bytes':len(raw)})
    packet=save('SOURCE_PACKET.json',{'schema':'e8-native11-foundation-staging-source-packet-v1','status':'SOURCE_ONLY_REVIEW_PENDING_HELPER_NOT_INVOKED','source':code_pin,'baseline_sha256':BASE_SHA,'actual_input':contract['actual_input'],'files':members,'file_count':len(members),'new_acceptance_claimed':False,'executable_specification_created':False})
    print(json.dumps({'status':'SOURCE_AND_AST_ONLY_PASS_HELPER_NOT_INVOKED','source':code_pin,'packet':packet,'members':len(members)},sort_keys=True))

if __name__ == '__main__':
    try:
        main()
    except BaseException as error:
        failure=OUT/'PREPARATION_FAILURE.json'
        if not failure.exists():
            failure.write_text(json.dumps({'status':'SOURCE_PREPARATION_FAILED_NO_STAGER_INVOCATION','error':repr(error),'traceback':traceback.format_exc()},indent=2)+'\n')
        raise
