#!/usr/bin/env python3
"""Independent text/hash/AST review. Never import or call the controller or intake."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import re
import textwrap

ROOT = Path('/workspace/scratch/ffba608bf883')
ASSEMBLY = ROOT/'provenance/completion36_assembly'
FINAL = ASSEMBLY/'controller/final'
SOURCE = ASSEMBLY/'frozen'
PREP = ROOT/'p196-runtime/accepted501-preparation'
INTAKE = PREP/'frozen'
OUT = Path(__file__).resolve().parent
PREFIX = 'research/checkpoints/ffba-left-tail-verified52/'
SOURCE_PREFIX = PREFIX+'completion36-source-20261224/'
INTAKE_PREFIX = PREFIX+'accepted501-intake-controls-20261224/'
CONTROL_PREFIX = PREFIX+'completion36-hosted-20261224/'
DOWNLOADER = ROOT/'p196-runtime/root35/controller35_static_checkout'/PREFIX/'accepted222-artifact-inventory-preparation-20261224/inventory.py'

checks = []
inputs = {}
def check(name, condition, detail=None):
    row = {'name':name, 'pass':bool(condition)}
    if detail is not None:
        row['detail'] = detail
    checks.append(row)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def read(path):
    raw = path.read_bytes()
    inputs[str(path)] = {'sha256':sha(raw), 'bytes':len(raw)}
    return raw
def doc(path):
    return json.loads(read(path))
def functions(raw):
    return {node.name:node for node in ast.parse(raw).body if isinstance(node, ast.FunctionDef)}
def constants(raw):
    values = {}
    for node in ast.parse(raw).body:
        if not isinstance(node, ast.Assign) or len(node.targets) != 1:
            continue
        target, value = node.targets[0], node.value
        try:
            if (isinstance(value, ast.Call) and isinstance(value.func, ast.Attribute)
                    and isinstance(value.func.value, ast.Name)
                    and value.func.value.id == 'json' and value.func.attr == 'loads'
                    and len(value.args) == 1 and not value.keywords):
                parsed = json.loads(ast.literal_eval(value.args[0]))
            else:
                parsed = ast.literal_eval(value)
        except (ValueError, TypeError, SyntaxError):
            continue
        if isinstance(target, ast.Name):
            values[target.id] = parsed
        elif isinstance(target, ast.Tuple):
            values.update((item.id, val) for item, val in zip(target.elts, parsed)
                          if isinstance(item, ast.Name))
    return values
def node_text(raw, node):
    return ast.get_source_segment(raw.decode(), node)

control = doc(FINAL/'control_manifest.json')
source_rows = doc(ASSEMBLY/'publication_staging/all_file_bindings.json')
intake_binding = doc(PREP/'publication_binding.json')
intake_rows = intake_binding['files']
source_binding = doc(FINAL/'source_tree_binding.json')
source_map = {SOURCE_PREFIX+r['path']:r for r in source_rows}
intake_map = {r['path']:r for r in intake_rows}
control_rows = control['files']
control_map = {r['path']:r for r in control_rows}
check('control_unique_1966_paths', len(control_rows)==len(control_map)==1966)
check('source_952_paths', len(source_map)==952)
check('intake_1004_paths', len(intake_map)==1004)
check('source_plus_intake_all_present', set(source_map)|set(intake_map) <= set(control_map))
partition = {'source':0, 'intake':0, 'controls':0, 'downloader':0}
for row in control_rows:
    name = row['path']
    if name.startswith(SOURCE_PREFIX):
        path = SOURCE/name[len(SOURCE_PREFIX):]
        expected = source_map[name]
        partition['source'] += 1
        check('published_source_pin/'+name, row['sha256']==expected['sha256']
              and row['bytes']==expected['utf8_bytes'])
    elif name.startswith(INTAKE_PREFIX):
        path = INTAKE/name[len(INTAKE_PREFIX):]
        expected = intake_map[name]
        partition['intake'] += 1
        check('published_intake_identity/'+name, row['sha256']==expected['sha256']
              and row['bytes']==expected['bytes'])
    elif name.startswith(CONTROL_PREFIX):
        path = FINAL/name[len(CONTROL_PREFIX):]
        partition['controls'] += 1
    else:
        path = DOWNLOADER
        partition['downloader'] += 1
        check('single_downloader_path', name == PREFIX+'accepted222-artifact-inventory-preparation-20261224/inventory.py')
    raw = read(path)
    check('actual_local_pin/'+name, sha(raw)==row['sha256'] and len(raw)==row['bytes'])
check('exact_execution_partition', partition == {'source':952,'intake':1004,'controls':9,'downloader':1})
check('control_scope', (control['accepted_pairs'],control['new_modules'],control['new_endpoint_audits'])==(501,24,61))
check('zero_old_proofs_and_queries', all(control[k]==0 for k in ['accepted_source_compilations','accepted_object_replays','new_queries']) and control['p196_decided'] is False)

manifest = doc(SOURCE/'manifest.json')
registry = doc(SOURCE/'registry.json')
aggregate = doc(FINAL/'source_interface_review.json')
handoff = doc(INTAKE/'handoff.json')
core = doc(INTAKE/'accepted501_core.json')
review = doc(FINAL/'intake_independent_review.json')
inner = doc(FINAL/'intake_independent_review_inner.json')
runner_raw = read(FINAL/'completion36_runner.py')
runner = constants(runner_raw)
runner_functions = functions(runner_raw)
check('runner_source_context', runner['ACCEPTED_CONTEXT']==manifest['accepted_context']==aggregate['accepted_context']==source_binding['accepted_context'])
check('runner_target_scope', runner['TARGET_SCOPE']==manifest['scope']==aggregate['scope']==source_binding['scope'])
check('complete_reviewed_targets', runner['REVIEWED_TARGET_ROWS']==manifest['targets']==source_binding['targets'])
check('source_projection', [{k:r[k] for k in ['module','source_path','target_source_path','source_sha256','source_utf8_bytes','imports','endpoints']} for r in manifest['targets']]==aggregate['source_bindings'])
check('source_binding_full_rows_include_provenance', source_binding['source_bindings']==manifest['targets'])
check('source_revision', manifest['source_revision']==aggregate['source_revision']==2)
check('source_core', manifest['accepted501_core_sha256']==source_binding['accepted501_core_sha256']==sha(read(INTAKE/'accepted501_core.json')))
check('source_digest_constants', runner['MANIFEST_SHA']==sha(read(SOURCE/'manifest.json')) and runner['REGISTRY_SHA']==sha(read(SOURCE/'registry.json')) and runner['SOURCE_REVIEW_SHA']==sha(read(FINAL/'source_interface_review.json')) and runner['SOURCE_TREE_BINDING_SHA']==sha(read(FINAL/'source_tree_binding.json')))
check('runner_counts', (runner['ACCEPTED_COUNT'],runner['NEW_MODULES'],runner['NEW_ENDPOINTS'])==(501,24,61))
accepted = {r['module']:r for r in core['pairs']}
selected = manifest['targets']
selected_names = {r['module'] for r in selected}
check('501_unique_pairs', len(core['pairs'])==len(accepted)==501)
check('24_targets_exclude_accepted', len(selected)==len(selected_names)==24 and not selected_names.intersection(accepted))
names = set(accepted)
all_endpoints = []
for row in selected:
    check('ordered_imports/'+row['module'], all(not d.startswith('P196.') or d in names for d in row['imports']))
    check('target_paths/'+row['module'], row['target_source_path']==row['module'].replace('.','/')+'.lean' and row['source_path']=='source_text/'+row['target_source_path']+'.txt')
    names.add(row['module'])
    all_endpoints += row['endpoints']
check('61_unique_endpoints', len(all_endpoints)==len(set(all_endpoints))==61)
check('registry_complete', registry=={'Completion36':{'modules':[r['module'] for r in selected], 'endpoints':all_endpoints,'endpoint_modules':{e:r['module'] for r in selected for e in r['endpoints']}}})
direct = manifest['accepted_direct_dependencies']
check('13_direct_tuple_list', len(direct)==13 and direct==aggregate['accepted_direct_dependencies']==source_binding['accepted_direct_dependencies'])
for row in direct:
    check('accepted_direct_tuple/'+row['module'], row['module'] in accepted and all(row[k]==accepted[row['module']][k] for k in ['module','source_sha256','object_sha256','imports']))
needed={d for row in selected for d in row['imports'] if d in accepted}
check('exact_direct_dependency_set', needed=={r['module'] for r in direct})
used={d for row in selected for d in row['imports'] if d in selected_names}
roots=selected_names-used
check('five_terminal_roots', roots==set(source_binding['new_registry_roots'])==set(aggregate['source_packet']['roots']) and len(roots)==5)
check('source_actual_identity', source_binding['source_commit']=='7c61adde354870df2fa8e51a4b95f0d8fb5fc748' and source_binding['source_tree']=='b6374474067ebf0e8f449fa3f307ceb53e5443cb' and source_binding['source_subtree']=='9c7747b51b2baef811ae4e9fd6189955d96d5640' and source_binding['parents']==['cabcae1a481ac31387b957c66f718aa6b26928e5'] and source_binding['base_tree']=='53b7eb0a94976bcd4c5c65b5f071ec7a676b6c84')
check('source_actual_status', source_binding['status']=='ALL952_EXACT_ACTUAL_TREE_BINDINGS_PASS' and source_binding['source_packet_file_count']==952 and source_binding['source_packet_utf8_bytes']==13769288)
check('source_actual_rowset', {r['path'] for r in source_binding['actual_tree_file_readbacks']}==set(source_map))
for row in source_binding['actual_tree_file_readbacks']:
    expected=source_map[row['path']]
    check('source_tree_binding/'+row['path'], row['exact'] is True and row['source_sha256']==expected['sha256'] and row['utf8_bytes']==expected['utf8_bytes'] and row['git_blob_sha']==expected['git_blob_sha'])
check('source_no_execution', source_binding['all_selected_proof_checks']=='PENDING' and source_binding['branch_or_ref_updated'] is False and source_binding['source_frozen_bytes_modified'] is False and all(source_binding[k]==0 for k in ['accepted_modules_selected','compiler_calls','checker_calls','numeric_queries','intake_calls','accepted_object_reads','accepted_proof_reruns']))
check('intake_actual_parent', intake_binding['commit']=='cabcae1a481ac31387b957c66f718aa6b26928e5' and intake_binding['tree']=='53b7eb0a94976bcd4c5c65b5f071ec7a676b6c84' and intake_binding['subtree']=='eb4e0efdf4e5ef08926f56e58c65fa94b6c27669')
check('standard_review_exact_sha', sha(read(FINAL/'intake_independent_review.json'))==runner['INTAKE_REVIEW_SHA']=='8b3c0642425957b166aa1ff5b7d936f40098a2ecf23c4b93920bee12b742382c')
check('standard_review_status', review['status']=='PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA')
check('standard_review_pins', review['pins']==handoff['pins'])
check('standard_review_original_evidence', review['original_evidence']==handoff['original_evidence'])
check('standard_review_inner_document', review['inner_review_document']==inner and sha(read(FINAL/'intake_independent_review_inner.json'))=='44dbc4a4246cfab0f93280522e9003d90d0f9589a9b922d480f93fc44b47cf41')
check('standard_review_adapter_binding', review['pins']['intake_adapter_sha256']==runner['INTAKE_ADAPTER_SHA']==sha(read(INTAKE/'intake_reuse501.py')))
check('standard_review_config_binding', review['pins']['config_sha256']==sha(read(INTAKE/'cohort_binding.json')))
check('standard_review_core_binding', review['pins']['accepted501_core_sha256']==sha(read(INTAKE/'accepted501_core.json')))
check('standard_review_original_binding', review['pins']['original_bindings_sha256']==sha(read(INTAKE/'original_completion35_bindings.json'))=='d09bdad80832015b913fd8dea0dc1172ee7bd391f2a50cc8146eb9e2b8f613fb')
check('standard_review_prior_gate', review['original_evidence']['gate_sha256']=='ef4491c5587ffdd19d157fe715fcfc81e1e99d5a4e68d742aa179c604b7ad3ca')
check('standard_review_no_activation', review['activation_authorized'] is False)

base13_raw=read(FINAL/'baseline_completion13_runner.py')
base35_raw=read(ASSEMBLY/'controller/baseline35/completion35_runner.py')
check('baseline13_hash', sha(base13_raw)=='f664c639f425d97457f018170acaa4de89ee6f1e1152b20b872f8079170e2b45')
base13,base35=functions(base13_raw),functions(base35_raw)
check('unchanged_controller_function_set', set(base13)==set(base35)==set(runner_functions))
for name in ['gate_targets','read_plan','main']:
    check('protected_AST/'+name, ast.dump(base13[name],include_attributes=False)==ast.dump(base35[name],include_attributes=False)==ast.dump(runner_functions[name],include_attributes=False))
check('prepare_mechanism_only_parser_identifier_changed', node_text(base35_raw,base35['prepare']).replace('p196_completion35_parser','p196_completion36_parser')==node_text(runner_raw,runner_functions['prepare']))

workflow_raw=read(FINAL/'workflow.yml.txt')
workflow=workflow_raw.decode()
validator_raw=read(FINAL/'validate_static.py')
vf=functions(validator_raw)
inverse=vf['original_workflow_from_exact_optional']
suffix=next(ast.literal_eval(n.value) for n in inverse.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='suffix' for t in n.targets))
check('optional_suffix_exact_hash', sha(suffix.encode())=='388da1daa621b26c8cd0f95e42a56df6670f6e61adaa9178a948991e3d406cff')
check('optional_suffix_exact_bytes', workflow.endswith(suffix))
prefix=workflow[:-len(suffix)]
marker='      - name: Save original closure and all proof and failure records\n'
identifier='        id: original_proof_artifact\n'
check('one_original_upload_identifier', prefix.count(marker+identifier)==prefix.count(identifier)==1)
base_workflow=prefix.replace(marker+identifier,marker)
delta=doc(FINAL/'final_binding_delta.json')
check('optional_inverse_hash', sha(base_workflow.encode())==delta['final_hashes']['base_workflow']=='623c024b0d5232ad693e0c42f4a88801941fb6cb81eee4ce00c14b45ea2e7ee7')
check('optional_only_continue_on_error', 'continue-on-error' not in base_workflow and workflow.count('continue-on-error: true')==2)
check('only_postproof_optional_steps', suffix.count('      - name: ')==2 and 'steps.original_proof_artifact.outcome == \'success\'' in suffix and 'steps.optional_runtime_export.outcome != \'skipped\'' in suffix)
check('full_base_failure_preservation', base_workflow.count('        if: always()\n')==2 and 'BEGIN_FULL_RECEIPT ' in base_workflow and 'END_FULL_RECEIPT ' in base_workflow and 'FAILED_AND_BLOCKED_NOT_ACCEPTED' in base_workflow)
check('compression6_original_only', base_workflow.count('compression-level: 6')==1 and 'compression-level: 0' not in base_workflow and suffix.count('compression-level: 0')==1)
check('branch_push_only', "'on':\n  push:\n    branches:\n      - research/ffba-completion36-20261224\n" in workflow and 'workflow_dispatch' not in workflow and 'pull_request:' not in workflow)
check('read_only_token_and_no_checkout_credentials', 'permissions:\n  contents: read\n  actions: read\n' in workflow and '          persist-credentials: false\n' in workflow)
check('noncancelling_concurrency', 'concurrency:\n  group: ffba-completion36\n  cancel-in-progress: false\n' in workflow)
check('blocking_check_order', workflow.index('Validate all actual checkout inputs')<workflow.index('Validate the exact source and controller interfaces before intake')<workflow.index('Download the original partially successful completion35 artifact')<workflow.index('Install the pinned Lean toolchain')<workflow.index('Build only the official pinned checker tool')<workflow.index('Reuse501 original accepted pairs')<workflow.index('Verify24 new modules and61 endpoints')<workflow.index('Preserve every original and new individual outcome')<workflow.index('Save original closure and all proof and failure records')<workflow.index('Export existing pinned runtime'))
check('preserved_limits', all(v in workflow for v in ['timeout-minutes: 360','timeout-minutes: 330','timeout-minutes: 20','ulimit -v 8388608','ulimit -t 1200',"LEAN_NUM_THREADS: '1'","KERNEL_REPLAY_JOBS: '1'","KERNEL_REPLAY_BATCH_SIZE: '1'"]))
check('exact_original_archive', '"id":17855232578,"size_in_bytes":541178142,"sha256":"ea9295528ce3d92458a297970f12b2c38cf4d89a51083725ea66362c3deacc6a"' in workflow)
check('no_new_carrier_identity', '17859330970' not in workflow and '51812614975' not in workflow)
check('pinned_downloader', sha(read(DOWNLOADER))=='904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb')
check('bounded_installer_retry', '--retry 4 --retry-delay 2 --retry-max-time 90 --connect-timeout 15 --max-time 60' in workflow)
check('pinned_toolchain_checker', 'leanprover/lean4:v4.19.0' in workflow and workflow.count('e11f65c651edd58d68ba260015d2bfde5102cd7f')==2)
check('strict_subprocess_gate_exits', workflow.count('],check=True)')==2 and 'set -euo pipefail' in workflow)
check('original_upload_error_and_retention', '          if-no-files-found: error\n' in base_workflow and base_workflow.count('          retention-days: 90\n')==1)
blocks=[]
for found in re.finditer(r"(?m)^([ ]+)python3 - <<'PY'\n",base_workflow):
    indent=found.group(1);end=base_workflow.find('\n'+indent+'PY',found.end())
    if end<0:
        check('complete_workflow_heredoc',False);continue
    embedded=textwrap.dedent(base_workflow[found.end():end])
    ast.parse(embedded);blocks.append(embedded)
check('five_workflow_python_blocks_ast_only',len(blocks)==5)
check('control_manifest_outer_hash',sha(read(FINAL/'control_manifest.json')) in blocks[0])
check('static_validator_process_blockers', all('"'+v+'"' in validator_raw.decode() for v in ['Popen','run','call','check_call','check_output']) and 'module.intake_adapter.prepare=prohibited' in validator_raw.decode() and 'module.intake_adapter.read_intake=prohibited' in validator_raw.decode() and 'module.prepare=module.read_plan=module.gate_targets=prohibited' in validator_raw.decode())
check('static_preserves_1966_and_1004', '==1966' in validator_raw.decode() and 'assert len(intake_rows)==1004' in validator_raw.decode())
check('static_limits_literal', '"address_space_bytes":8589934592,"cpu_seconds":1200,"lean_threads":1,"wall_seconds":1200' in validator_raw.decode())
exporter=read(FINAL/'optional_toolkit/export_existing_runtime.py')
check('exporter_exact_adopted_source',sha(exporter)=='145d6c4577377b953ba733b0f64c4ec275156b47b439e08ae73d0bdc1be5feeb')
check('optional_no_proof_tool_execution_imports',not any(isinstance(n,(ast.Import,ast.ImportFrom)) and any(a.name.split('.')[0]=='subprocess' for a in n.names) for n in ast.walk(ast.parse(exporter))))
check('optional_terminal_and_saved_artifact_guard', all(t in exporter.decode() for t in ['SKIPPED_NO_SAVED_TERMINAL_PROOF_ARTIFACT','SKIPPED_GATE_NOT_TERMINAL','Gate/plan binding mismatch','Installed Lean hash mismatch','Built checker hash mismatch','Symlink escapes its allowlisted runtime root','os.O_NOFOLLOW']))

base35_workflow=read(ASSEMBLY/'controller/baseline35/workflow.yml.txt').decode()
(OUT/'workflow_vs_original35.diff').write_text(''.join(difflib.unified_diff(base35_workflow.splitlines(keepends=True),base_workflow.splitlines(keepends=True),fromfile='original35/workflow.yml.txt',tofile='completion36/workflow.after_exact_optional_inverse.yml')))
(OUT/'workflow_after_exact_optional_inverse.yml').write_text(base_workflow)
report={'schema':'p196-completion36-independent-integration-static-checks/v1',
        'status':'PASS' if all(r['pass'] for r in checks) else 'FAIL',
        'scope':'Exact final source/controller/workflow/review integration; no independent re-review of author-owned501 intake semantics.',
        'checks':checks,'passed':sum(r['pass'] for r in checks),'failed':sum(not r['pass'] for r in checks),
        'execution_partition':partition,'input_bindings':inputs,
        'execution_kind':'NATIVE_STDLIB_TEXT_HASH_JSON_AST_ONLY',
        'controller_imports':0,'adapter_imports':0,'full_static_validator_executions':0,
        'accepted_rows_calls':0,'prepare_calls':0,'read_intake_calls':0,'archive_reads':0,
        'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'ref_updates':0,
        'immutable_controller_binding':'PENDING_SEPARATE_POSTPUBLICATION_READONLY_BINDING'}
(OUT/'checks.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'passed':report['passed'],'failed':report['failed'],'failures':[r for r in checks if not r['pass']]}))
raise SystemExit(0 if not report['failed'] else 1)
