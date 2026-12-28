from pathlib import Path
import ast, base64, gzip, hashlib, json, shutil

r = Path(__file__).resolve().parent
m = 'UpperTenLowerReturnInterior'
parent = Path('/home/agent/uniform-upper-ten-small-phase-successor-0001')
earlier = Path('/home/agent/uniform-upper-ten-eleven-zero-small-return-0001')

def fp(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'mode': '100644'}

def write(n, x):
    p = r / n
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(x, indent=2, ensure_ascii=False)+'\n')

v = json.loads((r / 'LEAN_VERIFICATION.json').read_text())
assert v['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert len(v['stages']) == v['native_processes_started'] == 3
(r / 'reference').mkdir(exist_ok=True)
for old, new in [
    ('UpperTenSmallPhaseSuccessor.lean', 'Parent.lean'),
    ('UpperTenSmallPhaseSuccessorAudit.lean', 'ParentAudit.lean'),
    ('LEAN_VERIFICATION.json', 'Parent_LEAN_VERIFICATION.json'),
    ('PUBLIC_INTERFACES.json', 'Parent_PUBLIC_INTERFACES.json'),
    ('PUBLICATION.json', 'Parent_PUBLICATION.json'),
    ('CURRENT_FINAL_STATUS.json', 'Parent_CURRENT_FINAL_STATUS.json'),
    ('CURRENT_STATUS.json', 'Parent_HISTORICAL_CURRENT_STATUS.json'),
    ('CUMULATIVE_EXECUTION_LEDGER.json', 'Parent_CUMULATIVE_EXECUTION_LEDGER.json'),
    ('INPUT_OBJECT_BINDINGS.json', 'Parent_INPUT_OBJECT_BINDINGS.json'),
    ('readback/SOURCE_READBACK.json', 'Parent_SOURCE_READBACK.json')]:
    shutil.copyfile(parent / old, r / 'reference' / new)
for old in ['ACCEPTED63_OBJECTS.json', 'ROOT_NATIVE_ACCEPTANCE.json']:
    shutil.copyfile(earlier / 'reference' / old, r / 'reference' / old)
shutil.copytree(earlier / 'reference/accepted_profiles', r / 'reference/accepted_profiles', dirs_exist_ok=True)

pub = json.loads((parent / 'PUBLICATION.json').read_text())
references = [{'label': 'Parent', 'source': 'reference/Parent.lean', 'audit': 'reference/ParentAudit.lean', 'record': 'reference/Parent_LEAN_VERIFICATION.json', 'immutable_commit': pub['candidate']['commit'], 'readback_commit': pub['readback']['commit'], 'expected_status': 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT', 'qualification': 'The complete parent conclusion and exact object are reused. No parent native stage or historical suite is repeated.'}]
copies = ['row_bit', 'row_high', 'row_low', 'row_ng', 'row_grow']
write('SOURCE_PROVENANCE.json', {'schema': 1, 'author': 'uniform_gluing', 'references': references, 'exact_private_copies': [{'name': n, 'source': 'reference/Parent.lean'} for n in copies], 'reused_public_apis': ['same_u26_nine_one_fourteen_upper_ten_small_phase_successor', 'two_nongrowth_profile_adjacent'], 'source': v['source'], 'audit': v['audit'], 'source_role': 'Parent-authorized actual51 terminal-lower continuation. The original17 attachment is separately owned by audit_existing; the Q9 StateFrame lane remains paused.', 'parent_conclusion': 'PARENT_CONCLUSION_PRESERVATION.json', 'public_interfaces': 'PUBLIC_INTERFACES.json', 'literal_expansion': 'LITERAL_TYPE_EXPANSION.json'})
write('PARENT_CURRENT_RESOLUTION.json', {'schema': 1, 'status': 'EXACT_PARENT_THREEPASS_AND_PUBLICATION_RESOLVED', 'candidate': pub['candidate'], 'readback': pub['readback'], 'parent_source': v and fp((parent/'UpperTenSmallPhaseSuccessor.lean').read_bytes()), 'parent_object': json.loads((parent/'LEAN_VERIFICATION.json').read_text())['object'], 'complete_parent_receipt': fp((r/'reference/Parent_LEAN_VERIFICATION.json').read_bytes()), 'complete_parent_readback': fp((r/'reference/Parent_SOURCE_READBACK.json').read_bytes()), 'historical_pending_documents_preserved': ['DRAFT_FREEZE.json', 'SCOPE_PREPARATION.json', 'PARENT_CONCLUSION_PRESERVATION.json', 'PREPARED_STRUCTURE_REPORT.json'], 'qualification': 'Their pending-parent, zero-launch and uncompiled fields record the earlier preparation time. This resolution and the actual current verification supersede them without rewriting their frozen bodies.', 'parent_cumulative_native_seconds': 403.47885593100364, 'parent_native_processes': 9, 'parent_zero_native_dispatcher_failures': 1, 'parent_history_is_not_current_component_cost': True})

scope = 'Same original51 UpperTen history and entire parent conclusion. Under P30=10, Q30=11, U32=16, Q32=10 and U34=0, prove 37<V; Q35=16 and U36=11 imply U37 is not 2. If the retained lower mismatch holds at A36, its actual successor is either Matched A37 at base 1..8 with P37=base+10 and U37=base+2, or LowerMismatch A37 with P37=9 and U37=10 or 11. No added public premise. The generic parent terminal alternative remains valid outside this actual-history join.'
write('RESULT_AND_SCOPE.json', {'schema': 1, 'module': m, 'status': v['status'], 'scope': scope, 'source': v['source'], 'audit': v['audit'], 'object': v['object'], 'stages': v['stages'], 'axioms': v['axioms'], 'failed_attempts': [], 'actual_processes': 3, 'actual_wrapper_attempts': 1, 'data_preparation_failures': [{'path': 'PREPARATION_PERMISSION_SELECTOR_FAILURE.json', 'native_processes': 0}], 'native_cumulative_stage_seconds': v['cumulative_native_stage_seconds'], 'current_independent_review': None, 'accepted_global_pool_change': 0, 'full_original196_endpoint_compiled': False, 'P196': 'UNDECIDED', 'outside_current_checked_scope': ['FOLLOWING_LOWER_BOUNDARY_DRAFT.lean.txt', 'FOLLOWING_LOWER_PREPARATION.json']})
write('CUMULATIVE_EXECUTION_LEDGER.json', {'schema': 1, 'current_component': m, 'actual_wrapper_attempts': 1, 'actual_native_processes': 3, 'stages': v['stages'], 'native_cumulative_stage_seconds': sum(s['seconds'] for s in v['stages']), 'child_user_seconds': sum(s['child_cpu']['user_seconds_delta'] for s in v['stages']), 'child_system_seconds': sum(s['child_cpu']['system_seconds_delta'] for s in v['stages']), 'data_preparation_failure': {'path': 'PREPARATION_PERMISSION_SELECTOR_FAILURE.json', 'native_processes': 0}, 'parent_cost_separate': {'native_processes': 9, 'seconds': 403.47885593100364, 'zero_native_dispatcher_failure': 1}, 'accepted_stage_reruns': 0, 'observed_cause_of_parent_stalls': 'UNESTABLISHED'})
raw = (r / (m+'.olean')).read_bytes()
assert fp(raw) == v['object']
packed = gzip.compress(raw, mtime=0)
carrier = m+'.olean.gz.b64.txt'
text = base64.b64encode(packed).decode()+'\n'
(r/carrier).write_text(text)
write('OBJECT_ENCODING.json', {'schema': 1, 'encoding': 'gzip-base64', 'path': carrier, 'text_carrier': fp(text.encode()), 'compressed': fp(packed), 'object': fp(raw), 'decompression_limit_bytes': len(raw)})
deps = json.loads((r/'INPUT_OBJECT_BINDINGS.json').read_text())
write('DEPENDENCY_OBJECTS.json', deps)
write('SAVED_DATA_LINEAGE.json', {'schema': 1, 'input_count': len(deps), 'accepted_profile_sources': {str(p.relative_to(r)): fp(p.read_bytes()) for p in sorted((r/'reference/accepted_profiles').rglob('*.lean'))}, 'exact_input_manifest': fp((r/'INPUT_OBJECT_BINDINGS.json').read_bytes()), 'first_run_preparation': fp((r/'FIRST_RUN_PREPARATION.json').read_bytes()), 'strict_driver_delta': fp((r/'STREAMING_RUNNER_DELTA.json').read_bytes()), 'current_native_record': fp((r/'LEAN_VERIFICATION.json').read_bytes()), 'source_unchanged_from_draft': True, 'audit_unchanged_from_draft': True})
(r/'README.md').write_text('# Upper-ten lower-return interior\n\n'+scope+'\n\nThe first strict compilation, official replay and fully expanded literal audit all passed, in 32.289142480, 2.439942837 and 23.088247050 seconds. All 58 dependency objects, source/audit bytes and their exact module paths were preserved. The full timing and child-CPU ledger is retained. No accepted source or parent stage was rerun. A data-only preparation assertion incorrectly assumed every input had permission 0644; the exact accepted Profiles object has permission 0444. That failure, its original preparation script and the corrected per-object permission check are preserved. No native process ran during that failure.\n\nThe frozen draft and earlier text-only structure report retain their historical pending-parent and uncompiled language. PARENT_CURRENT_RESOLUTION.json binds the now-complete parent success, publication and whole readback. The current LEAN_VERIFICATION.json is operative. The separate following-lower draft is uncompiled and outside this result. No original17 consumer compilation, independent review or global pool admission is inferred. P196 remains UNDECIDED.\n')
excluded = {m+'.olean', 'PUBLICATION_BUNDLE.json', 'PUBLICATION.json', 'PUBLICATION_PROGRESS.json', 'OFFLINE_SEAL.json', 'AUTHOR_DATA_CHECKS.json', 'AUTHOR_DATA_INPUT_RECIPE.json'}
paths = sorted(str(p.relative_to(r)) for p in r.rglob('*') if p.is_file() and p.name not in excluded and 'readback' not in p.parts and '__pycache__' not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json', {'schema': 1, 'paths': paths, 'entrypoint': 'AUTHOR_DATA_CHECKER.py', 'invocation': 'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json', 'scope': 'Pure saved DATA only. No native, provider, original collection or historical checker execution.'})
print(json.dumps({'module': m, 'source': v['source'], 'audit': v['audit'], 'input_objects': len(deps), 'recipe_paths': len(paths)}))
