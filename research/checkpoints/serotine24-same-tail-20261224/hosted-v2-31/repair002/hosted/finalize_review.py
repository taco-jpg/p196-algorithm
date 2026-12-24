from pathlib import Path, PurePosixPath
from collections import Counter
import hashlib, json, re

ROOT = '/workspace/scratch/ee28969dc423'
HERE = Path(__file__).resolve().parent
PREFIX = 'research/checkpoints/serotine24-same-tail-20261224/hosted-v2-31/repair002/'
MANIFEST = 'b0651db9ec3270400f6e32dd55059e9eef3b6fd0f7714f7e3c3b75463b17a024'
GATE_COMMIT = '95c50898ffe3509bafe5139d62245be7dca8c8bf'
SOURCE_COMMIT = 'b0bb953f38afa989c0f021d3da674029c9c4381d'
SOURCE_SHA = '8626d8b0e7a87785c296d6db490a3744e2234644b5ba4a5e6853efe4d90b14e5'
GATE_SHA = 'd97263d569355c8d49eada20c32352dc18d24490618bdac5c15f9a6fb6e743b6'
INPUT_SHA = 'a7884d25e9368d58a10624e8d48ec917d5dea21cf8b523d2037249e7e1067d56'
OLD_REVIEW_SHA = '2737256441a083352ae1d8f06ad9b1f6babdada9731b6b5eeb46470e2f2cf88b'
def sha(b): return hashlib.sha256(b).hexdigest()
def check(ok, label):
    if not ok: raise ValueError(label)

raw = Path('/tmp/p196-r24-repair002-review-route-inputs.json').read_bytes()
check(len(raw) == 37719 and sha(raw) == '517fc3944ef24707ecab24c2d196162ede0052b06e78d5b44279c9e76755f84e', 'input identity')
d = json.loads(raw)
check(d['manifest_sha256'] == MANIFEST, 'manifest')
check(d['gate_commit'] == GATE_COMMIT and d['source_checkpoint_commit'] == SOURCE_COMMIT, 'commits')
check(d['all27_gate_bodies_exact_readback'] is True, 'actual readbacks')
check(re.fullmatch('[0-9a-f]{64}', OLD_REVIEW_SHA) is not None, 'old review SHA format')
routes, catalog, sources = d['routes'], d['gate_readback_catalog'], d['source_checkpoint_providers']
check((len(routes), len(catalog), len(sources)) == (41, 26, 1), 'counts')
check(len({r['destination'] for r in routes}) == 41, 'distinct destinations')
providers = {}
for p in catalog:
    q = PurePosixPath(p['path'])
    check(not q.is_absolute() and '..' not in q.parts, 'safe provider')
    check(p['path'] == PREFIX + 'gate/' + p['local_gate_relative_path'], 'gate path')
    check(p['exact_body_readback'] is True and p['bytes'] > 0, 'readback size')
    check(re.fullmatch('[0-9a-f]{64}', p['sha256']) is not None, 'provider SHA')
    check(re.fullmatch('[0-9a-f]{40}', p['git_blob_sha']) is not None, 'Git blob SHA')
    key = (GATE_COMMIT, p['path'])
    check(key not in providers, 'unique provider')
    providers[key] = (p['sha256'], p['bytes'])
s = sources[0]
check(s['commit'] == SOURCE_COMMIT and s['repository'] == 'taco-jpg/p196-algorithm', 'source locator')
check(s['path'] == PREFIX + 'source/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean.txt', 'source path')
check(s['sha256'] == SOURCE_SHA and s['bytes'] == 31154 and s['exact_readback'] is True, 'source bytes')
providers[(s['commit'], s['path'])] = (s['sha256'], s['bytes'])
used = set()
for row in routes:
    q, loc = PurePosixPath(row['destination']), row['locator']
    check(q.is_absolute() and '..' not in q.parts and row['destination'].startswith(ROOT + '/'), 'safe destination')
    check(not row['destination'].endswith('EightBulkCompleteWidthContinuationV2.olean'), 'new object excluded')
    check(not any(x in row['destination'] for x in ['EightBulkWidthTwoPhysicalReturnExclusion', 'EightBulkForcedPrefixInletMismatch']), 'other consumer scopes excluded')
    check(loc['provider'] == 'github_repository' and loc['repository'] == 'taco-jpg/p196-algorithm', 'provider kind')
    q = PurePosixPath(loc['path'])
    check(loc['archive_member_chain'] == [] and not q.is_absolute() and '..' not in q.parts and loc['path'].startswith(PREFIX), 'plain safe provider path')
    key = (loc['commit'], loc['path'])
    check(key in providers and providers[key] == (row['expected_sha256'], row['expected_bytes']), 'exact provider identity')
    used.add(key)
partition = Counter(r['locator']['commit'] for r in routes)
check(partition == {GATE_COMMIT: 39, SOURCE_COMMIT: 2}, 'route partition')
check(len(used) == 23 and sum(x[0] == GATE_COMMIT for x in used) == 22, 'unique used providers')
check({r['destination'] for r in routes if r['locator']['commit'] == SOURCE_COMMIT} == {ROOT + '/completewidth/revisions/v2_compile_repair002/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean', ROOT + '/evidence/continuation_v2_repair002_gate/overlay/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean'}, 'both exact source destinations')
check(any(r['expected_sha256'] == '6058acf89d291e22acb306065f77312abd5e98e3ed9cb59f73ac9791e757e4a2' and r['expected_bytes'] == 5714 for r in routes), 'actual failure log retained')

review = {
 'schema': 'p196-repair002-independent-hosted-source-route-review-v1',
 'status': 'PASS', 'reviewer': '/root/fullwidth_boundary/hosted_artifact_inventory',
 'review_scope': 'SOURCE_ROUTE_REVIEW_ONLY', 'manifest_sha256': MANIFEST,
 'source_sha256': SOURCE_SHA, 'controller_sha256': GATE_SHA, 'input_manifest_sha256': INPUT_SHA,
 'native_processes_launched': 0, 'network_calls_in_finalizer': 0, 'jobs_or_refs_launched': 0,
 'immutable_packet_commit': '3258018750dda084b9cc802148a11ab3dcc1ae9c',
 'immutable_packet_provenance': 'Parent reports all 16 exact publication readbacks. This reviewer checked the frozen packet bytes before publication; no new independent network read is claimed.',
 'source_gate_review_sha256': '4cb79bbf20be0cc6d9b0e08adaf7bff8581acd407232924723b576795235de95',
 'root_cumulative_source_repair_review_sha256': '45183374aac47239268a7cae13bdd4171681b057d7497d42df8ca2b85073d360',
 'host_files': {
  'host_runner.py': {'bytes':13390,'sha256':'11d0b9f79eb0360a82a3b30e7a99b3673bdc070451f4418e14745a74f11e1478'},
  'restore.py': {'bytes':10616,'sha256':'25df0bda964204d1b0378b1b2ded6929cd306c211af31d858b22b0e84c245a5a'},
  'workflow.yml.txt': {'bytes':20726,'sha256':'4b5cd587eb2e1787d417117e234f2f2fdb39bd51517ecd2299e9b249ad2107c1'},
  'artifact_inventory.json': {'bytes':20614,'sha256':'f810e1bcbb5454317c5caf7857c3c059f46f0b6a75a88f60de9fa8f3b6e454b9'},
  'input_byte_locators.json': {'bytes':381301,'sha256':'ab7281010a3e3087c7bfe3545a2aae7b00c11f95ea50b8f981af6a755750df74'},
  'checkpoint_restore_map.json': {'bytes':120700,'sha256':'cbfa75b66af6b8494b07c8becee4ba57f7cf47c9b1b9cfb83eef62c5fa23585e'}},
 'previous_actual_packet': {'run_id':51667654234,'host_manifest_sha256':'5ce593f21b4c87649cfb0bca73b6a71f897648013aa3cc1afee8a3c33e2caf66','hosted_review_sha256':OLD_REVIEW_SHA,'restore_receipt_sha256':'53a21d76b56a3fd72da15b29bdbeeac0cd0b1319f20a0fa2a699e3812f84ea04','restore_receipt_status':'RESTORED_AND_SOURCE_PREFLIGHT_PASS','restore_file_count':376},
 'checks_completed_before_executor_reset': {
  'current_manifest_and_all_six_host_file_hashes_and_sizes_exact': True,
  'previous_packet_hashes_and_actual_root_review_bindings_exact': True,
  'whole_wrapper_equal_after_exactly_four_global_binding_replacements': True,
  'all_wrapper_function_definitions_byte_identical': True,
  'whole_restorer_equal_except_allowlist_and_66_to_107_376_to_417_counts': True,
  'runtime_download_extraction_restore_file_functions_byte_identical': True,
  'artifact_inventory_byte_identical': True,
  'whole_workflow_equal_after_exactly_two_packet_path_replacements': True,
  'all_43_previous_gate_function_definitions_byte_identical': True,
  'source_31154_bytes_exact_and_31_endpoints_unchanged': True,
  'all_155_accepted_pair_identities_unchanged': True,
  'all_310_accepted_provider_hash_size_locator_identities_unchanged': True,
  'all_310_previous_destinations_backed_by_actual_restore_receipt': True,
  'all_310_new_destination_and_input_manifest_bindings_exact': True,
  'all_66_previous_additional_hash_size_locator_tuples_retained_and_backed_by_actual_restore_receipt': True,
  'all_417_destinations_unique': True,
  'exact_six_commit_allowlist_checked': True,
  'all_26_hashed_gate_readback_records_matched_actual_provider_bytes_by_sha256_size_and_git_blob_sha1': True,
  'checkpoint_json_not_used_as_required_restore_provider': True,
  'new_target_olean_absent': True,
  'review_subprocess_Popen_run_and_urlopen_blocked': True},
 'final_route_reconciliation': {
  'status':'PASS','completion_input_bytes':len(raw),'completion_input_sha256':sha(raw),
  'gate_readback_export_sha256':'c863a30f871cc711be79d72c365d27f45e12152f5987c3d5bfa45d57ba089c19',
  'added_routes':41,'unique_destinations':41,'gate_routes':39,'gate_unique_used_providers':22,'source_routes':2,'source_unique_used_providers':1,
  'all_41_route_sizes_and_sha256_match_exact_immutable_provider_records':True,
  'all_paths_safe_and_in_expected_scope':True,'actual_failure_log_preserved':True,
  'new_target_object_and_future_consumer_scopes_excluded':True,'finalizer_sha256':sha(Path(__file__).read_bytes())},
 'scope': {'targets':1,'endpoints':31,'accepted_pairs':155,'accepted_overlay_files':310,'additional_restore_files':107,'total_restore_destinations':417,'sequential_native_stages':13,'memory_bytes_per_stage':3221225472,'cpu_seconds_per_stage':1200,'wall_seconds_per_stage':1200,'threads':1},
 'workflow_checks_completed_before_executor_reset': {
  'single_ubuntu_24_04_job':True,'single_exact_branch_and_activation_path_push_trigger':True,'read_only_contents_and_actions_permissions':True,
  'thirteen_success_guarded_native_steps_with_23_minute_outer_timeout':True,'fifteen_always_guarded_preservation_uploads':True,'always_guarded_final_collection':True,'actions_pinned_to_40_hex_commits':True,'no_old_workflow_in_packet':True},
 'current_destination_files_verified':False,
 'pre_reset_additional_destination_survey':{'matched':42,'absent':65,'mismatched':0},
 'current_filesystem_wrapper_check_executed':False,
 'limitations':[
  'The executor reset after the listed byte, code, workflow 和 prior-receipt checks. The final 41-route reconciliation used preserved exact publication records.',
  'No claim that all 417 destinations or the runtime are presently materialized. Actual prior restoration supports unchanged 376 identities; added 41 routes match exact immutable provider records.',
  'PASS covers source-route review only. Native Lean acceptance 和 dispatch authorization are separate. Fresh restoration checks, actual lane exclusivity 和 all 13 native stages remain execution requirements.'],
 'defects':[]}
out = (json.dumps(review, ensure_ascii=False, indent=2, sort_keys=True)+'\n').encode()
paths = [HERE/'hosted_review.json',Path(ROOT)/'evidence/hosted_v2_repair002/hosted_review.json']
for p in paths:
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes(out)
    check(p.read_bytes()==out,'review exact readback')
print(json.dumps({'status':'PASS_SOURCE_ROUTE_REVIEW_ONLY','review_sha256':sha(out),'review_bytes':len(out),'paths':[str(p) for p in paths],'finalizer_sha256':sha(Path(__file__).read_bytes())},indent=2))
