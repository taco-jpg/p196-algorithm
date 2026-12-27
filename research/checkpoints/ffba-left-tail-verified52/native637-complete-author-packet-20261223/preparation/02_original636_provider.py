from common import *

provider = O / 'provider'
oldspec = load(B / 'provider/copy635_spec.json')
spec = copy.deepcopy(oldspec)
artifact = load(I / 'retained_artifact_metadata.json')
acc = load(I / 'acceptance.json')
scope = load(O / 'controls/root_authority/ROOT_SCOPE.json')
ck('raw original636 artifact metadata', artifact['id'] == ARTIFACT_ID and artifact['size_in_bytes'] == ARTIFACT_BYTES and artifact['digest'] == 'sha256:' + ARTIFACT_SHA)
authorization = {
    'schema': 'p196-original636-exact-artifact-transport-bound/v1',
    'status': 'INACTIVE_STATIC_PREPARATION_ONLY', 'owner': 'Root',
    'authority': {'accepted_count': 653, 'publication': BASE, 'core_sha256': CORE_SHA},
    'artifact_id': ARTIFACT_ID, 'whole_archive_bytes': ARTIFACT_BYTES,
    'whole_archive_sha256': ARTIFACT_SHA, 'expanded_member_bound_bytes': ARTIFACT_BYTES,
    'basis': 'Root fixed native637 to the exact retained original636 artifact and the same bounded provider rules. The original workflow uses compression-level0. The enclosing-size expansion rule is explicit; no proof-resource guard changes.',
    'maximum_archive_members': 10000, 'maximum_proof_member_bytes': 67108864,
    'runtime_exact_exception_bytes': RUNTIME_BYTES,
    'minimum_free_bytes': ARTIFACT_BYTES + TOTAL_BYTES + 64 * 1024 * 1024,
    'selected_pairs': 318, 'selected_proof_bodies': 636, 'selected_proof_bytes': PAIR_BYTES,
    'selected_total_bodies': 637, 'selected_total_bytes': TOTAL_BYTES,
    'two_upload_exclusions': scope['upload_only_exclusions'],
    'upload_scope': scope['upload_exclusion_authorization'],
    'input_authentication_and_copy_behavior_unchanged': True,
    'proof_guards': scope['resources'], 'acquisition_or_execution_authorized_here': False}
put('provider/transport_bound_authorization.json', authorization)
spec['schema'] = 'p196-original636-selected318-byte-provider-spec/v1'
spec['artifact'] = {'id': ARTIFACT_ID, 'size_in_bytes': ARTIFACT_BYTES,
    'sha256': ARTIFACT_SHA, 'workflow_run': artifact['workflow_run']}
spec['authority'] = {'accepted_count': 653, 'core_sha256': CORE_SHA, 'accepted_publication': BASE}
spec['original'] = {'run': ORIGINAL_RUN, 'job': ORIGINAL_JOB, 'attempt': 1,
    'head': ORIGINAL_HEAD, 'tree': acc['original_tree'],
    'original_log_acquisition': 'PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER',
    'acceptance_sha256': pin(read(I / 'acceptance.json'))['sha256'],
    'successful_prefix_ordinals': [653], 'whole_batch_passed': True,
    'failed_target_position': None, 'no_failed_target_object_selected': True}
spec['selected_pairs'] = 318
spec['selected_source_object_members'] = 636
spec['selected_pair_bytes'] = PAIR_BYTES
spec['selected_manifest'] = {'path': 'selected318_pairs.json', **pin(read(provider / 'selected318_pairs.json'))}
spec['selected_groups'] = {'ORIGINAL636_SELECTED317_INPUT': 317, 'ORIGINAL636_ACCEPTED_COMPLETE_TARGET': 1}
runtime = copy.deepcopy(oldspec['auxiliary_runtime_archive'])
runtime['original_absolute_path'] = '/home/runner/work/_temp/' + RUNTIME_SUFFIX
runtime['archive_suffix'] = RUNTIME_SUFFIX
spec['auxiliary_runtime_archive'] = runtime
spec['selected_total_bytes'] = TOTAL_BYTES
spec['opened_member_body_limit'] = 637
spec['member_identity'] = {'mode': 'UNIQUE_CANONICAL_REVIEWED_WORK_SUFFIXES_WITH_ONE_COMMON_ARCHIVE_PREFIX',
    'full_zip_prefix_observed': False, 'crc32_observed': False,
    'reviewed_work_roots': [MAIN_ROOT, RUNTIME_SUFFIX.rsplit('/', 1)[0]],
    'scope': 'Only636 exact accepted source/object bodies and one saved runtime ZIP body may be opened. No original log or other nested archive body is opened.'}
spec['guards']['max_archive_expanded_bytes'] = ARTIFACT_BYTES
spec['guards']['transport_disk_free_minimum_bytes'] = authorization['minimum_free_bytes']
spec['explicit_transport_bound_delta'] = {
    'prior_provider_sha256': pin(read(B / 'provider/copy_original635_selected317.py'))['sha256'],
    'prior_expanded_bytes': oldspec['guards']['max_archive_expanded_bytes'],
    'new_expanded_bytes': ARTIFACT_BYTES, 'new_bound_equals_exact_enclosing_artifact_bytes': True,
    'executed_upload_compression_level': 0, 'authority': authorization['basis'],
    'authorization_file': 'transport_bound_authorization.json',
    'excluded_enclosing_original635_zip': {
        'archive_suffix': 'p196_native636_original635_copy317/P196_Original635_52037595427.zip',
        'expected_bytes': 1026860409, 'excluded_by_executed_upload': True,
        'body_open_or_extraction_allowed': False},
    'proof_guards': {'rlimit_as_bytes': 8589934592, 'rlimit_cpu_seconds': 1200,
        'subprocess_wall_timeout_seconds': 1200, 'max_heartbeats': 4000000, 'unchanged': True}}
spec['input_pins'] = {p.relative_to(provider).as_posix(): pin(read(p)) for p in sorted(provider.rglob('*')) if p.is_file()}
sp = put('provider/copy636_spec.json', spec)
before = read(B / 'provider/copy_original635_selected317.py').decode()
stages = []
def stage(label, old, new, count=1):
    global after
    previous = after
    after = replace_exact(after, old, new, count)
    stages.append({'label': label, 'before_fragment': old, 'after_fragment': new, 'occurrences': count,
        'before_sha256': pin(previous.encode())['sha256'], 'after_sha256': pin(after.encode())['sha256']})

names = {
    'p196_native635_five_ten_sources_remaining': 'p196_native636_five_exclusion_remaining',
    'p196_native635_original634_copy313': 'p196_native636_original635_copy317',
    'ORIGINAL635_SELECTED313_INPUT': 'ORIGINAL636_SELECTED317_INPUT',
    'ORIGINAL635_ACCEPTED_PREFIX_TARGET': 'ORIGINAL636_ACCEPTED_COMPLETE_TARGET',
    'prior_selected313_pairs.json': 'prior_selected317_pairs.json',
    'prior_copy634_spec.json': 'prior_copy635_spec.json',
    'selected317': 'selected318', 'SELECTED317': 'SELECTED318',
    'original635': 'original636', 'Original635': 'Original636', 'ORIGINAL635': 'ORIGINAL636',
    'original634': 'original635', 'copy635': 'copy636', 'core652': 'core653',
    '4a4d07c5fa53e70c05009dd16b7774d251cf9864': ORIGINAL_HEAD,
    '6d96b204c6ee535e75b9134c442fae030851c1576d235f5d27a445e189338ce7': ARTIFACT_SHA,
    'cfcfd0e8f3c373b10d6976fcb8f58046f8c5646a6da5d3e0eb1f2a492f6eb61f': CORE_SHA,
    '6fd556dfac171aed52ebd55fb4ad78933bf66ee16630af0aeea4849c0548b4d9': sp['sha256'],
    '52037595427': str(ORIGINAL_RUN), '160898581164': str(ORIGINAL_JOB),
    '17947780056': str(ARTIFACT_ID), '1026860409': str(ARTIFACT_BYTES),
    '230679447': str(PAIR_BYTES), '791096025': str(TOTAL_BYTES),
    '227523964': '230679447'}
after = simultaneous(before, names)
stages.append({'label': 'Exact literal identity and retained-root substitutions', 'replacements': names,
    'before_sha256': pin(before.encode())['sha256'], 'after_sha256': pin(after.encode())['sha256']})
numbers = {'648': '652', '652': '653', '313': '317', '317': '318', '634': '636', '635': '637'}
previous = after
after = re.sub(r'\b(?:648|652|313|317|634|635)\b', lambda m: numbers[m.group()], after)
stages.append({'label': 'Exact cardinality literals before explicit whole-success adaptation', 'integer_tokens': numbers,
    'before_sha256': pin(previous.encode())['sha256'], 'after_sha256': pin(after.encode())['sha256']})
stage('Exact complete single-original acceptance shape',
'''    require(acceptance["status"] == "ACCEPTED_EXACT_FOUR_ORIGINAL_PREFIX_BATCH_FAILED" and
            acceptance["previous_accepted_count"] == 652 and acceptance["accepted_count"] == 653 and
            acceptance["accepted_ordinals"] == [649, 650, 651, 653] and
            acceptance["whole_batch_passed"] is False and
            acceptance["whole_batch_acceptance"] is False, "Preserved prefix acceptance")''',
'''    require(acceptance["status"] == "ACCEPTED_EXACT_ONE_ORIGINAL_COMPLETE_BATCH" and
            acceptance["previous_accepted_count"] == 652 and acceptance["accepted_count"] == 653 and
            acceptance["accepted_ordinals"] == [653] and
            acceptance["whole_batch_passed"] is True and
            acceptance["whole_batch_acceptance"] is True, "Preserved complete original acceptance")''')
stage('One appended tuple description', '"Exact four appended tuples"', '"Exact one appended tuple"')
stage('Raw retained artifact object shape',
'''    require(len(retained["artifacts"]) == 1, "Artifact metadata cardinality")
    artifact = retained["artifacts"][0]''',
'''    require(isinstance(retained, dict) and "artifacts" not in retained,
            "Exact original636 single artifact metadata object")
    artifact = retained
    require(artifact == acceptance["original_artifact"], "Accepted artifact metadata differs")''')
stage('Exact executed one-target/eight-audit plan',
'''    require(plan["accepted_catalog_unchanged"] == 652 and len(plan["targets"]) == 5 and
            sum(len(t["expected_audits"]) for t in plan["targets"]) == 30,
            "Original5 plan scope")''',
'''    require(plan["accepted_catalog_unchanged"] == 652 and len(plan["targets"]) == 1 and
            sum(len(t["expected_audits"]) for t in plan["targets"]) == 8,
            "Original1 plan scope")''')
stage('Prior317 metadata label', '"Unchanged prior313 metadata"', '"Unchanged prior317 metadata"')
stage('Complete target sequence',
'''    require(len(originals) == 4 and
            [row["position"] for row in originals] == [1, 2, 3, 4] and
            [row["module"] for row in originals] ==
            [row["module"] for row in plan["targets"][:4]] and
            [row["module"] for row in originals] ==
            [row["module"] for row in core["pairs"][652:653]], "Exact successful prefix")''',
'''    require(len(originals) == 1 and
            [row["position"] for row in originals] == [1] and
            [row["module"] for row in originals] ==
            [row["module"] for row in plan["targets"]] and
            [row["module"] for row in originals] ==
            [row["module"] for row in core["pairs"][652:653]], "Exact complete successful target")''')
stage('Original complete plans', 'original_plans = {row["module"]: row for row in plan["targets"][:4]}',
      'original_plans = {row["module"]: row for row in plan["targets"]}')
stage('No failure or unattempted target in complete original',
'''    require(set(prior_by_module).isdisjoint(new_targets) and
            acceptance["failed_target"]["position"] == 5 and
            acceptance["failed_target"]["module"] not in authority, "Failed target excluded")''',
'''    require(set(prior_by_module).isdisjoint(new_targets) and
            acceptance["failed_target"] is None and acceptance["unattempted_targets"] == [],
            "Complete original has no failed or unattempted target")''')
stage('One successful provenance count', '"ORIGINAL636_ACCEPTED_COMPLETE_TARGET": 4', '"ORIGINAL636_ACCEPTED_COMPLETE_TARGET": 1')
stage('318 coverage label', '"Exact317 byte coverage"', '"Exact318 byte coverage"')
ast.parse(after)
ppin = emit('provider/copy_original636_selected318.py', after)
delta = edits(before, after)
delta['schema'] = 'p196-native637-original636-provider-complete-reversible-delta/v1'
delta['stages'] = stages
delta['whole_source_read_required'] = True
delta['baseline_full_peer'] = {'path': 'adopted_peers/native636_cap_review.json', 'checks': 6402}
delta['native_resource_changes'] = False
put('provider/source_delta.json', delta)
emit('provider/README.md', '''# Original636 selected318 byte provider

Inactive source/metadata packet. Root alone owns any future original artifact copy.
Exactly318 already-accepted source/object pairs and the existing runtime ZIP are selected from the exact retained original636 artifact. The current653 catalog, complete original success, original work roots, selected byte sizes/hashes and historical downloader are bound before any acquisition.
No compiler, checker, proof replay, original-log read, installer, runtime build or catalog reassessment is part of this provider. The runtime ZIP is copied as one body and never opened here. Full archive prefixes and CRCs are first observed only by a future authorized copy. Separate accepted614 is outside this provider and must be joined by the native637 harness.
''')
put('preparation/provider_author_summary.json', {'status': 'STATIC_CODE_PREPARED_NOT_EXECUTED',
    'provider': ppin, 'spec': sp, 'hunks': len(delta['changes']), 'explicit_stages': len(stages),
    'expected_pairs': 318, 'expected_body_opens': 637, 'proof_bytes': PAIR_BYTES,
    'total_bytes': TOTAL_BYTES, 'expanded_bound': ARTIFACT_BYTES,
    'whole_forward_exact': True, 'whole_inverse_exact': True, 'subject_execution': False})
print(json.dumps({'provider': ppin, 'spec': sp, 'hunks': len(delta['changes']),
    'minimum_free_bytes': authorization['minimum_free_bytes'], 'subject_execution': False}, indent=2))
