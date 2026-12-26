#!/usr/bin/env python3
"""One-shot pure JSON/text completion; never imports or executes packet sources.

The input directory and all historical review evidence remain unchanged. This
constructor consumes already-observed Git tree metadata and writes a distinct
source-only publication candidate. Publication, peer acceptance and activation
are separate; actual compile/original/object identities remain null.
"""
import hashlib
import json
from pathlib import Path

BASE = Path('/workspace/scratch/41adaf5a294f/cache_trace_completion_preparation')
INPUT = BASE / 'five_raw_completion_0001/candidate_packet'
OUTPUT = BASE / 'custody_completion_0002'

def require(condition, message):
    if not condition:
        raise ValueError(message)

def pin(body):
    return {'bytes': len(body), 'sha256': hashlib.sha256(body).hexdigest(),
            'git_blob': hashlib.sha1(('blob ' + str(len(body)) + '\0').encode() + body).hexdigest()}

def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()

def read_json(path):
    return json.loads(path.read_bytes())

def provider(name):
    path = BASE / 'custody_provider' / (name + '.json')
    receipt = read_json(path)
    require(receipt.get('isError') is False, 'Provider receipt must be successful: ' + name)
    return json.loads(receipt['structuredContent']['content']), {'path': str(path), **pin(path.read_bytes())}

def write_new(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as f:
        f.write(body)

require(not OUTPUT.exists(), 'Distinct output already exists; do not replay constructor')
old = {str(p.relative_to(INPUT)): p.read_bytes() for p in INPUT.rglob('*') if p.is_file()}
require(len(old) == 107, 'Exact five-raw candidate file count')
candidate = dict(old)

def get(name):
    return json.loads(candidate[name])

def put(name, value):
    candidate[name] = encoded(value)

checkout, checkout_receipt = provider('cacheCustody_checkout_tool')
source_tree, source_receipt = provider('cacheCustody_source_preparation_tool')
parent, parent_receipt = provider('cacheCompletionParentCommitTool')
root, root_receipt = provider('cacheSourceRootTreeTool')
reproduction, reproduction_receipt = provider('cacheSourceReproductionTreeTool')
lane, lane_receipt = provider('cacheSourceLaneTreeTool')
require(parent['sha'] == 'c41fec57ad8ea294ec08b3709a3116046cbef1a3', 'Exact source parent')
require(parent['tree']['sha'] == root['sha'], 'Commit-to-root tree binding')
for tree, name, child in [(root, 'reproduction', reproduction),
                         (reproduction, 'actual196_native_acceptance_cache_trace_41ada', lane),
                         (lane, 'source_preparation', source_tree)]:
    require(tree['truncated'] is False, 'Complete tree navigation')
    row = next(x for x in tree['tree'] if x['path'] == name)
    require(row['type'] == 'tree' and row['mode'] == '040000' and row['sha'] == child['sha'],
            'Exact source preparation navigation')

index = get('checkout_payload_index.json')
inventory = get('history/parent_source_inventory.json')
require(checkout['sha'] == index['git_tree'] == 'f5772bea2868f18b9eab1651378bf537ceadbfc1'
        and checkout['truncated'] is False, 'Exact complete checkout tree')
require(source_tree['sha'] == '1b8bd5c2355f64333a7858df084bfb30ed82ca76'
        and source_tree['truncated'] is False, 'Exact complete preparation tree')
comparisons = []
for role, expected_rows, observed_tree, path_key in [
    ('checkout_payload', index['entries'], checkout, 'sha256'),
    ('original_source_preparation', inventory['files'], source_tree, 'path')]:
    observed = {x['path']: x for x in observed_tree['tree'] if x['type'] == 'blob'}
    require(len(observed) == len(expected_rows), 'Exact path count: ' + role)
    require(set(observed) == {x[path_key] for x in expected_rows}, 'Exact path set: ' + role)
    for row in expected_rows:
        found = observed[row[path_key]]
        same = found['sha'] == row['git_blob'] and found['size'] == row['bytes'] and found['mode'] == '100644'
        require(same, 'Exact published object identity: ' + row[path_key])
        comparisons.append({'role': role, 'path': row[path_key],
                            'expected': {k: row[k] for k in ('bytes', 'sha256', 'git_blob')},
                            'observed': {'git_blob': found['sha'], 'bytes': found['size'], 'mode': found['mode']},
                            'pass': True,
                            'sha256_basis': 'Retained exact-body pin, bound to matching actual Git object; no body reread'})
require(len(comparisons) == 97, 'Exactly 60 new checkout and 37 new preparation custody comparisons')
manifest = get('source_manifest.json')
absent_local = manifest['alias_only_paths'][:]
require(len(absent_local) == 39 and all(x.startswith('checkout_payloads/') for x in absent_local),
        'Only 39 checkout aliases need placement')
require(all(not (INPUT / x).exists() for x in absent_local), 'Honest local-body absence')
custody = {
    'schema': 'p196-native-acceptance-cache-trace-completion-custody-v1',
    'status': 'EXACT_IMMUTABLE_SOURCE_AND_CHECKOUT_OBJECT_CUSTODY_COMPLETE',
    'repository': 'taco-jpg/p196-algorithm',
    'original_source_preparation': {'commit': parent['sha'], 'root_tree': root['sha'],
        'prefix': inventory['prefix'], 'tree': source_tree['sha'], 'files': 37,
        'inventory': pin(candidate['history/parent_source_inventory.json'])},
    'checkout_payloads': {'actual_git_tree': checkout['sha'], 'files': 60, 'bytes': 7092442,
        'existing_objects_reused': 59, 'new_exact_local_body_objects_created': 1,
        'new_blob': 'f1ec107d7f68a93bc4679b36632edf226cdc544d',
        'new_blob_bytes': 19223, 'initial_tree_attempt': 'CLOSED_EXPLICIT_422_NO_TREE',
        'corrected_tree_attempt': 'SUCCEEDED_EXACT_EXPECTED_TREE',
        'locally_absent_exact_published_paths': absent_local,
        'local_body_absence_is_not_a_missing_Git_object': True},
    'provider_receipts': [parent_receipt, root_receipt, reproduction_receipt, lane_receipt,
                          source_receipt, checkout_receipt],
    'comparison_scope': 'New immutable custody bindings only; no author, peer or Root replay',
    'new_comparisons': 97, 'new_passes': 97, 'new_failures': 0, 'comparisons': comparisons,
    'old_author_1818_replays': 0, 'old_author_12_correction_replays': 0,
    'old_independent_3862_replays': 0, 'old_Root_52_replays': 0,
    'source_only': True, 'execution_authorized': False,
    'subject_calls': 0, 'compiler_calls': 0, 'proof_calls': 0,
    'original_intake_calls': 0, 'decoder_calls': 0, 'fixture_calls': 0,
    'ref_mutations': 0, 'actual_compile_receipt': None, 'actual_object': None,
    'source_package_publication_commit': None,
    'independent_complete_operations_review': None, 'independent_complete_decoder_review': None,
    'activation_owner': 'Root', 'P196': 'UNRESOLVED'}
put('history/completion_custody.json', custody)

readiness = get('readiness_contract.json')
require(readiness['missing_required_raw_inputs'] == [] and len(readiness['resolved_required_raw_inputs']) == 5,
        'All five exact bodies already supplied')
readiness['status'] = 'COMPLETE_SOURCE_PREPARATION_INDEPENDENT_REVIEW_AND_ROOT_ADOPTION_PENDING'
readiness['preparation_complete'] = True
readiness['provider_hold'] = False
readiness['remaining_preparation_gates'] = []
readiness['immutable_custody'] = {'path': 'history/completion_custody.json',
                                 **pin(candidate['history/completion_custody.json'])}
readiness['remaining_activation_gates'] = [
    'Exact final source-package commit and immutable tree readback',
    'New independent complete operations and owned-decoder source reviews',
    'Root adoption, exact actual dispatch bindings and existing durable reservation']
readiness['source_preparation_only'] = True
put('readiness_contract.json', readiness)

plan = get('plan.json')
require(plan['first_timeout_seconds'] == 60 and plan['address_space_limit_bytes'] == 8589934592
        and plan['lean_threads'] == 1 and plan['stack_kib'] == 262144 and plan['warnings_fatal'] is True,
        'Retained original resource bounds')
old_plan_pin = pin(candidate['plan.json'])
plan['preparation_complete'] = True
plan['provider_hold'] = False
plan['readiness_contract_sha256'] = pin(candidate['readiness_contract.json'])['sha256']
put('plan.json', plan)
new_plan_pin = pin(candidate['plan.json'])
before = old['run_first_compile.py'].decode()
from_text = "PLAN_SHA = '" + old_plan_pin['sha256'] + "'"
to_text = "PLAN_SHA = '" + new_plan_pin['sha256'] + "'"
require(before.count(from_text) == 1 and to_text not in before, 'One exact plan literal')
after = before.replace(from_text, to_text, 1)
require(after.replace(to_text, from_text, 1) == before, 'One new reversible source-text delta')
candidate['run_first_compile.py'] = after.encode()
offset = len(before[:before.index(from_text)].encode('utf-16-le')) // 2
edit = {'kind': 'literal_replace_with_recorded_offsets', 'from': from_text, 'to': to_text,
        'count': 1, 'before_offsets': [offset], 'after_offsets': [offset],
        'before': pin(old['run_first_compile.py']), 'after': pin(candidate['run_first_compile.py']),
        'exact_inverse': True}
dp = 'derivations/run_first_compile.py.json'
derivation = get(dp)
require(derivation['operations'] == 30 and derivation['substitutions'] == 39 and
        derivation['derived'] == edit['before'], 'Retained prior derivation endpoint')
derivation['edits'].append(edit)
derivation['derived'] = edit['after']
derivation['operations'] = 31
derivation['substitutions'] = 40
derivation['custody_completion_delta'] = {'prior_derivation': pin(old[dp]), 'new_operations': 1,
    'prior_accepted_validator_replays': 0, 'independent_completion_review': None}
put(dp, derivation)
di = get('derivation.json')
target = [r for r in di['programs'] if r['path'] == 'run_first_compile.py']
require(len(target) == 1 and di['operations'] == 89 and di['substitutions'] == 169,
        'Retained derivation-index endpoint')
target[0].update(derivation=pin(candidate[dp]), derived=edit['after'], operations=31, substitutions=40)
di['operations'], di['substitutions'] = 90, 170
put('derivation.json', di)

contract = get('owned_decoder/binding_contract.json')
require(contract['hosted_plan'] == old_plan_pin, 'Retained decoder-plan consumer')
contract['hosted_plan'] = new_plan_pin
put('owned_decoder/binding_contract.json', contract)
contract_pin = pin(candidate['owned_decoder/binding_contract.json'])
decoder_request = get('owned_decoder/review_request.json')
decoder_request['status'] = 'PENDING_COMPLETE_PACKET_DECODER_SOURCE_REVIEW'
decoder_request['contract'] = contract_pin
decoder_request['required_review_fields']['contract_sha256'] = contract_pin['sha256']
put('owned_decoder/review_request.json', decoder_request)

updates = {'plan_sha256': new_plan_pin['sha256'],
           'coordinator_sha256': pin(candidate['run_first_compile.py'])['sha256'],
           'readiness_contract_sha256': pin(candidate['readiness_contract.json'])['sha256']}
dispatch = get('activation_dispatch_contract.json')
require(dispatch['digests']['source_manifest_sha256'] is None and dispatch['required_digest_count'] == 20,
        'No manifest self-hash cycle or altered dispatch shape')
dispatch['digests'].update(updates)
put('activation_dispatch_contract.json', dispatch)

rows = {r['path']: dict(r) for r in manifest['files']}
for name, body in candidate.items():
    if old.get(name) != body:
        require(name in rows or name == 'history/completion_custody.json', 'Only one new manifest row')
        rows[name] = {'path': name, **pin(body)}
manifest['files'] = [rows[k] for k in sorted(rows)]
manifest['status'] = 'COMPLETE_SOURCE_PREPARATION_INDEPENDENT_REVIEW_PENDING'
manifest['preparation_complete'] = True
manifest['alias_only_paths'] = []
manifest['locally_absent_exact_published_paths'] = absent_local
manifest['local_exact_raw_count'] = sum(r['path'] in candidate for r in manifest['files'])
manifest['published_exact_alias_count'] = 39
manifest['immutable_custody'] = {'path': 'history/completion_custody.json',
                               **pin(candidate['history/completion_custody.json'])}
require(len(manifest['files']) == 145 and manifest['local_exact_raw_count'] == 106,
        '145 declared files: 106 local and 39 exact Git aliases')
put('source_manifest.json', manifest)
request = get('review_request.json')
request['status'] = 'COMPLETE_SOURCE_PACKET_NEW_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW_REQUESTED'
request['source_manifest'] = pin(candidate['source_manifest.json'])
request['plan'] = new_plan_pin
request['coordinator'] = pin(candidate['run_first_compile.py'])
request['decoder_contract'] = contract_pin
request['required_review_fields'].update(updates)
request['required_review_fields']['source_manifest_sha256'] = request['source_manifest']['sha256']
request['readiness'].update(complete=True, alias_only_paths=[], provider_hold=False,
    locally_absent_exact_published_paths=absent_local,
    immutable_custody={'path': 'history/completion_custody.json',
                      **pin(candidate['history/completion_custody.json'])})
request['completion_review_scope'] = {
    'prior_3862_comparisons': 'Retain exact historical incomplete-stage evidence; do not replay',
    'new_scope': ['Five exact recovered raw inputs and all dependent pins',
                  '60 actual checkout Git objects and 37 unchanged source-preparation paths',
                  'Two appended coordinator PLAN_SHA substitutions across both completion stages',
                  'Complete source manifest, decoder plan binding and 20 dispatch digest requirements',
                  'Unchanged executable logic, mathematics, limits and null actual tuples'],
    'actual_reviewed_commit_rule': 'Use the immutable final publication receipt; no self-commit is fabricated',
    'prior_1818_12_3862_52_replays': 0,
    'new_complete_operations_review': None, 'new_complete_decoder_review': None,
    'activation_requires_Root': True}
put('review_request.json', request)

changed = sorted(k for k in old if old[k] != candidate[k])
expected_changed = ['activation_dispatch_contract.json', 'derivation.json',
    'derivations/run_first_compile.py.json', 'owned_decoder/binding_contract.json',
    'owned_decoder/review_request.json', 'plan.json', 'readiness_contract.json',
    'review_request.json', 'run_first_compile.py', 'source_manifest.json']
require(changed == expected_changed and len(candidate) == 108, 'Exact ten dependent updates and one custody file')
for name in ('readiness_contract.json', 'plan.json', 'source_manifest.json'):
    obj = get(name)
    require(obj['preparation_complete'] is True and obj['execution_authorized'] is False,
            'Source completeness is not activation')
require(get('review_request.json')['source_commit'] is None and
        get('review_request.json')['actual_source_commit'] is None, 'No fabricated actual publication or compile tuple')
require(candidate['compile_source/NativeAcceptanceCacheTrace.lean.txt'] == old['compile_source/NativeAcceptanceCacheTrace.lean.txt'],
        'Mathematical source untouched')
delta = {'schema': 'p196.CacheTrace.immutable_custody_completion_delta.v1',
    'status': 'COMPLETE_SOURCE_CANDIDATE_PUBLICATION_AND_NEW_PEER_PENDING',
    'input_five_raw_completion_delta': pin((BASE / 'five_raw_completion_0001/completion_delta.json').read_bytes()),
    'changed_existing_files': [{'path': k, 'before': pin(old[k]), 'after': pin(candidate[k])} for k in changed],
    'added_files': [{'path': 'history/completion_custody.json', **pin(candidate['history/completion_custody.json'])}],
    'unchanged_existing_files': len(old) - len(changed),
    'new_executable_text_edit': edit, 'new_custody_comparisons': 97,
    'new_peer_review_required': True, 'source_manifest': pin(candidate['source_manifest.json']),
    'review_request': pin(candidate['review_request.json']),
    'plan': pin(candidate['plan.json']), 'coordinator': pin(candidate['run_first_compile.py']),
    'compile_limits': {k: plan[k] for k in ['first_timeout_seconds', 'address_space_limit_bytes', 'lean_threads', 'stack_kib', 'warnings_fatal']},
    'parent_commit': parent['sha'], 'base_tree': root['sha'],
    'checkout_tree': checkout['sha'], 'source_preparation_tree': source_tree['sha'],
    'actual_publication_commit': None, 'actual_compile_receipt': None, 'actual_object': None,
    'source_only': True, 'preparation_complete': True, 'execution_authorized': False,
    'subject_calls': 0, 'compiler_calls': 0, 'proof_calls': 0, 'decoder_calls': 0,
    'original_intake_calls': 0, 'fixture_calls': 0, 'old_validator_replays': 0,
    'activation_owner': 'Root', 'P196': 'UNRESOLVED'}
for name, body in sorted(candidate.items()):
    write_new(OUTPUT / 'candidate_packet' / name, body)
write_new(OUTPUT / 'completion_delta.json', encoded(delta))
write_new(OUTPUT / 'construction_receipt.json', encoded({
    'schema': 'p196-cache-trace-custody-construction-receipt-v1',
    'status': 'PURE_METADATA_CONSTRUCTOR_COMPLETED_NO_SUBJECT_EXECUTION',
    'constructor': pin(Path(__file__).read_bytes()), 'completion_delta': pin(encoded(delta)),
    'source_preparation_complete': True, 'execution_authorized': False,
    'local_files': 108, 'declared_source_files': 145, 'published_checkout_aliases': 39,
    'input_directory_preserved': str(INPUT), 'output_directory': str(OUTPUT),
    'new_custody_comparisons': 97, 'old_comparison_replays': 0,
    'actual_compile_receipt': None, 'actual_object': None}))
print(json.dumps({'output': str(OUTPUT), 'delta': pin(encoded(delta)),
                  'manifest': pin(candidate['source_manifest.json']),
                  'request': pin(candidate['review_request.json']),
                  'custody_comparisons': 97, 'source_only': True, 'execution_authorized': False}))
