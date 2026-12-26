"""New metadata/text comparisons only. Never import or execute subject programs."""
import ast
import copy
import hashlib
import json
import traceback
from pathlib import Path

BASE = Path(__file__).resolve().parent
INDEX = json.loads((BASE / 'inputs/input_index.json').read_text())
ROWS = {r['alias']: r for r in INDEX['rows']}
PACKET = 'author/construction_0001/packet/'
COMMIT = '9856103a72eda92b0d71a9c72c93ad390d2cc312'
SOURCE = '55fad87143d7cd0fe4d85c64d5f539a6b3f41c70'
API = 'fcbbb5e3ff3d5d94fd8e0a880ebb896e05914b0a'
DONOR = '541787689f498659ccad891c61a189a95e0f5f2e'
OLD_ROOT = '/workspace/scratch/41adaf5a294f/native_acceptance_cache_trace/first_compile'
NEW_ROOT = '/workspace/scratch/41adaf5a294f/native_acceptance_cache_trace/elaboration_repair1_compile'
records = []
used_aliases = set()

def raw(alias):
    used_aliases.add(alias)
    return (BASE / ROWS[alias]['retained_path']).read_bytes()

def obj(path, prefix=PACKET):
    return json.loads(raw(prefix + path))

def src(path):
    return raw(PACKET + path).decode('utf-8')

def pin(path, prefix=PACKET):
    used_aliases.add(prefix + path)
    return {k: ROWS[prefix + path][k] for k in ('bytes', 'sha256', 'git_blob')}

def eq(label, actual, expected, scope):
    records.append({'id': f'B{len(records)+1:04d}', 'check': label,
                    'status': 'PASS' if type(actual) is type(expected) and actual == expected else 'FAIL',
                    'actual': actual, 'expected': expected, 'scope': scope})

def transform_paths(value):
    if isinstance(value, str):
        return value.replace(OLD_ROOT, NEW_ROOT).replace('native_acceptance_cache_trace/first_compile/',
                                                        'native_acceptance_cache_trace/elaboration_repair1_compile/')
    if isinstance(value, list):
        return [transform_paths(v) for v in value]
    if isinstance(value, dict):
        return {k: transform_paths(v) for k, v in value.items()}
    return value

consumer = {}
try:
    plan = obj('plan.json'); request = obj('review_request.json')
    dep = obj('dependency_binding.json'); req = obj('requirements.json')
    inputs = obj('compile_source/harness/execution_inputs.json')
    inventory = obj('compile_source/harness/import_inventory.json')
    accepted = obj('accepted_imports.json'); prepared = obj('reference/prepared_import_restore_inputs.json')
    transport = obj('checkout_transport_contract.json'); checkout = obj('checkout_payload_index.json')
    ep = obj('compile_source/harness/endpoint_plan.json'); cc = obj('compile_source/first_compile_contract.json')
    ac = obj('acceptance_contracts.json'); api = obj('reference/repair1_source_API.json')
    historical = obj('historical_field_roles.json'); closed = obj('reference/repair1_source/original_failure_binding.json')
    dispatch = obj('activation_dispatch_contract.json'); ready = obj('readiness_contract.json')
    oldreq = obj('requirements.json', 'accepted_parent/')
    olddep = obj('dependency_binding.json', 'accepted_parent/')
    oldinv = obj('compile_source/harness/import_inventory.json', 'accepted_parent/')
    oldindex = obj('checkout_payload_index.json', 'accepted_parent/')
    peer_request = obj('PEER_REQUEST.json', 'author/')
    stage1 = json.loads((BASE / 'results/custody_and_six_derivatives_0001.json').read_text())

    # Preservation of the existing import/restoration boundary in the NEW packet.
    eq('new map counts', [len(req['destinations']), len(req['contents']), len(inputs['protected_files'])], [90,90,90], 'new restoration/protection composition')
    eq('new map unique paths', len({r['path'] for r in req['destinations']}), 90, 'new restoration/protection composition')
    eq('original import destination block', req['destinations'][:68], prepared['destinations'], 'new packet versus immutable prepared import map')
    for i, row in enumerate(req['destinations'][:68]):
        eq(f'import destination {i}', row, oldreq['destinations'][i], 'accepted donor adoption: unchanged physical import path and pin')
    for key, value in prepared['contents'].items():
        eq('original complete locator ' + key, req['contents'].get(key), value, 'new packet retains all 68 original locator dictionaries; no payload fetch')
    oldapi = oldreq['destinations'][71]['content_key']
    # Locate the two intentionally replaced auxiliary records by suffix, never by array index.
    replacements = {
        'source_api_review.json': pin('reference/repair1_source_API.json'),
        'reference/accepted_recipe_operations_review.json': pin('reference/accepted_recipe_operations_review.json'),
    }
    removed = set(); added = set()
    for i, (prior, current) in enumerate(zip(oldreq['destinations'][68:], req['destinations'][68:]),68):
        expected = transform_paths(prior)
        suffix = expected['path'][len(NEW_ROOT)+1:] if expected['path'].startswith(NEW_ROOT + '/') else None
        if suffix in replacements:
            pp = replacements[suffix]
            removed.add(prior['content_key']); added.add(pp['sha256'])
            expected.update(sha256=pp['sha256'], bytes=pp['bytes'], content_key=pp['sha256'])
        eq(f'auxiliary destination {i}', current, expected, 'only namespace and two accepted metadata payloads change')
    eq('locator key delta', [sorted(set(oldreq['contents']) - set(req['contents'])), sorted(set(req['contents']) - set(oldreq['contents']))], [sorted(removed),sorted(added)], 'two metadata payload replacements only')
    for key in sorted(set(req['contents']) & set(oldreq['contents']) - set(prepared['contents'])):
        eq('retained auxiliary locator ' + key, req['contents'][key], transform_paths(oldreq['contents'][key]), 'accepted donor locator transformed only by namespace')
    for suffix, pp in replacements.items():
        val = req['contents'][pp['sha256']]
        expected_commit = API if suffix == 'source_api_review.json' else 'e4e75062621ebfaaf3dae6db9c78d7530e7bb7b1'
        eq('new auxiliary origin ' + suffix, [val['kind'],val['blob'],val['sha256'],val['bytes'],val['commit'],val['repository']], ['git_blob',pp['git_blob'],pp['sha256'],pp['bytes'],expected_commit,'taco-jpg/p196-algorithm'], 'exact accepted current API and accepted donor review')
    for i, row in enumerate(req['destinations']):
        content = req['contents'][row['content_key']]
        eq(f'new map payload relation {i}', [row['sha256'],row['bytes']], [content['sha256'],content['bytes']], 'new destination-to-locator binding')
    eq('execution protection rows', inputs['protected_files'], [{k:r[k] for k in ('path','sha256','bytes')} for r in req['destinations']], 'exact new 90-entry protection manifest')
    eq('inherited accepted import receipt map', accepted['protected_files'], inputs['protected_files'][:68], 'source-only protection inclusion')
    eq('required and unique restored bytes', [req['required_bytes'],req['unique_bytes']], [sum(r['bytes'] for r in req['destinations']),sum(r['bytes'] for r in req['contents'].values())], 'new map totals')
    eq('runtime unchanged in repair packet', [req['runtime'],plan['runtime'],req['artifacts']], [oldreq['runtime'],oldreq['runtime'],oldreq['artifacts']], 'accepted runtime provenance adopted, no availability or retrieval claim')
    eq('all 34 imported rows preserved', inventory['modules'], oldinv['modules'], 'new operational import inventory retains exact accepted pairs')
    eq('direct imports preserved', inventory['direct_p196_imports'], oldinv['direct_p196_imports'], 'new source metadata binds accepted import closure')
    eq('four FULL gates retained exactly', dep['current_FULL_gates'], olddep['current_FULL_gates'], 'unchanged accepted FULL records adopted, no proof replay')
    eq('current dependency cardinalities', [len(inventory['modules']),inventory['accepted_dependency_modules'],inventory['prospective_total_module_closure'],dep['accepted_imports'],dep['target_closure']], [34,34,35,34,35], 'new current source binding')

    # Exact checkout key substitution, without reading binary imported payloads.
    oldentries = {r['sha256']:r for r in oldindex['entries']}; entries = {r['sha256']:r for r in checkout['entries']}
    eq('checkout key delta', [sorted(set(oldentries)-set(entries)),sorted(set(entries)-set(oldentries))], [sorted(removed), sorted(added)], 'new checkout composition')
    for key in sorted(set(entries) & set(oldentries)):
        eq('checkout inherited pin ' + key, entries[key], oldentries[key], 'exact accepted checkout identity; no repeated payload validation')
    for key in sorted(added):
        content=req['contents'][key]
        eq('checkout new pin ' + key, entries[key], {'sha256':key,'git_blob':content['blob'],'bytes':content['bytes']}, 'two new metadata bytes')
    eq('checkout metadata counts', [checkout['entry_count'],checkout['total_payload_bytes'],checkout['maximum_payload_bytes']], [len(entries),sum(r['bytes'] for r in entries.values()),max(r['bytes'] for r in entries.values())], 'new checkout composition totals')
    eq('checkout declaration bindings', [plan['checkout_payload_tree'],plan['checkout_payload_count'],plan['checkout_payload_bytes'],plan['checkout_maximum_payload_bytes']], [checkout['git_tree'],60,7088505,3154488], 'new plan consumes exact checkout tree')

    # The source API is accepted evidence. These are NEW consumer bindings, not its proof checks.
    eq('current accepted mathematical source selectors', [dep['source_commit'],plan['compile_preparation_commit'],api['reviewed_commit'],api['source_commit'],cc['source_boundary_commit']], [SOURCE]*5, 'current source versus historical import target')
    eq('current accepted API selectors', [dep['source_API_commit'],plan['source_API_commit'],ac['source_API']['commit'],req['source_API_commit']], [API]*4, 'exact current accepted API')
    targetpin=pin('compile_source/NativeAcceptanceCacheTrace.lean.txt')
    eq('current target pin binding', dep['source'], targetpin, 'source bytes adopted from Root API, no Lean execution')
    for k in ('source_sha256','source_bytes','endpoints','endpoint_count','module'):
        eq('new operational API binding ' + k, plan[k], api[k], 'new plan consumes exact accepted current API field')
    for field, descriptor in dep['source_preparation_API_inputs'].items():
        pp=pin(descriptor['path'])
        eq('canonical API descriptor ' + field, [descriptor['sha256'],descriptor['bytes'],api[field]], [pp['sha256'],pp['bytes'],pp['sha256']], 'canonical immutable API-input metadata')
    eq('canonical API input role table', historical['canonical_source_API_hash_bindings'], dep['source_preparation_API_inputs'], 'explicit canonical versus operational metadata roles')
    for role in ('source_API','closed_first_compile_failure'):
        contract=ac[role]; value=obj(contract['file']['path'])
        eq('new accepted evidence descriptor ' + role, {k:contract['file'][k] for k in ('sha256','bytes')}, {k:pin(contract['file']['path'])[k] for k in ('sha256','bytes')}, 'new consumer descriptor')
        for key, expected in contract['required'].items():
            eq('new contract selector ' + role + '/' + key, value.get(key,'MISSING'), expected, 'JSON field consumption only, no validator or proof replay')
    for role in ('current_binding','current_binding_review'):
        prior=obj('history/accepted_first_compile/acceptance_contracts.json')[role]
        current=copy.deepcopy(ac[role]); scope=current.pop('target_field_scope')
        eq('retained accepted contract with explicit history scope ' + role, current, prior, 'unchanged import evidence contract')
        eq('historical scope declared ' + role, scope.startswith('HISTORICAL_PRIOR_SOURCE'), True, 'explicit target historical classification')
    eq('all unchanged FULL contract rows', ac['parent_FULL'], obj('history/accepted_first_compile/acceptance_contracts.json')['parent_FULL'], 'adopt accepted FULL verification; no replay')
    eq('historical target role equality', historical['historical_target'], dep['historical_target'], 'explicit old target metadata only')
    eq('historical imported-pair descriptors retained', [dep[x] for x in ('current_inventory','current_binding','current_binding_review','prepared_imports','historical_inventory','edge_repair_API')], [olddep[x] for x in ('current_inventory','current_binding','current_binding_review','prepared_imports','historical_inventory','edge_repair_API')], 'unchanged imported evidence aliases')
    eq('closed failed source distinct from new target', [closed['source_commit'] != COMMIT,closed['original_source']['sha256'] != targetpin['sha256']], [True,True], 'new source only; prior original not reopened')
    eq('closed original metadata scope', [closed['source_commit'],closed['run_id'],closed['job_id'],closed['attempt'],closed['original_log_requests'],closed['decoder_invocations'],closed['original_artifact_reads'],closed['original_intake_closed']], ['1bb6ea831ce05ef851d9ebc5e0ea54cb33118ece',51999622099,160776532621,1,1,1,0,True], 'adopt exact closed failure metadata; no originals read')
    eq('operational versus canonical endpoint metadata source', ep['source_preparation_endpoint_plan']['sha256'], dep['source_preparation_API_inputs']['endpoint_plan_sha256']['sha256'], 'operational plan identifies canonical snapshot')
    eq('operational endpoint identities', [ep['module'],ep['source_bytes'],ep['source_sha256'],ep['endpoint_count'],ep['endpoints']], [plan['module'],19540,targetpin['sha256'],4,plan['endpoints']], 'current operations metadata only')
    eq('operational API no longer pending', [ep['source_api_review_pending'],ep['pending_full_dependency_modules']], [False,0], 'current API accepted, canonical pre-review snapshot explicitly historical')

    # Inspect literal selector paths in the NEW dependency-guard block. No code evaluation.
    guard=src('require_actual_dependencies.py'); guardtree=ast.parse(guard)
    objects={'source_review':api,'closed':closed,'historical':dep['historical_target'],'binding':dep,'plan':plan,
             'current':obj('reference/current_dependency_binding.json'),'peer':obj('reference/current_dependency_review.json'),'contracts':ac}
    def selector(node):
        if isinstance(node,ast.Name): return node.id, []
        if isinstance(node,ast.Subscript) and isinstance(node.slice,ast.Constant) and isinstance(node.slice.value,(str,int)):
            parent=selector(node.value)
            if parent:return parent[0],parent[1]+[node.slice.value]
        return None
    paths=set()
    for node in ast.walk(guardtree):
        if isinstance(node,ast.Subscript) and 78<=node.lineno<=120:
            value=selector(node)
            if value and value[0] in objects:paths.add((value[0],tuple(value[1])))
    for role,path in sorted(paths):
        value=objects[role];found=True
        for item in path:
            if not isinstance(value,(dict,list)) or isinstance(value,dict) and item not in value:found=False;break
            value=value[item]
        eq('new guard selector exists ' + role + '/' + '/'.join(map(str,path)), found, True, 'static AST selector resolution, no guard execution')
    eq('new guard exact canonical-input loop', "for field, descriptor in binding['source_preparation_API_inputs'].items():\n        need(source_review[field] == digest(read(package, descriptor))," in guard, True, 'source text for canonical metadata binding')
    eq('new guard explicit historical branch', "historical = binding['historical_target']" in guard and "current['source_preparation_commit'] == historical['source_preparation_commit']" in guard, True, 'current import evidence retains explicitly historical target')

    # Bind every field actually dispatched by the coordinator to current immutable bytes.
    coord=src('run_first_compile.py'); tree=ast.parse(coord)
    bindings_node=next(n.value for n in ast.walk(tree) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='bindings' for t in n.targets))
    codekeys=[ast.literal_eval(k) for k in bindings_node.keys]
    digest_paths={
      'plan_sha256':'plan.json','coordinator_sha256':'run_first_compile.py','source_manifest_sha256':'source_manifest.json',
      'restorer_sha256':'restore_inputs.py','installer_sha256':'install_new_source.py','requirements_sha256':'requirements.json',
      'harness_sha256':'compile_source/harness/compile_new_module.py','execution_inputs_sha256':'compile_source/harness/execution_inputs.json',
      'workflow_sha256':'workflow.yml.draft','dependency_guard_sha256':'require_actual_dependencies.py',
      'dependency_binding_sha256':'dependency_binding.json','compile_contract_sha256':'compile_source/first_compile_contract.json',
      'acceptance_contracts_sha256':'acceptance_contracts.json','source_api_review_sha256':'reference/repair1_source_API.json',
      'endpoint_plan_sha256':'compile_source/harness/endpoint_plan.json','inventory_sha256':'compile_source/harness/import_inventory.json',
      'checkout_payload_index_sha256':'checkout_payload_index.json','checkout_transport_contract_sha256':'checkout_transport_contract.json',
      'readiness_contract_sha256':'readiness_contract.json','stdout_export_contract_sha256':'stdout_export_contract.json'}
    eq('coordinator exact 20 dispatch key set', sorted(codekeys), sorted(digest_paths), 'static AST dictionary keys, no coordinator execution')
    eq('activation contract exact dispatch key set', sorted(dispatch['digests']), sorted(codekeys), 'current dispatch descriptor')
    for key,path in digest_paths.items():
        expected=pin(path)['sha256']; value=request['required_review_fields'][key]
        eq('current consumer digest ' + key, value, expected, 'every consumed byte hash belongs to current packet')
        if key in plan:eq('plan digest ' + key, plan[key], expected, 'new plan literal binding')
        if key != 'source_manifest_sha256':eq('dispatch literal ' + key, dispatch['digests'][key], expected, 'new activation descriptor')
        consumer[key]=expected
    eq('deliberate self-reference-free manifest slot', [dispatch['digests']['source_manifest_sha256'],dispatch['source_manifest_digest_rule']], [None,'HASH_EXACT_FINAL_PUBLISHED_REPAIR1_SOURCE_MANIFEST; NULL HERE AVOIDS_SELF_REFERENCE; ROOT MUST BIND ACTUAL DIGEST'], 'final review binds actual manifest; future dispatch must use it')
    eq('exact postpublication current-commit rule', peer_request['reviewed_source_commit'], COMMIT, 'companion review never replaces subject commit')
    eq('peer request consumer map unchanged', peer_request['required_operations_review_fields'], request['required_review_fields'], 'postpublication handoff preserves frozen consumer obligations')
    eq('coordinator current plan pin literal', "PLAN_SHA = '" + pin('plan.json')['sha256'] + "'" in coord, True, 'current coordinator binds current plan bytes')
    eq('both current postcompile byte guards', coord.count("plan['source_sha256'], 19540)"), 2, 'new source size at snapshot and target')
    eq('new parent inventory guard size', "len(parent_inventory['files']) == 82" in coord and 'All 82 exact reviewed CacheTrace elaboration repair1 source-preparation files' in coord, True, 'source preparation boundary updated without importing proof')
    pi=obj('history/parent_source_inventory.json')
    eq('current parent inventory metadata', [pi['commit'],len(pi['files']),pin('history/parent_source_inventory.json')['sha256']], [SOURCE,82,plan['parent_source_inventory_sha256']], 'exact 82-file source-preparation identity manifest only')

    # Source controls affected by the new pins/paths. Old algorithms adopted through exact derivatives.
    eq('one fixed reviewed helper command', plan['compiler_command'], ['python3','-B','native_acceptance_cache_trace/elaboration_repair1_compile/harness/compile_new_module.py',plan['module'],'--group','NativeAcceptanceCacheTrace','--seconds','60','--stack-kib','262144'], 'new namespace with unchanged first-attempt limits')
    eq('fixed resource metadata', [plan['first_timeout_seconds'],plan['address_space_limit_bytes'],plan['lean_threads'],plan['stack_kib'],plan['warnings_fatal'],plan['hosted_target_compile_limit']], [60,8589934592,1,262144,True,1], 'source-only prospective first attempt')
    eq('coordinator enforces 60 seconds and memory limit', "plan['first_timeout_seconds'] == 60 and plan['address_space_limit_bytes'] == 8589934592" in coord, True, 'static current command guard')
    eq('current helper command exact guard', "'--group', GROUP, '--seconds', '60', '--stack-kib', '262144']" in coord, True, 'no inherited maximum used as attempt budget')
    harness=src('compile_source/harness/compile_new_module.py')
    for label,needle in [('target byte guard','target.stat().st_size!=19540'),('execution input pin',pin('compile_source/harness/execution_inputs.json')['sha256']),('single thread','"-j1"'),('fatal warnings','"-DwarningAsError=true"'),('8 GiB address space','resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))')]:
        eq('current harness text ' + label,needle in harness,True,'new derivative retains fixed resource/source controls')
    installer=src('install_new_source.py');restorer=src('restore_inputs.py')
    for label,needle in [('target pin',targetpin['sha256']),('source API pin',pin('reference/repair1_source_API.json')['sha256']),('current compile contract',pin('compile_source/first_compile_contract.json')['sha256'])]:
        eq('current installer binding ' + label,needle in installer,True,'source-only current bytes consumed by installer')
    for label,needle in [('requirements pin',pin('requirements.json')['sha256']),('checkout index pin',pin('checkout_payload_index.json')['sha256']),('checkout tree',checkout['git_tree'])]:
        eq('current restorer binding ' + label,needle in restorer,True,'immutable checkout transport consumes new metadata')
    for label,value in [('target compile contract',cc),('current plan',plan),('readiness',ready),('dispatch',dispatch),('postpublication handoff',peer_request)]:
        for key,v in value.items():
            if (key.startswith('actual_') and key not in ('actual_restoration_calls','actual_network_payload_reads')) or key in ('first_compile_source_commit','first_compile_run_id','first_compile_job_id','first_compile_artifact_id'):
                eq('future actual null ' + label + '/' + key,v,None,'no future run/object/receipt invented')
    eq('source-only and Root activation ownership', [plan['source_only'],plan['execution_authorized'],dispatch['execution_authorized'],dispatch['activation_owner'],ready['target_compiled'],plan['full_kernel_acceptance']], [True,False,False,'Root',False,False], 'review cannot authorize an execution or proof claim')
    eq('historical helper ceiling explicitly scoped', plan['resource_scope'], 'This distinct first attempt remains fixed at 60 seconds; inherited helper maximum is not an increased attempt budget', 'no resource-limit change')

    # Complete consumer record assembled from inspected current data and the completed derivative evidence.
    consumer.update(status=plan['required_review_status'],compile_status=plan['required_compile_status'],reviewed_commit=COMMIT,
      module=plan['module'],module_count=1,endpoint_count=4,endpoints=api['endpoints'],source_sha256=targetpin['sha256'],source_bytes=targetpin['bytes'],
      accepted_dependencies=len(inventory['modules']),target_closure=len(inventory['modules'])+1,protected_paths=len(req['destinations']),distinct_payloads=len(req['contents']),
      prospective_compile_protection_entries=len(req['destinations'])+1,checkout_payload_count=len(entries),exact_original_import_paths=len(prepared['destinations']),
      exact_original_payload_locators=len(prepared['contents']),historical_source_API_pending_imports=obj('reference/original_source_API.json')['pending_import_module_count'],
      current_pending_full_imports=req['pending_full_dependencies'],all_four_parent_FULL_objects_bound=len(dep['current_FULL_gates'])==4,
      both_postcompile_source_size_guards=19540,provider_identity_checks_unchanged=True,provider_http_error_metadata_bounded=True,
      original_intake_calls=0,compiler_calls=0,old_import_compiles=0,old_proof_replays=0,source_only=True,execution_authorized=False,
      current_source_API_accepted_imports=api['accepted_import_module_count'],current_source_API_pending_imports=api['pending_import_module_count'],
      prior_compile_failure_closed=closed['original_intake_closed'],prior_failed_source_distinct=closed['original_source']['sha256']!=targetpin['sha256'],
      first_compile_timeout_seconds=plan['first_timeout_seconds'],address_space_limit_bytes=plan['address_space_limit_bytes'],lean_threads=plan['lean_threads'],stack_kib=plan['stack_kib'],warnings_fatal=plan['warnings_fatal'])
    eq('all required consumer field names',sorted(consumer),sorted(request['required_review_fields']),'complete coordinator-consumable review')
    for key,value in request['required_review_fields'].items():
        eq('required consumer field ' + key,consumer.get(key),COMMIT if key=='reviewed_commit' else value,'independently assembled consumer record')
    # Exact publication history is retained, never recreated or replayed.
    origin=obj('publication_preparation_0002/origin_correction.json','author/')
    eq('publication origin correction retains first plan', 'author/publication_preparation_0001/publication_plan.json' in ROWS, True, 'exact failed-selector/provenance history retained')
    eq('two completed origin corrections preserved', [len(origin['changes']),origin['packet_bytes_unchanged'],origin['computed_trees_unchanged'],origin['successful_author_340_not_replayed']], [2,True,True,True], 'adopt completed author metadata correction, no rerun')
except Exception as exc:
    records.append({'id':f'B{len(records)+1:04d}','check':'reviewer data-selector exception','status':'FAIL','exception_type':type(exc).__name__,'message':str(exc),'traceback':traceback.format_exc(),'scope':'reviewer comparison failure, not source execution'})

result={'schema':'p196-independent-cachetrace-repair1-current-bindings-v1','reviewed_commit':COMMIT,
 'method':'NEW JSON composition and static source/AST selectors only. No subject module is imported, evaluated or executed.',
 'completed_previous_comparisons_adopted_without_replay':{'operations_custody_six_derivatives':942,'decoder_producer':133,'author_delta':340,'author_publication':227},
 'comparisons':len(records),'passed':sum(r['status']=='PASS' for r in records),'failed':sum(r['status']=='FAIL' for r in records),
 'records':records,'input_aliases':sorted(used_aliases),'consumer_candidate':consumer,
 'subject_calls':0,'compiler_calls':0,'decoder_calls':0,'producer_calls':0,'original_calls':0,'runtime_calls':0,'old_validator_replays':0,
 'source_only':True,'execution_authorized':False,'P196':'UNRESOLVED'}
out=BASE/'results/current_bindings_0001.json'
if out.exists():raise RuntimeError('Frozen completed result already exists; do not replay')
out.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
rawout=out.read_bytes()
print(json.dumps({'path':str(out),'comparisons':result['comparisons'],'passed':result['passed'],'failed':result['failed'],
 'bytes':len(rawout),'sha256':hashlib.sha256(rawout).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(rawout)).encode()+b'\0'+rawout).hexdigest(),
 'failures':[r for r in records if r['status']=='FAIL']},indent=2))
