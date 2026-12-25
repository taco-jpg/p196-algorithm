#!/usr/bin/env python3
"""Inspect one original compiled-only artifact; never execute any archived source."""
import base64, hashlib, json, os, pathlib, stat, sys, urllib.error, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
API = 'https://api.github.com/repos/' + REPO
RUN = 51761624175
JOB = 160017947931
ARTIFACT = 17838363336
SOURCE = 'fd243e1b7a6a0b81cf0eb5bc8e40d578a5bbbb13'
SIZE = 2663287
SHA = '9fbaddfb5cdeb37f89196208d1fa3fa3959e0f941b0789668f3a80337ffb808d'
SOURCE_SHA = '470cfcae189c67c674eab2c7a2b1ce98e93c1d9ec64a1b96d440346f4338baca'
OBJECT_SHA = 'de56bd45618e070dd8b7eb8701bb2c460e870caab4b602e511eeb49f35c3a01e'
REPORT_SHA = '6a122a48163ca76a5ab0c94f3efa6a7ce67fbdf4dc7650421f9a5b1c13def5ad'
MEMBER_COUNT = 211
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness'
HERE = pathlib.Path(__file__).resolve().parent
PACKAGE = 'reproduction/actual196_profile_strengthened_witness_41ada/original_compile_intake'
WORKFLOW = '.github/workflows/research-41ada-profile-strengthened-witness-original-compile-intake.yml'
BRANCH = 'research/41ada-profile-strengthened-witness-original-compile-intake'
REVIEW_STATUS = 'PASS_PROFILE_STRENGTHENED_WITNESS_ORIGINAL_COMPILE_INTAKE_SOURCE_REVIEW'

def need(value, message):
    if not value:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def request(path, body=None):
    need(path.startswith('/') and '://' not in path, 'Only the fixed repository API is allowed')
    headers = {'Authorization': 'Bearer ' + os.environ['P196_ARTIFACT_TOKEN'],
               'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28',
               'User-Agent': 'p196-original-artifact-diagnostic'}
    raw = None if body is None else json.dumps(body).encode()
    if raw is not None:
        headers['Content-Type'] = 'application/json'
    with urllib.request.urlopen(urllib.request.Request(API + path, data=raw, headers=headers), timeout=120) as response:
        return json.load(response)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def blob(raw):
    result = request('/git/blobs', {'content': base64.b64encode(raw).decode('ascii'), 'encoding': 'base64'})
    expected = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    need(result.get('sha') == expected, 'Published Git blob differs')
    return expected

def file_pin(path):
    with path.open('rb') as stream:
        return {'bytes': path.stat().st_size,
                'sha256': hashlib.file_digest(stream, 'sha256').hexdigest()}

def immutable(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    return file_pin(path)

def dump(path, value):
    return immutable(path, (json.dumps(value, indent=2) + '\n').encode())

def download_original(path):
    headers = {'Authorization': 'Bearer ' + os.environ['P196_ARTIFACT_TOKEN'],
               'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'}
    opener = urllib.request.build_opener(NoRedirect())
    try:
        response = opener.open(urllib.request.Request(
            API + '/actions/artifacts/' + str(ARTIFACT) + '/zip', headers=headers), timeout=120)
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308), 'Expected artifact redirect')
        location = error.headers.get('Location', '')
        need(location.startswith('https://'), 'Artifact redirect must use HTTPS')
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=120)
    partial = path.with_suffix(path.suffix + '.partial')
    value, count = hashlib.sha256(), 0
    with response, partial.open('xb') as stream:
        while True:
            block = response.read(min(1024**2, SIZE + 1 - count))
            if not block:
                break
            stream.write(block); value.update(block); count += len(block)
            need(count <= SIZE, 'Original artifact exceeds its exact size')
        stream.flush(); os.fsync(stream.fileno())
    need(count == SIZE and value.hexdigest() == SHA, 'Original artifact bytes differ')
    partial.rename(path)
    return file_pin(path)

def publish_small(path):
    raw = path.read_bytes()
    need(len(raw) <= 4 * 1024**2, 'Metadata publication bound')
    return {'file': path.name, **file_pin(path), 'git_blob': blob(raw)}

def strict_json(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'Duplicate JSON field')
            result[key] = value
        return result
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)

def bounded_member_name(name):
    path = pathlib.PurePosixPath(name)
    need(type(name) is str and name and not path.is_absolute() and
         '\\' not in name and '\0' not in name and
         all(part not in ('', '.', '..') for part in name.split('/')) and
         not any(ord(c) < 32 for c in name) and path.as_posix() == name,
         'Original ZIP has a noncanonical member name')
    return path

def archive_members(archive, out, publication_cache):
    members, inventory = {}, []
    with zipfile.ZipFile(archive) as saved:
        infos = saved.infolist()
        need(len(infos) <= 512 and len({x.filename for x in infos}) == len(infos),
             'Bounded unique original ZIP members')
        files = [x for x in infos if not x.is_dir()]
        need(len(files) == MEMBER_COUNT, 'Exactly the observed original uploaded files')
        need(sum(x.file_size for x in files) <= 64 * 1024**2, 'Expanded original ZIP bound')
        for info in infos:
            if info.is_dir():
                bounded_member_name(info.filename[:-1])
                continue
            relative = bounded_member_name(info.filename)
            mode = info.external_attr >> 16
            need(stat.S_IFMT(mode) in (0, stat.S_IFREG) and not info.flag_bits & 1 and
                 info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED) and
                 0 <= info.file_size <= 4 * 1024**2, 'Regular bounded unencrypted original file')
            raw = saved.read(info)  # ZIP CRC is verified here, exactly once per member.
            need(len(raw) == info.file_size, 'Original member length differs')
            target = out / 'original_members' / relative
            pin = immutable(target, raw)
            key = (pin['bytes'], pin['sha256'])
            if key not in publication_cache:
                publication_cache[key] = blob(raw)
            row = {'path': relative.as_posix(), **pin, 'crc32': info.CRC,
                   'git_blob': publication_cache[key]}
            members[relative.as_posix()] = raw
            inventory.append(row)
    dump(out / 'original_member_inventory.json', {
        'schema': 'p196-strengthened-witness-original-compile-artifact-inventory-v1',
        'original_artifact': ARTIFACT, 'original_archive_sha256': SHA,
        'member_count': len(inventory), 'files': inventory})
    return members, inventory

def read_compile_evidence(members, references, plan):
    root = 'workspace/scratch/41adaf5a294f'
    base = root + '/anchored_successor_normalization/native/lean'
    target = base + '/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileStrengthenedWitness.lean'
    stage = 'tmp/p196_profile_strengthened_witness_compile_staging/ProfileStrengthenedWitness/attempt_0001'
    attempt = root + '/profile_strengthened_witness/first_compile/compile_history/ProfileStrengthenedWitness/attempt_0001'
    report_path = root + '/profile_strengthened_witness/first_compile/hosted_first_compile/compiled_only_report.json'
    def read(path, expected=None):
        need(path in members, 'Required original member is missing: '+path)
        raw = members[path]
        need(expected is None or digest(raw) == expected, 'Pinned original member differs: '+path)
        return raw
    def obj(path, expected=None):
        return strict_json(read(path, expected))
    report_raw = read(report_path, REPORT_SHA)
    report = strict_json(report_raw)
    parent_plan = strict_json(references['reference/hosted_plan.json'])
    inputs = strict_json(references['reference/execution_inputs.json'])
    inventory = strict_json(references['reference/import_inventory.json'])
    endpoints = strict_json(references['reference/endpoint_plan.json'])
    need(endpoints['module'] == MODULE and endpoints['module_count'] == 1 and
         endpoints['endpoint_count'] == 1 and len(endpoints['endpoints']) == 1 and
         [endpoints['namespace'] + '.' + name for name in endpoints['endpoints']] == parent_plan['endpoints'] and
         endpoints['source_sha256'] == SOURCE_SHA,
         'Exact one prospective official endpoint; no audit is executed here')
    need(report['schema'] == 'p196-profile-strengthened-witness-hosted-compiled-only-v1' and
         report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and
         report['source_commit'] == SOURCE and type(report['run_id']) is int and report['run_id'] == RUN and
         type(report['run_attempt']) is int and report['run_attempt'] == 1 and
         report['module'] == MODULE and report['source_sha256'] == SOURCE_SHA and
         report['object_sha256'] == OBJECT_SHA, 'Actual compiled-only report identity')
    for key in ('official_replays', 'old_import_compiles', 'old_proof_replays', 'fresh_imported_axiom_audits'):
        need(type(report[key]) is int and report[key] == 0, 'Report cannot claim official or old proof work')
    need(report['full_kernel_acceptance'] is False and report['old_inputs_unchanged'] is True and
         report['P196'] == 'UNRESOLVED' and report['compile_helper_invocations'] == 1 and
         report['new_target_compilations'] == 1 and report['accepted_dependencies'] == 82 and
         report['original_protected_paths'] == 1253 and
         report['hosted_plan_sha256'] == digest(references['reference/hosted_plan.json']) and
         report['harness_sha256'] == parent_plan['harness_sha256'] and
         report['planned_official_endpoints'] == parent_plan['endpoints'],
         'The original compile scope must remain separate from official acceptance')
    receipt_raw = read(stage+'/receipt.json', report['compile_receipt_sha256'])
    receipt = strict_json(receipt_raw)
    started = obj(stage+'/started.json', report['compile_started_sha256'])
    source = read(target, SOURCE_SHA)
    need(source == references['reference/ProfileStrengthenedWitness.lean.txt'] and len(source) == 4829 and
         read(stage+'/source.lean.snapshot', SOURCE_SHA) == source and
         read(attempt+'/source.lean.snapshot', SOURCE_SHA) == source,
         'Exact source and both original snapshots')
    new_object = read(stage+'/module.olean', OBJECT_SHA)
    need(type(report['object_bytes']) is int and 64 <= report['object_bytes'] <= 4*1024**2 and
         len(new_object) == report['object_bytes'] and new_object.startswith(b'olean') and
         read(attempt+'/module.olean', OBJECT_SHA) == new_object and
         read(target[:-5]+'.olean', OBJECT_SHA) == new_object,
         'Genuine same compiled object at all original paths')
    lean = '/'+root+'/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean'
    command = [lean, '-j1', '-s262144', '-DwarningAsError=true', '-o', '/'+stage+'/module.olean', '/'+target]
    need(receipt['schema'] == 'p196-owned-new-module-local-compile-v2' and
         receipt['status'] == 'COMPILER_SUCCESS' and type(receipt['returncode']) is int and receipt['returncode'] == 0 and
         receipt['module'] == MODULE and receipt['source_sha256'] == SOURCE_SHA and
         receipt['object_sha256'] == OBJECT_SHA and receipt['object_bytes'] == len(new_object) and
         receipt['harness_sha256'] == parent_plan['harness_sha256'] and
         receipt['compiler_sha256'] == parent_plan['runtime']['compiler_sha256'] and
         receipt['command'] == command and receipt['timeout_seconds'] == 60 and
         receipt['virtual_memory_limit_bytes'] == 8589934592 and
         receipt['stage_path'] == '/'+stage and receipt['workspace_attempt'] == '/'+attempt and
         receipt['LEAN_PATH'] == '/'+base and receipt['LEAN_SYSROOT'] == lean.rsplit('/bin/',1)[0] and
         receipt['official_replay'] is False and receipt['old_import_build'] is False,
         'Original strict first-compile receipt and limits')
    need(started['status'] == 'RUNNING' and started['module'] == MODULE and
         started['source_sha256'] == SOURCE_SHA and started['command'] == command and
         canonical(started['protected_inputs_before']) == canonical(receipt['protected_inputs_before']),
         'Original started receipt is retained')
    old = {row['path']: row['sha256'] for row in inputs['protected_files']}
    need(len(inputs['protected_files']) == len(old) == 1253, 'Exact original input-map size')
    need('/'+target not in old, 'New target source is additional to all original protected inputs')
    expected = dict(old)
    expected['/'+target] = SOURCE_SHA
    need(receipt['protected_inputs_unchanged'] is True and
         canonical(receipt['protected_inputs_before']) == canonical(expected) and
         canonical(receipt['protected_inputs_after']) == canonical(expected) and
         report['actual_compile_protection_entries'] == len(expected),
         'Full original compile-time inputs and new source are unchanged')
    need(read(root+'/profile_strengthened_witness/first_compile/harness/execution_inputs.json') ==
         references['reference/execution_inputs.json'] and
         read(root+'/profile_strengthened_witness/first_compile/harness/compile_new_module.py') ==
         references['reference/compile_new_module.py.txt'],
         'Actual installed execution inputs and unchanged harness')
    log = read(stage+'/compiler.log', receipt['compiler_log_sha256'])
    need(report['compiler_log_sha256'] == digest(log) and
         read(attempt+'/compiler.log') == log and
         read(attempt+'/started.json') == read(stage+'/started.json') and
         read(attempt+'/receipt.json') == receipt_raw,
         'All original logs and compile mirrors are byte-identical')
    mirrors = obj(stage+'/mirrors.json')
    need(mirrors['schema'] == 'p196-local-compile-stage-mirror-v1' and
         mirrors['receipt_sha256'] == digest(receipt_raw) and
         set(mirrors['mirrors']) ==
         {'source.lean.snapshot','compiler.log','receipt.json','attempt_object','installed_object'} and
         all(row['status'] == 'MATCH' for row in mirrors['mirrors'].values()) and
         read(attempt+'/mirrors.json') == read(stage+'/mirrors.json'),
         'Original completed mirror evidence')
    for prefix in ('tmp/p196_profile_strengthened_witness_compile_staging/ProfileStrengthenedWitness/',
                   root+'/profile_strengthened_witness/first_compile/compile_history/ProfileStrengthenedWitness/'):
        attempts = {name[len(prefix):].split('/')[0] for name in members if name.startswith(prefix)}
        need(attempts == {'attempt_0001'}, 'No additional target attempt may be inferred or discarded')
    rows = inventory['modules']
    by_name = {row['module']: row for row in rows}
    need(len(rows) == len(by_name) == 82 and inventory['module'] == MODULE and
         inventory['accepted_dependency_modules'] == 82 and inventory['prospective_total_module_closure'] == 83 and
         inventory['direct_imports'] == [
             'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOutputSupport',
             'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcRouteProjection',
             'P196.FoldedDFAMonitor.AnchoredReachableOrder.ReachableCutoffLowerBound'],
         'The original 82-module inventory is exact')
    closure = {}
    for name, row in by_name.items():
        need(old['/workspace/scratch/41adaf5a294f/'+row['source']] == row['source_sha256'] and
             old['/workspace/scratch/41adaf5a294f/'+row['object']] == row['object_sha256'],
             'Every imported pair remains bound to the actual compile protection map')
        closure[name] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    reached, todo = set(), list(inventory['direct_imports'])
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        need(name in by_name, 'No missing member of the recorded original import graph')
        reached.add(name)
        todo.extend(by_name[name]['direct_p196_imports'])
    need(reached == set(by_name) and MODULE not in reached, 'Exact transitive import closure')
    closure[MODULE] = {'source': SOURCE_SHA, 'object': OBJECT_SHA}
    need(canonical(report['complete_closure']) == canonical(closure) and len(closure) == 83,
         'Actual report preserves all imported identities and the new object')
    need(report['source_snapshot_sha256'] == SOURCE_SHA and
         report['original_source_boundary'] == 'SOURCE_ONLY_UNBOUND_HISTORY_PRESERVED',
         'Original unbound source preparation remains historical metadata')
    return {
        'status': 'PASS_ORIGINAL_COMPILED_ONLY_ARTIFACT_NO_OFFICIAL_VERIFICATION',
        'source_sha256': SOURCE_SHA, 'object_sha256': OBJECT_SHA, 'object_bytes': len(new_object),
        'report_sha256': REPORT_SHA, 'compile_receipt_sha256': digest(receipt_raw),
        'compile_started_sha256': report['compile_started_sha256'],
        'compiler_log_sha256': digest(log), 'accepted_dependencies': 82, 'target_closure': 83,
        'protected_paths_before_target': 1253, 'actual_compile_protection_entries': len(expected),
        'original_compile_attempts': ['attempt_0001'], 'complete_closure': closure,
        'planned_official_endpoints': report['planned_official_endpoints'],
        'source_member': target, 'object_member': stage+'/module.olean',
        'compile_receipt_member': stage+'/receipt.json', 'report_member': report_path,
        'full_kernel_acceptance': False, 'official_replay_status': 'PENDING'}

def main():
    need(__debug__ and sys.flags.optimize == 0, 'Metadata validation must remain enabled')
    need(type(RUN) is int and RUN > 0 and type(JOB) is int and JOB > 0 and
         type(SOURCE) is str and len(SOURCE) == 40 and all(c in '0123456789abcdef' for c in SOURCE) and
         type(ARTIFACT) is int and ARTIFACT > 0 and type(SIZE) is int and SIZE > 0 and
         type(MEMBER_COUNT) is int and 0 < MEMBER_COUNT <= 512 and
         all(type(value) is str and len(value) == 64 and all(c in '0123456789abcdef' for c in value)
             for value in (SHA, OBJECT_SHA, REPORT_SHA)),
         'Future original artifact identity must be independently bound before any intake')
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_REPOSITORY') == REPO and os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and
         os.environ.get('GITHUB_EVENT_NAME') == 'push' and
         os.environ.get('GITHUB_REF') == 'refs/heads/'+BRANCH and
         os.environ.get('GITHUB_WORKFLOW_REF') == REPO+'/'+WORKFLOW+'@refs/heads/'+BRANCH,
         'Only the reviewed sole original-artifact metadata reader')
    workspace = pathlib.Path(os.environ['GITHUB_WORKSPACE']).resolve()
    need(HERE == workspace/PACKAGE, 'The exact owned source checkout is required')
    out = pathlib.Path(os.environ['RUNNER_TEMP'])/'p196_profile_strengthened_witness_original_compile_intake'
    need(not out.exists() and not out.is_symlink(), 'No repeated or resumed original intake')
    out.mkdir()
    record = {'schema':'p196-profile-strengthened-witness-original-compile-intake-v1',
              'status':'STARTED_NO_ACCEPTANCE','original_run':RUN,'original_job':JOB,
              'original_source':SOURCE,'original_artifact':ARTIFACT,
              'artifact_bytes':SIZE,'artifact_sha256':SHA,
              'hosted_run':int(os.environ['GITHUB_RUN_ID']),'hosted_source':os.environ['GITHUB_SHA'],
              'archive_downloads':0,'archive_scans':0,
              'compiler_calls':0,'checker_calls':0,'proof_replays':0,'runtime_restorations':0,
              'control_calls':0,'solver_calls':0,'native_queries':0,
              'full_kernel_acceptance':False,'P196':'UNRESOLVED'}
    failed = None
    publication_cache = {}
    try:
        plan_raw = (HERE/'plan.json').read_bytes()
        plan = strict_json(plan_raw)
        review = strict_json((HERE/'independent_review.json').read_bytes())
        need(review['status'] == REVIEW_STATUS and
             review['plan_sha256'] == digest(plan_raw) and
             review['reader_sha256'] == file_pin(pathlib.Path(__file__))['sha256'] and
             review['workflow_sha256'] == plan['workflow_sha256'] and
             review['original_run'] == RUN and review['original_artifact'] == ARTIFACT and
             review['object_sha256'] == OBJECT_SHA and review['compiled_report_sha256'] == REPORT_SHA,
             'Exact independent final source review is required')
        need(file_pin(workspace/WORKFLOW)['sha256'] == plan['workflow_sha256'] and
             file_pin(HERE/'workflow.yml.draft')['sha256'] == plan['workflow_sha256'],
             'Actual and inert reviewed workflow are identical')
        need(plan['original_run'] == RUN and plan['original_job'] == JOB and
             plan['original_source'] == SOURCE and plan['original_artifact'] == ARTIFACT and
             plan['artifact_bytes'] == SIZE and plan['artifact_sha256'] == SHA and
             plan['compiled_report_sha256'] == REPORT_SHA and plan['object_sha256'] == OBJECT_SHA,
             'Frozen original artifact scope')
        references = {}
        for row in plan['references']:
            relative = bounded_member_name(row['path'])
            path = HERE/relative
            need(path.is_file() and not path.is_symlink() and
                 path.resolve().is_relative_to(HERE) and
                 file_pin(path) == {'bytes':row['bytes'],'sha256':row['sha256']},
                 'Pinned reference bytes differ')
            references[row['path']] = path.read_bytes()
        need(len(references) == len(plan['references']) == 8, 'Exact eight inert reference texts')
        current = request('/git/commits/'+os.environ['GITHUB_SHA'])
        need(current['sha'] == os.environ['GITHUB_SHA'] and
             [x['sha'] for x in current['parents']] == [review['reviewed_commit']],
             'The only activation is a reviewed single-parent child')
        listing = request('/actions/runs?head_sha='+os.environ['GITHUB_SHA']+'&per_page=100')
        matching = [row for row in listing['workflow_runs'] if row['head_sha'] == os.environ['GITHUB_SHA'] and row['path'] == WORKFLOW]
        need(listing['total_count'] < 100 and len(matching) <= 1 and
             all(row['id'] == record['hosted_run'] for row in matching),
             'No second reader run for the same source')
        run = request('/actions/runs/'+str(RUN))
        job = request('/actions/jobs/'+str(JOB))
        artifact = request('/actions/artifacts/'+str(ARTIFACT))
        need(type(run['id']) is int and run['id'] == RUN and type(run['run_attempt']) is int and run['run_attempt'] == 1 and
             run['head_sha'] == SOURCE and run['status'] == 'completed' and run['conclusion'] == 'success' and
             run['event'] == 'push' and run['repository']['full_name'] == REPO and
             run['head_branch'] == 'research/41ada-profile-strengthened-witness-first-compile' and
             run['path'] == '.github/workflows/research-41ada-profile-strengthened-witness-first-compile.yml',
             'Exact completed original first compile run')
        need(job['id'] == JOB and job['run_id'] == RUN and job['status'] == 'completed' and
             job['conclusion'] == 'success' and job['head_sha'] == SOURCE,
             'Exact original completed compile job')
        need(type(artifact['id']) is int and artifact['id'] == ARTIFACT and
             artifact['name'] == 'p196-profile-strengthened-witness-first-compile-'+str(RUN)+'-1' and
             type(artifact['size_in_bytes']) is int and artifact['size_in_bytes'] == SIZE and
             artifact['digest'] == 'sha256:'+SHA and artifact['expired'] is False and
             artifact['workflow_run']['id'] == RUN and artifact['workflow_run']['head_sha'] == SOURCE,
             'Exact original provider artifact identity')
        dump(out/'original_provider_metadata.json', {'run':run,'job':job,'artifact':artifact,
                                                    'reader_source':current,'reader_runs':listing})
        archive = out/'original_artifact.zip'
        record['archive_downloads'] = 1
        dump(out/'original_download_started.json',record)
        download_original(archive)
        record['original_archive_git_blob'] = blob(archive.read_bytes())
        publication_cache[(SIZE,SHA)] = record['original_archive_git_blob']
        dump(out/'original_archive_publication.json', {'artifact_id':ARTIFACT,'bytes':SIZE,'sha256':SHA,
                                                     'git_blob':record['original_archive_git_blob']})
        record['archive_scans'] = 1
        members, inventory = archive_members(archive,out,publication_cache)
        record['original_member_count'] = len(inventory)
        evidence = read_compile_evidence(members,references,plan)
        dump(out/'compiled_only_readback.json',evidence)
        record.update(status=evidence['status'],readback=file_pin(out/'compiled_only_readback.json'),
                      object_sha256=OBJECT_SHA,object_bytes=evidence['object_bytes'],
                      compiled_report_sha256=REPORT_SHA,official_verification='PENDING')
    except Exception as error:
        failed = error
        record.update(status='INCOMPLETE_NO_NEW_COMPILE_ACCEPTANCE',
                      error_class=type(error).__name__,error=str(error),automatic_retry=False)
    finally:
        dump(out/'original_compile_intake_receipt.json',record)
    published = []
    for name in ('original_compile_intake_receipt.json','original_provider_metadata.json',
                 'original_archive_publication.json','original_member_inventory.json','compiled_only_readback.json'):
        path=out/name
        if path.is_file():
            published.append(publish_small(path))
    dump(out/'metadata_publication.json', {'schema':'p196-strengthened-witness-compiled-artifact-immutable-publication-v1',
         'files':published,'original_archive_sha256':SHA,'original_archive_git_blob':record.get('original_archive_git_blob'),
         'original_member_payloads_retained':record.get('original_member_count',0),
         'git_ref_writes':0,'git_commit_writes':0,'proof_calls':0})
    print(json.dumps({'status':record['status'],'files':published,
                      'original_archive_git_blob':record.get('original_archive_git_blob'),
                      'output':str(out),'official_verification':'PENDING','P196':'UNRESOLVED'},sort_keys=True))
    if failed is not None:
        raise failed

if __name__ == '__main__':
    main()
