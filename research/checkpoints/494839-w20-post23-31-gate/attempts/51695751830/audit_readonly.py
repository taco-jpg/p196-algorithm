"""Authenticate an existing failed prebuild artifact; no cache installation or Lean."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, math, re, tarfile, zipfile
import zstandard

ROOT = Path('/dev/shm/p196_fixed31_attempt_51695751830')
RAW = ROOT / 'raw'
RAW.mkdir(parents=True, exist_ok=True)
SOURCE = '8e165dad8cc74bd72eeed0a65a3774179d53b483'
STATUS = 'UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS'
LEDGER = '.lake/kernel-replay-ok.json'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def pin(data):
    return {'bytes': len(data), 'sha256': sha(data), 'git_blob': hashlib.sha1(
        b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def need(value, message):
    if not value:
        raise AssertionError(message)

def safe_name(name):
    p = PurePosixPath(name)
    need(name and not p.is_absolute() and '..' not in p.parts and '\\' not in name,
         'Unsafe archive name: ' + name)

def checked_zip(path, expected_bytes, expected_sha):
    data = path.read_bytes()
    need(len(data) == expected_bytes and sha(data) == expected_sha, 'Original ZIP pin')
    z = zipfile.ZipFile(io.BytesIO(data))
    need(len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None, 'ZIP inventory/CRC')
    for row in z.infolist():
        safe_name(row.filename)
        need(not row.is_dir() and (row.external_attr >> 16) & 0o170000 != 0o120000,
             'Nonregular ZIP member')
    return z, data

z, zipraw = checked_zip(ROOT/'partial.zip', 43165856,
    'b01981de8a62f0bba426b364a227f74bcd11b4a88c1261732d6f6d5942aa6070')
e, evraw = checked_zip(ROOT/'evidence.zip', 1772948,
    '196663ad26e088ba7835337672470a6d6c804b6428fcbe9ca272c63c336b3b60')
meta_raw = z.read('artifact-source.json'); meta = json.loads(meta_raw)
cache_raw = z.read('cache-files.json'); cache = json.loads(cache_raw)
cfgraw = z.read('evidence/INPUTS.json'); cfg = json.loads(cfgraw)
need(cfgraw == Path('/tmp/p196_fixed31_retry26/ACTIVE_INPUTS.json').read_bytes(), 'Exact active inputs')
need(meta['status'] == STATUS and meta['source_commit'] == SOURCE
     and meta['acceptance_inferred'] is False and meta['ledger_modified'] is False,
     'Original partial status')
need(meta['inputs_sha256'] == sha(cfgraw) and meta['environment']['GITHUB_RUN_ID'] == '51695751830'
     and meta['environment']['GITHUB_SHA'] == SOURCE
     and meta['environment']['CANONICAL_OUTCOME'] == 'failure', 'Actual source/run binding')
need(set(z.namelist()) == set(meta['preserved_files']) | {'artifact-source.json','lake.tar.zst'},
     'Exact ZIP member set')
for name, row in meta['preserved_files'].items():
    data = z.read(name)
    need(len(data) == row['bytes'] and sha(data) == row['sha256'], 'Preserved ZIP pin: '+name)
packed = z.read('lake.tar.zst')
need(len(packed) == meta['archive_bytes'] and sha(packed) == meta['archive_sha256'], 'Inner archive')
pre_raw = z.read('evidence/w20-prebuild-verification.json'); pre = json.loads(pre_raw)
res_raw = z.read('evidence/w20-resource-monitor.json'); res = json.loads(res_raw)
binding = json.loads(z.read('evidence/w20-downstream-cache-binding.json'))
ib = json.loads(z.read('evidence/w20-downstream-input-binding.json'))
intake = json.loads(z.read('evidence/w20-partial31-intake.json'))
need(pre['source_commit'] == res['source_commit'] == binding['source_commit'] == SOURCE,
     'Actual receipt source')
need(pre['canonical_started'] is False and pre['canonical_returncode'] is None
     and pre['mathematical_acceptance_inferred'] is False and pre['prebuild_ledger_modified'] is False,
     'Canonical absence/ledger status')
need(res['status'] == 'failed' and res['driver_returncode'] == res['canonical_returncode'] == 1
     and res['actual_canonical_returncode'] is None and res['violations'] == [], 'Actual monitor result')
need(res['invocation_limit_seconds'] == res['module_limit_seconds'] == 1200
     and res['memory_limit_bytes'] == 6442450944, 'Resource contract')
need(res['monitor_sha256'] == '69cf9bc589657b925b7bc67b4f7c07aef7c128bf857cbda365f6f69638018f04'
     and res['scope_adapter_sha256'] == cfg['support_files']['gate/prebuild_monitor.py']['sha256']
     and res['scope_driver_sha256'] == cfg['support_files']['gate/prebuild_verify.py']['sha256'], 'Monitor identity')
need('evidence/w20-downstream-verification.json' not in z.namelist(), 'Unexpected canonical receipt')
selected = set(ib['modules']); foundations = set(cfg['expected_existing112_sha256'])
closure = meta['current_import_closure_sha256']
need(len(selected) == 31 and len(foundations) == 112 and len(closure) == 143
     and selected.isdisjoint(foundations) and set(closure) == selected | foundations, 'Scope union')
need(closure == cfg['preservation_import_closure_sha256'] == ib['current_import_closure_sha256']
     == binding['current_import_closure_sha256'], 'Current full source closure')
source_pins = {}
for module, expected in closure.items():
    data = z.read('sources/lean/' + module.replace('.','/') + '.lean')
    need(sha(data) == expected, 'Archived source: '+module)
    source_pins[module] = pin(data)
toolchain = z.read('evidence/lean-toolchain').decode().strip()
rows = pre['rows']
need(len(rows) == 5 and len({x['module'] for x in rows}) == 5, '5 prebuild targets')
fresh = {x['module'] for x in rows if x['status'] == 'built-unreplayed'}
failed = {x['module'] for x in rows if x['status'] == 'prebuild-failed'}
blocked = {x['module'] for x in rows if x['status'] == 'blocked-not-invoked'}
reused = set(pre['preserved_unreplayed_modules'])
need((len(fresh),len(failed),len(blocked),len(reused)) == (4,1,0,26)
     and fresh|failed|blocked|reused == selected, 'Actual prebuild outcome sets')
need(len({m for group in [fresh,failed,blocked,reused] for m in group}) == 31, 'Disjoint outcome sets')
members = {}; keys = {}; traces = {}; ledger_raw = None
with zstandard.ZstdDecompressor().stream_reader(io.BytesIO(packed)) as reader:
    with tarfile.open(fileobj=reader, mode='r|') as tf:
        for member in tf:
            name = member.name; safe_name(name)
            need(member.isfile() and not member.issym() and not member.islnk()
                 and name not in members and name in cache['files'], 'Exact regular inner member')
            expected = cache['files'][name]
            need(member.size == expected['bytes'], 'Member size')
            stream = tf.extractfile(member); need(stream is not None, 'Readable member')
            matched = re.fullmatch(r'\.lake/build/lib/lean/(.+)\.(olean|trace)', name)
            module = matched.group(1).replace('/','.') if matched else None
            kind = matched.group(2) if matched else None
            if kind == 'olean': keys[module] = hashlib.sha256(toolchain.encode())
            digest = hashlib.sha256(); length = 0; chunks = []
            for block in iter(lambda:stream.read(1<<20), b''):
                digest.update(block); length += len(block)
                if kind == 'olean': keys[module].update(block)
                if kind == 'trace' or name == LEDGER: chunks.append(block)
            need(length == member.size and digest.hexdigest() == expected['sha256'], 'Member bytes: '+name)
            members[name] = {'bytes':length,'sha256':digest.hexdigest(),'regular':True}
            if kind == 'trace': traces[module] = b''.join(chunks)
            if name == LEDGER: ledger_raw = b''.join(chunks)
need(set(members) == set(cache['files']) and len(members) == 996, 'Complete inner membership')
need(ledger_raw == z.read('evidence/w20-foundation31-prebuild-ledger.json')
     == e.read('_temp/w20-foundation31-prebuild-ledger.json'), 'Byte-identical actual ledger')
ledger = json.loads(ledger_raw)
need(len(ledger) == 6560 and sha(ledger_raw) == binding['prebuild_ledger_sha256']
     == '4debcd99ae857efc3c120c7594d906525307593af57aefbb0897f0a6a199af10'
     and selected.isdisjoint(ledger), 'No selected replay keys')
objects = {}
for module, digest in keys.items():
    need(module in traces, 'Object lacks actual trace')
    digest.update(traces[module]); stem = '.lake/build/lib/lean/'+module.replace('.','/')
    objects[module] = {'source':source_pins[module], 'olean':members[stem+'.olean'],
        'trace':members[stem+'.trace'], 'actual_object_key':digest.hexdigest(),
        'actual_ledger_entry':ledger.get(module)}
need(set(objects) == foundations|reused|fresh and len(objects) == 142, 'Actual 142 objects')
original_objects = json.loads(Path('/tmp/p196_fixed31_attempt_51691965354/OBJECT_INVENTORY.json').read_bytes())
for module in foundations|reused:
    old = original_objects[module]; new = objects[module]
    need(new['actual_object_key'] == old['actual_object_key'] and new['olean'] == old['olean']
         and new['trace'] == old['trace'] and new['source'] == old['source']
         and new['actual_ledger_entry'] == old['actual_ledger_entry'], 'Preserved old object: '+module)
all_old_outputs = dict(binding['foundation_output_files']); all_old_outputs.update(binding['unreplayed_output_files'])
need(len(all_old_outputs) == 966, '138 full original output stems')
for name, old in all_old_outputs.items():
    need(members[name]['bytes'] == old['bytes'] and members[name]['sha256'] == old['sha256'], 'Preserved prior output')
for module in failed|blocked:
    stem = '.lake/build/lib/lean/'+module.replace('.','/')
    need(stem+'.olean' not in members and stem+'.trace' not in members, 'Unexpected failed/blocked object')
inv = res['invocations']
need(len(inv) == 5 and {x['module'] for x in inv} == fresh|failed
     and all(x['kind'] == 'compile' for x in inv), 'Exact5 new compiler invocations/no replay')
costs = {}
previous_costs = json.loads(Path('/tmp/p196_fixed31_attempt_51691965354/UNREPLAYED26_RESOURCES.json').read_bytes())
need(set(previous_costs) == reused, 'Original26 cost coverage')
for module in selected:
    current = sum(x['elapsed_seconds'] for x in inv if x['module'] == module)
    need(math.isclose(current,res['module_totals_seconds'].get(module,0),abs_tol=1e-9)
         and 0 <= current <= 1200, 'Current invocation cost')
    if module in reused:
        prior = intake['prior_object_resources'][module]
        need(prior['actual_object_key'] == objects[module]['actual_object_key'] and current == 0,
             'Original twenty-six actual objects and no recompilation')
        known = prior['known_same_object_compile_replay_seconds']
        need(known == previous_costs[module]['known_same_object_compile_replay_seconds']
             and prior['actual_object_key'] == previous_costs[module]['actual_object_key'],
             'Preserved26 exact actual object costs')
        costs[module] = dict(prior,current_compile_seconds=0,current_replay_seconds=0,
                            cost_origin='original_source_'+prior['original_source_commit'])
    elif module in fresh:
        known = current
        costs[module] = dict(objects[module],known_same_object_compile_replay_seconds=current,
            current_compile_seconds=current,current_replay_seconds=0,
            cost_origin='current_run_51695751830',resource_sha256=sha(res_raw),acceptance_inferred=False)
    else:
        known = current
    need(math.isclose(known,res['known_prior_plus_current_module_seconds'].get(module,0),abs_tol=1e-9),
         'Bound prior plus current cost')
for module in foundations:
    need(res['module_totals_seconds'].get(module,0) == 0, 'Foundation invocation')
need({m for m in foundations if ledger.get(m) != objects[m]['actual_object_key']}
     == set(binding['receipt_authenticated_unselected_keys']), 'Seven documented peer absences')
matches = {}
evidence_only = {'_temp/w20-foundation31-fixtures-execution.log',
    '_temp/w20-partial31-reassembly.json', '_temp/w20-partial31-reassembly.stderr.log'}
for name in e.namelist():
    data = e.read(name); counterpart = 'evidence/'+name.removeprefix('_temp/')
    if name in evidence_only:
        need(counterpart not in z.namelist(), 'Unexpected duplicate evidence-only log')
    else:
        need(counterpart in z.namelist() and data == z.read(counterpart), 'Duplicate full evidence: '+name)
    matches[name] = dict(pin(data),partial_member=None if name in evidence_only else counterpart)
log_pins = {}
for module in fresh|failed:
    for kind in ['stdout','stderr']:
        name = 'evidence/w20-prebuild-logs/'+module+'.'+kind+'.log'
        log_pins[module+'.'+kind] = pin(z.read(name))
summary = {
    'schema':'p196-fixed31-prebuild-failure-authentication-v1',
    'status':'AUTHENTICATED_UNACCEPTED_PARTIAL_OUTPUTS_NO_REPLAY',
    'source_commit':SOURCE,'run_id':51695751830,'job_id':159804876888,'run_attempt':1,
    'archive_pins':{'partial.zip':pin(zipraw),'evidence.zip':pin(evraw),'lake.tar.zst':pin(packed)},
    'inventory':{'zip_members':len(z.namelist()),'evidence_members':len(e.namelist()),
        'inner_regular_members':len(members),'expanded_bytes':sum(x['bytes'] for x in members.values()),
        'source_modules':143,'actual_objects':142,'foundations':112,'prior_unreplayed':26,
        'new_unreplayed':4,'unreplayed_total':30,'failed':1,'blocked':0,'prior_outputs_unchanged':966},
    'ledger':dict(pin(ledger_raw),entries=6560,byte_identical_to_prebuild=True,
        selected_entries=0,documented_peer_absences=sorted(binding['receipt_authenticated_unselected_keys'])),
    'prebuild':{'canonical_started':False,'official_replays':0,'audits':0,
        'successful_new':sorted(fresh),'failed':sorted(failed),'blocked':sorted(blocked)},
    'resource':{'violations':res['violations'],'compiler_invocations':5,
        'foundation_invocations':0,'reused_twentysix_invocations':0,
        'memory_limit_bytes':6442450944,'invocation_limit_seconds':1200,'module_limit_seconds':1200,
        'failed_current_source_costs':{m:res['module_totals_seconds'][m] for m in sorted(failed)}},
    'logs':log_pins,
    'actions':{'compiler':False,'checker':False,'cache_installation':False,'ledger_write':False,'ref_mutation':False},
}
for name, data in [('artifact-source.json',meta_raw),('cache-files.json',cache_raw),('actual-ledger.json',ledger_raw)]:
    (RAW/name).write_bytes(data)
for name,value in [('AUTHENTICATION.json',summary),('OBJECT_INVENTORY.json',objects),
    ('INNER_MEMBER_HASHES.json',members),('EVIDENCE_MATCHES.json',matches),('UNREPLAYED30_RESOURCES.json',costs)]:
    (ROOT/name).write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')
print(json.dumps({'summary':summary,'authentication_pin':pin((ROOT/'AUTHENTICATION.json').read_bytes())},indent=2))
