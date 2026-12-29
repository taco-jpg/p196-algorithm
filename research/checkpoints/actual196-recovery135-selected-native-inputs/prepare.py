from pathlib import Path
import copy,hashlib,json,re

out=Path(__file__).resolve().parent
root=out.parent
base=json.loads((root/'1889-native-inputs/MANIFEST.json').read_text())
m=copy.deepcopy(base)
def pin(p):
    b=p.read_bytes()
    return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
       'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(p,o):
    p.write_text(json.dumps(o,indent=2)+'\n'); return pin(p)

m['targets'][0]['kind']='UNCHANGED_SOURCE_RETRY_AFTER_ENOSPC_CONTROL_FAILURE'
m['targets'][0]['prior_attempt_status']='COMPILE_REPLAY_PASS_FULL_AUDIT_INTERRUPTED_BY_ENOSPC'
m['targets'][0]['prior_unaccepted_raw_object']={'bytes':635888,
  'git_blob':'5eacca5d5125475eccc16592ca288d71a2c69c0e',
  'sha256':'5d102bcf3301982a7a1d8ad19651628f472b02efdb6fc860aa33f78ee6df481e'}
specs=[
 {'folder':'917-selected','module':'NineSeventeenElevenIncoming',
  'review':'a9488490df9c57302b53c3cf2df96e8d1f99bde5',
  'receipt_path':'research/checkpoints/actual196-nine-seventeen-eleven-independent-review/COMBINED_REVIEW.json',
  'receipt_bytes':64682,'receipt_git':'f08ee7b937778af71190337d4f966b611f9e99aa',
  'receipt_sha256':'29a7058f9170bb891746a6911e97dd0417b60077f782f9fafa13474591562e89','checks':45},
 {'folder':'917-incoming','module':'TenSevenTenEightIncoming',
  'review':'bdd18b8eec863121cb7e466ad7440db5c63d0d33',
  'receipt_path':'research/checkpoints/actual196-ten-seven-ten-eight-independent-review/COMBINED_REVIEW.json',
  'receipt_bytes':68360,'receipt_git':'e4f6aec19481b7be7f97eaf6885f5573b8146afa',
  'receipt_sha256':'03cf7eb5a0c4f13b16b59585805b260658c78b40c4652938909a8c2b7087c465','checks':34}]
for s in specs:
    folder=root/s['folder']; api=json.loads((folder/'API_BINDINGS.json').read_text())
    t={'module':'P196.Actual196NongrowthAdjacency.'+s['module'],
       'kind':'FIRST_NATIVE_REVIEWED_ACTUAL_HISTORY',
       'source':pin(folder/(s['module']+'.lean')),'audit':pin(folder/'ImportedAudit.lean'),
       'endpoints':api['endpoints'],'source_api_review_status':'PASS','source_api_review':s['review'],
       'source_api_review_receipt':{'path':s['receipt_path'],'bytes':s['receipt_bytes'],
          'git_blob':s['receipt_git'],'sha256':s['receipt_sha256'],'fresh_checks':s['checks']}}
    for role in ['source','audit']:
        assert all(t[role][k]==api[role][k] for k in ['bytes','sha256','git_blob'])
    m['targets'].append(t)
extra=json.loads(Path(base['local_extra_inputs']['path']).read_text())
by_path={x['path']:x for x in extra['files']}
for t in m['targets']:
    for role in ['source','audit']:
        spec=t[role]
        if spec['path'] in by_path: assert by_path[spec['path']]==spec
        else: extra['files'].append(spec); by_path[spec['path']]=spec
m['local_extra_inputs']=save(out/'LOCAL_EXTRA_INPUTS.json',extra)
m['native_retry_policy']='FIRST_TARGET_UNCHANGED_ENOSPC_RETRY_OTHER_TARGETS_FIRST_NATIVE'
m['continuation']={'reason':'Exact c095 controller lacks audit-only resume; original partial passes remain credited but unaccepted. Fresh target gates preserve all checks after documented storage repair.',
    'prior_attempt_root':str(root/'1889-native-run-1'),
    'storage_repair_plan_commit':'d76804e14a66e94ba9303e27114d8d221297436b',
    'storage_repair_plan_blob':'5d6fe64c489fa3a05ded4cd94f729110ee0062ae',
    'selected_target_order':[t['module'] for t in m['targets']]}
manifest_pin=save(out/'MANIFEST.json',m)
assert m['providers']==base['providers']
for key in ['runtime','local_runtime','local_reuse_inputs','allowed_axioms','execution_controller','accepted_provider_builds','accepted_provider_replays']:
    assert m[key]==base[key],key
modules={p['module'] for p in m['providers']}
for t in m['targets']:
    source=Path(t['source']['path']).read_text(); audit=Path(t['audit']['path']).read_text()
    imports=re.findall(r'^import\s+(\S+)',source,re.M)
    assert all(x in modules for x in imports),(t['module'],imports)
    for e in t['endpoints']:
        short=e['name'].rsplit('.',1)[1]
        raw=re.search(r'^theorem '+re.escape(short)+r'([\s\S]+?) := by\n',source,re.M).group(1)
        assert raw==e['raw_type'] and raw in audit
    modules.add(t['module'])
record={'status':'EXACT_DATA_PREPARATION_PASS_NO_NATIVE','manifest':manifest_pin,
    'extra':pin(out/'LOCAL_EXTRA_INPUTS.json'),'accepted_providers_literal':136,
    'accepted_provider_builds':0,'accepted_provider_replays':0,
    'targets':[{'module':t['module'],'source':t['source'],'audit':t['audit'],
       'source_api_review':t['source_api_review'],
       'type_bytes':[len(e['raw_type'].encode()) for e in t['endpoints']],
       'caller_counts':[len(e['callers']) for e in t['endpoints']]} for t in m['targets']],
    'imports_available_in_order':True,'whole_types_literal':True,
    'storage_available_bytes':__import__('os').statvfs('/workspace').f_bavail*__import__('os').statvfs('/workspace').f_frsize}
save(out/'PREPARATION_RESULT.json',record)
print(json.dumps({'manifest':manifest_pin,'extra':record['extra'],'targets':len(m['targets']),
    'storage_available_bytes':record['storage_available_bytes']}))
