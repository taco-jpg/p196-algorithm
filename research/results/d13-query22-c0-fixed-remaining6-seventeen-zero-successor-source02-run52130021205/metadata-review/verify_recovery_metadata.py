import hashlib, json, re, stat
from pathlib import Path, PurePosixPath

ROOT = Path('/tmp/d13-packet-remaining6-hosted-intake')
SAVED = Path('/tmp/d13-packet-remaining6-hosted-recovery/source01')
REPORT = ROOT / 'report'
checks = []
def check(name, ok, detail=None):
    checks.append({'name': name, 'pass': bool(ok), 'detail': detail})
def read(path):
    return json.loads(Path(path).read_text())
def pin(data):
    return {'blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(), 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}
def pin_equal(name, data, p):
    actual = pin(data)
    for k in ('blob', 'sha256', 'bytes'):
        check(name+'.'+k, actual[k] == p[k], {'expected': p[k], 'actual': actual[k]})

plan = read(ROOT/'PLAN01.json')
paths = read(ROOT/'REPORT_PATHS.json')
tree = {r['relative']: r for r in paths['rows']}
metadata = {r['path']: read(REPORT/r['path']) for r in paths['metadata_readbacks']}
manifest = metadata['recovered-objects/manifest.json']
state = metadata['RECOVERY_STATE.json']
api = metadata['PUBLICATION_API_QUALIFICATION.json']
zip_index = metadata['ZIP_INDEX.json']
artifact = plan['required_fresh_hosted_provenance']['artifact']
selected = plan['selected_objects']
modules = [s['module'] for s in selected]
check('exact.recovery.receipt', paths['receipt']=='4a0278101b3b0c333e2dd5acddc0480b5b4f8c04')
check('exact.report.tree', paths['tree']=='1e7951d6248e0ff29c6132270daa745705aad2cf')
check('exact.report.leaves', len(tree)==41)
check('exact.metadata.records', len(metadata)==29)
for r in paths['metadata_readbacks']:
    pin_equal('metadata.'+r['path'], (REPORT/r['path']).read_bytes(), r['pin'])
    check('tree.metadata.'+r['path'], tree[r['path']]['blob']==r['pin']['blob'] and tree[r['path']]['bytes']==r['pin']['bytes'])
for name,r in tree.items():
    check('tree.regular.'+name, r['mode']=='100644')
    check('tree.path.'+name, not PurePosixPath(name).is_absolute() and '..' not in PurePosixPath(name).parts)
    check('tree.no.raw.object.or.archive.'+name, not name.endswith(('.olean','.zip')))
reported_files = metadata['REPORT_FILES.json']['files']
check('report.files.exact.set', set(r['path'] for r in reported_files)==set(tree)-{'REPORT_FILES.json'})
for r in reported_files:
    check('report.file.tree.'+r['path'], tree[r['path']]['blob']==r['blob'] and tree[r['path']]['bytes']==r['bytes'])

for dname,d in [('manifest',manifest),('state',state)]:
    check(dname+'.status', d['status']=='SIX_ORIGINAL_OBJECTS_VERIFIED_TRANSPORT_ONLY')
    check(dname+'.source', d['recovery_source_commit']==plan['candidate'])
    check(dname+'.run', d['recovery_run_id']==plan['run'])
    check(dname+'.attempt', d['recovery_attempt']==1)
    check(dname+'.guard', d['guard_label']==plan['hosted_guard'])
    check(dname+'.plan', d['plan_sha256']==plan['required_fresh_hosted_provenance']['plan']['sha256'])
    check(dname+'.prior.failure', d['original_publication_exit_code']==1 and d['original_hosted_publication_synthesized'] is False)
    check(dname+'.no.context.admission', d['accepted_context'] is None)
    check(dname+'.exact.modules', set(d['recovered'])==set(modules))
    check(dname+'.prior.local.spent', d['prior_local_recovery']['provider_invocations']==1 and d['prior_local_recovery']['cache_materialization_invocations']==1 and d['prior_local_recovery']['member_opens']==0 and d['prior_local_recovery']['bytes_received']==0 and d['prior_local_recovery']['retry'] is False)
check('state.operation', state['operation_id']==plan['operation_id'])
check('state.download.once', state['archive_download_invocations']==1)
check('state.extraction.once', state['extraction_invocations']==1)
check('state.api.six', state['publication_api_new_target_invocations']==6)
check('state.member.each.once', state['member_open_invocations']==dict.fromkeys(modules,1))
for k in ['audit_calls','checker_calls','compiler_calls','restoration_calls','solver_calls','ref_actions','carrier_roundtrip_decode_invocations','publication_helper_main_invocations','inherited_member_bodies_opened']:
    check('state.zero.'+k, state[k]==0)
check('state.archive', state['archive_verified']=={'bytes':artifact['bytes'],'sha256':artifact['sha256']})
check('archive.verified', metadata['ARCHIVE_VERIFIED.json']==state['archive_verified'])
retention=metadata['ARCHIVE_RETENTION.json']
check('archive.retained', retention['retained'] is True and retention['verified'] is True and retention['archive_present'] is True)
check('archive.retention.identity', retention['actual_bytes']==artifact['bytes'] and retention['actual_sha256']==artifact['sha256'])
for k in ['provider_downloads_added','cache_materializations_added','member_bodies_opened_by_retention']:
    check('retention.zero.'+k, retention[k]==0)
check('api.status', api['status']=='PASS_UNCHANGED_NEW_TARGET_API_EXACT_CALLER_EXCEPTION')
for k in ['audit_calls','compiler_calls','replay_calls','encoder_invocations','helper_main_invocations']:
    check('api.zero.'+k, api[k]==0)
check('api.original.failure', api['original_publication_exit_code']==1 and api['original_hosted_publication_synthesized'] is False)
check('api.modules', [r['module'] for r in api['results']]==modules)

check('zip.directory.only', zip_index['status']=='CENTRAL_DIRECTORY_ONLY' and zip_index['inherited_member_bodies_opened']==0)
check('zip.entry.count', zip_index['entry_count']==len(zip_index['entries'])==1276)
check('zip.unique.names', len({e['name'] for e in zip_index['entries']})==len(zip_index['entries']))
check('zip.selected.names.order', zip_index['selected']==[s['archive_member'] for s in selected])
zmap={e['name']:e for e in zip_index['entries']}
layout=metadata['ORIGINAL_LAYOUT_METADATA.json']
check('layout.metadata.exact.count', len(layout['files'])==86)
check('layout.no.inherited.body', layout['inherited_object_bodies_staged']==0 and layout['original_record_bytes_changed'] is False)
for r in layout['files']:
    pin_equal('layout.'+r['relative'], (SAVED/r['pin']['path']).read_bytes(), r['pin'])
master_path=SAVED/manifest['original_master']['path']
pin_equal('original.master', master_path.read_bytes(), manifest['original_master'])
master=read(master_path)
pin_equal('original.caller', (SAVED/manifest['original_caller']['path']).read_bytes(), manifest['original_caller'])
check('original.master.six.passed', master['status']=='passed' and master['completed_targets']==modules and master['target_order']==modules)
check('original.master.candidate', master['source_commit']==plan['original']['candidate'])
check('original.master.exact.source.object', master['all_input_bytes_unchanged'] is True and master['strict_objects_and_replayed_objects_identical'] is True)
check('original.master.actions', len(master['actions'])==18)
allowed={'propext','Classical.choice','Quot.sound'}
endpoint_count=0
for s in selected:
    i=s['index']; module=s['module']; stem='target.'+str(i)
    side=metadata['recovered-objects/objects/'+module+'.json']
    z=zmap[s['archive_member']]
    original=read(SAVED/s['target_record']['path'])
    pin_equal(stem+'.original.record',(SAVED/s['target_record']['path']).read_bytes(),s['target_record'])
    check(stem+'.manifest.sidecar',side==manifest['recovered'][module]==state['recovered'][module])
    check(stem+'.master.target',original==master['targets'][module])
    check(stem+'.native.passed',original['status']=='passed' and original['stage']=='complete')
    for flag in ['source_unchanged','object_unchanged','object_unchanged_after_replay','strict_object_and_replayed_object_identical']:
        check(stem+'.original.'+flag,original[flag] is True)
    check(stem+'.native.endpoints',original['endpoints']==s['endpoints'])
    check(stem+'.native.hashes',original['source_sha256']==s['source']['sha256'] and original['object_sha256']==s['object_sha256'])
    check(stem+'.index',side['index']==i and side['module']==module)
    check(stem+'.original.identity',side['original_run_id']==plan['original']['run'] and side['original_job_id']==plan['original']['job'] and side['original_attempt']==1 and side['original_source_commit']==plan['original']['candidate'])
    check(stem+'.source.identity',side['source_blob']==s['source']['blob'] and side['source_sha256']==s['source']['sha256'] and side['source_bytes']==s['source']['bytes'])
    check(stem+'.object.identity',side['object_sha256']==s['object_sha256'])
    check(stem+'.member.identity',side['original_member']==s['archive_member'] and side['artifact_id']==artifact['id'] and side['archive_sha256']==artifact['sha256'])
    check(stem+'.member.size',0<side['object_bytes']==z['file_size']<=33554432)
    check(stem+'.member.crc',side['zip_crc32']==z['CRC'])
    check(stem+'.member.type',stat.S_ISREG(z['external_attr']>>16))
    check(stem+'.member.not.encrypted',(z['flag_bits']&1)==0)
    check(stem+'.member.compression',z['compress_type'] in (0,8))
    check(stem+'.proof.not.rerun',side['compiler_or_replay_invoked'] is False and side['new_mathematical_credit'] is False)
    check(stem+'.once.open.zero.decode',side['member_open_invocations']==1 and side['carrier_roundtrip_decode_invocations']==0)
    check(stem+'.hash.crc.verified',side['original_hash_verified'] is True and side['zip_crc_verified'] is True)
    check(stem+'.encoding',side['encoding']=='gzip-mtime0-base64-lines' and side['compression_level']==9)
    check(stem+'.carrier.limits',0<side['gzip_bytes']<=34603008 and 0<side['encoded_object_file']['bytes']<=67108864)
    for k in ['source_file','encoded_object_file']:
        q=side[k]; check(stem+'.tree.'+k,tree[q['path']]['blob']==q['blob'] and tree[q['path']]['bytes']==q['bytes'])
    pin_equal(stem+'.saved.source',(SAVED/s['source']['path']).read_bytes(),side['source_file'])
    ent=metadata['MEMBER_'+str(i)+'_ENTERED.json']
    check(stem+'.member.reservation',ent=={'central_directory_bytes':side['object_bytes'],'invocations':1,'member':s['archive_member'],'module':module,'original_object_sha256':s['object_sha256']})
    a=metadata['API_'+str(i)+'_ENTERED.json']
    check(stem+'.api.reservation',a=={'compiler_calls':0,'function':'new_target','helper_main_invocations':0,'invocations':1,'module':module})
    ar=api['results'][i]
    check(stem+'.api.result',ar['object_bytes']==side['object_bytes'] and ar['object_sha256']==s['object_sha256'] and ar['axioms']==original['axioms'] and ar['selector']==['targets',module] and ar['kind']=='new_target_already_verified')
    for stage,fn in [('build','strict-build'),('replay','official-same-object-replay'),('endpoint_audit','audit-imported-endpoints')]:
        a=original[stage]; check(stem+'.'+stage+'.status',a['exit_code']==0 and a['status']=='passed' and a['wall_timeout'] is False)
        check(stem+'.'+stage+'.limits',a['cpu_limit_seconds']==1200 and a['wall_limit_seconds']==1210 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1' and a['cpu_affinity']==[0])
        actual=read(SAVED/'inputs/native'/(fn+'-'+str(i)+'.json'))
        check(stem+'.'+stage+'.record',a==actual)
        log=(SAVED/'inputs/native'/(fn+'-'+str(i)+'.log')).read_bytes()
        check(stem+'.'+stage+'.log',hashlib.sha256(log).hexdigest()==a['log_sha256'])
    audit_text=(SAVED/'inputs/native'/('audit-imported-endpoints-'+str(i)+'.log')).read_text()
    audit_pattern=r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]"
    audit_matches=re.findall(audit_pattern,audit_text)
    audit_map={name:[x.strip() for x in terms.split(',') if x.strip()] for name,terms in audit_matches}
    check(stem+'.literal.audit.exact.map',len(audit_matches)==len(audit_map) and audit_map==original['axioms'])
    check(stem+'.literal.audit.no.extra.output',not re.sub(audit_pattern,'',audit_text).strip())
    for endpoint,axioms in original['axioms'].items():
        endpoint_count+=1
        check(stem+'.axioms.'+endpoint,set(axioms)<=allowed and axioms==original['build_axioms'][endpoint])
        check(stem+'.literal.audit.'+endpoint,audit_map.get(endpoint)==axioms)
check('original.endpoint.count',endpoint_count==15)
failed=[c for c in checks if not c['pass']]
result={'schema':'p196.remaining6.hosted-recovery-metadata-binding.v1','status':'PASS_METADATA_CARRIER_BYTES_PENDING' if not failed else 'FAIL','checks':len(checks),'failures':failed,'recovery_receipt':paths['receipt'],'original_receipt':plan['original']['receipt'],'original_publication_exit_code':1,'eligible_targets':modules if not failed else [],'carrier_reads':0,'decode_invocations':0,'context_extended':False,'details':checks}
out=ROOT/'METADATA_CHECK.json';data=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();out.write_bytes(data)
print(json.dumps({'status':result['status'],'checks':len(checks),'failures':failed,'report':pin(data)}))
raise SystemExit(1 if failed else 0)
