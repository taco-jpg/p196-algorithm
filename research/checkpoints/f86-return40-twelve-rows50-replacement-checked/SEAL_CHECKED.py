from pathlib import Path
import base64, gzip, hashlib, json, re, shutil

root = Path(__file__).resolve().parent
packet = root / 'checked_packet'
assert not packet.exists()
module = 'Return40TwelveRows50'

def pin(p):
    b = Path(p).read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'mode': '100644'}

def dump(p, value):
    with p.open('x') as f:
        f.write(json.dumps(value, indent=2)+'\n')

r = json.loads((root/'LEAN_VERIFICATION.json').read_text())
a = json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
p = json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
i = json.loads((root/'INPUT_BINDINGS.json').read_text())
history = json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
checks = []
def ck(name, value):
    checks.append({'name': name, 'pass': bool(value)})
    assert value, name

ck('complete three stages', r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
   and [s['stage'] for s in r['stages']]==['compile','official_replay','imported_audit'])
ck('exact frozen source', pin(root/(module+'.lean'))==r['source']==i['source'])
ck('exact literal audit', pin(root/(module+'Audit.lean'))==r['audit']==i['audit'])
ck('source commit', r['exact_source_revision']=='2311e472a451031839a8fdc717016253c2646cfd')
ck('frozen prelaunch', p['commit']=='a3be8a7135349bc79ccb3b7e6d7cb438b72eec6f'
   and p['status']=='PASS_COMPLETE_PRELAUNCH_READBACK' and p['whole_files']==9)
for field, name in [('runner','verify_three_stages.py'),('inputs','INPUT_BINDINGS.json'),
                    ('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json')]:
    ck('prelaunch '+field, pin(root/name)==p[field])
ck('first replacement activation', r['native_processes_started']==3 and r['accepted_supplier_reruns']==0)
ck('exact object', pin(root/(module+'.olean'))==r['object'])
ck('Foundation', r['dependency_count']==1 and pin(i['foundation']['path'])==r['foundation'])
ck('runtime scope', r['runtime_standard_precheck']=={'standard':1471,'runtime':5,'content_and_permissions':'EXACT'})
ck('CPU1 resources', r['affinity_selection']['selected_cpu']==1 and r['limits']==
   {'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
ck('claim live through finish', r['stages'][-1]['timing']['combined_end']['unix_ns']//1000000<a['task']['expiresAt'])
ck('prior costs preserved', history['column50_total_seconds']==518.2130373779873
   and r['prior_aggregate_seconds']==history['column50_total_seconds']
   and r['separate_original153_remaining_seconds']==history['separate_original153_remaining_seconds'])
for s in r['stages']:
    stage=s['stage']
    ck(stage+' success', s['returncode']==0 and not s['timed_out'])
    ck(stage+' exact object', s['object']==r['object'])
    ck(stage+' log', pin(root/s['log'])['sha256']==s['log_sha256'])
    ck(stage+' resources', pin(root/(stage+'.resource.json'))==s['resource_evidence_binding']
       and s['resource_evidence']=={'affinity':[1],'cpu':[60,60],'memory':[8589934592,8589934592],
                                    'stack':[67108864,67108864]})
    ck(stage+' input postcheck', s['runtime_unchanged'] and s['exact_foundation_unchanged']
       and s['dependency_objects_unchanged'] and s['runtime_and_standard_postcheck']==r['runtime_standard_precheck'])
    t=s['timing']
    ck(stage+' timing order', all(t[x]['monotonic_ns']<=t[y]['monotonic_ns'] for x,y in
       zip(['combined_begin','launch_begin','launch_end','wait_begin','wait_end'],
           ['launch_begin','launch_end','wait_begin','wait_end','combined_end'])))
    ck(stage+' combined charge', abs(s['seconds']-t['combined_wall_charge_seconds'])<1e-12)
ck('empty replay log', (root/'official_replay.log').read_bytes()==b'')
for name, declaration in [('compile.log','P196.Research.Return40TwelveRows50Scalars.six_next_two_rows'),
                          ('imported_audit.log','P196.Research.Return40TwelveRows50ScalarsAudit.literal_six_next_two_rows')]:
    text=(root/name).read_text()
    match=re.fullmatch("'"+re.escape(declaration)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*",text)
    ck(name+' exact declaration output', match is not None)
    axioms={s.strip() for s in (match.group(1) or '').split(',') if s.strip()}
    ck(name+' standard axioms only', axioms<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in text)
ck('honest mathematical scope', not r['full_project_endpoint_compiled'] and r['accepted_global_pool_change']==0
   and r['P196']=='UNDECIDED')

packet.mkdir()
names=[module+'.lean',module+'Audit.lean','verify_three_stages.py','INPUT_BINDINGS.json',
       'PRIOR_ATTEMPT_HISTORY.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json',
       'PRELAUNCH_WHOLE_READBACK.json','ROOT_SOURCE_APPLICATION_REVIEW.json','WRAPPER_DELTA.json',
       'PREPARATION.json','LEAN_VERIFICATION.json','ACTIVATION_CONSUMED.json',
       'compile.log','official_replay.log','imported_audit.log',
       'compile.resource.json','official_replay.resource.json','imported_audit.resource.json','SEAL_CHECKED.py',
       'SEAL_CHECKED_SYNTAX_FAILURE.py.txt','SEALER_PREEXECUTION_FAILURE.json']
for name in names:
    shutil.copyfile(root/name,packet/name)
    assert pin(root/name)==pin(packet/name)
obj=(root/(module+'.olean')).read_bytes()
compressed=gzip.compress(obj,compresslevel=9,mtime=0)
parts=[]
for index, offset in enumerate(range(0,len(compressed),300000)):
    block=compressed[offset:offset+300000]
    name='object_segment_'+str(index).zfill(3)+'.b64'
    (packet/name).write_text(base64.b64encode(block).decode()+'\n')
    parts.append({'index':index,'offset':offset,'path':name,'encoded':pin(packet/name),
                  'decoded_bytes':len(block),'decoded_sha256':hashlib.sha256(block).hexdigest()})
reassembled=b''.join(base64.b64decode((packet/x['path']).read_text()) for x in parts)
ck('complete object carrier roundtrip', reassembled==compressed and gzip.decompress(reassembled)==obj)
encoding={'schema':1,'encoding':'ordered-gzip-base64-parts','module':module,'object':r['object'],
          'gzip_bytes':len(compressed),'gzip_sha256':hashlib.sha256(compressed).hexdigest(),'parts':parts}
dump(packet/'OBJECT_ENCODING.json',encoding)
report={'schema':1,'status':r['status'],'source_commit':r['exact_source_revision'],'prelaunch':p['commit'],
        'source':r['source'],'audit':r['audit'],'object':r['object'],'current_native_session':65376,
        'native_session_closed':True,'native_exit_code':0,'stages':r['stages'],'axioms':r['axioms'],
        'current_attempt_seconds':r['current_attempt_seconds'],
        'column50_cumulative_seconds':r['all_column50_seconds_including_preserved_history'],
        'original153_separate_remaining_seconds':r['separate_original153_remaining_seconds'],
        'result':'Under the exact17 scalar inputs, the two complete seven-coordinate rows are (10,0,1,3,0,0,0) and (11,2,5,12,0,0,1).',
        'same_history_wrapper_compiled':False,'canonical_pool_admission':False,
        'full5145_runtime_equivalence_claimed':False,'P196':'UNDECIDED','coarse_obligations_open':7}
dump(packet/'COMPONENT_REPORT.json',report)
dump(packet/'SAVED_DATA_CHECKS.json',{'checks':checks,'passed':len(checks),'failed':0,'native_reruns':0})
(packet/'README.md').write_text('Checked scalar replacement for the recovered SAME-history exclusion. Exact source, official object replay, and literal public type all pass. The unrecovered older scalar draft remains a distinct unverified history item. The two complete rows are (10,0,1,3,0,0,0) and (11,2,5,12,0,0,1). All 1471 standard objects, five runtime components, and the accepted Foundation object were pinned before and after each native stage. This component does not compile its downstream history wrapper or prove P196. Earlier failed-attempt costs remain charged.\n')
manifest={str(p.relative_to(packet)):pin(p) for p in sorted(packet.rglob('*')) if p.is_file()}
dump(root/'CHECKED_PACKET_MANIFEST.json',manifest)
print(json.dumps({'files':len(manifest),'bytes':sum(f['bytes'] for f in manifest.values()),
                  'saved_data_checks':len(checks),'object_parts':len(parts),'status':r['status']}))
