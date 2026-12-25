import copy, hashlib, json, pathlib, shutil, subprocess, sys, zipfile
ROOT=pathlib.Path(__file__).resolve().parent
OUT=ROOT/'retained'; OUT.mkdir(exist_ok=False)
def pin(d):
    return {'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()}
def save(n,v):
    p=OUT/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes((json.dumps(v,indent=2,sort_keys=True)+'\n').encode());return pin(p.read_bytes())
def read(n):return json.loads((OUT/n).read_bytes())
shutil.copytree(ROOT/'authenticated',OUT,dirs_exist_ok=True)
for n in ('AUTHENTICATION.json','LOCAL_FILE_PINS.json','BINDING.json','DOWNLOAD_CHECK.json','ORIGINAL_RUN_API.json','ORIGINAL_ARTIFACTS_API.json','INPUTS.json','BASELINE_OBJECTS.json','BASELINE_RESOURCES.json','BASELINE_LEDGER.json','IMPORT_GRAPH.json','authenticate.py','reassemble.py'):
    shutil.copyfile(ROOT/n,OUT/n)
cfg=read('INPUTS.json');auth=read('AUTHENTICATION.json');binding=read('BINDING.json');inner=read('INNER_MEMBERS.json');cache=read('raw/cache-files.json');keys=read('ACTUAL_OBJECT_KEYS.json');ledger=read('raw/actual-ledger.json');pre=read('raw/evidence/w20-prebuild-verification.json');resource=read('raw/evidence/w20-resource-monitor.json');base=read('BASELINE_OBJECTS.json');oldcost=read('BASELINE_RESOURCES.json');graph=read('IMPORT_GRAPH.json')
objects=copy.deepcopy(base);costs=copy.deepcopy(oldcost);new={};rows={x['module']:x for x in pre['rows']}
assert len(auth['new_objects_present'])==3 and len(base)==143 and len(keys)==146
rawresource=pin((OUT/'raw/evidence/w20-resource-monitor.json').read_bytes())
for m in sorted(auth['new_objects_present']):
    stem='.lake/build/lib/lean/'+m.replace('.','/');src=cfg['source_files']['lean/'+m.replace('.','/')+'.lean']
    obj={s:inner[stem+s] for s in ('.olean','.ilean','.trace')}
    obj.update(actual_object_key=keys[m],source_sha256=src['sha256'],olean_sha256=obj['.olean']['sha256'],trace_sha256=obj['.trace']['sha256'])
    assert m not in ledger and rows[m]['status']=='built-unreplayed' and rows[m]['returncode']==0 and rows[m]['capture']['full_capture'] is True
    outputs={p:cache['files'][p] for p in cache['modules'][m]};assert len(outputs)==7
    for p,v in outputs.items():assert inner[p]=={k:v[k] for k in ('bytes','sha256')}==rows[m]['output_files']['lean/'+p]
    native=[x for x in resource['invocations'] if x['module']==m];assert len(native)==1 and native[0]['kind']=='compile'
    sec=resource['module_totals_seconds'][m];assert sec==native[0]['elapsed_seconds'] and 0<sec<1200 and native[0]['max_observed_kernel_rss_peak_bytes']<=6*1024**3
    rec={'actual_object_key':keys[m],'source_sha256':src['sha256'],'olean_sha256':obj['olean_sha256'],'trace_sha256':obj['trace_sha256'],'known_same_object_compile_replay_seconds':sec,'compile_replay_seconds':sec,'earlier_historical_cost_unknown':False,'zero_lifetime_cost_inferred':False,'no_historical_cost_reset':True,'status':'BUILT_UNREPLAYED_NO_ACCEPTED_LEDGER_ENTRY','canonical_replayed':False,'accepted_key_claimed':False,'source_commit':binding['source_commit'],'run_id':binding['original_run_id'],'job_id':binding['original_job_id'],'resource_receipt':rawresource,'cost_kind':'actual_original_native_compile_only','native_invocations':native}
    objects[m]=obj;costs[m]=rec;new[m]={**obj,'source':src,'output_files':outputs,'resource':rec,'accepted_ledger_entry_present':False}
assert all(objects[m]==base[m] and costs[m]==oldcost[m] for m in base)
save('OBJECT_INVENTORY.json',objects);save('OBJECT_RESOURCES.json',costs);save('NEW_UNREPLAYED_OBJECTS.json',new)
def closure(m):
    seen=set();pending=[m]
    while pending:
        x=pending.pop()
        if x in seen:continue
        if x not in graph:
            assert x == 'Std', 'unexpected external import'
            continue
        seen.add(x);pending.extend(graph[x])
    return sorted(seen)
failed={'P196.W20ScalarT240.Terminal32ThirdNineBound','P196.W20ScalarT240.Terminal36EightTwelveFourteenTenEarlier'}
closures={m:closure(m) for m in sorted(new)};intersections={m:sorted(set(v)&failed) for m,v in closures.items()};assert not any(intersections.values())
save('SOURCE_IMPORT_GUARD.json',{'schema':'p196-priority8-three-unreplayed-source-import-guard-v1','source_commit':binding['source_commit'],'source_count':151,'original_inputs':pin((OUT/'INPUTS.json').read_bytes()),'original_import_graph':pin((OUT/'IMPORT_GRAPH.json').read_bytes()),'graph_origin':'Existing reviewed exact-source import inventory; no parser or compiler rerun.','candidate_repaired_modules':sorted(failed),'successful_module_closures':closures,'intersections':intersections,'later_source_revision_map_still_required':True,'acceptance_inferred':False})
save('FAILED_SOURCE_RESOURCES.json',{m:{'source':cfg['source_files']['lean/'+m.replace('.','/')+'.lean'],'original_run_id':binding['original_run_id'],'resource_receipt':rawresource,'native_invocations':[x for x in resource['invocations'] if x['module']==m],'actual_attempt_seconds':resource['module_totals_seconds'][m],'actual_object_present':False,'applied_to_successful_objects':False,'canonical_replayed':False} for m in sorted(failed)})
archives=[]
for r in sorted(binding['artifacts'],key=lambda x:x['name']):
    name=r['name'];d=(ROOT/(name+'.zip')).read_bytes();assert len(d)==r['bytes'] and hashlib.sha256(d).hexdigest()==r['sha256'];parts=[]
    for i,off in enumerate(range(0,len(d),512*1024)):
        b=d[off:off+512*1024];rel=f'parts/{name}/{i:03d}.bin';p=OUT/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);parts.append({'index':i,'path':rel,**pin(b)})
    with zipfile.ZipFile(ROOT/(name+'.zip')) as z:n=len(z.infolist())
    archives.append({'name':name,'original_artifact_id':r['artifact_id'],'original_role':name,'zip_bytes':len(d),'zip_sha256':r['sha256'],'zip_members':n,'parts':parts})
save('ARCHIVES.json',{'schema':'p196-original-actions-zip-parts-v1','original_source_commit':binding['source_commit'],'original_run_id':binding['original_run_id'],'original_status':binding['original_run_conclusion'],'archives':archives})
cmd=[sys.executable,'-B',str(OUT/'reassemble.py'),'--output',str(ROOT/'roundtrip')];done=subprocess.run(cmd,capture_output=True,text=True)
save('RESTORE_CHECK.json',{'schema':'p196-original-failure-zip-restore-check-v1','command':cmd,'returncode':done.returncode,'stdout':done.stdout,'stderr':done.stderr,'compiler_invoked':False,'cache_installed':False,'ledger_modified':False,'acceptance_inferred':False});assert done.returncode==0,done.stderr
for r in archives:assert (ROOT/'roundtrip'/(r['name']+'.zip')).read_bytes()==(ROOT/(r['name']+'.zip')).read_bytes()
(OUT/'README.md').write_text('# Original priority8 failure evidence\n\nRun 51714470701 at a395d2f674952f6683209b4faff962208407651b failed. Both original ZIP archives are preserved exactly in checked parts. No accepted artifact or canonical invocation exists.\n\nThree fresh modules compiled and remain unreplayed; one source failed and one timed out. Three later targets were not invoked. The original interrupted receipt still says running for the timed-out target and is retained unchanged.\n\nAll 143 existing foundation objects, 1,001 outputs and the 6,591-entry ledger are unchanged. Three new objects add 21 genuine outputs and no accepted ledger entry. Successful-object costs and the two failed-source costs remain separate.\n\nRetention and archive roundtrip used no compiler, proof replay, cache installation or ledger mutation. No mathematical acceptance is inferred.\n')
index={p.relative_to(OUT).as_posix():pin(p.read_bytes()) for p in sorted(OUT.rglob('*')) if p.is_file()}
(ROOT/'RETENTION_FILE_INDEX.json').write_bytes((json.dumps(index,indent=2,sort_keys=True)+'\n').encode())
print(json.dumps({'files':len(index),'parts':sum(n.startswith('parts/') for n in index),'objects':len(objects),'new_unreplayed':len(new),'ledger_entries':len(ledger),'archive_roundtrip':'PASS','pins':{n:index[n] for n in ('ARCHIVES.json','AUTHENTICATION.json','RESTORE_CHECK.json','OBJECT_INVENTORY.json','OBJECT_RESOURCES.json','NEW_UNREPLAYED_OBJECTS.json','SOURCE_IMPORT_GUARD.json')}}))
