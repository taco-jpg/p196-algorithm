import copy,hashlib,json,pathlib
ROOT=pathlib.Path(__file__).resolve().parent
OUT=ROOT/"authenticated"
def pin(d):
    return {"bytes":len(d),"sha256":hashlib.sha256(d).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(d)).encode()+b"\0"+d).hexdigest()}
def save(n,v):
    p=OUT/n;p.write_bytes((json.dumps(v,indent=2,sort_keys=True)+"\n").encode());return pin(p.read_bytes())
def read(n):
    p=OUT/n
    return json.loads((p if p.is_file() else ROOT/n).read_bytes())
cfg=read('INPUTS.json');auth=read('AUTHENTICATION.json');binding=read('BINDING.json');inner=read('INNER_MEMBERS.json');cache=read('raw/cache-files.json');keys=read('ACTUAL_OBJECT_KEYS.json');ledger=read('raw/actual-ledger.json');pre=read('raw/evidence/w20-prebuild-verification.json');resource=read('raw/evidence/w20-resource-monitor.json');base=read('PRIOR_OBJECT_INVENTORY.json');oldcost=read('PRIOR_OBJECT_RESOURCES.json');graph=read('IMPORT_GRAPH.json')
objects=copy.deepcopy(base);costs=copy.deepcopy(oldcost);new={};prior_three=read('PRIOR_THREE_UNREPLAYED.json');rows={x['module']:x for x in pre['rows']}
assert len(auth['newly_built_unreplayed_modules'])==2 and len(base)==146 and len(keys)==148
rawresource=pin((OUT/'raw/evidence/w20-resource-monitor.json').read_bytes())
for m in sorted(auth['newly_built_unreplayed_modules']):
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
save('OBJECT_INVENTORY.json',objects);save('OBJECT_RESOURCES.json',costs);save('NEW_THIS_ATTEMPT_OBJECTS.json',new);new={**prior_three,**new};assert len(new)==5;save('NEW_UNREPLAYED_OBJECTS.json',new)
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
failed={'P196.W20ScalarT240.Terminal32FourFifteenBound'}
closures={m:closure(m) for m in sorted(new)};intersections={m:sorted(set(v)&failed) for m,v in closures.items()};assert not any(intersections.values())
save('SOURCE_IMPORT_GUARD.json',{'schema':'p196-priority8-five-unreplayed-source-import-guard-v1','source_commit':binding['source_commit'],'source_count':151,'original_inputs':pin((ROOT/'INPUTS.json').read_bytes()),'original_import_graph':pin((ROOT/'IMPORT_GRAPH.json').read_bytes()),'graph_origin':'Existing reviewed exact-source import inventory; no parser or compiler rerun.','candidate_repaired_modules':sorted(failed),'successful_module_closures':closures,'intersections':intersections,'later_source_revision_map_still_required':True,'acceptance_inferred':False})
save('FAILED_SOURCE_RESOURCES.json',{m:{'source':cfg['source_files']['lean/'+m.replace('.','/')+'.lean'],'original_run_id':binding['original_run_id'],'resource_receipt':rawresource,'native_invocations':[x for x in resource['invocations'] if x['module']==m],'actual_attempt_seconds':resource['module_totals_seconds'][m],'actual_object_present':False,'applied_to_successful_objects':False,'canonical_replayed':False} for m in sorted(failed)})

save("FAILED_SOURCE_HISTORY.json",{"schema":"p196-priority8-failed-source-history-v1","original_attempt_51714470701":read("PRIOR_FAILED_SOURCE_RESOURCES.json"),"current_attempt_51724162737":read("FAILED_SOURCE_RESOURCES.json"),"failed_attempts_applied_to_successful_objects":False})
print(json.dumps({"objects":len(objects),"old_unchanged":len(base),"own_unreplayed":len(new),"ledger_entries":len(ledger),"new_costs":{m:r["resource"]["compile_replay_seconds"] for m,r in read("NEW_THIS_ATTEMPT_OBJECTS.json").items()},"pins":{n:pin((OUT/n).read_bytes()) for n in ("OBJECT_INVENTORY.json","OBJECT_RESOURCES.json","NEW_UNREPLAYED_OBJECTS.json","NEW_THIS_ATTEMPT_OBJECTS.json","SOURCE_IMPORT_GUARD.json","FAILED_SOURCE_RESOURCES.json","FAILED_SOURCE_HISTORY.json")}}))
