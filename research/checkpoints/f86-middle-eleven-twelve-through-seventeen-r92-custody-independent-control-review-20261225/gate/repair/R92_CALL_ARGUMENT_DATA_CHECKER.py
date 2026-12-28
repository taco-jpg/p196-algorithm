"""Pure saved-text/JSON DATA checks; no controller/helper execution."""
from pathlib import Path
import ast, copy, hashlib, json, sys
def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(root):
    root=Path(root); checks=[]
    def read(p): return (root/p).read_bytes()
    def js(p): return json.loads(read(p))
    def ck(n,a,e=True):
        def brief(v):
            s=json.dumps(v,sort_keys=True,ensure_ascii=False)
            return v if len(s)<800 else {'canonical_bytes':len(s.encode()),'canonical_sha256':hashlib.sha256(s.encode()).hexdigest()}
        checks.append({'name':n,'passed':a==e,'actual':brief(a),'expected':brief(e)})
    old=read('history/failed_run/run_gate.py').decode();new=read('run_gate.CORRECTION.py').decode();d=js('CONTROLLER_DELTA.json');w=old
    ck('old.binding',fp(old.encode()),d['prior']);ck('new.binding',fp(new.encode()),d['corrected'])
    for i,o in enumerate(d['operations']):
        ck('forward.unique.'+str(i),w.count(o['before']),1);w=w.replace(o['before'],o['after'])
    ck('forward.whole',w,new)
    for i,o in reversed(list(enumerate(d['operations']))):
        ck('inverse.unique.'+str(i),w.count(o['after']),1);w=w.replace(o['after'],o['before'])
    ck('inverse.whole',w,old)
    ot,nt=ast.parse(old),ast.parse(new)
    of={n.name:n for n in ot.body if isinstance(n,ast.FunctionDef)};nf={n.name:n for n in nt.body if isinstance(n,ast.FunctionDef)}
    ck('all_function_names',list(nf),list(of))
    for n in nf:
        if n not in ['validate_admission','preflight']:ck('unchanged.function.'+n,ast.get_source_segment(new,nf[n]),ast.get_source_segment(old,of[n]))
    ck('unchanged.assignments',[ast.dump(n) for n in nt.body if isinstance(n,ast.Assign)],[ast.dump(n) for n in ot.body if isinstance(n,ast.Assign)])
    m=js('accepted62/accepted_imports.json');hr=read('accepted62/INPUTS38_HANDOFF.json');h=json.loads(hr)['original35'];origin=js('HISTORICAL_CUSTODY_ORIGIN.json')
    rows=[r for r in m['imports'] if r['original_acceptance'].get('cohort')=='R92_ORIGINAL35'];records=[r['original_acceptance']['original_record'] for r in rows];p=m['providers']['original_r92_35'];argument={'original35':h}
    ck('old.argument_lacks_original35','original35' not in js('accepted62/ACCEPTED62_HANDOFF.json'))
    for n in ['ACCEPTED62_HANDOFF.json','accepted_imports.json']:ck('saved.exact.'+n,fp(read('accepted62/'+n)),fp(read('history/failed_run/accepted62/'+n)))
    ck('historical.whole_binding',fp(hr),origin['binding']);ck('historical.manifest_authority',fp(hr)['sha256'],m['authority']['handoff_sha256'])
    ck('custody.exact_projection',h,origin['original35_projection']);ck('custody.record_count',len(records),35);ck('custody.unique_modules',len({r['module'] for r in records}),35)
    ck('custody.record_order',h['records'],records);ck('custody.provider',h['archive'],{'artifact_id':p['artifact_id'],'bytes':p['bytes'],'run_id':p['original_run'],'sha256':p['sha256']})
    ck('custody.context_authority',h['current24_context_review']['sha256'],m['authority']['r92_context_review_sha256'])
    ck('custody.trace_counts',[sum(r['trace'] is not None for r in records),sum(r['trace'] is None for r in records)],[18,17])
    def relationship(x):
        try:return len(records)==35 and len({r['module'] for r in records})==35 and x['records']==records and x['archive']=={'artifact_id':p['artifact_id'],'bytes':p['bytes'],'run_id':p['original_run'],'sha256':p['sha256']} and x['current24_context_review']['sha256']==m['authority']['r92_context_review_sha256']
        except (KeyError,TypeError):return False
    ck('translated.data_relationship',relationship(h))
    mutations=[('missing_archive',lambda x:x.pop('archive')),('missing_records',lambda x:x.pop('records')),('archive_sha',lambda x:x['archive'].__setitem__('sha256','0'*64)),('record_count',lambda x:x['records'].pop()),('object_mode',lambda x:x['records'][0]['object'].__setitem__('mode',0)),('replay_key',lambda x:x['records'][0].__setitem__('original_provider_replay_key','0'*64)),('context_sha',lambda x:x['current24_context_review'].__setitem__('sha256','0'*64))]
    for n,f in mutations:
        x=copy.deepcopy(h);f(x);ck('negative.'+n,relationship(x),False)
    ck('flow.return',ast.dump(nf['validate_admission'].body[-1].value),ast.dump(ast.parse('({"original35": original35}, modules, graph)',mode='eval').body))
    pre=ast.get_source_segment(new,nf['preflight'])
    ck('flow.preflight_receives',pre.count('handoff, modules, graph = validate_admission(packet, manifest, restore)'),1)
    ck('flow.preflight_returns',pre.count('return helper, restore, targets, handoff, manifest, modules, graph, frozen'),1)
    ck('flow.main_receives',ast.get_source_segment(new,nf['main']).count('helper, restore, targets, handoff, manifest, modules, graph, frozen = preflight(packet, pins)'),1)
    for caller,callee,index in [('main','restore_inputs63',4),('restore_inputs63','bind_restored',5)]:
        calls=[n for n in ast.walk(nf[caller]) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id==callee]
        ck('flow.unique.'+callee,len(calls),1);ck('flow.handoff.'+callee,ast.dump(calls[0].args[index]),ast.dump(ast.Name(id='handoff',ctx=ast.Load())))
    ck('flow.required_whole_handoff','"accepted62/INPUTS38_HANDOFF.json"' in pre)
    def key_path(n):
        keys=[]
        while isinstance(n,ast.Subscript) and isinstance(n.slice,ast.Constant) and isinstance(n.slice.value,str):
            keys.insert(0,n.slice.value);n=n.value
        return (n.id,tuple(keys)) if isinstance(n,ast.Name) and keys else None
    accesses={p for n in ast.walk(nf['bind_restored']) if (p:=key_path(n)) and p[0] in ('handoff','old','spec')}
    ck('consumer.handoff_paths',sorted([list(p) for a,p in accesses if a=='handoff']),[['original35'],['original35','archive'],['original35','archive','bytes'],['original35','archive','sha256'],['original35','records']])
    for _,keys in sorted(x for x in accesses if x[0]=='handoff'):
        v=argument
        for k in keys:v=v[k]
        ck('consumer.present.'+'.'.join(keys),v is not None)
    for i,(row,r) in enumerate(zip(rows,records)):
        prefix='record.%02d.'%i
        ck(prefix+'module_and_imports',[r['module'],r['imports']],[row['module'],row['imports']])
        ck(prefix+'object_fields',{k:r['object'][k] for k in ['bytes','sha256','mode','path']},{'bytes':row['object']['bytes'],'sha256':row['object']['sha256'],'mode':row['object']['original_mode'],'path':row['object']['member']})
        ck(prefix+'replay_key',r['original_provider_replay_key'],row['original_acceptance']['original_provider_replay_key'])
        ck(prefix+'source_provider',any(s['path']==row['source']['member'] and s['sha256']==row['source']['sha256'] and s['bytes']==row['source']['bytes'] and s['mode']==row['source']['original_mode'] for s in r['source_records']))
        for _,keys in sorted(x for x in accesses if x[0]=='old'):
            if keys[:1]==('trace',) and r['trace'] is None and len(keys)>1:continue
            v=r
            for k in keys:v=v[k]
        ck(prefix+'all_consumer_record_keys_present',True)
        selected=r['source_records']+[r['object']]+([r['trace']] if r['trace'] is not None else [])
        for spec in selected:
            for _,keys in sorted(x for x in accesses if x[0]=='spec'):
                v=spec
                for k in keys:v=v[k]
        ck(prefix+'all_selected_member_keys_present',all(type(s['bytes']) is int and type(s['mode']) is int and isinstance(s['path'],str) and len(s['sha256'])==64 for s in selected))
        if r['trace'] is None:ck(prefix+'null_key',r['original_provider_replay_key'] is None)
        else:
            t=row['original_acceptance']['trace_provider'];ck(prefix+'trace_fields',{k:r['trace'][k] for k in ['path','bytes','sha256','mode']},{'path':t['member'],'bytes':t['bytes'],'sha256':t['sha256'],'mode':t['original_mode']})
    run=js('history/failed_run/run.json')
    for k,e in [('status','failed'),('failure',"'original35'"),('targets',[]),('stages',[]),('native_processes_started',0),('old_source_compilations',0),('old_replays',0),('canonical_key_updates',0),('canonical_activation',False)]:ck('failure.'+k,run[k],e)
    ck('failure.exact_trace',"KeyError: 'original35'\n" in read('history/failed_run/controller.log').decode())
    return {'schema':1,'status':'PASS' if all(c['passed'] for c in checks) else 'FAIL','checks':len(checks),'failed':sum(not c['passed'] for c in checks),'records':checks,'actual_call_argument':argument,'consumer_literal_key_paths':[{'root':a,'keys':list(p)} for a,p in sorted(accesses)],'controller_executions':0,'helper_executions':0,'native_executions':0,'original_provider_requests':0}
if __name__=='__main__':
    r=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(r,indent=2,ensure_ascii=False)+'\n');print(json.dumps({k:r[k] for k in ['status','checks','failed']}));raise SystemExit(bool(r['failed']))
