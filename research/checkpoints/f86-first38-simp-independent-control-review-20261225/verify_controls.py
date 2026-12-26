from pathlib import Path
import ast, copy, hashlib, json, re, stat, shutil

P=Path('/home/agent/uniform_first38_simp_gate_0001/packet')
B=Path('/home/agent/root_five_nine38_recdepth_original_51881502003/original/r64-five-nine-eighth-first-bootstrap')
O=Path('/home/agent/root_first38_simp_control_review/packet')
A=json.loads(Path('/home/agent/root_first38_control_authorities.json').read_text())
R=json.loads(Path('/home/agent/root_first38_fresh_read_bodies.json').read_text())
C=[]
def ck(n,v):
    C.append({'name':n,'passed':bool(v)})
    if not v: raise AssertionError(n)
def j(p): return json.loads(p.read_text())
def sp(b): return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,v):
    p=O/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n');p.chmod(0o644)
def funcs(p):
    s=p.read_text();ls=s.splitlines(keepends=True)
    return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}

def run():
    O.mkdir(parents=True,exist_ok=True)
    candidate=A['candidate'];cm=A['current_commit'];ct=A['current_tree'];bt=A['baseline_tree']
    ck('exact current commit parent and tree',cm['sha']==candidate['commit'] and cm['tree']['sha']==candidate['tree'] and [v['sha'] for v in cm['parents']]==[candidate['parent']])
    for name,trees,allowed in [('root',A['root_trees'],'research'),('research',A['research_trees'],'checkpoints'),('checkpoints',A['checkpoint_trees'],'f86-five-nine-eighth-first-simp-repair-native-20261225')]:
        current,prior=trees
        ck('whole untruncated '+name+' trees',not current['truncated'] and not prior['truncated'])
        m=lambda t:{x['path']:{k:v for k,v in x.items() if k!='url'} for x in t['tree'] if x['path']!=allowed}
        ck('all other '+name+' entries exact',m(current)==m(prior))
        if name=='checkpoints':ck('sole new checkpoint subtree',len(current['tree'])==len(prior['tree'])+1 and all(x['path']!=allowed for x in prior['tree']))
    paths={str(p.relative_to(P)):p for p in P.rglob('*') if p.is_file()};specs={n:sp(p.read_bytes()) for n,p in paths.items()}
    blobs={e['path']:e for e in ct['tree'] if e['type']=='blob'};oldblobs={e['path']:e for e in bt['tree'] if e['type']=='blob'}
    ck('1053 complete actual current bodies',len(paths)==len(blobs)==1053 and set(paths)==set(blobs) and not ct['truncated'])
    for n,p in paths.items():
        e=blobs[n];s=specs[n]
        ck('actual complete Git identity '+n,e['sha']==s['git_blob_sha1'] and e['size']==s['bytes'] and e['mode']=='100644' and stat.S_ISREG(p.lstat().st_mode) and stat.S_IMODE(p.stat().st_mode)==0o644)
    ck('33 independent fresh whole remote reads',len(R)==33 and len({r['path'] for r in R})==33)
    for r in R:ck('fresh actual whole body '+r['path'],r['body'].encode()==paths[r['path']].read_bytes() and r['sha']==specs[r['path']]['git_blob_sha1'])
    preservation=j(P/'ORIGINAL936_BASELINE_PRESERVATION.json')
    ck('936 original current Git identities',preservation['baseline_commit']=='932bfeebcd8939dfa7973f74be897316a399f957' and preservation['baseline_subtree']==bt['sha'] and len(preservation['files'])==len(oldblobs)==936 and not bt['truncated'])
    for r in preservation['files']:
        n=r['path'];body=(B/n).read_bytes();s=sp(body);e=oldblobs[n]
        ck('full original936 body '+n,body==paths[r['current_preserved_path']].read_bytes() and e['sha']==s['git_blob_sha1'] and e['size']==s['bytes'] and e['mode']==s['mode'] and all(r[k]==s[k] for k in s))
    failure=j(P/'ORIGINAL_FAILURE_BINDINGS.json');fr=j(Path('/home/agent/root_five_nine_first_custody_first_readback.json'))
    ck('33 original failure bodies bound',failure['failure_commit']==fr['commit']=='ddf0c127e6dfd11c359d2cd39da256d3858eaef5' and len(failure['exact_files'])==fr['complete_evidence_bodies']==33 and failure['native_acceptance'] is False)
    for r in failure['exact_files']:
        n=r['path'];n=n if n.startswith('actual_51881502003_1/') else 'actual_51881502003_1/'+n
        ck('complete preserved failure '+n,all(specs[n][k]==r[k] for k in ['bytes','sha256','git_blob_sha1','mode']))
    pins=j(P/'gate_pins.json');oldpins=j(B/'gate_pins.json');req=j(P/'CONTROL_REVIEW_REQUIREMENTS.json')
    scope={'accepted_inputs':38,'new_modules':1,'new_endpoints':1,'native_stages':3}
    limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
    ck('disabled exact scope and unchanged process bounds',pins['enabled'] is False and pins['new_scope']==req['approved_scope']==scope and pins['limits']==oldpins['limits']==req['approved_limits']==limits)
    ck('1052 complete immutable pin domain',len(pins['files'])==1052 and set(pins['files'])==set(paths)-{'gate_pins.json'})
    for n,h in pins['files'].items(): ck('exact SHA256 pin '+n,specs[n]['sha256']==h)
    ck('pending review exact two-field descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':specs['INDEPENDENT_CONTROL_REVIEW.json']['sha256']} and j(P/'INDEPENDENT_CONTROL_REVIEW.json')['status']!=req['required_status'])
    for name,excluded in [('SOURCE_MANIFEST.json','excluded_self_describing_files'),('BODY_BINDINGS.json','excluded')]:
        m=j(P/name);rows={r['path']:r for r in m['rows']}
        ck('complete metadata domain '+name,len(rows)==len(m['rows']) and set(rows)==set(paths)-set(m[excluded]))
        for n,r in rows.items():ck('whole metadata binding '+name+':'+n,all(r[k]==specs[n][k] for k in specs[n]))
    for name,dn,count in [('run_gate.py','CONTROLLER_DELTA.json',9),('WORKFLOW.yml','WORKFLOW_DELTA.json',2)]:
        d=j(P/dn);old=(B/name).read_bytes();new=(P/name).read_bytes();v=old
        ck('exact code delta endpoint '+name,d['before']==sp(old) and d['after']==sp(new) and d['groups']==len(d['changes'])==count)
        for g in d['changes']:
            ck('code forward occurrence '+name+':'+g['label'],v.count(g['before'].encode())==g['count']);v=v.replace(g['before'].encode(),g['after'].encode())
        ck('complete code forward '+name,v==new)
        for g in reversed(d['changes']):
            ck('code inverse occurrence '+name+':'+g['label'],v.count(g['after'].encode())==g['count']);v=v.replace(g['after'].encode(),g['before'].encode())
        ck('complete code inverse '+name,v==old)
    cd=j(P/'CONFIG_DELTA.json');old={k:v for k,v in oldpins.items() if k!='files'};new={k:v for k,v in pins.items() if k!='files'}
    ck('twelve exact configuration groups',len(cd['changes'])==cd['non_file_changes']==12 and cd['old_non_files']==old and cd['new_non_files']==new)
    for reverse in [False,True]:
        x=copy.deepcopy(new if reverse else old)
        for g in reversed(cd['changes']) if reverse else cd['changes']:
            a,b=('after','before') if reverse else ('before','after');k=g['key']
            ck('config presence '+str(reverse)+':'+k,(k in x)==g[a+'_present'])
            if g[a+'_present']:ck('config prior value '+str(reverse)+':'+k,x[k]==g[a])
            if g[b+'_present']:x[k]=copy.deepcopy(g[b])
            else:x.pop(k)
        ck('whole config inverse' if reverse else 'whole config forward',x==(old if reverse else new))
    f0,f1=funcs(B/'run_gate.py'),funcs(P/'run_gate.py')
    ck('only preflight function changes',set(f0)==set(f1) and {n for n in f0 if f0[n]!=f1[n]}=={'preflight'})
    code=(P/'run_gate.py').read_text();oldcode=(B/'run_gate.py').read_text()
    suffix=code.encode()[-19618:];old_suffix=oldcode.encode()[-19618:]
    native=code[code.index('        def stage('):code.index('        need(len(record["targets"])')].encode()
    ck('entire19618 restoration through main exact',suffix==old_suffix and len(suffix)==19618 and sp(suffix)['sha256']=='caed219b808fae4cc5c5d923a5842ecf8d02a51c2e8ffd48221d3f40f0bf4ad1')
    ck('exact3921 native loop',len(native)==3921 and sp(native)['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
    for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json','accepted_imports.json','INPUTS38_HANDOFF.json','original37/run_gate.py','original37/original36/run_gate.py','original37/original36/original35/run_gate.py']:
        ck('complete unchanged authority '+n,(P/n).read_bytes()==(B/n).read_bytes())
    ck('exact seven code approvals',len(req['approved_code_sha256'])==7 and all(specs[n]['sha256']==h for n,h in req['approved_code_sha256'].items()))
    ck('whole workflow handoff closure approvals',req['approved_workflow_sha256']==specs['WORKFLOW.yml']['sha256'] and req['approved_input_handoff_sha256']==specs['INPUTS38_HANDOFF.json']['sha256'] and req['approved_operative_closure']=={'file':'accepted_imports.json','sha256':specs['accepted_imports.json']['sha256'],'expected_import_count':38})
    im=j(P/'accepted_imports.json');ck('all38 exact original source object provider rows',len(im['imports'])==38 and im==j(B/'accepted_imports.json'))
    target=pins['targets'][0];sr=pins['source_authorities']['EighthFirstSupport'];review=j(P/sr['review']['file']);comp=j(P/sr['bindings']['file'])
    ck('genuine final source review body',sr==req['genuine_source_review'] and sr['review_commit']=='52d4a9c13950f75846912e977a5f944b5e93dd58' and (P/sr['review']['file']).read_bytes()==A['source_review_body'].encode() and specs[sr['review']['file']]['bytes']==21358 and specs[sr['review']['file']]['sha256']=='c9f92c642a09fe12dd2653a2c455d5048b093dc3092b66e44320f9a52da4c1c5')
    ck('genuine358 check companion exact',review['status']=='PASS_UNCOMPILED' and review['static_verification']['check_count']==358 and review['static_verification']['all_pass'] and specs[sr['bindings']['file']]['sha256']=='14f9c269a826f2fd5ffebd9b1b36b8610506f8ef3f91b6148f112b8ac5b67439' and comp['candidate']==review['candidate'] and comp['status']=='PASS_COMPLETE_SOURCE_API_TYPE_AND_IMMUTABLE_BINDINGS')
    src=(P/target['source_file']).read_bytes();aud=(P/target['audit_file']).read_bytes();prior=(B/target['source_file']).read_bytes()
    ck('selected exact repaired source20353 andaudit2197',len(src)==review['source']['bytes']==20353 and sp(src)['sha256']==target['source_sha256']==review['source']['sha256']=='c0875e6205c92e08a24e75e7827240308461e07403b71deef7a95d0ef46db30b' and len(aud)==review['audit']['bytes']==2197 and sp(aud)['sha256']==target['audit_sha256']==review['audit']['sha256']=='e928f61062615c34828aefea07c810e5befb946ccde7be47a3e8bb0a1b270dc3' and aud==(B/target['audit_file']).read_bytes())
    pd=j(P/'simp_source/PROOF_DELTA.json');v=prior.decode();ck('five exact source repair spans',len(pd['spans'])==5)
    for i,g in enumerate(pd['spans']):ck('proof forward unique '+str(i),v.count(g['before'])==1);v=v.replace(g['before'],g['after'],1)
    ck('whole source forward',v.encode()==src)
    for i,g in enumerate(reversed(pd['spans'])):ck('proof inverse unique '+str(i),v.count(g['after'])==1);v=v.replace(g['after'],g['before'],1)
    ck('whole original failed source inverse',v.encode()==prior and len(prior)==20268)
    headers=lambda s:re.findall(r'(?m)^(?:private )?theorem\s+[\s\S]*? := by',s)
    ck('all26 declaration headers exact',headers(src.decode())==headers(prior.decode()) and len(headers(src.decode()))==26)
    marker='theorem '+target['endpoints'][0].rsplit('.',1)[1];suf=src[src.index(marker.encode()):]
    literal=src.decode().split(marker,1)[1].split(' := by',1)[0].lstrip('\n')
    ck('original19/16 complete type andpublic2991 suffix',literal==review['literal_full_type']==review['full_type'] and review['original_public_binders']==19 and review['original_telescope_premises']==16 and suf==prior[prior.index(marker.encode()):] and len(suf)==2991 and review['full_audit_text'].encode()==aud)
    ck('all import and options unchanged',re.findall(r'(?m)^(?:import|set_option) .+$',src.decode())==re.findall(r'(?m)^(?:import|set_option) .+$',prior.decode()))
    ck('no admitted or native-decide proof',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src.decode()+aud.decode()))
    for n,s in comp['candidate_files'].items():ck('complete genuine42 source body '+n,all(specs['simp_source/'+n][k]==s[k] for k in ['bytes','sha256','git_blob_sha1']))
    cl=j(P/'EXACT_SOURCE_CLOSURE.json');ck('closed39node68project5Std unchanged graph',cl==j(B/'EXACT_SOURCE_CLOSURE.json') and cl['total_nodes']==39 and cl['total_project_edges']==68 and cl['standard_edges']==5 and cl['missing']==[])
    claim=j(P/'ACTUAL_NATIVE_CLAIM.json')['task'];ck('actual historical root fence4 issuance',claim==req['current_task_snapshot'] and claim['taskId']=='p196-r64-five-nine-eighth-first-native-38-1-1' and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['fence']==pins['native_task_fence']==4 and claim['updatedAt']==1798252397245 and claim['expiresAt']==1798253297245 and req['current_task_snapshot_is_live_preflight'] is False)
    ck('strict current fence guards','claim.get("fence") == 4' in code and 'pins.get("native_task_fence") == 4' in code)
    wf=(P/'WORKFLOW.yml').read_text();ck('fresh first-push route and original150min wrapper','research/f86-five-nine-eighth-first-simp-repair-native-20261225' in wf and 'timeout-minutes: 150' in wf and 'github.run_attempt == 1' in wf and 'contents: read' in wf and 'actions: read' in wf and 'cancel-in-progress: false' in wf)
    projection=j(P/'BYTE_PROJECTION.json');ck('original nine-file sealed byte projection',projection['expected_files']==9 and projection['archive_sealed_before_projection'] and projection['original_projection_algorithm_unchanged'] and projection['partial_objects_are_not_accepted'])
    epd=j(P/'ENDPOINT_AUTHORITY_DELTA.json');ck('original andcurrent complete endpoint bodies bound',epd['before']==sp((B/'ENDPOINTS.json').read_bytes()) and epd['after']==specs['ENDPOINTS.json'])
    report={'schema':1,'status':req['required_status'],'reviewer':'root64','candidate':candidate,'approved_scope':scope,'approved_limits':limits,'approved_code_sha256':req['approved_code_sha256'],'approved_immutable_input_sha256':{n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'},'approved_workflow_sha256':specs['WORKFLOW.yml']['sha256'],'approved_input_handoff_sha256':specs['INPUTS38_HANDOFF.json']['sha256'],'approved_operative_closure':req['approved_operative_closure'],'source_review_commit':sr['review_commit'],'source':sp(src),'audit':sp(aud),'literal_full_type':literal,'static_verification':{'check_count':len(C),'all_pass':True,'actual_complete_current_bodies':1053,'fresh_independent_complete_remote_reads':33,'original_baseline_bodies':936,'original_failure_bodies':33,'immutable_approval_rows':1051,'native_processes':0},'independence':'Uniform authored the controls; root independently inspected the frozen candidate and authored this review. Root authored the mathematical repair, which Cap independently reviewed at52d4a9c1. This review does not assert source compilation.','findings':['All1053 complete local bodies match actual hosted Git mode/blob/size; all33 newly authored remote bodies were independently fetched and compared literally.','All936 original bootstrap and33 original failure bodies remain exact.','Nine controller, two workflow and twelve configuration inverse groups are exact. Complete19618-byte restoration-through-main and3921-byte native loop remain unchanged.','The exact20353-byte source and2197-byte full audit match the genuine358-check source review, all26 headers, original19/16 type and2991-byte public suffix.','Historical fence4 snapshot is genuine; a fresh live lease check is still required before activation.'],'blocking_findings':[],'limitations':{'controller_invocations':0,'helper_invocations':0,'Lean_or_checker_invocations':0,'model_evaluations':0,'provider_or_original_acquisitions':0,'new_native_acceptance':False,'current_physical_restoration':False,'fresh_live_lease_required':True},'P196_status':'UNDECIDED'}
    write('INDEPENDENT_CONTROL_REVIEW.json',report)
    write('INDEPENDENT_BINDINGS.json',{'schema':1,'checks':C,'candidate':candidate,'actual_current_tree':ct,'actual_baseline_tree':bt,'root_research_checkpoint_trees':{k:A[k] for k in ['root_trees','research_trees','checkpoint_trees']},'complete_current_specs':specs,'independent_remote_readbacks':[{k:v for k,v in r.items() if k!='body'}|{'bytes':len(r['body'].encode()),'sha256':sp(r['body'].encode())['sha256'],'complete_literal_equal':True} for r in R],'source_review':review})
    shutil.copy2(__file__,O/'verify_controls.py')
    rows=[{'path':'research/checkpoints/f86-first38-simp-independent-control-review-20261225/'+str(p.relative_to(O)),'mode':'100644','type':'blob','content':p.read_text()} for p in sorted(O.rglob('*')) if p.is_file()]
    pp=O.parent/'GIT_PAYLOAD.json';pp.write_text(json.dumps(rows,ensure_ascii=False))
    print(json.dumps({'status':'PASS','checks':len(C),'files':len(rows),'payload_chars':len(pp.read_text()),'report':sp((O/'INDEPENDENT_CONTROL_REVIEW.json').read_bytes())}))

if __name__=='__main__':
    try:run()
    except Exception as e:
        O.mkdir(parents=True,exist_ok=True);write('REVIEW_ATTEMPT_FAILURE.json',{'error':str(e),'checks':C,'candidate_changed':False,'native_processes':0});raise
