#!/usr/bin/env python3
"""Independent DATA review of the saved Growing17 R2 original. Never invokes Lean."""
import argparse, ast, base64, hashlib, json, re, zlib
from pathlib import Path

MODULE='P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor'
NAME='growing_seventeen_zero_predecessor'
FULL=MODULE+'.'+NAME
REL=MODULE.replace('.','/')
SOURCE='e7f733bedf84a02c3ef6019e68cacbefe32725c178e033a5f7b4047a52b73f09'
AUDIT='903730993d749360dce6c57cb20ec15017aa6757f272e45e91a2de8c301a74e4'
OBJECT='3af217f0377ca1a093a37a80ee3ed00430e0ffba46f8a8357c76e302695f0532'
OWNER='827742356292c32da84c3b0489720918e41d1289'
ACTIVATION='678faf82368010123cae299dca63bf770056e2b5'
LIMITS={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
AXIOMS=['propext','Classical.choice','Quot.sound']
ARGUMENTS=['f','a','F','A','v','hf','hAF','hfg','hfa','hRoom','hSeventeen','hZero']
HEADER='''theorem growing_seventeen_zero_predecessor
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A) (hSeventeen : a (v+1)=17) (hZero : a (v+2)=0) :
    f v=7 ∧ f (v+1)=9 ∧ f (v+2)=10 ∧
    carry f (v+1)=0 ∧ carry f (v+2)=0 ∧ carry f (v+3)=1 ∧
    backCarry f F v=0 ∧ backCarry f F (v+1)=1 ∧ backCarry f F (v+2)=1'''
EXPECTED={
 'driver':(4268,'d4e0a4acdb569de4fe4c7643b9963cc8b850bfb7d3618931573f30bad68551a2','c67f92f0f24640dec5431268f8af2211831bee20'),
 'helper':(29007,'a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6','1168180f307e7f4dd05e81a8a07198923e75fbac'),
 'control':(93318,'51ce4bb5866f5cacc566ec3cc913eb29b20f508b216e0f0e8e3d2ac88068654c','7fc407c66850c87e064884a8818a0335fde26683'),
 'R2_packet':(221083,'390de83e8d3cc4863e2c905dddd535c7cc04273c72e8e5ee358b3babfa04d5b4','ca0d1fb7095f861694e6791e96e788698aa6fea0')}
FOUNDATION={
 'lean':(218799,'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57','8a865176625283648a8a20dd2411ed77670eb0a2'),
 'olean':(13922984,'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4','63f80c5d3211e3835241337b7622593246519fb3'),
 'trace':(24198,'9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea','13b62a10abdbdb59c2e643241577588be9d7c70a')}
RUNTIME={
 'compiler':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',
 'checker':'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9',
 'runtime_receipt':'76a4a340850940a6bd4ef6577dbeb1638fa9bcdf0a860d86e433cdbd905fb0be',
 'runtime_manifest':'7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'}

def pin(b):
    if isinstance(b,str): b=b.encode('utf-8')
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def pins(d): return {k:d[k] for k in ('bytes','sha256','git_blob')}
def describe(v):
    if isinstance(v,bytes):return {'complete_bytes_pin':pin(v)}
    if isinstance(v,str) and len(v)>1500:return {'complete_text_pin':pin(v),'body_retained_in_inputs':True}
    if isinstance(v,dict):return {k:describe(x) for k,x in v.items()}
    if isinstance(v,list):return [describe(x) for x in v]
    return v
def raw(d):
    if not d.get('data_retained',True): raise ValueError('Body is explicitly descriptor-only')
    return base64.b64decode(d['content']) if d.get('encoding')=='base64' else d['content'].encode('utf-8')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('inputs');ap.add_argument('output');args=ap.parse_args()
    envelope_raw=Path(args.inputs).read_bytes();envelope=json.loads(envelope_raw)
    payload=zlib.decompress(base64.b64decode(envelope['data']));data=json.loads(payload);fs=data['files']
    checks=[]
    def ck(label,condition,evidence=None):
        entry={'check':label,'pass':bool(condition)}
        if evidence is not None:entry['evidence']=describe(evidence)
        checks.append(entry)
        if not condition:raise AssertionError(json.dumps(entry,ensure_ascii=False))
    def eq(label,left,right):ck(label,left==right,{'observed':left,'expected':right})
    def js(key):return json.loads(raw(fs[key]))
    def txt(key):return raw(fs[key]).decode('utf-8')
    def pkeq(label,key,expected):eq(label,pins(fs[key]),dict(zip(('bytes','sha256','git_blob'),expected)))
    eq('input envelope schema',envelope['schema'],'p196-complete-inputs-zlib-base64-v1')
    eq('entire decompressed input pins',pin(payload),envelope['uncompressed'])
    eq('collector input schema',data['schema'],'p196-growing17-r2-existing-original-inputs-v1')
    eq('collector native count',data['collector_native'],0)
    eq('collector original-provider acquisitions',data['provider_original_acquisitions'],0)
    eq('collector read-only original handling',data['read_only_originals'],True)
    omitted=[]
    for key,f in fs.items():
        eq('stable complete read: '+key,f['observed_stable'],True)
        if f['data_retained']:
            eq('whole retained raw bytes: '+key,pin(raw(f)),pins(f))
        else:
            omitted.append(key)
            ck('explicit binary body qualification: '+key,'All local bytes were read and hashed' in f['qualification'])
            ck('only allowed prior binaries are descriptor-only: '+key,key in ('compiler','checker') or key.endswith('Foundations/LychrelDigitSums.olean'))
    eq('descriptor-only inventory',sorted(omitted),sorted(['compiler','checker']+[f'attempt{n}/work/P196/Foundations/LychrelDigitSums.olean' for n in (1,2,3)]))
    for key,value in EXPECTED.items():pkeq('immutable authority '+key,key,value)
    for key,value in RUNTIME.items():eq('accepted runtime '+key,fs[key]['sha256'],value)
    eq('R0 full source review identity',fs['prior_source_review']['git_blob'],'7b8f7e8f2cc8e16467d4f18b3f02187b70a2ad4f')
    eq('Root R2 source-delta review identity',fs['r2_source_review']['git_blob'],'521227977d3b418313d34ad6f963a1cddae2530e')
    sr=js('r2_source_review')
    eq('Root R2 exact source pin',sr['source']['sha256'],SOURCE)
    eq('Root R2 retained original statement review',sr['prior_independent_statement_review'],fs['prior_source_review']['git_blob'])
    eq('Root R2 unchanged audit pin',sr['audit']['sha256'],AUDIT)
    eq('Root R2 review did not perform native',sr['native_executions'],0)

    pkt=js('R2_packet');members={f['path']:f for f in pkt['files']}
    eq('R2 packet unique complete member inventory',len(members),18)
    eq('R2 packet member uniqueness',len(members),len(pkt['files']))
    for name,f in members.items():eq('R2 member bytes '+name,pin(raw(f)),pins(f))
    delta=json.loads(members['PROOF_DELTA.json']['content'])
    src={n:txt(f'attempt{n}/work/{REL}.lean') for n in (1,2,3)}
    au={n:txt(f'attempt{n}/ImportedAudit.lean') for n in (1,2,3)}
    md={n:js(f'attempt{n}/ENDPOINTS.json') for n in (1,2,3)}
    pkeq('current exact source',f'attempt3/work/{REL}.lean',(3826,SOURCE,'77ce3676fef5a094c6fa7a56eedf967ff6a46fec'))
    pkeq('current exact full audit','attempt3/ImportedAudit.lean',(879,AUDIT,'66a8166049d74ad485c96f1e16e39fb167026b33'))
    eq('packet current source is executed source',members['ElevenFiveFourGrowingSeventeenZeroPredecessor.lean.txt']['content'],src[3])
    eq('packet current audit is executed audit',members['ImportedAudit.lean.txt']['content'],au[3])
    eq('packet current metadata is executed metadata',members['ENDPOINTS.json']['content'],txt('attempt3/ENDPOINTS.json'))
    changed=src[2]
    eq('R2 replacement count',len(delta['patches']),2)
    for p in delta['patches']:
        eq('unique R2 preimage '+p['site'],changed.count(p['old']),1)
        eq('unique R2 image '+p['site'],src[3].count(p['new']),1)
        changed=changed.replace(p['old'],p['new'])
    eq('complete forward repair',changed,src[3])
    inverse=src[3]
    for p in reversed(delta['patches']):inverse=inverse.replace(p['new'],p['old'])
    eq('complete inverse to failed R1 source',inverse,src[2])
    eq('current delta source pin',delta['current_source'],pin(src[3]))
    eq('baseline delta source pin',delta['baseline_source'],pin(src[2]))
    eq('delta unchanged audit pin',delta['unchanged_audit'],pin(au[3]))
    expected_audit=HEADER.replace('theorem '+NAME,'example',1)+' := by\n  exact '+FULL+' '+' '.join(ARGUMENTS)+'\n'
    for n in (1,2,3):
        header=src[n].split('theorem '+NAME,1)[1].split(' := by',1)[0]
        eq('unchanged complete public12 header attempt'+str(n),'theorem '+NAME+header,HEADER)
        eq('unchanged complete audit attempt'+str(n),au[n],au[3])
        eq('single literal Foundation import attempt'+str(n),re.findall(r'^import (.+)$',src[n],re.M),['P196.Foundations.LychrelDigitSums'])
        eq('single source endpoint axiom query attempt'+str(n),re.findall(r'^#print axioms (.+)$',src[n],re.M),[NAME])
        ep=md[n]['endpoints'][0]
        if n==1:
            ck('R0 metadata has no later added count field','full_endpoint_count' not in md[n])
        else:
            eq('metadata full endpoint count attempt'+str(n),md[n]['full_endpoint_count'],1)
        eq('metadata sole endpoint attempt'+str(n),len(md[n]['endpoints']),1)
        eq('metadata complete public type attempt'+str(n),ep['complete_public_header'],HEADER)
        eq('metadata complete imported example attempt'+str(n),ep['complete_literal_audit'],expected_audit)
        eq('metadata 12 input names attempt'+str(n),ep['argument_names'],ARGUMENTS)
        eq('metadata 12 input count attempt'+str(n),ep['argument_count'],12)
        ck('full exact example occurs once attempt'+str(n),au[n].count(expected_audit)==1)
        eq('metadata source matches executed source attempt'+str(n),md[n]['source'],pin(src[n]))
        eq('metadata audit matches executed audit attempt'+str(n),md[n]['audit'],pin(au[n]))
    eq('single imported audit query',re.findall(r'^#print axioms (.+)$',au[3],re.M),[FULL])
    eq('audit only current module import',re.findall(r'^import (.+)$',au[3],re.M),[MODULE])
    eq('no a(v)=11 assumption','a v=11' in HEADER,False)
    eq('private scalar complete unchanged',src[3].split('private theorem ',1)[1].split('\ntheorem ',1)[0],src[1].split('private theorem ',1)[1].split('\ntheorem ',1)[0])
    clean=re.sub(r'/\-.*?\-/','',src[3],flags=re.S)
    for token,pattern in [('proof hole',r'\b(?:sorry|admit|sorryAx)\b'),('new axiom',r'(?m)^\s*(?:axiom|opaque)\s'),('native decision',r'\b(?:native_decide|implemented_by|unsafe)\b')]:
        ck('no '+token+' in current source',re.search(pattern,clean) is None)
    for opt in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:
        eq('unchanged source option '+opt,src[3].count(opt),1)
    ck('interior derives from existing zero-overflow API','have hs : v+2<F := hZeroDigits.2.1' in src[3])
    ck('literal actual growth relation consumed','(hfa (v+2) hRoom).trans hZero' in src[3])
    ck('first index equality rewrites both actual equations','rw [hv12] at hLowP hBackP' in src[3])
    ck('second index equality rewrites both actual equations','rw [hv23] at hLowS hBackS' in src[3])

    r1=json.loads(members['history/R1_SOURCE_PACKET.json']['content'])
    r1files={f['path']:f for f in r1['files']}
    eq('R2 embedded R1 history pin',pin(members['history/R1_SOURCE_PACKET.json']['content']),delta['baseline_packet'])
    for name,f in r1files.items():eq('R1 history member pins '+name,pin(raw(f)),pins(f))
    # Bind both historical originals from embedded histories to the actual saved attempts.
    maps={
      'failure_attempt2/result.json':'attempt2/RESULT.json','failure_attempt2/activation.json':'attempt2/ACTIVATION.json',
      'failure_attempt2/metadata.json':'attempt2/ENDPOINTS.json','failure_attempt2/audit.lean.txt':'attempt2/ImportedAudit.lean',
      'failure_attempt2/compile_receipt.json':'attempt2/evidence/compile.json','failure_attempt2/compile_log.log':'attempt2/evidence/compile.log',
      'failure_attempt2/dependency_receipt.json':'attempt2/evidence/dependency-reuse.json','failure_attempt2/failed_source.lean.txt':f'attempt2/work/{REL}.lean'}
    for a,b in maps.items():eq('R2 embeds actual failed original '+a,raw(members[a]),raw(fs[b]))
    r1maps={'failure/RESULT.json':'attempt1/RESULT.json','failure/ACTIVATION.json':'attempt1/ACTIVATION.json','failure/ENDPOINTS.json':'attempt1/ENDPOINTS.json','failure/ImportedAudit.lean':'attempt1/ImportedAudit.lean','failure/compile.json':'attempt1/evidence/compile.json','failure/compile.log':'attempt1/evidence/compile.log','failure/dependency-reuse.json':'attempt1/evidence/dependency-reuse.json','failure/work_source.lean.txt':f'attempt1/work/{REL}.lean'}
    for a,b in r1maps.items():eq('R1 embeds actual failed original '+a,raw(r1files[a]),raw(fs[b]))

    control=js('control');receipt=js('runtime_receipt');manifest=js('runtime_manifest')
    eq('accepted toolchain',control['toolchain'],'leanprover/lean4:v4.19.0')
    eq('export passed',receipt['status'],'PASS_TOOL_EXPORT')
    for o,label in [(receipt,'receipt'),(manifest,'manifest')]:
        eq(label+' toolchain',o['toolchain'],control['toolchain'])
        eq(label+' checker commit',o['checker_commit'],'e11f65c651edd58d68ba260015d2bfde5102cd7f')
        for key,tool in [('lean_sha256','compiler'),('checker_sha256','checker')]:eq(label+' '+key,o[key],fs[tool]['sha256'])
        eq(label+' old P196 compilations',o['p196_compilations'],0)
        eq(label+' old P196 replays',o['p196_replays'],0)
    eq('runtime receipt full manifest pin',receipt['manifest_sha256'],fs['runtime_manifest']['sha256'])
    for key,value in [('export_receipt_sha256',RUNTIME['runtime_receipt']),('manifest_sha256',RUNTIME['runtime_manifest']),('lean_sha256',RUNTIME['compiler']),('checker_sha256',RUNTIME['checker'])]:eq('control runtime '+key,control['runtime'][key],value)
    eq('runtime manifest records',len(manifest['files']),receipt['file_records'])
    # Exact helper/driver source has a fixed authority pin; inspect critical guards without importing or executing it.
    helper=txt('helper');driver=txt('driver');ast.parse(helper);ast.parse(driver)
    for s in ["resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))","resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))","process.wait(timeout=SECONDS)","os.killpg(process.pid, signal.SIGKILL)","preexec_fn=limits, start_new_session=True","check_snapshots(snapshots)","record.get('input_object_sha256') == record.get('object_sha256')","'Forbidden endpoint axiom'","'Unexpected imported audit output'"]:
        ck('bound unchanged helper guard '+s,s in helper)
    for s in ["assert not output.exists()","h.NATIVE_PROCESSES==0","a['scope']['old_native']==0","LEAN_PATH=str(work),LEAN_NUM_THREADS='1'","os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})","h.validate_runtime(args,control)","h.check_snapshots(snapshots)","acceptance_credit=0"]:
        ck('bound unchanged driver guard '+s,s in driver)
    eq('driver declares exactly three stages',len(re.findall(r"\('(compile|replay|audit)',\[",driver)),3)

    histories=[];table=[]
    expected_fail_sources={1:'9605eb380ba7880d549bc56694d7e86af4f57a7fe1dd147fb5e291eb850b6996',2:'78fb7f19975871b2e9282e33de105c5c48b0332d3908e08dd842fddcf482e39d'}
    expected_fail_logs={1:'263ea24351c1608fb07e66029be25fac6f6f4644d75543755262d4424120ebdc',2:'5fae63f27d7f603189cf713924522c7171fad284a8404cd9efcb24866a2c6ba6'}
    for n in (1,2,3):
        pre=f'attempt{n}/';act=js(pre+'ACTIVATION.json');result=js(pre+'RESULT.json');dep=js(pre+'evidence/dependency-reuse.json')
        eq('activation module '+str(n),act['module'],MODULE)
        eq('result module '+str(n),result['module'],MODULE)
        eq('activation genuine blob '+str(n),result['activation_blob'],fs[pre+'ACTIVATION.json']['git_blob'])
        eq('result source owner '+str(n),result['source_commit'],act['source_commit'])
        eq('activation status '+str(n),act['status'],'AUTHORIZED_SINGLE_LOCAL_ORIGINAL')
        eq('activation exact bounded scope '+str(n),act['scope'],{'new_modules':1,'full_endpoints':1,'max_native':3,'old_modules':1,'old_native':0,'closure':2})
        eq('activation full endpoint name '+str(n),act['endpoint_names'],[FULL])
        eq('activation source '+str(n),pins(act['source']),pin(src[n]))
        eq('activation full audit '+str(n),pins(act['audit']),pin(au[n]))
        eq('activation metadata '+str(n),pins(act['endpoints']),pins(fs[pre+'ENDPOINTS.json']))
        eq('result source hash '+str(n),result['source_sha256'],pin(src[n])['sha256'])
        eq('result audit hash '+str(n),result['audit_sha256'],AUDIT)
        eq('result old-native count '+str(n),result['old_native'],0)
        eq('result endpoint count '+str(n),result['full_endpoints'],1)
        eq('result no admission credit '+str(n),result['acceptance_credit'],0)
        eq('local original has no invented GitHub run '+str(n),result['github_run'],None)
        eq('activation helper pin '+str(n),act['stage_helper_sha256'],fs['helper']['sha256'])
        eq('activation exact driver pin '+str(n),pins(act['driver']),pins(fs['driver']))
        eq('dependency copy-only count '+str(n),dep['old_native'],0)
        eq('one Foundation supplier file triplet '+str(n),sorted(dep['files']),sorted('P196/Foundations/LychrelDigitSums.'+x for x in FOUNDATION))
        eq('dependency activation file triplet '+str(n),len(act['dependencies']),3)
        for a in act['dependencies']:
            rel=a['path'];ext=rel.rsplit('.',1)[1];f=fs[pre+'work/'+rel];d=dep['files'][rel]
            pkeq(f'exact copied Foundation {n}/{ext}',pre+'work/'+rel,FOUNDATION[ext])
            eq(f'activation Foundation pins {n}/{ext}',pins(a),pins(f))
            eq(f'receipt Foundation bytes {n}/{ext}',d['bytes'],f['bytes'])
            eq(f'receipt Foundation hash {n}/{ext}',d['sha256'],f['sha256'])
            eq(f'receipt Foundation original path {n}/{ext}',d['source'],a['original_local_path'])
            eq(f'receipt Foundation destination {n}/{ext}',d['destination'],f['path'])
            eq(f'copied Foundation identical across attempts {n}/{ext}',pins(f),pins(fs['attempt1/work/'+rel]))
        stages=['compile','replay','audit'] if n==3 else ['compile']
        eq('exact completed stage list '+str(n),[s['stage'] for s in result['stages']],stages)
        eq('exact original native count '+str(n),result['native_processes'],len(stages))
        work=act['output']+'/work';sourcepath=work+'/'+REL+'.lean';objectpath=work+'/'+REL+'.olean'
        commands={'compile':[act['compiler'],'-DwarningAsError=true','-j1','-o',objectpath,sourcepath],
                  'replay':[act['checker'],MODULE],'audit':[act['compiler'],'-DwarningAsError=true','-j1',act['output']+'/ImportedAudit.lean']}
        for stage in stages:
            r=js(pre+'evidence/'+stage+'.json');log=raw(fs[pre+'evidence/'+stage+'.log'])
            eq(f'whole result/standalone stage record {n}/{stage}',r,result['stages'][stages.index(stage)])
            eq(f'exact command {n}/{stage}',r['command'],commands[stage])
            eq(f'cwd {n}/{stage}',r['cwd'],work)
            eq(f'staged import path {n}/{stage}',r['LEAN_PATH'],work)
            eq(f'one thread {n}/{stage}',r['LEAN_NUM_THREADS'],'1')
            eq(f'unchanged resources {n}/{stage}',r['limits'],LIMITS)
            eq(f'source binding {n}/{stage}',r['source_sha256'],pin(src[n])['sha256'])
            eq(f'audit binding {n}/{stage}',r['audit_source_sha256'],AUDIT)
            eq(f'whole dependency-receipt binding {n}/{stage}',r['dependency_reuse_sha256'],fs[pre+'evidence/dependency-reuse.json']['sha256'])
            eq(f'whole raw log binding {n}/{stage}',r['log_sha256'],pin(log)['sha256'])
            ck(f'bounded elapsed time {n}/{stage}',0<r['seconds']<1200)
            ck(f'no recorded launch/snapshot error {n}/{stage}',not any(x in r for x in ['launch_error','binding_error']))
            eq(f'exit code {n}/{stage}',r['exit_code'],0 if n==3 else 1)
            eq(f'stage status {n}/{stage}',r['status'],'PASS' if n==3 else 'FAIL')
            if n==3:
                obj=fs[pre+'work/'+REL+'.olean']
                eq('same object full bytes '+stage,r['object_bytes'],obj['bytes'])
                eq('same object exact hash '+stage,r['object_sha256'],obj['sha256'])
                if stage!='compile':eq('input/output object equality '+stage,r['input_object_sha256'],obj['sha256'])
                else:ck('fresh compile no inherited target object','input_object_sha256' not in r)
                table.append({'stage':stage,'exit_code':r['exit_code'],'seconds':r['seconds'],'receipt':pins(fs[pre+'evidence/'+stage+'.json']),'log':pins(fs[pre+'evidence/'+stage+'.log']),'command':r['command'],'object_sha256':r['object_sha256']})
            else:ck(f'failed stage has no object receipt {n}',not any(x in r for x in ['object_sha256','input_object_sha256','object_bytes']))
        if n<3:
            eq('historical failed status '+str(n),result['status'],'FAILED')
            eq('historical source pin '+str(n),result['source_sha256'],expected_fail_sources[n])
            eq('historical full failed log pin '+str(n),fs[pre+'evidence/compile.log']['sha256'],expected_fail_logs[n])
            eq('historical no successful axiom parse '+str(n),result['axioms'],None)
            log=txt(pre+'evidence/compile.log')
            eq('historical two actual diagnostics '+str(n),len(re.findall(': error:',log)),2)
            ck('historical sorryAx retained without credit '+str(n),'sorryAx' in log)
            for missing in ['evidence/replay.json','evidence/replay.log','evidence/audit.json','evidence/audit.log','work/'+REL+'.olean']:
                eq(f'actual absent later evidence {n}/{missing}',[o for o in data['absent'] if o['attempt']==n and o['path']==missing],[{'attempt':n,'path':missing,'exists':False}])
                ck(f'no retained invented later file {n}/{missing}',pre+missing not in fs)
            histories.append({'attempt':n,'status':'FAILED_COMPILE_NO_OBJECT_NO_REPLAY_NO_AUDIT','source':pin(src[n]),'activation':pins(fs[pre+'ACTIVATION.json']),'result':pins(fs[pre+'RESULT.json']),'compile_receipt':pins(fs[pre+'evidence/compile.json']),'compile_log':pins(fs[pre+'evidence/compile.log']),'diagnostic_count':2,'native_processes':1,'admission_credit':0})
        else:
            eq('successful original identity',act['source_commit'],OWNER)
            eq('successful activation identity',result['activation_blob'],ACTIVATION)
            eq('successful status remains pending admission',result['status'],'PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION')
            eq('no successful result error',result['error'],None)
            eq('activation binds entire exact R2 source packet',pins(act['source_packet']),pins(fs['R2_packet']))
            eq('activation independent source approval',act['review'],fs['r2_source_review']['git_blob'])
            eq('current target object body is retained',fs[pre+'work/'+REL+'.olean']['data_retained'],True)
            eq('current object byte count',fs[pre+'work/'+REL+'.olean']['bytes'],664152)
            eq('current object authoritative digest',fs[pre+'work/'+REL+'.olean']['sha256'],OBJECT)
            expected_log="'"+FULL+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            # Native printer may wrap the list; independently parse the complete log and reject all residue.
            axpat=re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",re.S)
            for stage in ['compile','audit']:
                log=txt(pre+'evidence/'+stage+'.log');found=axpat.findall(log)
                eq('single raw axiom query '+stage,len(found),1)
                eq('raw axiom endpoint '+stage,found[0][0],FULL)
                eq('raw standard-only axiom list '+stage,[s.strip() for s in found[0][1].split(',')],AXIOMS)
                eq('no other raw output '+stage,axpat.sub('',log),'')
                eq('raw log byte count '+stage,len(log.encode()),168)
            eq('exact successful compile/audit logs',txt(pre+'evidence/compile.log'),txt(pre+'evidence/audit.log'))
            eq('replay log empty',txt(pre+'evidence/replay.log'),'')
            eq('result axiom mapping matches full raw logs',result['axioms'],{FULL:AXIOMS})

    findings=[
      'Attempt3 is the one saved R2 local original: the exact source owner and activation are bound to all three successful receipts. This review does not itself admit a theorem.',
      'The complete twelve-input type and complete imported example are identical across R0, R1 and R2. There is no premise fixing a(v) to 11.',
      'The two R2 replacements are exactly reversible to the failed R1 body. Explicit equalities normalize actual carry/backCarry indices; the private scalar and all other proof bytes remain unchanged.',
      'R0 and R1 each retain two index-normalization diagnostics, their full original logs, compile receipts and absent object/replay/audit records. Historical sorryAx output receives no credit.',
      'Current compile, checker replay and imported full-type audit all have exit zero under the unchanged 8 GiB, 1200 CPU-second, 1200 wall-second and one-thread profile.',
      'The complete new target object is retained in the input envelope and freshly hashed. The same object digest occurs after compile, before and after replay, and before and after audit.',
      'The sole old import is the exact Foundation source/object/trace triplet. Its unchanged local copies were read completely and compared across all three attempts; no old native process is scheduled or credited.',
      'The compiler/checker binaries and Foundation objects were read completely by the DATA collector. Their large binary bodies are descriptor-only in the portable envelope; the checker replays these recorded observations and does not claim to rehash omitted binary bytes.',
      'Accepted runtime receipt and manifest bodies are complete; their toolchain, checker commit and executable digests match the actual collected executable digests and the immutable control.',
      'The unchanged driver checks fresh output, exact source inputs, copied dependency bytes, runtime and snapshots; the unchanged helper enforces limits, wall timeout and same-object replay/audit guards.',
      'The complete compile and audit logs contain exactly one query for the required endpoint and only propext, Classical.choice and Quot.sound. Replay output is exactly empty.',
      'The final theorem returns all three F values and six actual carry equalities. Its v+2<F fact is derived internally through next_zero_overflow, not exported as a new conclusion.',
      'The activation prior_failure field is null, but both complete real failures are independently bound through the immutable R2/R1 histories and actual saved attempt files; the report retains this distinction.',
      'Source-only metadata remains historical source status. The successful original evidence is assessed separately; Root retains final admission, object publication and any ref mutation.',
      'This checker is standard-library DATA only: it never imports the native driver/helper, invokes Lean/checker, fetches provider originals, modifies original files or changes refs.'
    ]
    report={'schema':'p196-growing17-r2-independent-original-review-v1','status':'PASS_COMPLETE_ORIGINAL_PENDING_ROOT_ADMISSION','reviewer':'direct196_frontier','scope':{'new_modules':1,'complete_endpoints':1,'endpoint_arguments':[12],'successful_original_stages':3,'old_modules_reused':1,'old_native':0,'reviewer_native':0,'provider_original_acquisitions':0,'ref_actions':0},'checks_passed':len(checks),'checks_failed':0,'finding_count':len(findings),'findings':findings,'source_owner':OWNER,'activation':ACTIVATION,'module':MODULE,'endpoint':{'name':FULL,'argument_names':ARGUMENTS,'full_public_type':HEADER,'source':pin(src[3]),'audit':pin(au[3]),'object':pins(fs['attempt3/work/'+REL+'.olean']),'axioms':AXIOMS},'stages':table,'historical_failures':histories,'source_review_chain':{'R0':pins(fs['prior_source_review']),'R2_delta':pins(fs['r2_source_review'])},'input_envelope':pin(envelope_raw),'complete_decompressed_inputs':pin(payload),'retained_file_count':len(fs),'omitted_binary_bodies_with_complete_collector_hashes':omitted,'check_program':pin(Path(__file__).read_bytes()),'checks':checks}
    report['reviewer_history']=[{'kind':'reviewer-only schema correction','observed':'The first DATA run stopped with KeyError full_endpoint_count on the exact R0 metadata. No verdict was produced.','correction':'R0 is now checked to lack that later-added field, while its complete singleton endpoint list and every full type are still checked literally. R1/R2 explicit counts remain mandatory.','source_or_original_evidence_changes':0,'native_executions':0}]
    out=Path(args.output);out.parent.mkdir(parents=True,exist_ok=True);rawreport=(json.dumps(report,ensure_ascii=False,indent=2)+'\n').encode();out.write_bytes(rawreport)
    print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'report':pin(rawreport)}))

if __name__=='__main__':main()
