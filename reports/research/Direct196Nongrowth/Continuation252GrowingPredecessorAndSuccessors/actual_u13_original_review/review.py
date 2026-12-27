#!/usr/bin/env python3
"""Portable independent DATA review of the completed actual13 U13 original."""
import argparse, ast, base64, hashlib, json, re, zlib
from pathlib import Path

MODULE='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedThirteenReturn'
NAME='actual196_q_sixteen_five_nine_swapped_r_five_four_paired_thirteen_return'
FULL=MODULE+'.'+NAME
PARENT='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedTwelveSelected'
GENERIC='P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenReturn'
P13='P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance'
ARGS=['t','d','L','hd','hL','hp','hcU','hcT','hcR','hcQ','hcS','hcZ','hpal']
SOURCE=(52249,'3043c4ec5810f0b1c966b5283499adf71313d5b7c38345e759133f5d83e9707e','bd1103a2cf680251a80a9d25d3cb4321a17113ab')
AUDIT=(290461,'cf2e069cc6bdc8fd86a8edb18babb4466d2f04d69481ed225a39b0f35f54ffeb','5796021da31299f9a1fba83832682bb1f1335031')
OBJECT=(2972712,'a5d3ad68311160acee10625199c61c6d30ce87b6efccb4b8e5fd29af1c7e2df6','74f9e0aec26252819a81676e8d64f2a703e6b0aa')
OWNER='6f96fc110d4ee7e5ab28cb4570fd9374974883a3'
ACTIVATION='a1efa73796758f39c5acd7a84e7c6aa60d1571cf'
LIMITS={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
STANDARD=['propext','Classical.choice','Quot.sound']
REVIEWER_HISTORY={'bytes': 65770, 'sha256': '05a7e77659b4420a8c099025343bb055c048ea76a1dd2d565f6f6c3b6665e8a4', 'git_blob': 'fb9c83e8de757efd7f1641a5f7d58c433daa4938'}
AUTHORITY={
 'preparation/INDEPENDENT_SOURCE_REVIEW.json':(674337,'a4464745a5bfa87e3ded956a3eddc800895d6ecdc6651076d144ba45aadd5e8d','246fd06cb9a3aaea9e8c3f7ecade19e1dc86dc8a'),
 'parent_admission':(362310,'3479ab7296104ef08ae4a992e86c1f4ec407ee831c7e6730f9c81ddafa1ca6a8','8dc966cb2c36c9b5763db5447ad523c1f3cd3eea'),
 'parent_original_review':(601357,'e05414992376817ec8ac50a74b4e114a38e4d0fe32fa22bf62d794aa5d35c023','7e8ca451239cf65982c9e1e26731787e73205a5a'),
 'generic_admission':(505620,'ea30eca6e9bb0e736122dd3bec2d4e88df8c5b6f9afc562c63632d3c039e0eee','3354cfb98fc52dcf76cf7aa4b4c4a2810cce625a'),
 'generic_original_review':(49577,'0eae98c7e1f212456fe0af22bcad4a8f0ea9cf3f3ddc6334a053053607278951','14d11ba61ee00e9d0925c92e56ba090453bcd74f'),
 'driver':(4268,'d4e0a4acdb569de4fe4c7643b9963cc8b850bfb7d3618931573f30bad68551a2','c67f92f0f24640dec5431268f8af2211831bee20'),
 'helper':(29007,'a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6','1168180f307e7f4dd05e81a8a07198923e75fbac'),
 'control':(93318,'51ce4bb5866f5cacc566ec3cc913eb29b20f508b216e0f0e8e3d2ac88068654c','7fc407c66850c87e064884a8818a0335fde26683')}

def pin(b):
    if isinstance(b,str):b=b.encode('utf-8')
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def pins(d):return {k:d[k] for k in ['bytes','sha256','git_blob']}
def raw(f):return base64.b64decode(f['content']) if f.get('encoding')=='base64' else f['content'].encode('utf-8')
def describe(v):
    if isinstance(v,bytes):return {'whole_bytes_pin':pin(v)}
    if isinstance(v,str) and len(v)>1000:return {'whole_text_pin':pin(v),'body_retained_in_complete_inputs':True}
    if isinstance(v,dict):return {k:describe(x) for k,x in v.items()}
    if isinstance(v,(list,tuple)):return [describe(x) for x in v]
    if isinstance(v,set):return [describe(x) for x in sorted(v)]
    return v
def imports(s):
    return [token for line in re.findall(r'(?m)^import\s+([^\n]+)',s) for token in line.split('--',1)[0].split()]
def header(s,name):
    start=s.index('theorem '+name+'\n');end=s.index(' := by',start)
    return s[start:end]
def arg_names(h,name):
    s=h[len('theorem '+name):];depth=0;start=None;out=[]
    for i,c in enumerate(s):
        if c=='(':
            if depth==0:start=i
            depth+=1
        elif c==')':
            depth-=1
            if depth==0:out.extend(s[start+1:i].split(':',1)[0].strip().split())
        elif c==':' and depth==0:break
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('inputs');ap.add_argument('output');args=ap.parse_args()
    envelope_raw=Path(args.inputs).read_bytes();env=json.loads(envelope_raw);compressed=base64.b64decode(env['data']);blob=zlib.decompress(compressed);data=json.loads(blob)
    files=data['files'];copies=data['copied_dependencies'];old_texts=data['old_text_bodies'];checks=[]
    def ck(name,yes,evidence=None):
        d={'check':name,'pass':bool(yes)}
        if evidence is not None:d['evidence']=describe(evidence)
        checks.append(d)
        if not yes:raise AssertionError(json.dumps(d,ensure_ascii=False))
    def eq(name,a,b):ck(name,a==b,{'actual':a,'expected':b})
    def text(k):return raw(files[k]).decode('utf-8')
    def js(k):return json.loads(raw(files[k]))
    eq('input envelope schema',env['schema'],'p196-complete-inputs-zlib-base64-v1')
    eq('entire compressed input pins',pin(compressed),env['compressed'])
    eq('entire decompressed input pins',pin(blob),env['uncompressed'])
    eq('DATA collection schema',data['schema'],'p196-actual-paired-thirteen-original-complete-inputs-v1')
    eq('collection operation',data['operation'],'DATA_ONLY_READ_HASH_NO_IMPORT_NO_NATIVE')
    for k in ['native','provider_original_acquisitions','refs']:eq('collector '+k,data[k],0)
    eq('complete current original text/object/runtime records',len(files),29)
    for k,f in files.items():
        eq('whole retained body '+k,pin(raw(f)),pins(f))
        ck('complete stable existing original read '+k,f['observed_stable'] and f['complete_bytes_read'])
    for k,p in AUTHORITY.items():eq('immutable authority '+k,pins(files[k]),dict(zip(['bytes','sha256','git_blob'],p)))
    for k,p in [('source',SOURCE),('ImportedAudit.lean',AUDIT),('object',OBJECT)]:eq('exact new original '+k,pins(files[k]),dict(zip(['bytes','sha256','git_blob'],p)))
    act=js('ACTIVATION.json');result=js('RESULT.json');meta=js('ENDPOINTS.json');reuse=js('evidence/dependency-reuse.json')
    prep=js('preparation/SOURCE_PACKET.json');peer=js('preparation/INDEPENDENT_SOURCE_REVIEW.json');old_meta=js('preparation/ORIGINAL_ENDPOINTS.json');binding=js('preparation/CURRENT_REVIEW_BINDING.json')
    source=text('source');audit=text('ImportedAudit.lean');ep=meta['endpoints'][0];peer_ep=peer['full_endpoint_table'][0]
    eq('activation genuine identity',files['ACTIVATION.json']['git_blob'],ACTIVATION)
    eq('activation module',act['module'],MODULE)
    eq('activation exact source owner',act['source_commit'],OWNER)
    eq('activation status',act['status'],'AUTHORIZED_SINGLE_LOCAL_ORIGINAL')
    eq('activation one new original/95 old bound scope',act['scope'],{'new_modules':1,'full_endpoints':1,'max_native':3,'old_modules':95,'old_native':0,'closure':96})
    eq('activation full endpoint list',act['endpoint_names'],[FULL])
    for a,k in [('source','source'),('audit','ImportedAudit.lean'),('endpoints','ENDPOINTS.json')]:eq('activation exact '+a,pins(act[a]),pins(files[k]))
    eq('activation source metadata adapter',pins(act['source_packet']),pins(files['preparation/SOURCE_PACKET.json']))
    eq('activation independent source approval',act['review'],files['preparation/INDEPENDENT_SOURCE_REVIEW.json']['git_blob'])
    eq('activation fresh original no claimed prior failure',act['prior_failure'],None)
    eq('result module',result['module'],MODULE)
    eq('result source owner',result['source_commit'],OWNER)
    eq('result activation',result['activation_blob'],ACTIVATION)
    eq('result complete successful original status',result['status'],'PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION')
    eq('result source hash',result['source_sha256'],SOURCE[1])
    eq('result full audit hash',result['audit_sha256'],AUDIT[1])
    eq('result old-native count',result['old_native'],0)
    eq('result new native count',result['native_processes'],3)
    eq('result full endpoint count',result['full_endpoints'],1)
    eq('result admission credit reserved',result['acceptance_credit'],0)
    eq('result no recorded error',result['error'],None)
    eq('no invented GitHub run',result['github_run'],None)
    eq('complete original scope metadata',meta['full_endpoint_count'],1)
    eq('single complete metadata endpoint',len(meta['endpoints']),1)
    eq('current metadata module',meta['module'],MODULE)
    eq('source public count',re.findall(r'(?m)^theorem (\w+)',source),[NAME])
    h=header(source,NAME)
    eq('entire current public header versus completed peer review',h,peer_ep['complete_public_header'])
    eq('metadata complete source type',h[len('theorem '+NAME):].strip(),ep['source_type'].strip())
    eq('original13 exact argument names',arg_names(h,NAME),ARGS)
    eq('metadata13 exact argument names',ep['argument_names'],ARGS)
    eq('metadata13 exact argument count',ep['argument_count'],13)
    eq('peer13 exact argument names',peer_ep['argument_names'],ARGS)
    eq('metadata endpoint qualification',ep['fully_qualified_name'],FULL)
    eq('literal imports',imports(source),[PARENT,GENERIC])
    eq('metadata literal imports',meta['imports'],imports(source))
    eq('audit exact sole current module import',imports(audit),[MODULE])
    eq('single full audit example',len(re.findall(r'(?m)^example\b',audit)),1)
    start=audit.index('example\n');end=audit.rindex('\n#print axioms ');example=audit[start:end].rstrip()+'\n'
    eq('whole literal expanded example versus metadata',example,ep['audit_example'].rstrip()+'\n')
    eq('whole imported audit versus peer review',audit,peer_ep['complete_literal_audit'])
    expanded=example[len('example\n'):example.rindex(':= by')].strip()
    eq('complete expanded type versus metadata',expanded,ep['full_expanded_type'].strip())
    eq('complete expanded type versus prior peer review',expanded,peer_ep['complete_expanded_type'].strip())
    application=example[example.rindex('  exact '):].split()
    eq('full thirteen-argument target application',application,['exact',FULL]+ARGS)
    eq('audit full endpoint axiom suffix',re.findall(r'(?m)^#print axioms (.+)$',audit),[FULL])
    eq('source full endpoint axiom suffix',re.findall(r'(?m)^#print axioms (.+)$',source),[NAME])
    current_proof=source[source.index(' := by',source.index('theorem '+NAME))+3:source.index('\n#print axioms',source.index('theorem '+NAME))].rstrip()+'\n'
    eq('whole current public proof versus completed peer review',current_proof,peer['complete_new_public_proof'])
    for label,s in [('source',source),('audit',audit)]:
        for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:
            eq(label+' strict option '+option,s.count(option),1)
    clean=re.sub(r'/\-.*?\-/','',source,flags=re.S)
    ck('no holes/native shortcut/custom axiom',not re.search(r'\b(sorry|admit|sorryAx|native_decide|unsafe)\b|(?m:^\s*(?:axiom|opaque)\s)',clean))
    eq('metadata adapter changes no original endpoint object',meta['endpoints'],old_meta['endpoints'])
    projected=dict(meta);del projected['adapter'];eq('metadata adapter full inverse',projected,old_meta)
    eq('adapter original metadata pins',meta['adapter']['original_endpoints'],pins(files['preparation/ORIGINAL_ENDPOINTS.json']))
    eq('metadata current source/audit',{'source':meta['source'],'audit':meta['audit']},{'source':pins(files['source']),'audit':pins(files['ImportedAudit.lean'])})
    eq('native input packet exact source',prep['source'],pins(files['source']))
    eq('native input packet exact audit',prep['audit'],pins(files['ImportedAudit.lean']))
    eq('native input packet whole full13 scope',prep['endpoint_argument_counts'],[13])
    eq('native input packet original metadata',prep['original_endpoints'],pins(files['preparation/ORIGINAL_ENDPOINTS.json']))
    eq('adapter source review authority',meta['adapter']['independent_source_review']['report'],pins(files['preparation/INDEPENDENT_SOURCE_REVIEW.json']))
    eq('adapter completed review binding',meta['adapter']['independent_source_review']['current_review_binding'],pins(files['preparation/CURRENT_REVIEW_BINDING.json']))
    eq('current review overlay complete same source',binding['actual']['review']['source'],pins(files['source']))
    eq('current review overlay complete same audit',binding['actual']['review']['audit'],pins(files['ImportedAudit.lean']))
    eq('peer source-review status',peer['status'],'PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY')
    eq('peer source-review check count',peer['check_count'],98)
    eq('peer source-review findings',peer['finding_count'],13)
    eq('peer source review unchanged source',peer['source'],pins(files['source']))
    eq('peer source review unchanged audit',peer['audit'],pins(files['ImportedAudit.lean']))
    eq('peer no source correction',peer['source_correction_required'],False)
    for key in ['selected_rechosen','pairCount_rechosen']:eq('whole parent retained '+key,peer['retained_parent'][key],False)
    eq('no new actual premise',peer['retained_parent']['new_public_premises'],0)

    deps={d['path']:d for d in act['dependencies']};eq('195 unique copied files',len(deps),195);eq('no duplicate dependency paths',len(deps),len(act['dependencies']))
    eq('complete copy receipt inventory',sorted(deps),sorted(reuse['files']))
    eq('complete actual read inventory',sorted(deps),sorted(copies))
    eq('copy receipt old-native zero',reuse['old_native'],0)
    eq('copy receipt scope retained',reuse['scope'],act['dependency_status'])
    sources={};objects={};traces={}
    for rel,d in deps.items():
        expected=pins(d);ob=copies[rel];rr=reuse['files'][rel]
        eq('whole original and destination pins '+rel,{'original':pins(ob['original']),'copy':pins(ob['copy'])},{'original':expected,'copy':expected})
        ck('stable full original and copy reads '+rel,all(ob[k]['observed_stable'] and ob[k]['complete_bytes_read'] for k in ['original','copy']))
        eq('copy receipt exact paths and bytes '+rel,{'source':rr['source'],'destination':rr['destination'],'bytes':rr['bytes'],'sha256':rr['sha256']},{'source':d['original_local_path'],'destination':act['output']+'/work/'+rel,'bytes':d['bytes'],'sha256':d['sha256']})
        eq('actual original/destination path identity '+rel,[ob['original']['path'],ob['copy']['path']],[rr['source'],rr['destination']])
        if rel.endswith('.lean'):
            body=old_texts[rel];eq('complete copied source bytes '+rel,pin(raw(body)),expected)
            sources[rel[:-5].replace('/','.')]=body['content']
        elif rel.endswith('.olean'):
            objects[rel[:-6].replace('/','.')]=expected
            ck('large old binary omission explicit '+rel,'not duplicated' in ob['original']['qualification'] and 'not duplicated' in ob['copy']['qualification'])
        elif rel.endswith('.trace'):
            eq('complete copied trace bytes '+rel,pin(raw(old_texts[rel])),expected);traces[rel[:-6].replace('/','.')]=expected
        else:raise AssertionError('unexpected dependency suffix '+rel)
    eq('one source and object per old semantic module',sorted(sources),sorted(objects))
    eq('old semantic module count',len(objects),95)
    eq('matching old trace count',len(traces),5)
    ck('all trace owners present',set(traces)<=set(objects))
    eq('all retained old source/trace bodies',len(old_texts),100)
    ck('fresh target absent from reused providers',MODULE not in sources and MODULE not in objects)
    seen=set();builtin=set();todo=imports(source)
    while todo:
        name=todo.pop()
        if name in seen or name in builtin:continue
        if name=='Std':
            runtime_std=[x for x in js('runtime_manifest')['files'] if x['path']=='runtime/toolchain/lib/lean/Std.olean']
            eq('standard-library sole literal import is in accepted runtime manifest',len(runtime_std),1)
            eq('standard-library exact accepted object record',{'bytes':runtime_std[0]['bytes'],'sha256':runtime_std[0]['sha256']},{'bytes':17800,'sha256':'7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1'})
            builtin.add(name);continue
        ck('literal transitive supplier exists '+name,name in sources and name in objects)
        seen.add(name);todo.extend(imports(sources[name]))
    eq('sole external literal import is accepted runtime Std',sorted(builtin),['Std'])
    eq('complete minimal project import closure equals copied set',sorted(seen),sorted(objects))

    pa=js('parent_admission');ga=js('generic_admission');pr=js('parent_original_review');gr=js('generic_original_review');pact=js('parent_activation')
    eq('parent Root admission genuine status',pa['status'],'ADMITTED')
    eq('generic Root admission genuine status',ga['status'],'ADMITTED')
    eq('parent Root admission did not rerun native',pa['new_native_executions_for_admission'],0)
    eq('generic Root admission did not rerun native',ga['new_native_executions_for_admission'],0)
    pm=next(m for m in pa['modules'] if m['module']==PARENT);gm=next(m for m in ga['modules'] if m['module']==GENERIC)
    for label,module,authority,review in [('parent',PARENT,pm,pr),('generic',GENERIC,gm,gr)]:
        eq(label+' copied source matches actual admission',pin(sources[module]),authority['source'])
        eq(label+' copied object matches actual admission',objects[module],authority['object'])
        eq(label+' entire original review authority',pins(authority['independent_original_review']),pins(files[label+'_original_review']))
        eq(label+' original review module',review['module'],module)
        eq(label+' original review source',pins(review['source']),authority['source'])
        eq(label+' original review object',pins(review['object']),authority['object'])
        eq(label+' admitted full original audit',pins(review['audit']),authority['audit'])
        eq(label+' accepted original status',review['status'],'PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT')
        eq(label+' original stages',len(review['stages']),3)
        for stage in review['stages']:eq(label+' provider stage '+stage['record']['stage'],[stage['record']['status'],stage['record']['exit_code']],['PASS',0])
    eq('parent actual full13 admission scope',[pm['full_endpoint_table'][0]['argument_count']],[13])
    eq('parent exact original activation',pins(files['parent_activation']),pm['activation'])
    eq('parent review192-file scope',pr['scope']['old_modules'],92)
    eq('parent peer source retained exact',peer['retained_parent']['source'],pm['source'])
    eq('generic peer source retained exact',peer['generic_supplier']['source'],gm['source'])
    eq('generic full29 supplier type is covered',gm['full_endpoint_table'][0]['argument_count'],29)
    basis={}
    for label,review in [('parent',pr),('generic',gr)]:
        for d in review['dependencies']['files']:
            rel=d['path'];p=d['pin']
            if rel in basis:eq('consistent admitted overlapping provider '+rel,basis[rel],p)
            basis[rel]=p
    for module,authority in [(PARENT,pm),(GENERIC,gm)]:
        for ext,key in [('lean','source'),('olean','object')]:basis[module.replace('.','/')+'.'+ext]=authority[key]
    eq('95 old providers are exact union of admitted closures',sorted(basis),sorted(deps))
    for rel,p in basis.items():eq('accepted provider pin '+rel,pins(deps[rel]),p)
    old_parent_set={d['path'][:-5].replace('/','.') for d in pact['dependencies'] if d['path'].endswith('.lean')}
    eq('only three old modules extend admitted U12 closure',sorted(set(sources)-old_parent_set),sorted([PARENT,GENERIC,P13]))
    eq('no admitted U12 old module dropped',old_parent_set-set(sources),set())
    eq('Foundation source remains exact',pin(sources['P196.Foundations.LychrelDigitSums'])['git_blob'],'8a865176625283648a8a20dd2411ed77670eb0a2')
    eq('Foundation object remains exact',objects['P196.Foundations.LychrelDigitSums']['git_blob'],'63f80c5d3211e3835241337b7622593246519fb3')
    eq('Foundation trace remains exact',traces['P196.Foundations.LychrelDigitSums']['git_blob'],'13b62a10abdbdb59c2e643241577588be9d7c70a')
    # Native metadata history is retained, with completed current review/admission bound separately.
    eq('earlier source status retained',old_meta['status']['source'],'NEW_SOURCE_ONLY')
    eq('earlier review status retained',old_meta['status']['independent_review'],'PENDING')
    eq('earlier native status retained',old_meta['status']['native'],'NOT_EXECUTED')
    ck('adapter identifies historical status', 'historical freeze context' in meta['adapter']['qualification'])

    ctrl=js('control');receipt=js('runtime_receipt');manifest=js('runtime_manifest');helper=text('helper');driver=text('driver');ast.parse(helper);ast.parse(driver)
    eq('activation helper immutable pin',act['stage_helper_sha256'],files['helper']['sha256'])
    eq('activation driver immutable pin',pins(act['driver']),pins(files['driver']))
    eq('runtime accepted receipt pin',files['runtime_receipt']['sha256'],ctrl['runtime']['export_receipt_sha256'])
    eq('runtime accepted manifest pin',files['runtime_manifest']['sha256'],ctrl['runtime']['manifest_sha256'])
    eq('runtime export status',receipt['status'],'PASS_TOOL_EXPORT')
    for key in ['toolchain','checker_commit']:
        eq('runtime receipt/control '+key,receipt[key],ctrl[key]);eq('runtime manifest/control '+key,manifest[key],ctrl[key])
    eq('runtime exact manifest receipt binding',receipt['manifest_sha256'],files['runtime_manifest']['sha256'])
    eq('runtime manifest inventory',len(manifest['files']),receipt['file_records'])
    for key,field in [('compiler','lean_sha256'),('checker','checker_sha256')]:
        exe=data['runtime_executables'][key]
        ck('actual full stable executable hash '+key,exe['observed_stable'] and exe['complete_bytes_read'])
        eq('actual runtime '+key+' equals receipt/control/manifest',[exe['sha256'],receipt[field],manifest[field]],[ctrl['runtime'][field]]*3)
        eq('actual executable path '+key,exe['path'],act[key])
    for token in ["resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))","resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))","process.wait(timeout=SECONDS)","os.killpg(process.pid, signal.SIGKILL)","preexec_fn=limits, start_new_session=True","record.get('input_object_sha256') == record.get('object_sha256')","'Forbidden endpoint axiom'","'Unexpected imported audit output'"]:
        ck('unchanged helper enforces '+token,token in helper)
    for token in ["assert not output.exists()","h.NATIVE_PROCESSES==0","a['scope']['old_native']==0","LEAN_PATH=str(work),LEAN_NUM_THREADS='1'","os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})","h.validate_runtime(args,control)","h.check_snapshots(snapshots)","acceptance_credit=0"]:
        ck('unchanged driver enforces '+token,token in driver)
    eq('original completed stage order',[r['stage'] for r in result['stages']],['compile','replay','audit'])
    stages=[];work=act['output']+'/work';object_path=work+'/'+MODULE.replace('.','/')+'.olean';source_path=object_path[:-6]+'.lean'
    commands={'compile':[act['compiler'],'-DwarningAsError=true','-j1','-o',object_path,source_path],'replay':[act['checker'],MODULE],'audit':[act['compiler'],'-DwarningAsError=true','-j1',act['output']+'/ImportedAudit.lean']}
    axpat=re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",re.S)
    for i,stage in enumerate(['compile','replay','audit']):
        r=js('evidence/'+stage+'.json');log=text('evidence/'+stage+'.log')
        eq('whole result/standalone stage '+stage,r,result['stages'][i])
        eq('exact authorized command '+stage,r['command'],commands[stage])
        eq('strict fixed limits '+stage,r['limits'],LIMITS)
        eq('one thread '+stage,r['LEAN_NUM_THREADS'],'1')
        eq('staged working/import path '+stage,[r['cwd'],r['LEAN_PATH']],[work,work])
        eq('source binding '+stage,r['source_sha256'],SOURCE[1])
        eq('complete audit binding '+stage,r['audit_source_sha256'],AUDIT[1])
        eq('copy receipt binding '+stage,r['dependency_reuse_sha256'],files['evidence/dependency-reuse.json']['sha256'])
        eq('complete raw log binding '+stage,r['log_sha256'],pin(log)['sha256'])
        eq('zero exit '+stage,r['exit_code'],0)
        eq('stage passed '+stage,r['status'],'PASS')
        ck('bounded elapsed time '+stage,0<r['seconds']<1200)
        ck('no launch/snapshot failure '+stage,'launch_error' not in r and 'binding_error' not in r)
        eq('same object bytes '+stage,r['object_bytes'],OBJECT[0])
        eq('same object digest '+stage,r['object_sha256'],OBJECT[1])
        if stage=='compile':ck('fresh compile no inherited target object','input_object_sha256' not in r)
        else:eq('same object before/after '+stage,r['input_object_sha256'],OBJECT[1])
        if stage=='replay':eq('replay full log empty',log,'')
        else:
            found=axpat.findall(log);eq('single full endpoint raw query '+stage,len(found),1)
            eq('raw endpoint name '+stage,found[0][0],FULL)
            eq('raw standard-only axioms '+stage,[x.strip() for x in found[0][1].split(',')],STANDARD)
            eq('no other output '+stage,axpat.sub('',log),'')
        stages.append({'stage':stage,'receipt':pins(files['evidence/'+stage+'.json']),'log':pins(files['evidence/'+stage+'.log']),'record':r})
    eq('whole compile and audit logs identical',text('evidence/compile.log'),text('evidence/audit.log'))
    eq('result axiom mapping matches complete logs',result['axioms'],{FULL:STANDARD})
    notes=[
      'One unchanged actual13 U13 consumer completed exactly the saved compile, same-object official-checker replay and full expanded imported audit. This review executes no native process and does not itself admit it.',
      'All thirteen original domain arguments, the complete retained parent, SAME selected/pairCount witness and complete newly attached profile match the finished 98+13 independent source review.',
      'The 52,249-byte source and 290,461-byte full audit are exact original bytes. The entire public proof, source type and fully expanded imported type are compared, not only a first row or short header.',
      'The metadata adapter retains every original endpoint object and is inverted by removing only its adapter field. Earlier source-only/pending labels remain historical; current peer review and actual originals are bound separately.',
      'All 2,972,712 new object bytes are retained in the replay inputs and independently hashed. All stage receipts bind that same object; the initial compile has no inherited target object.',
      'The exact copied closure is 95 old modules through 195 files:95 source bodies,95 objects and5 traces. Every original provider path and destination was read completely and hashed, with stable size/mtime observations.',
      'The complete closure is exactly the admitted actual U12 closure plus the actual U12 object, generic U13 return and its existing P13 supplier. No old module is silently promoted from a source-only status.',
      'The actual U12 provider is bound to genuine Root admission8dc966cb and its reproduced505+14 original review. The generic U13 supplier is bound to admission3354cfb9 and its reproduced128+12 original review.',
      'The exact old P13 source/object are reused through the admitted generic U13 dependency identity. This review does not reacquire its original provider artifacts or repeat that theorem proof.',
      'A fresh literal-import traversal reaches exactly the copied95 project modules plus Std, whose exact object record is in the accepted runtime manifest. No project supplier is absent and no target object is copied.',
      'The accepted Foundation source/object/trace pins are unchanged. Compiler/checker bytes, complete runtime receipt/manifest, immutable helper and original driver all bind to the accepted runtime controls.',
      'Every original stage retains warningAsError, one thread,8GiB memory,1200CPU seconds and1200wall seconds, with the staged LEAN_PATH only. Driver/helper snapshot and same-object guards are unchanged.',
      'Complete compile/audit output names exactly the required endpoint and only propext,Classical.choice,Quot.sound. Official replay output is empty; no warnings, extra axiom queries or sorryAx are admitted.',
      'The large old object/runtime executable bodies are not duplicated in portable inputs. Their complete local reads/hashes are recorded explicitly; portable DATA replay checks those observations and does not pretend to rehash omitted binary bodies.',
      'The complete new object, all source/trace bodies, all original receipts/logs, the full source review and both current Root provider admissions are retained in the input envelope.',
      'Two reviewer-only parser assumptions were corrected before the final report: the peer audit field contains the entire file, and Std is supplied by the accepted runtime rather than the project copy set. Exact prior checker/log bodies are retained in REVIEWER_HISTORY. No authoritative source or original evidence changed.',
      'Root owns final admission, binary publication and refs. No actual196 global recurrence, terminal contradiction or orbit occurrence is inferred from this conditional consumer.'
    ]
    report={'schema':'p196-independent-actual-paired-thirteen-original-review-v1','status':'PASS_COMPLETE_ORIGINAL_PENDING_ROOT_ADMISSION','reviewer':'direct196_frontier','source_author':'support_witness_lean','module':MODULE,'source_owner':OWNER,'activation':pins(files['ACTIVATION.json']),'source':pins(files['source']),'audit':pins(files['ImportedAudit.lean']),'metadata':pins(files['ENDPOINTS.json']),'original_result':pins(files['RESULT.json']),'object':pins(files['object']),'checks_passed':len(checks),'checks_failed':0,'finding_count':len(notes),'findings':notes,'scope':{'new_modules':1,'full_endpoints':1,'argument_counts':[13],'original_stages':3,'old_modules':95,'old_files':195,'old_native':0,'reviewer_native':0,'provider_original_acquisitions':0,'ref_actions':0,'root_admission_reserved':True},'full_endpoint_table':[{'name':NAME,'fully_qualified_name':FULL,'argument_count':13,'argument_names':ARGS,'complete_public_header':h,'complete_literal_audit':example,'axioms':STANDARD}],'stages':stages,'source_authority':pins(files['preparation/INDEPENDENT_SOURCE_REVIEW.json']),'provider_authorities':{k:pins(files[k]) for k in ['parent_admission','parent_original_review','generic_admission','generic_original_review']},'dependency_inventory':[{'path':rel,'pin':pins(d),'provider_original_path':d['original_local_path']} for rel,d in sorted(deps.items())],'semantic_import_closure':sorted(seen),'runtime':{k:pins(files[k]) for k in ['helper','driver','control','runtime_receipt','runtime_manifest']},'runtime_executable_observations':data['runtime_executables'],'input_envelope':pin(envelope_raw),'complete_decompressed_inputs':pin(blob),'checker':pin(Path(__file__).read_bytes()),'reviewer_history':REVIEWER_HISTORY,'checks':checks}
    output=Path(args.output);output.parent.mkdir(parents=True,exist_ok=True);s=(json.dumps(report,ensure_ascii=False,indent=2)+'\n').encode();output.write_bytes(s)
    print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(notes),'report':pin(s)}))

if __name__=='__main__':main()
