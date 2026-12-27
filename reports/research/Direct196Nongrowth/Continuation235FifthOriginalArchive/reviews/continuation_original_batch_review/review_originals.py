#!/usr/bin/env python3
"""Independent DATA-only binding of three originals and one same-object audit continuation."""
import argparse, ast, base64, gzip, json, re, sys
from pathlib import Path
from evidence_core import Review, core, short, pin, dumps, guard
from source_parser import binders, compact
CFG = {
 'odd_one_ten': ('OneLowTwoBackOddOneTenCorridor','212c42d60ee54a55b8aab427176f6fdd232a2fb4','1ee551edbad74973c784548594387bd317d6cd4f',183,12,[15,24,19,29],6,13,'aa4df64a4fb1a3e6d0e9f35905bcc220ca36bb64','29227852e924fe4da55b2edd2be2dad1bef9d59b',2141872,'1ee9a825a30c21f2b4b3a135128c3bf6bf9d9cd6a6fa2c48efadc4d54121138c'),
 'odd_departures': ('OneLowTwoBackOddTerminalDepartures','d4cd2a777b4e461f57e845e65550bdca3d7d368b','1b6e9b32ce963bf6a8dd8cecc92e62fb80ce2a3b',533,23,[15,16,20,29],15,31,'aa4df64a4fb1a3e6d0e9f35905bcc220ca36bb64','628a0a3601aff7b3e961b49259065e13ae6b60a2',3245408,'4723e1176e9d3a3a9ce35b21692acc486d86d7242e364e851aed88acfe852426'),
 'small_room': ('ElevenFiveFourMirroredPairedStopThreeRoom','b6d4c5e63354f9a44660123b9d67bbd07b5de1f9','31b34a0ee0d3c18736fbc7ab929791de9b749bc6',134,11,[15],5,11,'40b505077ce9d853f6635181974812e5f8470a58','f621d2a04f0bc6711e36b53c323a5a84ab605f69',386672,'bbd8f421ee8aa0fdf2189801bed0a2adfaa90bdf4d83aac7fe081032dab99c78'),
 'actual_paired': ('ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedExit','db06cfe8322911500b65bca18177adb6bc165201','10d71a8b5a42d0ad786920c2dbb486f28ec59dfb',117,21,[13],80,165,'bd2c9ef36cf34f105516c77aa61bda2a790308e7','e569130df60f7108c30824a7770416f2283808ff',3263768,'6f3913539340533fc8c5e508512db44abb96820424202f74464893445916c2cf')}
CFG={k:dict(zip(['module','packet','review','review_count','findings','arguments','old','copies','owner','activation','object_bytes','object_sha'],v)) for k,v in CFG.items()}
RAW_PIN={'bytes':8814608,'sha256':'335ac77b422270c6a8b73fce22d1d46da065a4535ca37c65c9c492c0dfb9b722','git_blob':'0cd1628b7087110a5de98d9b0c784333e4083cab'}
COMPRESSED_PIN={'bytes':1317717,'sha256':'09016e5f35e7707caf981115fa0384994e5fca3c277fa94cffe877499132df57','git_blob':'77afb2353fcdc79eb03db20577386d93813a447b'}
LIMITS={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
AXIOMS=['propext','Classical.choice','Quot.sound']

def full_header(source,name):
    m=re.search(r'^theorem '+re.escape(name)+r'\b',source,re.M);assert m,name
    rest=source[m.end():];depth=0
    for i,c in enumerate(rest):
        if depth==0 and re.match(r':=\s*by\b',rest[i:]):return rest[:i].strip()
        if c in '([{':depth+=1
        elif c in ')]}':depth-=1
    raise AssertionError('No complete public proof terminator: '+name)

def full_types(r,c,source,audit,meta,peer):
    eps=meta['endpoints'];prior=peer['full_endpoint_table'];names=[];table=[]
    r.ok('All intended full endpoints and exact argument counts',len(eps)==len(prior)==len(c['arguments']) and [v['argument_count'] for v in eps]==c['arguments'] and meta['full_endpoint_count']==peer['full_endpoint_count']==len(eps))
    r.ok('Actual public theorem inventory',re.findall(r'^theorem (\w+)\b',source,re.M)==[v['name'] for v in eps])
    for e,p in zip(eps,prior):
        name=e['fully_qualified_name'];names.append(name);head=full_header(source,e['name']);args=binders(head)[0];example=e.get('complete_audit_example',e.get('audit_example'))
        r.ok('Complete public statement '+name,compact(head)==compact(e['source_type']) and compact('theorem '+e['name']+'\n'+head)==compact(p['complete_public_header']) and name==p.get('endpoint',p.get('fully_qualified_name')))
        r.ok('Every public binder '+name,args==e['argument_names']==p['argument_names'] and len(args)==e['argument_count']==p['argument_count'])
        r.ok('Complete literal expanded audited example '+name,example==p['complete_literal_audit'] and audit.count(example)==1 and example.lstrip().startswith('example'))
        table.append({'fully_qualified_name':name,'argument_count':len(args),'argument_names':args,'complete_public_header':'theorem '+e['name']+'\n'+head,'complete_literal_audit':example})
    r.ok('No missing full examples or axiom queries',len(re.findall(r'^example(?:\s|:)',audit,re.M))==len(eps) and re.findall(r'^#print axioms (\S+)',audit,re.M)==names)
    r.ok('Strict source and audit policy unchanged','set_option autoImplicit false' in source and 'set_option autoImplicit false' in audit and 'set_option maxHeartbeats 4000000' in source and not re.search(r'^\s*(?:axiom|sorry|admit)\b',source,re.M))
    return names,table

def copies(r,g,f,a,c,name):
    origins=g['dependency_origin_files'];reuse=r.js(f['evidence/dependency-reuse.json']);plans={v['path']:v for v in a['dependencies']};r.group(origins,'actual dependency origins')
    r.ok('Exact original copy-only dependency membership',len(plans)==len(a['dependencies'])==len(origins)==len(reuse['files'])==c['copies'] and set(plans)==set(origins)==set(reuse['files']) and reuse['old_native']==0)
    rows=[]
    for p,v in reuse['files'].items():
        now=f['work/'+p];origin=origins[p];plan=plans[p]
        r.ok('Actual source object trace identity '+p,core(now)==core(origin) and short(now)==short(plan)==short(v) and v['source']==origin['local_path']==plan['original_local_path'] and v['destination']==now['local_path'])
        rows.append({'path':p,'pin':core(now),'original_local_path':origin['local_path'],'work_local_path':now['local_path'],'receipt':v})
    olds=sorted(p[:-5].replace('/','.') for p in reuse['files'] if p.endswith('.lean'))
    r.ok('Complete staged old source object pairs',len(olds)==c['old'] and sum(p.endswith('.olean') for p in plans)==c['old'] and all(n.replace('.','/')+'.olean' in plans for n in olds))
    r.ok('Target is new and not in copied old set',name not in olds);graph=r.imports(f,olds,name)
    r.ok('Literal semantic and restoration closure is explicit',graph['staged_old_count']==c['old'] and graph['semantic_closure_count']==c['old']+1 and graph['restoration_only']==[])
    for ext,sha in [('.lean','ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'),('.olean','a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'),('.trace','9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea')]:r.ok('Exact originally accepted Foundation '+ext,f['work/P196/Foundations/LychrelDigitSums'+ext]['sha256']==sha)
    return rows,graph

def failure(r,g,a,peer,name):
    f=g.get('failure_files',{})
    if not f:r.ok('No invented prior failure',a['prior_failure'] is None);return None
    r.group(f,'retained previous rejected original');res=r.js(f['RESULT.json']);rec=r.js(f['evidence/compile.json']);log=r.body(f['evidence/compile.log']);rel=name.replace('.','/')
    r.ok('Prior failed source was never accepted',res['status']=='FAILED' and res['native_processes']==1 and res['old_native']==0 and res['acceptance_credit']==0 and res['stages']==[rec] and rec['exit_code']==1 and rec['status']=='FAIL')
    r.ok('No object replay or audit for prior rejected compile','work/'+rel+'.olean' not in f and not any('evidence/'+s+'.json' in f for s in ['replay','audit']))
    r.ok('Complete unchanged previous diagnostic',rec['log_sha256']==f['evidence/compile.log']['sha256'] and rec['source_sha256']==f['work/'+rel+'.lean']['sha256'] and rec['audit_source_sha256']==f['ImportedAudit.lean']['sha256'])
    if 'failed_original' in peer:p=peer['failed_original'];mapping={'result':'RESULT.json','activation':'ACTIVATION.json','compile':'evidence/compile.json','log':'evidence/compile.log'};previous=a['prior_failure'];literal=p['complete_log']
    else:p=peer['failure'];mapping={'result':'RESULT.json','receipt':'evidence/compile.json','raw_log':'evidence/compile.log'};previous=a['prior_failure']['result'];literal=p['complete_raw_log']
    r.ok('Exact previous failure already examined in source delta',all(core(p[k])==core(f[path]) for k,path in mapping.items()) and literal==log and core(previous)==core(f['RESULT.json']))
    r.ok('Original complete audit not repaired in current source change',core(f['ImportedAudit.lean'])==core(g['original_files']['ImportedAudit.lean']))
    return {'result':core(f['RESULT.json']),'activation':core(f['ACTIVATION.json']),'compile':core(f['evidence/compile.json']),'log':core(f['evidence/compile.log']),'complete_raw_log':log,'original_record':res,'member_inventory':{k:core(v) for k,v in f.items()},'accepted_object':False,'printed_failed_elaboration_axioms_are_not_acceptance':True}

def audit_continuation(r,g,a,res,source,audit,obj,names,work):
    f=g['original_files'];q=g['continuation_files'];r.group(q,'actual audit continuation');ca=r.js(q['ACTIVATION.json']);cr=r.js(q['RESULT.json']);rv=r.js(g['authorities']['continuation_source_review']);driver=r.body(r.common['continuation_driver'])
    r.ok('Genuine independent audit-only driver review',g['authorities']['continuation_source_review']['git_blob']=='e9814512db04197dcf413ee4906e09be12493abc' and rv['status']=='PASS' and rv['check_count']==len(rv['checks'])==357 and all(z['passed'] for z in rv['checks']) and rv['finding_count']==12)
    r.exact(r.common['continuation_driver'],'actual continuation driver')
    r.ok('Actual continuation code and activation equal reviewed bytes',core(r.common['continuation_driver'])==rv['current']['current/run_bound_audit_continuation.py'] and core(q['ACTIVATION.json'])==rv['current']['current/ACTUAL_PAIRED_EXIT_AUDIT_CONTINUATION_2.json'] and ca['driver_sha256']==r.common['continuation_driver']['sha256'] and q['ACTIVATION.json']['git_blob']=='a454b6004244b722612232e6e04dc02e99df1032')
    expected={'ACTIVATION.json','ENDPOINTS.json','ImportedAudit.lean','ORIGINAL_RESULT.json','RESULT.json','evidence/audit.json','evidence/audit.log','evidence/dependency-reuse.json','evidence/placement.json'}
    r.ok('Only the actual audit continuation records exist',set(q)==expected and ca['module']==a['module'] and ca['output']==str(Path(q['RESULT.json']['local_path']).parent) and ca['scope']=={'new_native':1,'new_compilations':0,'new_replays':0,'old_native':0,'unchanged_complete_audit':True})
    rel=a['module'].replace('.','/')
    for k,path in [('source','work/'+rel+'.lean'),('object','work/'+rel+'.olean'),('audit','ImportedAudit.lean'),('endpoints','ENDPOINTS.json'),('original_result','RESULT.json'),('original_activation','ACTIVATION.json'),('original_dependency_reuse','evidence/dependency-reuse.json')]:r.ok('Continuation binds original exact '+k,core(ca[k])==core(f[path]) and ca[k]['local_path']==f[path]['local_path'])
    for current,old in [('ORIGINAL_RESULT.json','RESULT.json'),('ENDPOINTS.json','ENDPOINTS.json'),('ImportedAudit.lean','ImportedAudit.lean'),('evidence/dependency-reuse.json','evidence/dependency-reuse.json')]:r.ok('Unchanged whole continuation copy '+current,core(q[current])==core(f[old]) and r.body(q[current])==r.body(f[old]))
    r.ok('Same existing runtime control',core(ca['runtime_control'])==core(r.common['runtime_control']) and ca['runtime_control']['local_path']==a['runtime_control'])
    calls=[n for n in ast.walk(ast.parse(driver)) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='run_stage']
    r.ok('Exactly one audit launch in reviewed driver',len(calls)==1 and isinstance(calls[0].args[0],ast.Constant) and calls[0].args[0].value=='audit' and "'--execute-local',action='store_true',required=True" in driver)
    r.ok('Explicit actual one-CPU placement without resource increase',r.js(q['evidence/placement.json'])=={'cpu_affinity':[0],'one_cpu':True,'limits':LIMITS} and ca['cpu']==0)
    oldrec=r.js(f['evidence/audit.json']);newrec=r.js(q['evidence/audit.json']);command=[a['compiler'],'-DwarningAsError=true','-j1',a['output']+'/ImportedAudit.lean']
    r.ok('Original timed-out audit receipt remains immutable',res['status']=='FAILED' and res['stages'][2]==oldrec and oldrec['stage']=='audit' and oldrec['status']=='TIMEOUT' and oldrec['exit_code']==124 and 1200<=oldrec['seconds']<1201 and oldrec['command']==command and oldrec['limits']==LIMITS and oldrec['cwd']==oldrec['LEAN_PATH']==work and oldrec['LEAN_NUM_THREADS']=='1')
    r.ok('Timeout retained same source object audit closure',oldrec['source_sha256']==source['sha256'] and oldrec['audit_source_sha256']==audit['sha256'] and oldrec['object_sha256']==oldrec['input_object_sha256']==obj['sha256'] and oldrec['object_bytes']==obj['bytes'] and oldrec['dependency_reuse_sha256']==f['evidence/dependency-reuse.json']['sha256'] and oldrec['log_sha256']==f['evidence/audit.log']['sha256'] and r.body(f['evidence/audit.log'])=='')
    r.ok('Composed result keeps successful originals and failed audit separately',cr['status']=='PASS_COMPOSED_ORIGINAL_PENDING_INDEPENDENT_ADMISSION' and cr['error'] is None and cr['module']==a['module'] and cr['source_commit']==a['source_commit'] and cr['continuation_activation_blob']==q['ACTIVATION.json']['git_blob'] and core(cr['original_result'])==core(f['RESULT.json']) and cr['stages']==res['stages'][:2]+[newrec] and cr['prior_failed_audit']==oldrec)
    r.ok('No compile or replay rerun and no premature admission',cr['original_prior_native_processes']==3 and cr['new_native_processes']==1 and cr['new_compilations']==cr['new_replays']==cr['old_native']==cr['acceptance_credit']==0 and cr['full_endpoints']==1 and cr['source_sha256']==source['sha256'] and cr['audit_sha256']==audit['sha256'] and cr['object_sha256']==obj['sha256'] and cr['object_bytes']==obj['bytes'])
    record=r.stage(newrec,q['evidence/audit.json'],q['evidence/audit.log'],'audit',source,audit,obj,[a['compiler'],'-DwarningAsError=true','-j1',ca['output']+'/ImportedAudit.lean'],work,q['evidence/dependency-reuse.json'])
    return cr,q['evidence/audit.log'],record,{'activation':core(q['ACTIVATION.json']),'result':core(q['RESULT.json']),'driver':core(r.common['continuation_driver']),'driver_review':core(g['authorities']['continuation_source_review']),'actual_cpu_placement':r.js(q['evidence/placement.json']),'prior_failed_audit':oldrec,'prior_failed_audit_receipt':core(f['evidence/audit.json']),'prior_failed_audit_log':core(f['evidence/audit.log']),'all_continuation_members':{k:core(v) for k,v in q.items()},'new_compilations':0,'new_replays':0,'new_audits':1}

def review_lane(x,raw,key):
    c=CFG[key];g=x['lanes'][key];r=Review({**x,'authorities':g['authorities']},raw);f=g['original_files'];r.group(f,'actual original');a=r.js(f['ACTIVATION.json']);res=r.js(f['RESULT.json']);meta=r.js(f['ENDPOINTS.json']);peer=r.js(g['authorities']['source_review']);p=g['packet_projection'];name='P196.Direct196Nongrowth.'+c['module'];rel=name.replace('.','/');source=core(f['work/'+rel+'.lean']);audit=core(f['ImportedAudit.lean']);obj=core(f['work/'+rel+'.olean']);st=r.body(f['work/'+rel+'.lean']);at=r.body(f['ImportedAudit.lean'])
    for k,v in g['authorities'].items():r.exact(v,'authority/'+k)
    r.ok('Exact existing independent full source authority',g['authorities']['source_review']['git_blob']==c['review'] and peer['status'].startswith('PASS') and peer['check_count']==len(peer['checks'])==c['review_count'] and all(z.get('passed',z.get('pass')) is True for z in peer['checks']) and peer['finding_count']==c['findings'] and peer['module']==name and core(peer['source'])==source and core(peer['audit'])==audit)
    r.ok('Genuine exact reviewed current packet',g['authorities']['source_packet']['git_blob']==c['packet'] and core(peer['packet'])==core(g['authorities']['source_packet']) and p['module']==name and core(p['source'])==source and core(p['audit'])==audit)
    r.group(p['members'],'bounded exact source-packet members')
    r.ok('Literal source audit and metadata are the current packet members',core(p['members'][p['source_path']])==source and core(p['members'][p['audit_path']])==audit and core(p['members']['ENDPOINTS.json'])==core(f['ENDPOINTS.json']))
    r.ok('Actual source owner and activation',a['source_commit']==res['source_commit']==c['owner'] and res['activation_blob']==f['ACTIVATION.json']['git_blob']==c['activation'] and a['module']==res['module']==name and a['status']=='AUTHORIZED_SINGLE_LOCAL_ORIGINAL' and a['output']==g['original_directory'])
    r.ok('Current source audit metadata authenticated by activation',core(a['source'])==source and core(a['audit'])==audit and core(a['endpoints'])==core(f['ENDPOINTS.json']) and core(meta['source'])==source and core(meta['audit'])==audit)
    r.ok('Exactly one new module with no old native stages',a['scope']=={'new_modules':1,'full_endpoints':len(c['arguments']),'max_native':3,'old_modules':c['old'],'old_native':0,'closure':c['old']+1} and res['native_processes']==3 and res['old_native']==0 and res['acceptance_credit']==0 and res['github_run'] is None and res['full_endpoints']==len(c['arguments']))
    r.ok('Actual object fully read and pinned',obj['bytes']==c['object_bytes'] and obj['sha256']==c['object_sha'])
    if key!='actual_paired':r.ok('Activation includes genuine current source review',a['review']==c['review'] and core(a['source_packet'])==core(g['authorities']['source_packet']))
    else:r.ok('Historical narrative activation is separately bound to actual peer verdict',isinstance(a['review'],str) and a['review'].startswith('Exact proof-only R1:') and core(a['source_packet'])==core(g['authorities']['source_packet']))
    names,table=full_types(r,c,st,at,meta,peer);r.ok('Actual full audit endpoint selection',a['endpoint_names']==names)
    r.runtime(r.js(r.common['runtime_control']),a);r.exact(r.common['runtime_control'],'actual runtime control');r.exact(r.common['driver'],'original driver')
    r.ok('Unchanged reviewed original execution helper and driver',core(a['driver'])==core(r.common['driver']) and r.common['driver']['git_blob']=='c67f92f0f24640dec5431268f8af2211831bee20' and a['stage_helper_sha256']==r.common['helper']['sha256'] and a['stage_helper']==r.common['helper']['local_path'] and a['runtime_control']==r.common['runtime_control']['local_path'])
    copyrows,graph=copies(r,g,f,a,c,name)
    fixed={'ACTIVATION.json','RESULT.json','ENDPOINTS.json','ImportedAudit.lean','evidence/dependency-reuse.json',*[f'evidence/{s}.{ext}' for s in ['compile','replay','audit'] for ext in ['json','log']]}
    r.ok('Actual original evidence directory complete and bounded',set(f)==fixed|{'work/'+q for q in g['dependency_origin_files']}|{'work/'+rel+'.lean','work/'+rel+'.olean'})
    work=a['output']+'/work';commands={'compile':[a['compiler'],'-DwarningAsError=true','-j1','-o',work+'/'+rel+'.olean',work+'/'+rel+'.lean'],'replay':[a['checker'],name],'audit':[a['compiler'],'-DwarningAsError=true','-j1',a['output']+'/ImportedAudit.lean']};stages=[]
    r.ok('Original exact stage order and source audit pins',[z['stage'] for z in res['stages']]==['compile','replay','audit'] and res['source_sha256']==source['sha256'] and res['audit_sha256']==audit['sha256'])
    for s in ['compile','replay']+([] if key=='actual_paired' else ['audit']):
        record=r.js(f['evidence/'+s+'.json']);r.ok('Result contains exact actual '+s+' receipt',[v for v in res['stages'] if v['stage']==s]==[record]);stages.append(r.stage(record,f['evidence/'+s+'.json'],f['evidence/'+s+'.log'],s,source,audit,obj,commands[s],work,f['evidence/dependency-reuse.json']))
    previous=failure(r,g,a,peer,name);continuation=None;final=res;auditlog=f['evidence/audit.log']
    if key=='actual_paired':final,auditlog,newrec,continuation=audit_continuation(r,g,a,res,source,audit,obj,names,work);stages.append(newrec)
    else:r.ok('Actual current result passed every original stage',res['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and res['error'] is None)
    axioms=r.parser(r.body(auditlog),names);r.ok('Every complete endpoint exposes only the exact standard logical axioms',axioms==final['axioms'] and set(axioms)==set(names) and all(z==AXIOMS for z in axioms.values()))
    parent=None
    if key=='odd_departures':
        parentlane=x['lanes']['odd_one_ten'];pn='P196/Direct196Nongrowth/OneLowTwoBackOddOneTenCorridor';pf=parentlane['original_files'];pr=json.loads(x['text_blobs'][pf['RESULT.json']['text_blob']])
        r.ok('Current parent source and same original object are copied byte-exact',core(f['work/'+pn+'.lean'])==core(pf['work/'+pn+'.lean']) and core(f['work/'+pn+'.olean'])==core(pf['work/'+pn+'.olean']) and pr['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION')
        parent={'module':pr['module'],'source':core(pf['work/'+pn+'.lean']),'object':core(pf['work/'+pn+'.olean']),'original_result':core(pf['RESULT.json']),'qualification':'The parent original is independently reviewed in this same batch. Root must admit it before admitting this dependent; copying does not itself constitute admission.'}
    findings=[
      'The existing full source/API/mathematical verdict is reused at its exact current packet, source and full audit bytes.',
      'Every public header is extracted through its top-level := by terminator; inner let assignments do not truncate the statement.',
      'All endpoint names, argument lists and complete expanded audit examples match both metadata and the existing independent source review.',
      'The actual whole object was read and binds the successful source compilation, official same-object replay and complete imported audit.',
      'All copied transitive source/object/trace files were whole-read at both their original locations and actual work locations; old native execution remains zero.',
      'The literal import graph distinguishes semantic dependencies and restoration context; no unlisted dependency or invented object is used.',
      'The compiler, checker, original helper and complete runtime provenance match their unchanged authenticated bytes.',
      'Actual native commands retain warningAsError, one thread, 8 GiB memory and 1200-second CPU/wall caps.',
      'autoImplicit=false is a source-local setting; no nonexistent argv flag is asserted.',
      'Every successful full endpoint audit has exactly propext, Classical.choice and Quot.sound, with no sorryAx.',
      'No original source, object, audit, result, receipt or log was edited by this review.',
      'This reviewer executed DATA-only validation and the authenticated pure axiom parser. Final admission remains Root-owned.'
    ]
    if previous:findings.append('The earlier compile failure and its entire raw diagnostic remain separately retained, with no target object, replay or audit credit.')
    if parent:findings.append(parent['qualification'])
    if continuation:findings += ['The original audit timeout remains a failed receipt with its empty original log; it is not rewritten as a success.','The continuation preserves the exact original source, object, complete full13 audit, metadata, runtime and import closure.','Only one new audit process ran; the successful original compile and official replay were reused without rerunning them.','The reviewed continuation driver and explicit actual CPU0 placement are bound independently; resource limits did not increase.','The original activation contains historical repair prose rather than a source-review SHA. The genuine later peer report is separately authenticated against all current source/audit/packet bytes.']
    return r.report('p196-independent-four-original-completion-v1',name,findings,lane=key,source=source,audit=audit,object=obj,source_owner=c['owner'],source_packet=core(g['authorities']['source_packet']),source_review=core(g['authorities']['source_review']),original_activation=core(f['ACTIVATION.json']),original_result=core(f['RESULT.json']),full_endpoint_count=len(names),full_endpoint_table=table,original_stage_table=stages,axioms=axioms,dependency_copy_table=copyrows,dependency_reuse_receipt=core(f['evidence/dependency-reuse.json']),closure=graph,runtime={k:core(v) for k,v in r.common.items() if k!='continuation_driver'},prior_failure=previous,audit_continuation=continuation,parent_admission_order=parent,original_scope={'new_modules':1,'full_endpoints':len(names),'successful_native_stages':3,'copied_old_modules':c['old'],'copied_old_files':c['copies'],'old_native':0,'original_current_native_processes':3,'additional_audit_processes':1 if continuation else 0},source_reproof=False)

def main():
    p=argparse.ArgumentParser();p.add_argument('--inputs',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();encoded=a.inputs.read_bytes();assert pin(encoded)==COMPRESSED_PIN;raw=gzip.decompress(base64.b64decode(encoded));assert pin(raw)==RAW_PIN;x=json.loads(raw);assert x['schema']=='p196-four-original-completion-batch-input-v1'
    sys.addaudithook(guard);reports={k:review_lane(x,raw,k) for k in CFG};a.output.mkdir(parents=True,exist_ok=True)
    for k,v in reports.items():(a.output/(k.upper()+'_REVIEW.json')).write_bytes(dumps(v))
    print(json.dumps({'status':'PASS_DATA_ONLY_FOUR_ORIGINALS','reports':{k:{'check_count':v['check_count'],'finding_count':v['finding_count'],'report':pin(dumps(v))} for k,v in reports.items()},'native':0,'provider_original':0,'refs':0},ensure_ascii=False))
if __name__=='__main__':main()
