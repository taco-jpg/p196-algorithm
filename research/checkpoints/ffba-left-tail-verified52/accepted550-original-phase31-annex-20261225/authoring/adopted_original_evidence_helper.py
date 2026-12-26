#!/usr/bin/env python3
"""Assess existing original evidence only; no compiler, checker or project import."""
from pathlib import Path
import hashlib
import json
import re

B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
W=B/'continuation40'; L=W/'lean'
OUT=Path('/workspace/scratch/ffba608bf883/p196-runtime/root42/original40_independent_acceptance531')
P='P196.UniformCapLeftTailDynamics.'
PINS={
'core516.json':'e26f92131230118a2892686c77cb94c04f2beae79d8183f4b1256de3c3b2ab8b',
'accepted516.json':'0d3ebaaa15761b8eef976eb71b9b3a5386d265120d25b4bad3b41d3fb7083d63',
'pending40_manifest.json':'7e7e0d205a9f77b7de566e8df95989926b1be7c8295bbb2be246dbb624c1d56f',
'pending40_registry.json':'57139d7bb2d114f8c04041fd086b21a3063b1797bb3afe4bcaed65934dae580d',
'staging_receipt.json':'1113ea13256bf1c90fa5a8c9f0c232295491e9bb1f0d16fa9e6f86836a64fc8c',
'plan.json':'edf206dbd1a8c0918f5766bbe646c0c6e9b958c7773ac975c5607c9657f7b7c1',
'new_target_gate/receipt.json':'ebfa8e68f4f0e8cb3205670c23e76bbab1f3db29cb0fa46bd1e6bde880a7ac4b',
'runtime_binding.json':'fde0b6e598ef68297a32e2eda46392abb9f522718e72c0d842739486dc206ddd',
'trusted_build.py':'28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00',
'continuation40_driver.py':'0d8b47749aab8b6b79fe132349fd2cfe070984403658c33780340d05a854e1c9'}
LEAN=str(B/'runtime36/lean4/bin/lean'); CHECKER=str(B/'runtime36/checker/.lake/build/bin/lean4checker')
LEAN_SHA='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
FORBIDDEN={P+'RootEightPhaseTenTwelveOneThirteenTwelveHeads',P+'RootEightOpeningThirteenTwelveFourteenPeel'}
ALLOWED={'propext','Quot.sound','Classical.choice'}
C=[]; E={}

def ck(name,ok):
    C.append({'check':name,'passed':bool(ok)})
    if not ok: raise AssertionError(name)

def pin(p,sha=None,text=False):
    p=Path(p)
    ck('canonical regular private file '+str(p),p.is_absolute() and '..' not in p.parts and B in p.parents and p.is_file() and all(not x.is_symlink() for x in (p,*p.parents)))
    h=hashlib.sha256(); n=0; chunks=[]
    with p.open('rb') as f:
        for chunk in iter(lambda:f.read(1048576),b''):
            h.update(chunk); n+=len(chunk)
            if text:
                ck('text <=16MiB '+str(p),n<=16777216); chunks.append(chunk)
    row={'path':str(p),'bytes':n,'sha256':h.hexdigest()}
    if sha: ck('exact hash '+str(p),row['sha256']==sha)
    if str(p) in E: ck('unchanged during assessment '+str(p),E[str(p)]==row)
    E[str(p)]=row
    return b''.join(chunks).decode() if text else row

def js(p,sha=None): return json.loads(pin(p,sha,True))
def rel(m,ext): return m.replace('.','/')+ext
def pair(r): return {k:r[k] for k in ('module','source_sha256','object_sha256','imports')}
def imports(s):
    out=[]
    for line in s.splitlines():
        if line.startswith('import '):
            v=line[7:].strip(); ck('literal import '+v,bool(re.fullmatch(r'[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*',v))); out.extend(v.split())
    return out

def axioms(s):
    out={}
    for name,values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",s):
        ck('unique axiom output '+name,name not in out); out[name]=[x.strip() for x in values.split(',') if x.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms",s):
        ck('unique axiom-free output '+name,name not in out); out[name]=[]
    return out

def builder(root,m,ss,os,rp,rs,endpoints,passed):
    source=root/rel(m,'.lean'); obj=root/rel(m,'.olean'); text=pin(source,ss,True); rp=Path(rp)
    ck('original attempt path '+m,rp.name=='receipt.json' and rp.parent.parent==root/'verification'/m.replace('.','_'))
    r=js(rp,rs)
    ck('builder identity/tools '+m,r['module']==m and r['source']==str(source) and r['source_sha256']==ss and r['lean_sha256']==LEAN_SHA and r['checker_sha256']==CHECKER_SHA)
    ck('unchanged source/pass flag '+m,r['source_unchanged'] is True and r['passed'] is passed)
    ck('snapshot exact '+m,r['source_snapshot']==str(rp.parent/'source.lean') and pin(rp.parent/'source.lean',ss,True)==text)
    ck('original step order '+m,[s['name'] for s in r['steps']]==(['compile','official_kernel_replay'] if passed else ['compile']))
    logs=[]
    for s in r['steps']:
        cmd=[LEAN,'-j1','-o',str(obj),str(source)] if s['name']=='compile' else [CHECKER,m]
        ck('exact original command '+m+'/'+s['name'],s['command']==cmd)
        ck('original step outcome '+m+'/'+s['name'],(type(s['exit_code']) is int and s['exit_code']==0) if passed else s['exit_code']!=0)
        log=rp.parent/(s['name']+'.log'); ck('original log path '+m+'/'+s['name'],s['log']==str(log)); logs.append(pin(log,s['log_sha256'],True))
    if passed:
        ck('original object identity '+m,r['olean_sha256']==os); pin(obj,os)
        parsed=axioms(logs[0]); ck('in-module audit exact '+m,r['axiom_audit_passed'] is True and parsed==r['axioms'] and set(parsed)==set(endpoints))
        ck('allowed axioms '+m,all(set(v)<=ALLOWED for v in parsed.values()))
        printed=re.findall(r'^#print axioms\s+(\S+)\s*$',text,re.M)
        resolved=[]
        for name in printed:
            matches=[ep for ep in endpoints if ep==name or ep.endswith('.'+name)]
            ck('unique printed endpoint suffix '+m+'/'+name,len(matches)==1)
            resolved.extend(matches)
        ck('source endpoint audits '+m,len(resolved)==len(endpoints) and set(resolved)==set(endpoints))
    return r,text,source,obj

def closure(direct,by):
    seen=set(); todo=[m for m in direct if m.startswith('P196.')]
    while todo:
        m=todo.pop()
        if m in seen: continue
        ck('accepted transitive import '+m,m in by); seen.add(m); todo.extend(i for i in by[m]['imports'] if i.startswith('P196.'))
    return sorted(seen)

def save(name,o):
    p=OUT/name; raw=(json.dumps(o,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode(); p.write_bytes(raw)
    return {'path':str(p),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}

SPECS=[
('third_four_draft','RootEightPhaseNineteenThirdFour','4925db680f6f8a91493b8c4f35b9396c83cd43bb7f4817f5fbc72b4fd04d77ed','e65740d15d54a144d681e6951c4720c43b4fd68b4683fa8e3f84cd3bff7b7abb','18ab2e9167b8740832452d558751ada5474b4e4ee669a4dad481b254480cc049','1b98a9eff74cefa1a20036312847c061eb955065dd51fc510730a5d4be0ed09d','93f9cc4ca5be9cac7728fe30ffb6a24d01bd0a1b0d7ccd157bd732ddd5433ece',2),
('second_support_draft','RootEightPhaseTwentyThreeNineNineSecond','6b1ce29525bcc6ba60b68e56e9b1f043c5ba81e831cd4f7219f51392a0a6f324','66d20ef60c4a97dc2c0e9ae1c90e16bf1b4dcb94c12616287f7ea106a1686995','b7b2550cc91e8716efbecc45417ac182615610e01ca8ed16064caae364d2cecd','b1453c5467851e6e817fdb6daaa5f48837edd5ebf80471b232f2295f7076c718','5b6fa47d8d772b1a1a955d62864d49c967aa4446a59725436116903d7c1af7a8',2),
('late_second_ports_draft','RootEightPhaseTwentySevenNineNineSecond','228ee10c74284b731de107b20bca6caf4f1dd45299f7b48699e84d6cd4c5e052','c410f38e5d0d9b58b4fe5fb26366d2d302f31e751d9ede85e9ad268db9d4a736','1af790316d218fdfa196461c0fcef50f080ab72162a9417fe26c834c1ae23501','341e57d90975201d697110ce55cd98967738b2904380f898006896c5030d3686','87e72028a329018213901188c138285bfb21aa5d42b7f6941417d61911e2eba4',5)]

def main():
    ck('fresh isolated output',not OUT.exists() and B not in OUT.parents and OUT not in B.parents); OUT.mkdir(parents=True,exist_ok=False)
    d={n:js(W/n,h) for n,h in PINS.items() if n.endswith('.json')}
    for n,h in PINS.items():
        if not n.endswith('.json'): pin(W/n,h)
    pin(LEAN,LEAN_SHA); pin(CHECKER,CHECKER_SHA)
    core=d['core516.json']; old=d['accepted516.json']; plan=d['plan.json']; gate=d['new_target_gate/receipt.json']; man=d['pending40_manifest.json']; reg=d['pending40_registry.json']['Continuation40']
    ck('exact516 ordered inheritance',core['accepted_count']==516 and len(core['pairs'])==len(old)==516 and [pair(r) for r in old]==core['pairs'] and plan['accepted']==old)
    by={r['module']:r for r in core['pairs']}; ck('unique516',len(by)==516)
    for r in old: ck('inherited canonical relatives '+r['module'],r['source_relative']==rel(r['module'],'.lean') and r['object_relative']==rel(r['module'],'.olean'))
    ts=man['targets']; names=[r['module'] for r in ts]; eps=[e for r in ts for e in r['endpoints']]
    ck('frozen40/92 exact rows',man['new_module_count']==plan['new_modules']==len(ts)==40 and man['endpoint_audit_count']==plan['new_endpoints']==len(eps)==92 and plan['new_targets']==ts)
    ck('exact registry order/ownership',reg['modules']==names and reg['endpoints']==eps and reg['endpoint_modules']=={e:r['module'] for r in ts for e in r['endpoints']})
    ck('unique disjoint targets',len(set(names))==40 and len(set(eps))==92 and not(set(names)&set(by)))
    ck('original resource limits',plan['limits']=={'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200})
    ck('original tool binding',plan['tools']==d['runtime_binding.json'] and plan['tools']['lean']==LEAN and plan['tools']['checker']==CHECKER)
    ck('original failure preserved',gate['status']=='FAILED_INDIVIDUAL_RESULTS_PRESERVED' and gate['p196_decided'] is False)
    ck('original plan/intake binding',gate['plan_sha256']==PINS['plan.json'] and gate['intake_receipt_sha256']==PINS['staging_receipt.json'] and gate['prior_gate_receipt_sha256']==plan['prior_gate_receipt_sha256'])
    ck('unchanged516 and zero accepted replay',gate['accepted_object_pairs_unchanged']==516 and gate['accepted_dependency_compilations_in_this_gate']==gate['accepted_dependency_replays']==0)
    ck('original target order/counts',gate['requested_new_modules']==names and [r['module'] for r in gate['targets']]==names and gate['requested_endpoint_audits']==92 and gate['new_objects_checked']==12 and gate['endpoint_audits_checked']==30)
    additions=[]; rich=[]; failures=[]; blocked=[]; remaining=[]; imported_count=0
    for t,row in zip(ts,gate['targets'],strict=True):
        m=t['module']; status=row['status']; source=L/rel(m,'.lean')
        ck('target identity '+m,row['source_sha256']==t['source_sha256'] and row['endpoints']==t['endpoints'] and t['target_source_path']==rel(m,'.lean'))
        s=pin(source,t['source_sha256'],True); ck('frozen source bytes/imports '+m,len(s.encode())==t['source_utf8_bytes'] and imports(s)==t['imports'])
        missing=[i for i in t['imports'] if i.startswith('P196.') and i not in by]
        if status=='BLOCKED_MISSING_ACCEPTED_IMPORTS':
            ck('original blocked frontier '+m,bool(missing) and row['missing_imports']==missing and 'builder_receipt' not in row and 'object_sha256' not in row); blocked.append(row); remaining.append(t); continue
        ck('attempt imports accepted '+m,not missing)
        if status=='FAILED_NOT_ACCEPTED':
            builder(L,m,t['source_sha256'],None,row['builder_receipt'],row['builder_receipt_sha256'],t['endpoints'],False)
            ck('failure excluded '+m,m not in by and 'object_sha256' not in row); failures.append(row); remaining.append(t); continue
        ck('original PASS only '+m,status=='PASSED')
        r,s,source,obj=builder(L,m,t['source_sha256'],row['object_sha256'],row['builder_receipt'],row['builder_receipt_sha256'],t['endpoints'],True)
        a=row['imported_endpoint_audit']; stem=m.replace('.','_')+'_audit'; ap=W/'new_target_gate'/(stem+'.lean'); lp=W/'new_target_gate'/(stem+'.log')
        ck('actual imported audit command '+m,a['command']==[LEAN,'-j1',str(ap)] and type(a['exit_code']) is int and a['exit_code']==0 and a['error_class'] is None and a['log']==str(lp))
        ck('actual imported audit source '+m,pin(ap,None,True)=='import '+m+'\n'+''.join('#print axioms '+e+'\n' for e in t['endpoints']))
        parsed=axioms(pin(lp,a['log_sha256'],True)); ck('same original imported axioms '+m,parsed==row['imported_endpoint_axioms']==r['axioms'])
        new={'module':m,'source_sha256':t['source_sha256'],'object_sha256':row['object_sha256'],'imports':t['imports']}
        additions.append(new); by[m]=new; imported_count+=len(t['endpoints'])
        rich.append({**new,'root':str(L),'source':str(source),'object':str(obj),'receipt':row['builder_receipt'],'receipt_sha256':row['builder_receipt_sha256'],'endpoints':t['endpoints'],'axioms':parsed,'audit_kind':'ORIGINAL_SEPARATE_IMPORTED_ENDPOINT_AUDIT','imported_audit':a,'original_gate_sha256':PINS['new_target_gate/receipt.json']})
    ck('exact original12/30/2/26 partition',len(additions)==12 and imported_count==30 and len(failures)==2 and len(blocked)==26 and [r['module'] for r in failures]==gate['failed_modules'] and [r['module'] for r in blocked]==gate['blocked_modules'])
    ck('failed module identities',{r['module'] for r in failures}==FORBIDDEN)
    separate_by={r['module']:r for r in core['pairs']}; supplemental={}; in_module_count=0
    for folder,short,result_sha,receipt_sha,context_sha,ss,os,count in SPECS:
        root=B/folder; m=P+short; result=js(root/'original_result.json',result_sha); context=js(root/'accepted_context.json',context_sha)
        ck('standalone identity '+m,result['module']==m and result['source_sha256']==ss and result['object_sha256']==os and result['receipt_sha256']==receipt_sha)
        ck('standalone original status '+m,result['status'].startswith('PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_') and result['separate_imported_audit_claimed'] is False and result['p196_decided'] is False)
        ck('standalone original516 context '+m,result['accepted_context']==context and context['core_sha256']==PINS['core516.json'] and context['core_count']==516 and context['accepted_compilations']==context['accepted_replays']==0 and context['original40_unchanged'] is True)
        if supplemental:
            ck('standalone supplemental module order '+m,context['supplemental_verified_modules']==list(supplemental) and context['context_count']==516+len(supplemental))
            ck('standalone supplemental receipt pins '+m,context['supplemental_original_receipt_sha256']==next(iter(supplemental.values())) if len(supplemental)==1 else context['supplemental_original_receipts']==supplemental)
        ck('standalone endpoint count '+m,len(result['axioms'])==count)
        r,s,source,obj=builder(root,m,ss,os,result['receipt'],receipt_sha,list(result['axioms']),True); direct=imports(s)
        ck('standalone exact closure '+m,closure(direct,separate_by)==context['validated_import_closure'])
        ck('standalone original axioms/new identity '+m,r['axioms']==result['axioms'] and m not in by)
        new={'module':m,'source_sha256':ss,'object_sha256':os,'imports':direct}; additions.append(new); by[m]=new; separate_by[m]=new; supplemental[m]=receipt_sha; in_module_count+=count
        rich.append({**new,'root':str(root),'source':str(source),'object':str(obj),'receipt':result['receipt'],'receipt_sha256':receipt_sha,'original_result':str(root/'original_result.json'),'original_result_sha256':result_sha,'accepted_context_sha256':context_sha,'endpoints':list(result['axioms']),'axioms':result['axioms'],'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT','separate_imported_audit_claimed':False})
    all_pairs=core['pairs']+additions
    ck('exact531 ordered extension',len(all_pairs)==len(by)==531 and len(additions)==15 and all_pairs[:516]==core['pairs'] and in_module_count==9)
    ck('active723 and failed856b excluded',not(FORBIDDEN & set(by)))
    ck('all531 P196 import closure',all(i in by for r in all_pairs for i in r['imports'] if i.startswith('P196.')))
    ck('remaining original28/62 exact filter',remaining==[t for t in ts if t['module'] not in by] and len(remaining)==28 and sum(len(t['endpoints']) for t in remaining)==62)
    accepted=list(old); origins=[]
    for r in old: origins.append({'module':r['module'],'root':str(L),'source':str(L/r['source_relative']),'object':str(L/r['object_relative']),'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'kind':'ADOPTED_EXACT516'})
    for r in rich:
        authority={k:r[k] for k in ('receipt','receipt_sha256','audit_kind','endpoints','axioms')}; authority.update(original_gate_sha256=r.get('original_gate_sha256'),separate_imported_audit_claimed=r.get('separate_imported_audit_claimed',True),original_result_sha256=r.get('original_result_sha256'))
        accepted.append(pair(r)|{'source_relative':rel(r['module'],'.lean'),'object_relative':rel(r['module'],'.olean'),'acceptance_authority':authority})
        origins.append({k:r[k] for k in ('module','root','source','object','source_sha256','object_sha256','receipt','receipt_sha256','audit_kind')})
    outputs={}
    outputs['core531.json']=save('core531.json',{'schema':'p196-accepted531-core/v1','accepted_count':531,'previous_accepted_count':516,'previous_core_sha256':PINS['core516.json'],'original40_gate_sha256':PINS['new_target_gate/receipt.json'],'original40_whole_gate_passed':False,'original40_new_passes':12,'standalone_original_additions':3,'pairs':all_pairs})
    for name,value in [('accepted531.json',accepted),('accepted531_origins.json',origins),('accepted_new15.json',rich),('original40_outcomes.json',gate)]: outputs[name]=save(name,value)
    outputs['remaining_original40_manifest.json']=save('remaining_original40_manifest.json',{'schema':'p196-original40-still-unaccepted-source/v1','status':'NOT_A_NEW_SELECTION_OR_EXECUTION','accepted_count':531,'new_module_count':28,'endpoint_audit_count':62,'original_manifest_sha256':PINS['pending40_manifest.json'],'original_gate_sha256':PINS['new_target_gate/receipt.json'],'excluded_successful_additions':[r['module'] for r in additions],'targets':remaining})
    outputs['remaining_original40_registry.json']=save('remaining_original40_registry.json',{'Original40StillUnaccepted':{'modules':[r['module'] for r in remaining],'endpoints':[e for r in remaining for e in r['endpoints']],'endpoint_modules':{e:r['module'] for r in remaining for e in r['endpoints']}}})
    outputs['checks.json']=save('checks.json',C); outputs['evidence_index.json']=save('evidence_index.json',sorted(E.values(),key=lambda r:r['path']))
    review={'schema':'p196-original40-plus-standalone-independent-acceptance/v1','status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':531,'unchanged_previous_count':516,'original40_passes':12,'original40_imported_endpoint_audits':30,'standalone_passes':3,'standalone_in_module_endpoint_audits':9,'standalone_separate_imported_audits_claimed':False,'original40_failed':2,'original40_blocked':26,'whole_original40_gate_passed':False,'active723_included':False,'failed856b_included':False,'new_native_proof_calls':0,'accepted_source_compilations':0,'accepted_object_replays':0,'old_acceptance_rerun':False,'archive_or_network_reads':0,'original_source_or_object_mutations':0,'inherited516_scope':'Pinned prior ordered tuples and original gate unchanged-pair counter adopted; prior proof acceptance not rerun. New15 source/object/log bytes checked directly.','checks_passed':len(C),'evidence_file_count':len(E),'original40_gate_sha256':PINS['new_target_gate/receipt.json'],'validator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'outputs':outputs}
    rp=save('review.json',review)
    print(json.dumps({'status':review['status'],'accepted_count':531,'checks_passed':len(C),'review':rp,'core531':outputs['core531.json'],'remaining_sources':28,'remaining_endpoints':62},sort_keys=True))

if __name__=='__main__':
    try: main()
    except Exception as ex:
        if OUT.is_dir(): save('assessment_failure.json',{'status':'FAILED_NO_ACCEPTANCE','exception':type(ex).__name__,'message':str(ex),'checks':C,'evidence':list(E.values()),'native_proof_calls':0})
        raise
