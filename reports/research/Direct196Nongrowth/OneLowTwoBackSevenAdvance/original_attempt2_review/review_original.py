#!/usr/bin/env python3
"""Bounded original completion review using the unchanged evidence core."""
import argparse,ast,hashlib,json,re,sys
from pathlib import Path
from evidence_core import Review,pin,core,short,dumps,guard

def review(raw):
 x=json.loads(raw);r=Review(x,raw);f=x['original_files'];b=r.body;j=r.js;r.group(f,'current');r.group(x['dependency_origin_files'],'copy-origins');r.group(x['prior_failure'],'prior-failure')
 for k,v in x['authorities'].items():r.exact(v,k)
 act=j(f['ACTIVATION.json']);res=j(f['RESULT.json']);meta=j(f['ENDPOINTS.json']);reuse=j(f['evidence/dependency-reuse.json']);rv=j(r.authorities['source_review']);packet=j(r.authorities['source_packet']);name=act['module'];rel=name.replace('.','/')
 source=b(f['work/'+rel+'.lean']);audit=b(f['ImportedAudit.lean']);sp=core(f['work/'+rel+'.lean']);ap=core(f['ImportedAudit.lean']);op=core(f['work/'+rel+'.olean'])
 r.ok('Exact later independent R1 source delta authority',r.authorities['source_review']['git_blob']=='c3bfeda24555082f9081602576c7c7e672227325' and rv['verdict']=='PASS_SOURCE_REPAIR_DATA_ONLY' and rv['check_count']==len(rv['checks'])==251 and rv['finding_count']==18 and all(q['pass'] for q in rv['checks']) and rv['source']==sp and rv['audit']==ap and rv['module']==name)
 r.ok('Exact source packet authority retained',core(r.authorities['source_packet'])==rv['packet']==core(act['source_packet']) and packet['source']==sp and packet['audit']==ap)
 r.ok('Whole actual source audit metadata match packet',source==packet['files'][packet['source_path']]['content'] and audit==packet['files'][packet['audit_path']]['content'] and b(f['ENDPOINTS.json'])==packet['files']['ENDPOINTS.json']['content'])
 r.ok('Distinct original attempt2 sourceowner and activation',act['source_commit']==res['source_commit']=='73c8fa701ab8190515ff08f72423b80c20057fc9' and res['activation_blob']==f['ACTIVATION.json']['git_blob']=='da01edbb4ffe20795b4a7274940c4b8e79729b59' and act['status']=='AUTHORIZED_SINGLE_LOCAL_ORIGINAL' and act['output']==x['original_directory'])
 r.ok('Original activation source audit endpoint pins exact',core(act['source'])==sp and core(act['audit'])==ap and core(act['endpoints'])==core(f['ENDPOINTS.json']))
 r.ok('Exact original full4 scope and old5 copied context',act['scope']=={'new_modules':1,'full_endpoints':4,'max_native':3,'old_modules':5,'old_native':0,'closure':6} and len(f)==24 and res['native_processes']==3 and res['old_native']==0 and res['full_endpoints']==4 and res['acceptance_credit']==0)
 r.ok('Original terminal result all stages successful',res['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and res['error'] is None and res['github_run'] is None and res['source_sha256']==sp['sha256'] and res['audit_sha256']==ap['sha256'])
 r.ok('Actual target object complete read identity',op['bytes']==2915032 and op['sha256']=='0ddc6dc0c061f746d181fc15fd1d597cc5f53441d2371f204d63a49e510754b1' and f['work/'+rel+'.olean']['whole_body_actually_read'])
 rows=meta['endpoints'];types=rv['complete_public_types'];names=[v['fully_qualified_name'] for v in rows]
 r.ok('All four full endpoint inventories retained',len(rows)==len(types)==4 and [q['argument_count'] for q in rows]==[15,14,26,32] and act['endpoint_names']==names)
 for m,v in zip(rows,types):
  r.ok('Complete actual public type '+m['name'],v['name']==m['fully_qualified_name'] and v['argument_count']==m['argument_count']==len(m['argument_names']) and v['argument_names']==m['argument_names'] and v['complete_expanded_type']==m['expanded_type'] and v['complete_literal_audit_example']==m['complete_audit_example'] and v['complete_literal_audit_example'] in audit and v['complete_public_header'] in source)
 r.ok('Four full literal examples and fully qualified axiom queries',len(re.findall(r'^example(?:\s|:)',audit,re.M))==4 and re.findall(r'^#print axioms (\S+)',audit,re.M)==names)
 r.ok('Source-local options and audit implicit discipline','set_option autoImplicit false' in source and 'set_option autoImplicit false' in audit and 'set_option maxHeartbeats 4000000' in source)
 r.runtime(j(r.common['runtime_control']),act);r.exact(r.common['driver'],'bound original driver');driver=b(r.common['driver'])
 r.ok('Unchanged exact original local driver',core(r.common['driver'])==core(act['driver']) and r.common['driver']['git_blob']=='c67f92f0f24640dec5431268f8af2211831bee20')
 r.ok('Original explicit local mode and no old native loop',"'--execute-local'" in driver and 'h.run_stage(stage,command,work,args,env,source,obj,audit,snapshots)' in driver and "a['scope']['old_native']==0" in driver)
 plans={q['path']:q for q in act['dependencies']}
 r.ok('Exact eleven original dependency files with old-native0',len(plans)==len(reuse['files'])==len(x['dependency_origin_files'])==11 and set(plans)==set(reuse['files'])==set(x['dependency_origin_files']) and reuse['old_native']==0)
 for path,row in reuse['files'].items():
  current=f['work/'+path];origin=x['dependency_origin_files'][path]
  r.ok('Whole exact copy source/object/trace '+path,core(current)==core(origin) and short(current)==short(row)==short(plans[path]) and row['source']==origin['local_path']==plans[path]['original_local_path'] and row['destination']==current['local_path'],core(current))
 olds=sorted(q[:-5].replace('/','.') for q in reuse['files'] if q.endswith('.lean'));closure=r.imports(f,olds,name)
 r.ok('Complete semantic old5 closure with no restoration extras',len(olds)==5 and closure['semantic_closure_count']==6 and closure['restoration_only']==[])
 r.ok('Exact original six object set',set(q for q in f if q.endswith('.olean'))=={'work/'+n.replace('.','/')+'.olean' for n in olds+[name]})
 admission=j(r.authorities['root_six_admission']);pub=j(r.authorities['root_six_publication'])
 r.ok('Genuine later Root six admission resolves historical pending labels',admission['schema']=='p196-root-six-completed-original-admission-v1' and admission['status']=='ACCEPTED_SIX_COMPLETE_MODULES' and admission['before']==212 and admission['after']==218)
 relevant=[]
 for shortname in ['OneLowTwoBackThreeAdvance','OneLowTwoBackThreeFourNine']:
  mod='P196.Direct196Nongrowth.'+shortname;matched=[q for q in admission['modules'] if q['module']==mod];r.ok('Distinct actual admitted supplier '+mod,len(matched)==1)
  supplier=matched[0];r.ok('Accepted supplier exact source and original object '+mod,supplier['source']==core(f['work/'+mod.replace('.','/')+'.lean']) and supplier['object']==core(f['work/'+mod.replace('.','/')+'.olean']))
  relevant.append({'module':mod,'source':supplier['source'],'object':supplier['object'],'source_owner':supplier['source_owner']})
 work=act['output']+'/work';commands={'compile':[act['compiler'],'-DwarningAsError=true','-j1','-o',work+'/'+rel+'.olean',work+'/'+rel+'.lean'],'replay':[act['checker'],name],'audit':[act['compiler'],'-DwarningAsError=true','-j1',act['output']+'/ImportedAudit.lean']};stages=[]
 r.ok('Exactly three distinct actual stage records',len(res['stages'])==3 and [q['stage'] for q in res['stages']]==['compile','replay','audit'])
 for stage in ['compile','replay','audit']:
  sr=j(f['evidence/'+stage+'.json']);r.ok('Original result exact standalone '+stage,[q for q in res['stages'] if q['stage']==stage]==[sr]);stages.append(r.stage(sr,f['evidence/'+stage+'.json'],f['evidence/'+stage+'.log'],stage,sp,ap,op,commands[stage],work,f['evidence/dependency-reuse.json']))
  r.ok('Actual stage log has no failure or untrusted axiom '+stage,not re.search(r'\berror:|sorryAx|INTERNAL PANIC|maximum number of heartbeats',b(f['evidence/'+stage+'.log'])))
 axioms=r.parser(b(f['evidence/audit.log']),names)
 r.ok('Four exact actual endpoint axiom sets',axioms==res['axioms'] and set(axioms)==set(names) and axioms[names[1]]==['propext','Quot.sound'] and all(axioms[n]==['propext','Classical.choice','Quot.sound'] for n in [names[0],names[2],names[3]]))
 for v in types:v['actual_axioms']=axioms[v['name']]
 prior=x['prior_failure'];pr=j(prior['RESULT.json']);pc=j(prior['evidence/compile.json']);pl=b(prior['evidence/compile.log'])
 r.ok('Original failed attempt remains exact and excluded',core(prior['RESULT.json'])==core(act['prior_failure']) and pr==rv['original_failure']['result'] and pc==rv['original_failure']['compile_receipt'] and pl==rv['original_failure']['complete_raw_log'] and pr['native_processes']==1 and pr['old_native']==0 and pr['status']=='FAILED' and pc['exit_code']==1)
 r.ok('Current audit remains same failed original full4 audit',core(prior['ImportedAudit.lean'])==ap)
 r.ok('Current source is separately repaired, not relabeled old original',core(prior['work/'+rel+'.lean'])==rv['original_source'] and sp!=rv['original_source'])
 findings=[
  'This binds the distinct actual repaired attempt2 original; its source-only 251+18 verdict and original 292+22 authority are reused without arithmetic reproof.',
  'All24 original files were read whole. The target object and all11 old source/object/trace copies were read from current work and their recorded original origins.',
  'The exact target object binds compile output, replay input/output and audit input/output. No second compile or replay is introduced by this review.',
  'Four complete public types and expanded audit examples remain 15/14/26/32 arguments. The full4 audit is identical to the failed original audit bytes.',
  'The actual new stages are compile 33.47309600400058 seconds, replay 17.361417316999905 seconds and audit 7.782281961999615 seconds, all exit0 under unchanged limits.',
  'The small point theorem uses only propext and Quot.sound; the other three actual endpoint axiom sets also contain Classical.choice. No sorryAx is present.',
  'Source-local autoImplicit false is retained; actual native argv records warningAsError and -j1, not an invented autoImplicit flag.',
  'The compiler/checker, runtime provenance, original run_stage and explicit local driver match the previously established exact authorities.',
  'The original copied closure is five semantic suppliers plus this new module, with no restoration-only extra modules and zero old native stages.',
  'Activation prose still says ThreeAdvance/ThreeFourNine admissions pending. The separate genuine Root six admission is now bound to their exact copied source/object pairs; the historical activation was not edited.',
  'The earlier original failed compile is preserved at 607.1461741979992 seconds with its complete heartbeat diagnostics, no object, no successful replay/audit and no acceptance.',
  'The successful repaired timing is an observation of this actual original only; no general performance guarantee or new resource allowance is inferred.',
  'The original RESULT retains acceptance_credit0. A separate Root admission remains required; this reviewer does not mutate counts or refs.',
  'Only data parsing and the original pure axiom parser execute here. No Lean, checker replay, provider original acquisition, native process or binary publication occurred.'
 ]
 return r.report('p196-seven-advance-r1-independent-original-v1',name,findings,source=sp,audit=ap,object=op,source_owner=act['source_commit'],source_review=core(r.authorities['source_review']),original_activation=core(f['ACTIVATION.json']),original_result=core(f['RESULT.json']),full_endpoint_table=types,original_stage_table=stages,axioms=axioms,closure=closure,old_original_receipt=core(f['evidence/dependency-reuse.json']),later_supplier_admission={'pin':core(r.authorities['root_six_admission']),'publication':core(r.authorities['root_six_publication']),'suppliers':relevant,'historical_activation_text':act['dependency_status']},original_scope={'new_modules':1,'full_endpoints':4,'successful_native_stages':3,'old_native':0,'prior_failed_native':1},prior_failure={'result':pr,'compile':pc,'whole_log':pl,'source':rv['original_source']},all_original_pins={k:core(v) for k,v in f.items()})

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--inputs',required=True);ap.add_argument('--output',required=True);a=ap.parse_args();raw=Path(a.inputs).read_bytes();out=review(raw);Path(a.output).write_bytes(dumps(out));print(json.dumps({'checks':out['check_count'],'findings':out['finding_count'],'report':pin(dumps(out))}))
if __name__=='__main__':sys.addaudithook(guard);main()
