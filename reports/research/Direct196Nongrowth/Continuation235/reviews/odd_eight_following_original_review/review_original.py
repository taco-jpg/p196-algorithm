#!/usr/bin/env python3
"""Bounded two-original DATA review reusing the immutable evidence core."""
import argparse,json,re,sys
from pathlib import Path
from evidence_core import Review,pin,core,short,dumps,guard
CONFIG={'odd8':dict(module='P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn',owner='5fdba2a85132a78f4d749603b2239e1fc4bb087a',activation='351fa2348304fbed4c2f81d1a3e2f00e43ea2654',review='690e836ea4780f038fc74a2933a8032817a3af39',review_checks=208,review_findings=21,args=[15,23,29],old=5,oldfiles=11,object_bytes=1308432,object_sha='71a3a193e7490bf7324bc16f1a4303e6f1cec9879adaf6247307abdd2d0e7c37')}
def review(raw):
 x=json.loads(raw);cfg=CONFIG[x['lane']];r=Review(x,raw);f=x['original_files'];b=r.body;j=r.js;r.group(f,'original');r.group(x['dependency_origin_files'],'copy-origins')
 for k,v in x['authorities'].items():r.exact(v,k)
 act=j(f['ACTIVATION.json']);res=j(f['RESULT.json']);meta=j(f['ENDPOINTS.json']);reuse=j(f['evidence/dependency-reuse.json']);rv=j(r.authorities['source_review']);packet=j(r.authorities['source_packet']);name=act['module'];rel=name.replace('.','/')
 source=b(f['work/'+rel+'.lean']);audit=b(f['ImportedAudit.lean']);sp=core(f['work/'+rel+'.lean']);ap=core(f['ImportedAudit.lean']);op=core(f['work/'+rel+'.olean'])
 r.ok('Exact completed module',name==cfg['module']==res['module']==rv['module']==packet['module'])
 r.ok('Genuine independent source review exact identity',r.authorities['source_review']['git_blob']==cfg['review'] and rv['check_count']==len(rv['checks'])==cfg['review_checks'] and rv['finding_count']==cfg['review_findings'] and all(q.get('pass',q.get('passed',False)) for q in rv['checks']))
 r.ok('Independent source review correct verdict and bytes',rv.get('status',rv.get('verdict')) in ['PASS_SOURCE_API_MATHEMATICS','PASS_SOURCE_REVIEW'] and rv['source']==sp and rv['audit']==ap)
 r.ok('Whole source packet bound to actual activation',core(r.authorities['source_packet'])==rv['packet']==core(act['source_packet']) and packet['source']==sp and packet['audit']==ap)
 r.ok('Whole current source audit metadata equal reviewed packet',source==packet['files']['OneLowTwoBackOddEightNineReturn.lean.txt']['content'] and audit==packet['files']['ImportedAudit.lean.txt']['content'] and b(f['ENDPOINTS.json'])==packet['files']['ENDPOINTS.json']['content'])
 r.ok('Distinct exact original activation and source owner',act['source_commit']==res['source_commit']==cfg['owner'] and res['activation_blob']==f['ACTIVATION.json']['git_blob']==cfg['activation'] and act['status']=='AUTHORIZED_SINGLE_LOCAL_ORIGINAL' and act['output']==x['original_directory'])
 r.ok('Activation current source audit metadata pins',core(act['source'])==sp and core(act['audit'])==ap and core(act['endpoints'])==core(f['ENDPOINTS.json']))
 r.ok('One new module exact current full scope',act['scope']==dict(new_modules=1,full_endpoints=len(cfg['args']),max_native=3,old_modules=cfg['old'],old_native=0,closure=cfg['old']+1) and res['full_endpoints']==len(cfg['args']) and res['native_processes']==3 and res['old_native']==0)
 r.ok('Original completed result preserves admission boundary',res['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and res['error'] is None and res['github_run'] is None and res['acceptance_credit']==0 and act['prior_failure'] is None)
 r.ok('Result exact source and audit hashes',res['source_sha256']==sp['sha256'] and res['audit_sha256']==ap['sha256'])
 r.ok('Whole actual target object identity',op['bytes']==cfg['object_bytes'] and op['sha256']==cfg['object_sha'] and f['work/'+rel+'.olean']['whole_body_actually_read'])
 rows=meta['endpoints'];names=[v['fully_qualified_name'] for v in rows]
 types=rv['full_endpoint_table'];full=[]
 r.ok('Complete intended endpoint inventory',len(rows)==len(types)==len(cfg['args']) and [v['argument_count'] for v in rows]==cfg['args'] and act['endpoint_names']==names)
 for m,v in zip(rows,types):
  start=re.search(r'^theorem '+re.escape(m['name'])+r'\b',source,re.M)
  actual=source[start.end():].split(':= by',1)[0].strip()
  reviewed_type=v['complete_public_header'].split('\n',1)[1]
  example=v['complete_literal_audit'];args=v['argument_names'];expanded=example.rsplit(' := by\n',1)[0].removeprefix('example ').strip()
  r.ok('Complete actual public type '+m['name'],v['endpoint']==m['fully_qualified_name'] and actual==reviewed_type==m['source_type'].strip() and m['argument_count']==v['argument_count']==len(args) and args==m['argument_names'])
  r.ok('Complete literal imported type '+m['name'],expanded==m['expanded_type'].strip() and example==m['complete_audit_example'] and audit.count(example)==1)
  full.append(dict(name=m['fully_qualified_name'],argument_count=m['argument_count'],argument_names=args,complete_public_header='theorem '+m['name']+'\n'+actual,complete_literal_type=expanded,complete_literal_audit=example))
 r.ok('Full audit examples and exact qualified queries',len(re.findall(r'^example(?:\s|:)',audit,re.M))==len(rows) and re.findall(r'^#print axioms (\S+)',audit,re.M)==names)
 r.ok('Source-local implicit and resource discipline','set_option autoImplicit false' in source and 'set_option autoImplicit false' in audit and 'set_option maxHeartbeats 4000000' in source)
 r.runtime(j(r.common['runtime_control']),act);r.exact(r.common['driver'],'original-driver');driver=b(r.common['driver'])
 r.ok('Exact unchanged local native driver',core(r.common['driver'])==core(act['driver']) and r.common['driver']['git_blob']=='c67f92f0f24640dec5431268f8af2211831bee20')
 r.ok('Driver explicit local mode and old-native guard',"'--execute-local'" in driver and "a['scope']['old_native']==0" in driver and 'h.run_stage(stage,command,work,args,env,source,obj,audit,snapshots)' in driver)
 plans={v['path']:v for v in act['dependencies']}
 r.ok('Complete recorded copied file set',len(plans)==len(reuse['files'])==len(x['dependency_origin_files'])==cfg['oldfiles'] and set(plans)==set(reuse['files'])==set(x['dependency_origin_files']) and reuse['old_native']==0)
 for path,rec in reuse['files'].items():
  current=f['work/'+path];origin=x['dependency_origin_files'][path]
  r.ok('Exact whole original copy '+path,core(current)==core(origin) and short(current)==short(rec)==short(plans[path]) and rec['source']==origin['local_path']==plans[path]['original_local_path'] and rec['destination']==current['local_path'],core(current))
 olds=sorted(n[:-5].replace('/','.') for n in reuse['files'] if n.endswith('.lean'));closure=r.imports(f,olds,name)
 r.ok('Minimal exact semantic closure',len(olds)==cfg['old'] and closure['semantic_closure_count']==cfg['old']+1 and closure['restoration_only']==[])
 r.ok('No unintended current object',set(n for n in f if n.endswith('.olean'))=={'work/'+n.replace('.','/')+'.olean' for n in olds+[name]})
 root=j(r.authorities['root226']);parent=j(r.authorities['parent_original_review'])
 r.ok('Genuine Root226 and parent original review',r.authorities['root226']['git_blob']=='e9a9d66836f7d970f5064eed4205e2686820dbf9' and root['status']=='ACCEPTED_TWO_COMPLETE_MODULES' and root['before']==224 and root['after']==226 and r.authorities['parent_original_review']['git_blob']=='551ea6974fac766bd4decbb2b2ecc23ba6ff03f5' and parent['check_count']==172 and parent['finding_count']==15)
 pn='P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight';matches=[v for v in root['modules'] if v['module']==pn];r.ok('Unique admitted OddSevenEight',len(matches)==1);pr=matches[0];accepted={}
 r.ok('Exact admitted OddSevenEight parent source/object',pr['source']==parent['source']==core(f['work/'+pn.replace('.','/')+'.lean']) and pr['object']==parent['object']==core(f['work/'+pn.replace('.','/')+'.olean']) and pr['independent_original_review']==core(r.authorities['parent_original_review']))
 parentpins=parent['all_original_pins']
 for n in olds:
  path='work/'+n.replace('.','/')
  if path+'.lean' in parentpins:
   r.ok('Inherited admitted parent supplier '+n,core(f[path+'.lean'])==parentpins[path+'.lean'] and core(f[path+'.olean'])==parentpins[path+'.olean'])
   accepted[n]={'module':n,'source':core(f[path+'.lean']),'object':core(f[path+'.olean']),'authority':core(r.authorities['parent_original_review']),'root_admission':core(r.authorities['root226'])}
 r.ok('Same admitted Foundation trace',core(f['work/P196/Foundations/LychrelDigitSums.trace'])==parentpins['work/P196/Foundations/LychrelDigitSums.trace'])
 r.ok('Source reviewer binds the same admitted parent',rv['parent']['root_admission']==core(r.authorities['root226']) and rv['parent']['admitted_object']==pr['object'])
 r.ok('Every old semantic source/object has an existing admission',set(accepted)==set(olds))
 suppliers=list(accepted.values())
 work=act['output']+'/work';commands={'compile':[act['compiler'],'-DwarningAsError=true','-j1','-o',work+'/'+rel+'.olean',work+'/'+rel+'.lean'],'replay':[act['checker'],name],'audit':[act['compiler'],'-DwarningAsError=true','-j1',act['output']+'/ImportedAudit.lean']};stages=[]
 r.ok('Exactly three actual stages',len(res['stages'])==3 and [v['stage'] for v in res['stages']]==['compile','replay','audit'])
 for stage in ['compile','replay','audit']:
  sr=j(f['evidence/'+stage+'.json']);r.ok('Standalone result record '+stage,[v for v in res['stages'] if v['stage']==stage]==[sr]);stages.append(r.stage(sr,f['evidence/'+stage+'.json'],f['evidence/'+stage+'.log'],stage,sp,ap,op,commands[stage],work,f['evidence/dependency-reuse.json']))
  r.ok('Actual successful log '+stage,not re.search(r'\berror:|sorryAx|INTERNAL PANIC|maximum number of heartbeats',b(f['evidence/'+stage+'.log'])))
 axioms=r.parser(b(f['evidence/audit.log']),names);r.ok('Every complete endpoint exact standard axiom set',axioms==res['axioms'] and set(axioms)==set(names) and all(v==['propext','Classical.choice','Quot.sound'] for v in axioms.values()))
 for row in full:row['actual_axioms']=axioms[row['name']]
 findings=[
  'This review binds the existing original first attempt, not a new compiler/replay invocation. Original RESULT remains pending distinct Root admission.',
  'Whole source/audit/metadata bytes match the genuine source packet and independent source review. No arithmetic or inherited source proof is redone.',
  'All complete public types, literal expanded audit examples, caller argument names and fully qualified axiom queries match the original execution.',
  'The actual target object was read whole and matches compile output plus both input/output object identities of replay and audit.',
  'Every staged old source/object/trace was read from current work and its exact recorded origin; the original reuse receipt and activation file set agree.',
  'The original copied semantic closure is minimal and complete. No restoration-only supplier is mislabeled as a semantic import; no old native stage occurs.',
  'Actual compiler/checker binaries and runtime receipt/manifest/restoration match the unchanged accepted runtime; original run_stage remains2118 bytes.',
  'The exact local driver retains explicit --execute-local and the old-native-zero guard. Actual commands retain8GiB/1200s/thread1/warningAsError.',
  'autoImplicit false is source-local. It is not invented as an additional actual command-line flag.',
  'All three original stage receipts are standalone-byte bound to the result. All stage logs are complete and contain no failure or untrusted axiom.',
  'Every intended endpoint reports exactly propext,Classical.choice,Quot.sound. Imported full types and actual result axiom maps agree.',
  'All five current semantic parent/source/object pairs are bound to existing Root admissions or the exact admitted parent original closure, without rerunning any accepted module.',
  'The admitted OddSevenEight parent and all four inherited suppliers match the complete Root226 original closure. No unrelated supplier or original object is staged.',
  'A reproduced report uses frozen raw texts and collector-recorded whole binary reads; it does not claim a fresh binary read or native execution.',
  'No source correction, provider-original acquisition, binary publication, ref update or admission-count mutation is performed by this reviewer.',
  'The bounded reviewer derives from the existing267-check original evidence program by explicit forward/inverse recipes. No new source mathematics or native action is repeated.'
 ]
 return r.report('p196-odd-eight-nine-return-independent-original-v1',name,findings,lane=x['lane'],source=sp,audit=ap,object=op,source_owner=act['source_commit'],source_review=core(r.authorities['source_review']),original_activation=core(f['ACTIVATION.json']),original_result=core(f['RESULT.json']),full_endpoint_table=full,original_stage_table=stages,axioms=axioms,closure=closure,old_original_receipt=core(f['evidence/dependency-reuse.json']),accepted_supplier_bindings=suppliers,original_scope=dict(new_modules=1,full_endpoints=len(full),successful_native_stages=3,old_native=0),all_original_pins={k:core(v) for k,v in f.items()})
if __name__=='__main__':
 sys.addaudithook(guard);ap=argparse.ArgumentParser();ap.add_argument('--inputs',required=True);ap.add_argument('--output',required=True);a=ap.parse_args();raw=Path(a.inputs).read_bytes();r=review(raw);Path(a.output).write_bytes(dumps(r));print(json.dumps(dict(checks=r['check_count'],findings=r['finding_count'],report=pin(dumps(r)))))
