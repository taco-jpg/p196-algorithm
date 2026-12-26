#!/usr/bin/env python3
"""Bounded two-original DATA review reusing the immutable evidence core."""
import argparse,json,re,sys
from pathlib import Path
from evidence_core import Review,pin,core,short,dumps,guard
CONFIG={
 'odd78':dict(module='P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight',owner='426ecec485787424d2f81f9426798db2107ea9a8',activation='08b529e10c587e4b8490e678863c5ed4fb31661e',review='e32d56eecc2a45a88ea14ef0cb36b2f2f193021c',review_checks=320,review_findings=22,args=[15,15,29],old=4,oldfiles=9,object_bytes=3375664,object_sha='f2359b22ca500adf651064e229a093746de1be017b9dfd87d262eb747f832bce'),
 'seven4':dict(module='P196.Direct196Nongrowth.OneLowTwoBackSevenFourReturn',owner='73c8fa701ab8190515ff08f72423b80c20057fc9',activation='28e6a67e572ac4ad3da0852e753532ba705bf474',review='cf73f81c5dc9f43e717c8dfaef27ed3a8e617d7f',review_checks=179,review_findings=21,args=[23,32],old=7,oldfiles=15,object_bytes=1086200,object_sha='08990b9f482c12411b8fd9ab4f884f1614aaa5703b9dcc0d5bf398a9e82e2d44')}
def review(raw):
 x=json.loads(raw);cfg=CONFIG[x['lane']];r=Review(x,raw);f=x['original_files'];b=r.body;j=r.js;r.group(f,'original');r.group(x['dependency_origin_files'],'copy-origins')
 for k,v in x['authorities'].items():r.exact(v,k)
 act=j(f['ACTIVATION.json']);res=j(f['RESULT.json']);meta=j(f['ENDPOINTS.json']);reuse=j(f['evidence/dependency-reuse.json']);rv=j(r.authorities['source_review']);packet=j(r.authorities['source_packet']);name=act['module'];rel=name.replace('.','/')
 source=b(f['work/'+rel+'.lean']);audit=b(f['ImportedAudit.lean']);sp=core(f['work/'+rel+'.lean']);ap=core(f['ImportedAudit.lean']);op=core(f['work/'+rel+'.olean'])
 r.ok('Exact completed module',name==cfg['module']==res['module']==rv['module']==packet['module'])
 r.ok('Genuine independent source review exact identity',r.authorities['source_review']['git_blob']==cfg['review'] and rv['check_count']==len(rv['checks'])==cfg['review_checks'] and rv['finding_count']==cfg['review_findings'] and all(q.get('pass',q.get('passed',False)) for q in rv['checks']))
 r.ok('Independent source review correct verdict and bytes',rv.get('status',rv.get('verdict')) in ['PASS_SOURCE_API_MATHEMATICS','PASS_SOURCE_REVIEW'] and rv['source']==sp and rv['audit']==ap)
 r.ok('Whole source packet bound to actual activation',core(r.authorities['source_packet'])==rv['packet']==core(act['source_packet']) and packet['source']==sp and packet['audit']==ap)
 r.ok('Whole current source audit metadata equal reviewed packet',source==packet['files'][packet['source_path']]['content'] and audit==packet['files'][packet['audit_path']]['content'] and b(f['ENDPOINTS.json'])==packet['files']['ENDPOINTS.json']['content'])
 r.ok('Distinct exact original activation and source owner',act['source_commit']==res['source_commit']==cfg['owner'] and res['activation_blob']==f['ACTIVATION.json']['git_blob']==cfg['activation'] and act['status']=='AUTHORIZED_SINGLE_LOCAL_ORIGINAL' and act['output']==x['original_directory'])
 r.ok('Activation current source audit metadata pins',core(act['source'])==sp and core(act['audit'])==ap and core(act['endpoints'])==core(f['ENDPOINTS.json']))
 r.ok('One new module exact current full scope',act['scope']==dict(new_modules=1,full_endpoints=len(cfg['args']),max_native=3,old_modules=cfg['old'],old_native=0,closure=cfg['old']+1) and res['full_endpoints']==len(cfg['args']) and res['native_processes']==3 and res['old_native']==0)
 r.ok('Original completed result preserves admission boundary',res['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and res['error'] is None and res['github_run'] is None and res['acceptance_credit']==0 and act['prior_failure'] is None)
 r.ok('Result exact source and audit hashes',res['source_sha256']==sp['sha256'] and res['audit_sha256']==ap['sha256'])
 r.ok('Whole actual target object identity',op['bytes']==cfg['object_bytes'] and op['sha256']==cfg['object_sha'] and f['work/'+rel+'.olean']['whole_body_actually_read'])
 rows=meta['endpoints'];names=[v['fully_qualified_name'] for v in rows]
 types=rv['full_endpoint_table'] if x['lane']=='odd78' else rv['complete_public_types'];full=[]
 r.ok('Complete intended endpoint inventory',len(rows)==len(types)==len(cfg['args']) and [v['argument_count'] for v in rows]==cfg['args'] and act['endpoint_names']==names)
 for m,v in zip(rows,types):
  start=re.search(r'^theorem '+re.escape(m['name'])+r'\b',source,re.M)
  actual=source[start.end():].split(':= by',1)[0].strip()
  reviewed_type=v['complete_public_header'].split('\n',1)[1] if x['lane']=='odd78' else v['complete_source_type']
  expanded=v['complete_literal_type'] if x['lane']=='odd78' else v['complete_expanded_type'];example=v['complete_literal_audit'] if x['lane']=='odd78' else v['audit_example'];args=v['argument_names'] if x['lane']=='odd78' else v['arguments']
  r.ok('Complete actual public type '+m['name'],v['name']==m['fully_qualified_name'] and actual==reviewed_type==m['source_type'].strip() and m['argument_count']==v['argument_count']==len(args) and args==m['argument_names'])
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
 admission=j(r.authorities['admission218']);r.ok('Genuine prior six admission',r.authorities['admission218']['git_blob']=='a20ddd4c800fc8ee8c401e7be16fe5e4d822511e' and admission['status']=='ACCEPTED_SIX_COMPLETE_MODULES' and admission['after']==218)
 suppliers=[]
 for shortname in (['OneLowTwoBackOddFourFourNine'] if x['lane']=='odd78' else ['OneLowTwoBackThreeAdvance','OneLowTwoBackThreeFourNine']):
  mod='P196.Direct196Nongrowth.'+shortname;matches=[q for q in admission['modules'] if q['module']==mod];r.ok('Unique admitted supplier '+mod,len(matches)==1);a=matches[0]
  r.ok('Genuine admitted original pair '+mod,a['source']==core(f['work/'+mod.replace('.','/')+'.lean']) and a['object']==core(f['work/'+mod.replace('.','/')+'.olean']))
  suppliers.append(dict(module=mod,source=a['source'],object=a['object'],admission=core(r.authorities['admission218'])))
 if x['lane']=='seven4':
  a224=j(r.authorities['admission224']);r.ok('Later Root SevenAdvance admission authentic status',a224['status']=='ACCEPTED_SIX_COMPLETE_MODULES' and a224['before']==218 and a224['after']==224)
  mod='P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance';matches=[v for v in a224['modules'] if v['module']==mod];r.ok('Unique admitted SevenAdvance',len(matches)==1);a=matches[0]
  r.ok('Exact new-to-old SevenAdvance source/object',a['source']==core(f['work/'+mod.replace('.','/')+'.lean']) and a['object']==core(f['work/'+mod.replace('.','/')+'.olean']))
  suppliers.append(dict(module=mod,source=a['source'],object=a['object'],admission=core(r.authorities['admission224'])))
  pa=j(r.authorities['p13_acceptance']);rest=j(r.authorities['p13_restoration']);oldreuse=j(r.authorities['p13_reuse']);p13=pa['accepted']['five_four_mirrored_thirteen_advance2'];mod=p13['module'];pref='work/'+mod.replace('.','/')
  r.ok('Genuine accepted P13 full batch authority',r.authorities['p13_acceptance']['git_blob']=='59517667f8a62c16aa9486ac7023b0c05c0d1ca0' and pa['status']=='PASS_EXACT_ORIGINAL_FULL5_EIGHT_ENDPOINTS' and p13['status']=='ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT' and p13['original_index']==4)
  r.ok('Restoration retains entire original accepted descriptor',all(rest[k]==v for k,v in p13.items()) and rest['acceptance_blob']==r.authorities['p13_acceptance']['git_blob'] and rest['original_custody_commit']=='b58f695bf45521ae0d488f3d48eeaf3f8440b993')
  r.ok('Actual restored P13 source/object equal acceptance',p13['source']==core(f[pref+'.lean']) and p13['object']==core(f[pref+'.olean']) and p13['native_reruns']==p13['proof_reruns']==rest['restoration']['native']==0)
  r.ok('Exact original P13 Foundation receipt',core(r.authorities['p13_reuse'])==p13['original_dependency_reuse'] and r.authorities['p13_reuse']['git_blob']=='797f5917c07025f411e496e0255d33db342f771a' and oldreuse['dependency_compilations']==oldreuse['dependency_replays']==0)
  od=oldreuse['original_dependencies']['P196.Foundations.LychrelDigitSums']
  for ext,key in [('lean','source_sha256'),('olean','object_sha256'),('trace','trace_sha256')]:r.ok('Same original P13 Foundation '+ext,od[key]==f['work/P196/Foundations/LychrelDigitSums.'+ext]['sha256'])
  r.ok('All four original accepted prefix records preserved',oldreuse['accepted_prior_targets']==p13['prior_accepted_original_targets'] and len(oldreuse['accepted_prior_targets'])==4)
  suppliers.append(dict(module=mod,source=p13['source'],object=p13['object'],admission=core(r.authorities['p13_acceptance']),restoration=core(r.authorities['p13_restoration']),original_dependency_reuse=core(r.authorities['p13_reuse']),qualification='Original batch index4 and full prior prefix retained as validation context; no prefix native rerun or additional staged modules.'))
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
  'The relevant current accepted parent/source/object pairs are explicitly bound to genuine Root admission records, without rerunning any accepted module.',
  ('P13 restoration binds original batch index4, full four-module accepted prefix and actual Foundation receipt797f. The current P13 object and Foundation source/object/trace match those accepted records.' if x['lane']=='seven4' else 'The complete admitted OddFourFourNine parent source/object pair matches a20ddd. Newly reviewed U7/U8 equality arms are preserved in the actual full3 audit.'),
  'A reproduced report uses frozen raw texts and collector-recorded whole binary reads; it does not claim a fresh binary read or native execution.',
  'No source correction, provider-original acquisition, binary publication, ref update or admission-count mutation is performed by this reviewer.'
 ]
 return r.report('p196-odd78-seven4-independent-original-v1',name,findings,lane=x['lane'],source=sp,audit=ap,object=op,source_owner=act['source_commit'],source_review=core(r.authorities['source_review']),original_activation=core(f['ACTIVATION.json']),original_result=core(f['RESULT.json']),full_endpoint_table=full,original_stage_table=stages,axioms=axioms,closure=closure,old_original_receipt=core(f['evidence/dependency-reuse.json']),accepted_supplier_bindings=suppliers,original_scope=dict(new_modules=1,full_endpoints=len(full),successful_native_stages=3,old_native=0),all_original_pins={k:core(v) for k,v in f.items()})
if __name__=='__main__':
 sys.addaudithook(guard);ap=argparse.ArgumentParser();ap.add_argument('--inputs',required=True);ap.add_argument('--output',required=True);a=ap.parse_args();raw=Path(a.inputs).read_bytes();r=review(raw);Path(a.output).write_bytes(dumps(r));print(json.dumps(dict(checks=r['check_count'],findings=r['finding_count'],report=pin(dumps(r)))))
