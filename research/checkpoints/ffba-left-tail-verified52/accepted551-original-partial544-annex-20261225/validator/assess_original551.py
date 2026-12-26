#!/usr/bin/env python3
"""Adopt exact550; assess only the qualified 4f1 result in interrupted original544."""
from pathlib import Path
import hashlib,importlib.util,json
B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
P=Path('/workspace/scratch/ffba608bf883/p196-runtime')
HELPER=P/'root42/original40_acceptance531_candidate/assess_original531.py'
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(HELPER.read_bytes())=='f719f5dd9b4c321d64e447c5a31771355e919d108000745e76396b61e4f250f8'
spec=importlib.util.spec_from_file_location('original_evidence_helpers',HELPER)
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
PRIOR=B/'accepted550_original_annex';OUT=B/'accepted551_original_annex'
W=B/'continuation544';L=W/'lean'
CORE='50e52a31f773fc56e5aba349261ff2de6a41e55c0081ae766270888e4d306f2f'
REVIEW='036891094d9063e37ebb689951807ef28ef537ab2b4743165b637b80fd078d32'
PLAN='16a730909c71561b080f344ec1a634bb73e053c4d50026c1bffc1cc29a16e73c'
GATE='0df87deab6c9e0f95e039dfa4ab1549e6d6d6e090c60c2e742b3b9270fc696e9'
STAGING='d891ca12293d911dd5059916dd2d6941e4b74ab45b5cd486c0b991fdf7f32221'
MANIFEST='4e8734249cf56ada33cbdc1c894e7faa4912f012c4ad89d3eba96298048ec698'
REGISTRY='3a36658859acc94a3a6b43309c21763660604a1a3b458384ea356a73b654ca8d'
EXEC_CORE='9a00173174cede5c5ed0d3feeb7739f0634781affec92e0c23a370073c8342a3'
M=h.P+'RootEightPhaseSixThirteenTwelveSixteenPeel'
SS='4f1f950b8b8ca9794d92ea7493bb478786834a5a9653d510fdf19123df363ddf'
OS='3e36911bed0d47058ce442b696ed1c14789bee001b8065fc5089fefd19076ca1'
RS='92fd0e5e089e743424c151c51ca2c6c0cea8fddc03b0798b72de551792a436b0'
def prior(name,sha):
 p=PRIOR/name
 h.ck('canonical adopted550 '+name,p.is_file() and not p.is_symlink() and '..' not in p.parts)
 b=p.read_bytes();h.ck('exact adopted550 '+name,H(b)==sha);return json.loads(b)
def main():
 h.ck('fresh551 output',not OUT.exists());OUT.mkdir();h.OUT=OUT
 core=prior('core550.json',CORE);review=prior('review.json',REVIEW)
 rich=prior('accepted550.json',review['outputs']['accepted550.json']['sha256'])
 origins=prior('accepted550_origins.json',review['outputs']['accepted550_origins.json']['sha256'])
 h.ck('adopted550 PASS and ordered identity',review['status']=='PASS_ORIGINAL_EVIDENCE_ONLY' and core['accepted_count']==len(core['pairs'])==len(rich)==len(origins)==550 and [h.pair(r) for r in rich]==core['pairs'])
 prior_by={r['module']:r for r in core['pairs']}
 h.ck('550 unique prior pairs',len(prior_by)==550)
 plan=h.js(W/'plan.json',PLAN);gate=h.js(W/'new_target_gate/receipt.json',GATE)
 staging=h.js(W/'staging_receipt.json',STAGING)
 manifest=h.js(W/'evidence/source_cohort/source_manifest.json',MANIFEST)
 registry=h.js(W/'evidence/source_cohort/theorem_registry.json',REGISTRY)['NextAfter538Candidate']
 execution=h.js(W/'core544.json',EXEC_CORE)
 h.ck('actual544 is exact prior550 prefix',execution['accepted_count']==len(execution['pairs'])==544 and execution['pairs']==core['pairs'][:544])
 h.ck('actual plan544 ordered identity',plan['accepted_count']==544 and [h.pair(x) for x in plan['accepted']]==execution['pairs'])
 h.ck('adopted exact staging authority',staging['status']=='PASS_DATA_ONLY_STAGING' and staging['accepted_count']==544 and staging['core544_sha256']==EXEC_CORE and staging['source_manifest_sha256']==MANIFEST and staging['source_registry_sha256']==REGISTRY)
 h.ck('original plan and partial-receipt bindings',plan['intake_receipt_sha256']==gate['intake_receipt_sha256']==STAGING and gate['plan_sha256']==PLAN and gate['prior_gate_receipt_sha256']==plan['prior_gate_receipt_sha256'])
 h.ck('exact original tool paths and pins',plan['tools']['lean']==h.LEAN and plan['tools']['checker']==h.CHECKER and plan['tools']['lean_sha256']==h.LEAN_SHA and plan['tools']['checker_sha256']==h.CHECKER_SHA)
 h.ck('original protected gate and builder',plan['trusted_build_sha256']=='28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00' and plan['baseline_gate_targets_source_sha256']=='a4b0550bfd41f64f97c300d95bde4ba87dd408915fb482bd75df43ab05b70059')
 h.ck('unchanged original process limits',plan['limits']=={'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200})
 h.ck('original whole gate remains INCOMPLETE',gate['status']=='INCOMPLETE' and gate['p196_decided'] is False and 'accepted_object_pairs_unchanged' not in gate)
 h.ck('no original accepted proof calls',plan['accepted_source_compilations']==plan['accepted_object_replays']==gate['accepted_dependency_compilations_in_this_gate']==gate['accepted_dependency_replays']==0)
 targets=manifest['targets'];names=[r['module'] for r in targets];eps=[e for r in targets for e in r['endpoints']]
 h.ck('fixed35 targets and78 endpoints',plan['new_targets']==targets and plan['new_modules']==manifest['module_count']==len(targets)==35 and plan['new_endpoints']==manifest['endpoint_count']==len(eps)==78)
 h.ck('original registry exact',registry['modules']==names and registry['endpoints']==eps and registry['endpoint_modules']=={e:r['module'] for r in targets for e in r['endpoints']} and len(set(names))==35 and len(set(eps))==78)
 h.ck('fixed targets disjoint from adopted550',not(set(names)&set(prior_by)))
 h.ck('partial receipt requested original selection',gate['requested_new_modules']==names and gate['requested_endpoint_audits']==78)
 rows=gate['targets'];h.ck('recorded outcome prefix is nine of35',[r['module'] for r in rows]==names[:9] and len(rows)==9)
 execution_by={r['module']:r for r in execution['pairs']}
 passed=[];failures=[];blocked=[];incomplete=[]
 for target,row in zip(targets,rows):
  m=target['module']
  h.ck('original target identity '+m,row['source_sha256']==target['source_sha256'] and row['endpoints']==target['endpoints'] and target['target_source_path']==h.rel(m,'.lean'))
  missing=[i for i in target['imports'] if i.startswith('P196.') and i not in execution_by]
  if row['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS':
   h.ck('original blocked imports '+m,bool(missing) and row['missing_imports']==missing and 'builder_receipt' not in row and 'object_sha256' not in row)
   blocked.append(row);continue
  h.ck('attempt had prior accepted imports '+m,not missing)
  if row['status']=='FAILED_NOT_ACCEPTED':
   failure=h.js(Path(row['builder_receipt']),row['builder_receipt_sha256'])
   h.ck('failed original stays unaccepted '+m,failure['module']==m and failure['source_sha256']==target['source_sha256'] and failure['passed'] is False and m not in prior_by and 'object_sha256' not in row)
   failures.append(row);continue
  if row['status']=='INCOMPLETE':
   h.ck('incomplete target has no acceptance authority '+m,m==h.P+'RootEightOpeningSixteenThreeNextBound' and 'builder_receipt' not in row and 'object_sha256' not in row)
   incomplete.append(row);continue
  h.ck('only original4f1 qualifies',row['status']=='PASSED' and m==M and row['source_sha256']==SS and row['object_sha256']==OS and row['builder_receipt_sha256']==RS)
  r,s,source,obj=h.builder(L,m,SS,OS,row['builder_receipt'],RS,target['endpoints'],True)
  h.ck('original source size and imports',len(s.encode())==target['source_utf8_bytes'] and h.imports(s)==target['imports'])
  closure=h.closure(target['imports'],execution_by);h.ck('closure is contained in original544',all(i in execution_by for i in closure))
  audit=row['imported_endpoint_audit'];stem=m.replace('.','_')+'_audit'
  ap=W/'new_target_gate'/(stem+'.lean');lp=W/'new_target_gate'/(stem+'.log')
  h.ck('actual separate imported audit command',audit['command']==[h.LEAN,'-j1',str(ap)] and type(audit['exit_code']) is int and audit['exit_code']==0 and audit['error_class'] is None and audit['log']==str(lp))
  h.ck('exact separate imported audit source',h.pin(ap,None,True)=='import '+m+'\n'+''.join('#print axioms '+e+'\n' for e in target['endpoints']))
  axioms=h.axioms(h.pin(lp,audit['log_sha256'],True))
  h.ck('two actual imported endpoints match original in-module audits',len(axioms)==len(target['endpoints'])==2 and axioms==row['imported_endpoint_axioms']==r['axioms'] and all(set(v)<=h.ALLOWED for v in axioms.values()))
  new={'module':m,'source_sha256':SS,'object_sha256':OS,'imports':target['imports']}
  passed.append(new);execution_by[m]=new
  authority={'receipt':row['builder_receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_SEPARATE_IMPORTED_ENDPOINT_AUDIT','endpoints':target['endpoints'],'axioms':axioms,'separate_imported_audit_claimed':True,'imported_audit':audit,'original_partial_gate_sha256':GATE,'original_gate_status':'INCOMPLETE','original_execution_accepted_count':544}
  rich.append(new|{'source_relative':h.rel(m,'.lean'),'object_relative':h.rel(m,'.olean'),'acceptance_authority':authority})
  origins.append(new|{'root':str(L),'source':str(source),'object':str(obj),'receipt':row['builder_receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_SEPARATE_IMPORTED_ENDPOINT_AUDIT'})
 h.ck('recorded partial partition only',len(passed)==1 and len(failures)==2 and len(blocked)==5 and len(incomplete)==1)
 pairs=core['pairs']+passed
 h.ck('exact ordered551 extension',len(pairs)==len(rich)==len(origins)==551 and pairs[:550]==core['pairs'] and [h.pair(x) for x in rich]==pairs and len({x['module'] for x in pairs})==551)
 h.ck('failed and incomplete targets not accepted',not({x['module'] for x in failures+incomplete}&{x['module'] for x in pairs}))
 h.ck('original plan and partial record unchanged at exit',H((W/'plan.json').read_bytes())==PLAN and H((W/'new_target_gate/receipt.json').read_bytes())==GATE)
 outputs={}
 records=[('core551.json',{'schema':'p196-accepted551-core/v1','accepted_count':551,'previous_accepted_count':550,'previous_core_sha256':CORE,'original544_execution_accepted_count':544,'original544_partial_gate_sha256':GATE,'original544_whole_gate_passed':False,'original544_gate_status':'INCOMPLETE','original544_qualified_passes_adopted':1,'pairs':pairs}),('accepted551.json',rich),('accepted551_origins.json',origins),('original544_partial_outcomes.json',gate),('interrupted_execution_status.json',{'status':'ORIGINAL_GATE_INCOMPLETE_NOT_RESTARTED','root_report':'Session86664 became unrecoverable after executor-key change; files persist. Root separately reported session14485 unavailable with no qualifying353 receipt.','report_authority':'Parent coordination message; not a reconstructed native receipt.','recorded_passes':1,'recorded_failures':2,'recorded_blocked':5,'recorded_incomplete':1,'requested_targets_without_recorded_row':26,'qualified_original_module':M,'original_gate_sha256':GATE,'full_gate_completion_claimed':False,'failed_or_unfinished_acceptance_claimed':False}),('checks.json',h.C),('evidence_index.json',list(h.E.values()))]
 for name,value in records:outputs[name]=h.save(name,value)
 raw=(W/'new_target_gate/receipt.json').read_bytes();(OUT/'original544_partial_receipt_exact.json').write_bytes(raw);outputs['original544_partial_receipt_exact.json']={'path':str(OUT/'original544_partial_receipt_exact.json'),'sha256':H(raw),'bytes':len(raw)}
 report=h.save('review.json',{'status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':551,'adopted550_review_sha256':REVIEW,'prior550_assessment_rerun':False,'original_execution_accepted_count':544,'new_original_gate_passes':1,'new_original_in_module_axiom_audits':2,'new_original_separate_imported_endpoint_audits':2,'whole_original544_gate_passed':False,'original_gate_status':'INCOMPLETE','original_session_recovery':'ROOT_REPORTED_UNRECOVERABLE_EXECUTOR_KEY_CHANGED','recorded_failed_modules':2,'recorded_blocked_modules':5,'recorded_incomplete_modules':1,'requested_targets_without_recorded_row':26,'accepted_dependency_compilations_in_original_gate':0,'accepted_dependency_replays_in_original_gate':0,'qualified4f1_source_included':True,'failed_or_incomplete_sources_accepted':False,'actual_partial_gate_sha256':GATE,'original_plan_sha256':PLAN,'proof_calls':0,'archive_calls':0,'original_mutations':0,'checks_passed':len(h.C),'validator_sha256':H(Path(__file__).read_bytes()),'outputs':outputs})
 print(json.dumps({'status':'PASS','accepted_count':551,'checks':len(h.C),'review':report,'core':outputs['core551.json']}))
if __name__=='__main__':
 try:main()
 except Exception as ex:
  if OUT.is_dir():(OUT/'failure.json').write_text(json.dumps({'status':'FAILED_NO_ACCEPTANCE','error':str(ex),'checks':h.C},indent=2)+'\n')
  raise
