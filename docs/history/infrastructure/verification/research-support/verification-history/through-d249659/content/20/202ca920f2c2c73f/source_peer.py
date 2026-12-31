"""Bind complete existing source reviews and unchanged public contracts; no reviewer execution."""
from pathlib import PurePosixPath
import json,re

SPECS = json.loads('[{"short": "687", "module": "P196.Direct196Overflow.BSixEightSevenFourthBound", "source": {"bytes": 8856, "sha256": "746d2e68fa44be7454fbd75d88c0f251bcd28830b64673927c72b81cb596e850", "git_blob": "c570ae0ef4ec6dda75464a1412847f1213eab4df"}, "audit": {"bytes": 1512, "sha256": "e79b8af5d7c79eb3d4244e18a40bbe283d1c321aaa299bb2ea23ca6d954700d9", "git_blob": "309e4ae67915e23e71d983d9e8afe43e33046e8e"}, "plan": {"bytes": 191894, "sha256": "ae0491f570e285abb8656efcfced68a0132e49ee5aa4cb8d57fea781a997c678", "git_blob": "ce2614bda42cf1e34e9692516b6ed32cb2a5a6b6"}, "source_path": "sources/P196/Direct196Overflow/BSixEightSevenFourthBound.lean", "audit_path": "audits/BSixEightSevenFourthBound.full3.audit.lean", "source_plan_path": "input/source_plans/687.json", "imports": ["Lean", "P196.Direct196Overflow.BTenEighteenZeroNineReturn", "P196.Actual196BSecondNongrowingRootOneGrowingRestriction"], "full_theorem_assertions": 3, "definition_signatures": 0, "definition_body_assertions": 0, "endpoints": ["Direct196Overflow.BSixEightSevenFourthBound.actual_six_eight_seven_fourth_le_seventeen", "Direct196Overflow.BSixEightSevenFourthBound.actual_six_eight_seven_eighteen_impossible", "Direct196Overflow.BSixEightSevenFourthBound.actual_twelve_sixteen_fifteen_seventeen_impossible"], "source_endpoints": ["Direct196Overflow.BSixEightSevenFourthBound.actual_six_eight_seven_fourth_le_seventeen", "Direct196Overflow.BSixEightSevenFourthBound.actual_six_eight_seven_eighteen_impossible", "Direct196Overflow.BSixEightSevenFourthBound.actual_twelve_sixteen_fifteen_seventeen_impossible"], "theorem_endpoints": ["Direct196Overflow.BSixEightSevenFourthBound.actual_six_eight_seven_fourth_le_seventeen", "Direct196Overflow.BSixEightSevenFourthBound.actual_six_eight_seven_eighteen_impossible", "Direct196Overflow.BSixEightSevenFourthBound.actual_twelve_sixteen_fifteen_seventeen_impossible"], "definition_endpoints": [], "audit_form": "whole_theorem_examples_and_predicate_bodies", "credit_classification": "NEW_REVIEWED_SOURCE_PENDING_ORIGINAL_FOUR_GATES"}, {"short": "289", "module": "P196.Direct196Overflow.BTwoEightNineFourthBound", "source": {"bytes": 8197, "sha256": "4bda5774daa0e013d9cb84b16841edbba08044ac43ab0863c9eaa67eb4068291", "git_blob": "b05cf69f0f0dde1157151ebd6bbe840276d533eb"}, "audit": {"bytes": 1484, "sha256": "1cacb909ea53c4bccd933db18776de5e88d036346149d1786ed076a5427ee870", "git_blob": "913245c4a090b4f9becf95dbc3ea886bd8335a18"}, "plan": {"bytes": 192392, "sha256": "0ff435eb3753731a5888bd8f94bf09af0548a0ed9ead1aa7fb9b6bcea58cc4ef", "git_blob": "2e9b351d171959079dd8de90412f4de679fa78ee"}, "source_path": "sources/P196/Direct196Overflow/BTwoEightNineFourthBound.lean", "audit_path": "audits/BTwoEightNineFourthBound.full3.audit.lean", "source_plan_path": "input/source_plans/289.json", "imports": ["Lean", "P196.Direct196Overflow.BTenEighteenZeroNineReturn"], "full_theorem_assertions": 3, "definition_signatures": 0, "definition_body_assertions": 0, "endpoints": ["Direct196Overflow.BTwoEightNineFourthBound.actual_one_four_four_fourth_le_eleven", "Direct196Overflow.BTwoEightNineFourthBound.actual_two_eight_nine_fourth_le_thirteen", "Direct196Overflow.BTwoEightNineFourthBound.actual_two_eight_nine_fourteen_impossible"], "source_endpoints": ["Direct196Overflow.BTwoEightNineFourthBound.actual_one_four_four_fourth_le_eleven", "Direct196Overflow.BTwoEightNineFourthBound.actual_two_eight_nine_fourth_le_thirteen", "Direct196Overflow.BTwoEightNineFourthBound.actual_two_eight_nine_fourteen_impossible"], "theorem_endpoints": ["Direct196Overflow.BTwoEightNineFourthBound.actual_one_four_four_fourth_le_eleven", "Direct196Overflow.BTwoEightNineFourthBound.actual_two_eight_nine_fourth_le_thirteen", "Direct196Overflow.BTwoEightNineFourthBound.actual_two_eight_nine_fourteen_impossible"], "definition_endpoints": [], "audit_form": "whole_theorem_examples_and_predicate_bodies", "credit_classification": "NEW_REVIEWED_SOURCE_PENDING_ORIGINAL_FOUR_GATES"}, {"short": "1510", "module": "P196.Direct196Overflow.BOneFiveTenFourthLowerBound", "source": {"bytes": 3862, "sha256": "aa937e0777e477321ec8f1d934ee037476cce26d83ce91c492fb92861eb028ea", "git_blob": "853b664c79a93fcadeea2979f30dd4e6cbc1f60e"}, "audit": {"bytes": 1118, "sha256": "a2e487df329211ba81a19a302ede1cb48af60f86a57ed392f9501d5c754f7fc8", "git_blob": "de54453f79d9cf8e86db8f8e6fe9eaa60594ae94"}, "plan": {"bytes": 191316, "sha256": "e6ea867732fde945856eff8e04cfa4e5035d1d21735ea19211f9db03c663b1f0", "git_blob": "7911256bb08fc57f994986d12b011558d1bca89d"}, "source_path": "sources/P196/Direct196Overflow/BOneFiveTenFourthLowerBound.lean", "audit_path": "audits/BOneFiveTenFourthLowerBound.full2.audit.lean", "source_plan_path": "input/source_plans/1510.json", "imports": ["Lean", "P196.Direct196Overflow.BTenEighteenZeroNineReturn"], "full_theorem_assertions": 2, "definition_signatures": 0, "definition_body_assertions": 0, "endpoints": ["Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_fourth_ge_five", "Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_four_impossible"], "source_endpoints": ["Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_fourth_ge_five", "Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_four_impossible"], "theorem_endpoints": ["Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_fourth_ge_five", "Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_four_impossible"], "definition_endpoints": [], "audit_form": "whole_theorem_examples_and_predicate_bodies", "credit_classification": "NEW_REVIEWED_SOURCE_PENDING_ORIGINAL_FOUR_GATES"}]')
PEERS = {
 '687': 'cf45885475b6ac733c11217d6763c49f8801a6f2',
 '2891510': '2fd272d6f33bdd8853897f16f96465e4ff29781d'
}

def norm(x):
 return {k:x[k] for k in ('bytes','sha256','git_blob')}

def verify_source_peers(C,W,exact,need):
 need([t['module'] for t in C['targets']]==[s['module'] for s in SPECS], 'fixed three reviewed modules')
 peer_data={}
 for key,wanted in PEERS.items():
  descriptor=next(x for x in C['source_peers'] if x['relative_path']=='peers/'+key+'/path_map.json')
  need(descriptor['git_blob']==wanted, 'exact existing distinct peer '+key)
  raw=(W/descriptor['relative_path']).read_bytes();exact(raw,descriptor);m=json.loads(raw);files={}
  for row in m['files']:
   rel=row['relative_path'];p=PurePosixPath(rel)
   need(not p.is_absolute() and '..' not in p.parts, 'owned peer relative path')
   b=(W/'peers'/key/rel).read_bytes();exact(b,row);files[rel]=b
  peer_data[key]=(m,files)
 m,f=peer_data['687'];r=json.loads(f['review.json']);a=json.loads(f['actual_result.json'])
 need(m['reviewer']==r['reviewer']=='/root/lean_environment/retained169_scope_check' and m['source_author']==r['source_author']=='/root','687 disclosed distinct review roles')
 need(m['status']==r['status']=='PASS_CORRECTED_SOURCE_API_REVIEW_NATIVE_PENDING','687 original source-only qualification')
 need(m['checks']=={'passed':907,'failed':0} and r['actual_static_result']=={'passed':907,'failed':0,'all_check_rows_retained':True,'math_api_assessments':24},'687 complete907/0 and24')
 need(a['passed']==907 and a['failed']==0 and len(a['checks'])==907 and all(x['pass'] is True for x in a['checks']),'687 original recorded check rows')
 need(m['unresolved_source_or_math_findings']==0 and r['unresolved_source_or_mathematical_findings']==[],'687 empty unresolved finding fields')
 need(len(r['assessments'])==24 and len(r['findings'])==1 and r['findings'][0]['status']=='RESOLVED_IN_SELECTED_ROOT_SUCCESSOR','687 proposed correction contribution retained')
 need(bool(m['contribution_disclosure']) and m['native_actions']==m['accepted_provider_rebuilds']==m['accepted_provider_replays']==0,'687 no native or replay credit')
 s=SPECS[0]
 for field,key in [('selected_source','source'),('unchanged_audit','audit'),('selected_plan','plan')]:need(norm(m[field])==norm(s[key]),'687 peer selected '+key)
 m,f=peer_data['2891510'];r=json.loads(f['actual_checks.json']);assessments=json.loads(f['assessments.json'])
 need(m['reviewer']==r['reviewer']=='/root' and m['source_author']==r['source_author']=='/root/issue_frontier','289/1510 distinct review roles')
 need(m['status']==r['status']=='SOURCE_REVIEW_PASS_NATIVE_PENDING','289/1510 original source-only qualification')
 need((m['passed'],m['failed'],r['passed'],r['failed'])==(846,0,846,0) and len(r['checks'])==846 and all(x['pass'] is True for x in r['checks']),'289/1510 original846 passing rows')
 need(m['assessments']==len(assessments)==18 and r['contracts']=={'bound289':3,'bound1510':2,'predicates':0},'289/1510 complete18 assessments and full5')
 need(m['initial_checker_diagnostic']['passed']==844 and m['initial_checker_diagnostic']['failed']==2 and m['initial_checker_diagnostic']['candidate_changed'] is False,'original review-only schema diagnostic retained')
 for key in ('native_actions','accepted_provider_rebuilds','accepted_provider_replays','source_edits'):need(m[key]==r[key]==0,'289/1510 original zero '+key)
 for s,label in zip(SPECS[1:],['bound289','bound1510']):
  for field,key in [('source_pins','source'),('audit_pins','audit'),('plan_pins','plan')]:need(m[field][label]==s[key]['git_blob'],'289/1510 selected '+key)
 tables=[]
 for s,t in zip(SPECS,C['targets']):
  need(t['short']==s['short'] and t['imports']==s['imports'],'fixed reviewed target imports')
  src=(W/t['source_path']).read_bytes();aud=(W/t['audit_path']).read_bytes();plan=(W/t['source_plan_path']).read_bytes()
  for b,key in [(src,'source'),(aud,'audit'),(plan,'plan')]:exact(b,s[key])
  p=json.loads(plan);tables.append(p['providers']);target=p['target']
  need(p['accepted_provider_count']==124 and p['pending_provider_count']==0 and p['node_count']==125,'each exact accepted124 minimal closure')
  need(target['module']==s['module'] and norm(target['source'])==norm(s['source']) and norm(target['audit'])==norm(s['audit']),'selected plan complete source/audit identity')
  source,audit=src.decode(),aud.decode();contracts=target['theorem_endpoints']
  need(len(contracts)==s['full_theorem_assertions'] and target['definition_endpoints']==[],'full theorem counts and zero predicates')
  for contract in contracts:
   name=contract['name'];local=name.rsplit('.',1)[1];typ=contract['raw_type']
   need('theorem '+local+typ+' := by' in source,'whole reviewed source type '+name)
   need('example'+typ+' :=\n  _root_.'+name+' '+' '.join(contract['callers']) in audit,'whole imported audit type/call '+name)
  need([x['name'] for x in contracts]==s['endpoints']==t['endpoints']==t['theorem_endpoints'],'exact theorem endpoint order')
  need(len(re.findall(r'^example\b',audit,re.M))==s['full_theorem_assertions'] and not re.search(r'^#check\b|^def\b',audit,re.M),'full theorem-only audit inventory')
  for label,text in [('source',source),('audit',audit)]:need(re.findall(r'^#print axioms (\S+)\s*$',text,re.M)==s['endpoints'],'exact '+label+' axiom endpoints')
 need(tables[0]==tables[1]==tables[2], 'three whole accepted124 tables identical')
 return {'status':'EXISTING_DISTINCT_PEERS_BOUND_WITHOUT_REEXECUTION','full_theorems':8,'predicates':0,'endpoints':8}
