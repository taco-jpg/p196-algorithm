"""Exact two-hunk successor binding; historical source plans remain immutable."""
import copy, importlib.util, json, re

MODULE = 'P196.Direct196Overflow.BOneFiveNineFifteenReturn'
OLD = dict(bytes=8410, sha256='b5b6bccab71ff587fb7652151e1b03ff966b6a5adaa511bdc6ffb1a2bf4f4ded', git_blob='0a944bde0bef3bb96a0cb46d6d15f4622ae7cccb')
NEW = dict(bytes=8595, sha256='004b53c879629aad5b51bb31970ccd00dc9132f4fd2259f70b2c235cd217e808', git_blob='d83a50ccb5999647363575300ba2e90314354fa0')
AUDIT = dict(bytes=2443, sha256='6e13a83c48c553ef93f4d529b441e6e13514c15ca11be0c39882000ac7753c15', git_blob='5540e6fabc976b1a1a33dee65d75dcd26ab8ed2f')
EDITS = [
 (b'    b=0 \xe2\x88\xa7 c=1 \xe2\x88\xa7 x=9 \xe2\x88\xa7 f=1 := by omega',
  b'    b=0 \xe2\x88\xa7 c=1 \xe2\x88\xa7 x=9 \xe2\x88\xa7 f=1 := by\n  rcases (show b=0 \xe2\x88\xa8 b=1 by omega) with rfl | rfl <;>\n    rcases (show c=0 \xe2\x88\xa8 c=1 by omega) with rfl | rfl <;>\n    rcases (show f=0 \xe2\x88\xa8 f=1 by omega) with rfl | rfl <;> omega'),
 (b'    (by omega) one low2 upper2zero (by rw [q1])',
  b'    (by omega) one low2 upper2zero (by rw [q1,Nat.add_zero])')]

def norm(p):
 return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))

def verified_historical_source_view(C,W,exact,need):
 """Return a separately labelled view for literal old authority/peer checks only.

 The actual runtime C, source files, source byte checks, full API audit, runner and
 registration remain selected NEW. This view changes exactly one source identity
 after proving its unique whole-byte forward/inverse and the explicit consumer join.
 """
 a=C['source_successor'];need(a['module']==MODULE,'one exact source successor')
 def read(p):
  rel=p['relative_path'];need(not rel.startswith('/') and '..' not in rel.split('/'),'owned successor input')
  b=(W/rel).read_bytes();exact(b,p);return b
 oldC=json.loads(read(a['original_config']));oldM=json.loads(read(a['original_manifest']))
 need(a['original_config']['git_blob']=='fff7818ccdcb29b3a140f461766512849c8cc2d4' and a['original_manifest']['git_blob']=='227b6fc8bfcc83746a5d643fc37b33902d4f581e','original reviewed controls')
 need(oldC['targets'][0]['module']==C['targets'][0]['module']==MODULE,'repaired target first in fixed order')
 need(norm(oldC['targets'][0]['source'])==OLD and norm(C['targets'][0]['source'])==NEW,'old and selected source identities')
 need(C['targets'][1:]==oldC['targets'][1:],'other three entire target contracts unchanged')
 for k,v in oldC['targets'][0].items():
  if k!='source':need(C['targets'][0][k]==v,'generic contract unchanged '+k)
 need(norm(C['targets'][0]['audit'])==AUDIT,'entire original audit retained')
 for key in ('runtime','runtime_paths','allowed_axioms','limits','historical_boundaries','retained_acceptances','fixed_order','closure','source_peers','source_plan_status_policy'):
  need(C[key]==oldC[key],'unchanged original policy '+key)
 old=read(a['original_source']);new=(W/C['targets'][0]['source_path']).read_bytes()
 exact(old,OLD);exact(new,NEW);exact((W/C['targets'][0]['audit_path']).read_bytes(),AUDIT)
 forward=old
 for before,after in EDITS:
  need(forward.count(before)==1,'unique original proof replacement');forward=forward.replace(before,after,1)
 need(forward==new and len(new)-len(old)==185,'exact complete two-hunk forward')
 inverse=new
 for before,after in reversed(EDITS):
  need(inverse.count(after)==1,'unique selected proof inverse');inverse=inverse.replace(after,before,1)
 need(inverse==old,'exact complete source inverse')
 os,ns=old.decode(),new.decode()
 for prefix in ('private theorem saturated_fifteen_cell','theorem previous_one_five_nine_fifteen'):
  get=lambda s:s[s.index(prefix):s.index(':=',s.index(prefix))]
  need(get(os)==get(ns),'complete unchanged declaration type '+prefix)
 pred=lambda s:s[s.index('def OneFiveNineFifteenEarlierAt'):s.index('\ntheorem previous_one_five_nine_fifteen')]
 need(pred(os)==pred(ns),'complete public predicate body literal')
 record=json.loads(read(a['repair_record']));need(record['original_session']==39998 and record['native_actions']==0,'actual-failure repair record')
 need(norm(record['original_source'])==OLD and norm(record['selected_source'])==NEW and norm(record['unchanged_audit'])==AUDIT,'repair record selected identities')
 read(a['source_diff'])
 peer=json.loads(read(a['delta_peer_map']));root=W/'peers/generic15915_delta'
 need(peer['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING' and peer['reviewer']=='issue_frontier' and peer['candidate_author']=='Root','distinct completed narrow peer')
 need(peer['checks']==dict(passed=41,failed=0,assessments=4) and peer['no_native_or_provider_replay'] is True,'narrow actual41/0 and four assessments')
 need(norm(peer['original_source'])==OLD and norm(peer['source'])==NEW and norm(peer['audit'])==AUDIT,'narrow peer exact old/new/audit')
 need(peer['repair_record']==a['repair_record']['git_blob'] and peer['original_failure_map']==a['failure_map']['git_blob'],'peer joins actual repair and failure')
 for p in peer['files']:
  rel=p['relative_path'];need(not rel.startswith('/') and '..' not in rel.split('/'),'owned whole peer payload');exact((root/rel).read_bytes(),p)
 report=json.loads((root/'report.json').read_bytes())
 need(report['status']==peer['status'] and report['passed']==41 and report['failed']==0 and len(report['checks'])==41 and all(x['pass'] is True for x in report['checks']),'complete actual narrow check result')
 need(len(report['assessments'])==4 and report['whole_original_reconstructed'] and report['whole_selected_reconstructed'],'complete narrow assessments and inverses')
 need(all(report[k]==0 for k in ('native_actions','checker_actions','provider_replays','source_mutations')),'narrow peer has no native or source mutation')
 fm=json.loads(read(a['failure_map']));F=W/'input/original_failure'
 need(fm['status']=='COMPLETE_FAILED_ORIGINAL_PRESERVED' and fm['original_session']==39998 and fm['collected_exit_code']==1,'original39998 terminal failure preserved')
 need(fm['accepted_targets']==0 and fm['accepted_registry'] is None and fm['completion'] is None and fm['raw_object'] is None and fm['later_targets']=='NOT_RUN_NO_ATTEMPT','no original acceptance or later invocation inferred')
 for p in fm['files']:exact((F/p['relative_path']).read_bytes(),p)
 out=json.loads((F/'generic15915/attempt/outcome.json').read_bytes());action=json.loads((F/'generic15915/attempt/strict-build.json').read_bytes())
 need(out['status']=='FAILED_PRESERVED' and out['module']==MODULE and out['actions']==[action],'exact sole failed original action')
 need(action['name']=='strict-build' and action['status']=='failed' and action['exit_code']==1 and not action['wall_timeout'],'concrete original strict failure')
 need(norm(out['source'])==OLD and norm(out['audit'])==AUDIT and norm(out['control_manifest'])==norm(a['original_manifest']),'failed source/audit/manifest binding')
 rootpeer=json.loads(read(a['original_controller_peer_map']))
 need(rootpeer['passed']==7685 and rootpeer['failed']==0 and norm(rootpeer['manifest'])==norm(a['original_manifest']),'original independent controller peer retained')
 original_files={x['relative_path']:x for x in oldM['files']}
 for t in C['targets']:
  exact((W/t['source_plan_path']).read_bytes(),t['plan'])
  need(norm(t['plan'])==norm(original_files[t['source_plan_path']]),'original complete source plan literal')
 plan=json.loads((W/C['targets'][0]['source_plan_path']).read_bytes())
 need(norm(plan['target']['source'])==OLD,'generic frozen original-source plan retained explicitly')
 saturated=next(t for t in C['targets'] if t['short']=='saturated')
 sp=json.loads((W/saturated['source_plan_path']).read_bytes());row=sp['providers'][MODULE]
 need(row['object'] is None and row['verification_status']=='SOURCE_ONLY_UNCOMPILED' and norm(row['source'])==OLD and norm(row['audit'])==AUDIT,'saturated original pending row preserved')
 join=json.loads(read(a['pending_source_join']))
 need(join==dict(schema='p196.generic15915.repaired-earlier-target-join.v1',consumer=saturated['module'],module=MODULE,frozen_provider_record=row,selected_source=NEW,unchanged_audit=AUDIT,delta_peer=a['delta_peer_map']['git_blob'],repair_record=a['repair_record']['git_blob'],activation='ONLY_AFTER_EARLIER_TARGET_ALL_FOUR_ACTUAL_GATES',original_plan_modified=False,accepted_provider_replays=0),'entire explicit repaired-source consumer join')
 for rel in ('input/providers.json','input/pending_parent_acceptance_joins.json','input/dependency_graph.json','input/source_graph_plan.json','controls/run_pair.py','controls/reference_gate_utility.py','controls/scope_authority.py'):
  exact((W/rel).read_bytes(),original_files[rel])
 need(C['accepted_proof_replays']==0 and a['historical_view_policy']=='ONLY_ONE_SOURCE_PIN_FOR_LITERAL_ORIGINAL_PEER_AND_PROVIDER_CHECKS','historical view is explicit and bounded')
 view=copy.deepcopy(C);view['targets'][0]['source']=copy.deepcopy(OLD)
 need(view['targets']==oldC['targets'],'historical target view exactly equals original four targets')
 return view

def load_literal(W,relative_path,name,exact,need,C):
 p=C['source_successor']['literal_helpers'][relative_path]
 b=(W/relative_path).read_bytes();exact(b,p)
 spec=importlib.util.spec_from_file_location(name,W/relative_path)
 helper=importlib.util.module_from_spec(spec);spec.loader.exec_module(helper)
 return helper
