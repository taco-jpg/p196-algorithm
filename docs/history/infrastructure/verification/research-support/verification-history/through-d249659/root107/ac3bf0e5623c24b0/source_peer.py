"""Bind the completed independent335 source/API review; no proof action."""
import json,re
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def verify_source_peers(C,W,exact,need):
 root=W/'peers/independent'
 mp=json.loads((root/'path_map.json').read_bytes())
 for f in mp['files']:exact((root/f['relative_path']).read_bytes(),f)
 report=json.loads((root/'review.json').read_bytes())
 checks=json.loads((root/'checks.json').read_bytes())
 maths=json.loads((root/'mathematical_assessments.json').read_bytes())
 types=json.loads((root/'public_types.json').read_bytes())['types']
 need(mp['status']==report['status']=='PASS_SOURCE_API_REVIEW_PENDING_PARENT_AND_TARGET_NATIVE','historical source-only peer status changed')
 need(mp['passed']==report['passed']==checks['passed']==len(checks['checks'])==463 and mp['failed']==report['failed']==checks['failed']==0,'executed463 source checks changed')
 need(checks['status']=='PASS' and all(x['passed'] is True for x in checks['checks']),'executed source-check array changed')
 need(mp['assessment_count']==report['assessment_count']==maths['assessment_count']==len(maths['assessments'])==24,'whole24 source assessments changed')
 need(mp['unresolved_findings']==report['unresolved_findings']==0 and report['findings']==maths['findings']==[],'unresolved peer finding')
 need(report['author']=='/root' and report['reviewer']=='/root/issue_frontier','candidate/peer authorship changed')
 disclosure=report['disclosure']
 need(disclosure['new_source_authorship'] is False and disclosure['earlier_donor_authorship']==['P196.Direct196Overflow.BTenEighteenZeroNineReturn'] and disclosure['reused_supplier_new_credit']==0,'earlier donor authorship disclosure lost')
 need(all(v==0 for v in report['no_actions'].values()),'source review promoted to proof execution')
 need(report['inherited_independent_peer']['map']=='96693022a141480f0c3f796cb0ec3381e37071a5' and report['inherited_independent_peer']['old_checker_reexecuted'] is False,'old124 peer reuse changed')
 t=C['targets'][0];source=(W/t['source_path']).read_bytes();audit=(W/t['audit_path']).read_bytes()
 exact(source,report['source']);exact(audit,report['audit'])
 exact((W/'input/source_plan.selected.json').read_bytes(),report['source_plan'])
 need(normal(t['source'])==normal(mp['source']) and normal(t['audit'])==normal(mp['audit']),'selected complete source/audit peer join')
 need(report['scope']['full_theorem_assertions']==5 and report['scope']['public_predicates']==0 and report['scope']['public_endpoints']==5,'full5/no-predicate scope changed')
 need(len(types)==5 and len(t['theorem_endpoints'])==5,'complete type inventory changed')
 examples=re.findall(r'^example\s*\n(.*?) :=\n\s*(.*?)\n(?=\n)',audit.decode(),re.M|re.S)
 need(len(examples)==5,'full5 audit assertions missing')
 for row,endpoint,(atype,call) in zip(types,t['theorem_endpoints'],examples):
  local=endpoint.rsplit('.',1)[1]
  header=re.search(r'^theorem '+re.escape(local)+r'(.*?) := by',source.decode(),re.M|re.S)
  need(header is not None and header.group(1).strip()==row['complete_type']==row['audit_type']==atype.strip(),'complete public/audit type changed '+local)
  need(row['name']==endpoint and row['audit_call']==call==local+' t n d can head','whole public application changed '+local)
 need(report['scope']['accepted_provider_count']==124 and report['scope']['pending_provider_count']==1 and report['scope']['node_count']==126,'frozen source dependency boundary changed')
 need(report['pending_dependencies']==[dict(module='P196.Direct196Overflow.BSixTwoOneObstruction',source='c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d',status='SOURCE_ONLY_AT_REVIEW_FREEZE')],'original pending-parent label lost')
 need(report['historical_boundaries']['original_gate_count']==3 and report['historical_boundaries']['historical_wall_seconds']==1210 and report['historical_boundaries']['gate_upgrade'] is False,'original historical qualification lost')
