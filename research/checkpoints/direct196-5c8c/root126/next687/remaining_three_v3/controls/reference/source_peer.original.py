"""Bind four completed whole-source peers; retain their pending-at-freeze labels."""
import json
def norm(p):
 return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def verify_source_peers(C,W,exact,need):
 expected=[('generic15915',554,22),('selected',524,12),('high',452,16),('saturated',465,20)]
 need(len(C['targets'])==len(C['source_peers'])==4,'four independent whole-source peer bindings')
 for target,mp,(short,count,math) in zip(C['targets'],C['source_peers'],expected):
  need(target['short']==short,'fixed source peer order')
  data=(W/mp['relative_path']).read_bytes();exact(data,mp);m=json.loads(data);root=W/'peers'/short
  rows=m.get('files',m.get('payloads',[]));need(bool(rows),'whole peer payload list')
  for row in rows:
   rel=row.get('relative_path',row.get('name'));need(rel and not rel.startswith('/') and '..' not in rel.split('/'),'owned peer relative path')
   exact((root/rel).read_bytes(),row)
  report=json.loads((root/'review.json').read_bytes())
  need(m['status']==report['status']=='PASS_SOURCE_API_NATIVE_PENDING','completed source peer remains distinct from native')
  need(m['source_author']=='/root' and m['reviewer']=='/root/lean_environment/retained169_scope_check','distinct source author and whole-source reviewer')
  need(report['findings']==[],'no unresolved source peer finding')
  for kind in ('source','audit','plan'):need(norm(m[kind])==norm(target[kind]),'exact selected peer '+kind)
  need(m['assessment_count']==math,'whole substantive assessment count')
  if short=='generic15915':
   need(m['passed']==count and m['failed']==0 and m['native_actions']==0,'generic completed554 source checks')
   need(report['checks']['passed']==count and report['checks']['failed']==0 and report['unresolved_findings']==0,'generic full report')
   result=json.loads((root/'checks.json').read_bytes());need(result['passed']==count and result['failed']==0,'generic actual recorded checks')
   need(len(report['assessments'])==math and report['native_actions']==0,'generic full assessments and no native')
  else:
   need(m['check_count']==count and m['failure_count']==0,'completed whole source checks')
   result=json.loads((root/'actual_result.json').read_bytes())
   if short=='selected':
    need(report['actual_static_result']['checks']==result['check_count']==count and report['actual_static_result']['failures']==result['failure_count']==0,'selected actual524 checks')
    need(len(report['mathematical_assessments'])==math,'selected all12 assessments')
   else:
    need(report['passed']==result['passed']==count and report['failed']==result['failed']==0,'high or saturated actual checks')
    need(len(report['assessments'])==math,'whole high or saturated assessments')
   need(m['qualifications']['lean_actions']==0 and m['qualifications']['accepted_provider_replays']==0,'whole peers do not execute suppliers')
  need(m['full_theorems']==1 and m['axiom_endpoints']==2,'one full theorem and one predicate endpoint')
 need(C['source_plan_status_policy']=='PRESERVE_ORIGINAL_PENDING_LABELS_WITH_ADDITIVE_ACTUAL_JOINS','no frozen source-plan rewrite')
