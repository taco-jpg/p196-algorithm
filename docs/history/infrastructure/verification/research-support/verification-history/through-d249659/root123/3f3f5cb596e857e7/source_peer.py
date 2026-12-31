"""Bind completed independent whole-source peers, without repeating their mathematics."""
import json
def norm(x):return dict(bytes=x['bytes'],sha256=x['sha256'],git_blob=x.get('git_blob',x.get('blob')))
def verify_source_peers(C,W,exact,need):
 expected=[('15214',492,18),('1525',495,17),('687refined',1185,29)]
 need(len(C['source_peers'])==3 and len(C['targets'])==3,'three independent peer bindings')
 for target,mp,(name,count,math) in zip(C['targets'],C['source_peers'],expected):
  b=(W/mp['relative_path']).read_bytes();exact(b,mp);p=json.loads(b);base=W/'peers'/name
  rows=p.get('files',p.get('payloads',[]));need(rows,'complete peer payload index')
  for row in rows:
   rel=row.get('relative_path',row.get('name'));exact((base/rel).read_bytes(),row)
  report=json.loads((base/'review.json').read_bytes())
  if name!='687refined':
   need(p['checks']=={'passed':count,'failed':0} and report['status']==p['status'],'original independent whole checks')
   need(len(report['mathematical_assessments'])==math,'whole substantive assessments')
   for k in ('source','audit'):need(norm(p[k])==norm(target[k]),'peer exact selected '+k)
   need(norm(p['dependency_plan'])==norm(target['plan']),'peer exact plan')
   need(p['reviewer']=='issue_frontier' and p['source_author']=='Root','distinct author/reviewer')
  else:
   s=p['summary'];need(s['checks']==1185 and s['failures']==0 and s['original_whole_source_checks']==1144 and s['selected_normalization_checks']==41 and s['mathematical_assessments']==29,'whole1144 plus41 selected normalization')
   need(report['checks']['count']==1185 and report['checks']['failures']==0 and report['mathematical_assessments']['count']==29,'complete selected peer report')
   need(p['findings']==[],'no unresolved peer finding')
   for k in ('source','audit'):need(norm(p['subject'][k])==norm(target[k]),'refinement peer selected '+k)
   need(norm(p['subject']['plan'])==norm(target['plan']) and p['supplier_pending_count']==0,'refinement128 accepted suppliers')
   need(p['source_author']=='/root' and p['reviewer']!='/root','distinct refinement reviewer')
  need(p['native_actions']==0,'source peer is not a native acceptance')
