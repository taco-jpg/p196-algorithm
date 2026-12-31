"""Bind the unchanged59514 whole source peer without rerunning its mathematical checks."""
from pathlib import Path,PurePosixPath
import json,re
MODULE='P196.Direct196Overflow.BFiveNineFiveFourteenReturn'
NS='Direct196Overflow.BFiveNineFiveFourteenReturn'
MAP=dict(bytes=7196,sha256='5867c79a27ab733a85a82376b1bbeb5b8c88846463f26533e3caecceab3f9a57',git_blob='c0bc28b31d649f8b6d2bfc0dc09b7f03ddba90a9')
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def rel(p):return p.get('relative_path') or p.get('name') or Path(p['path']).name
def verify_source_peers(C,W,exact,need):
 W=Path(W);Q=W/'peers/independent'
 def check(v,m):need(bool(v),'59514 source peer: '+m)
 def owned(root,n):
  q=PurePosixPath(n);check(bool(n) and not q.is_absolute() and '..' not in q.parts and '\\' not in n,'owned metadata path')
  p=Path(root);check(not p.is_symlink(),'real metadata root')
  for part in q.parts:p=p/part;check(not p.is_symlink(),'real metadata path')
  check(p.is_file(),'metadata exists');return p
 mb=owned(Q,'path_map.json').read_bytes();exact(mb,MAP);mp=json.loads(mb)
 rows={rel(x):x for x in mp['files']}
 check(len(rows)==len(mp['files'])==16,'whole16 original peer payloads')
 for n,p in rows.items():exact(owned(Q,n).read_bytes(),normal(p))
 report=json.loads(owned(Q,'review.json').read_bytes())
 check(mp['status']==report['status']=='SOURCE_API_PASS_NATIVE_PENDING','original source-only status')
 check(mp['check_count']==report['check_count']==len(report['checks'])==566,'existing566 checks retained')
 check(mp['failure_count']==report['failure_count']==0 and mp['findings']==report['findings']==[],'zero unresolved findings')
 check(all(x['passed'] is True for x in report['checks']),'whole successful original check array')
 maths=report['mathematical_api_assessments']
 check(mp['assessment_count']==report['assessment_count']==len(maths)==26,'whole26 original assessments')
 check([x['id'] for x in maths]==list(range(1,27)) and all(x['conclusion']=='PASS_SOURCE_API' and x['assessment'] for x in maths),'all substantive assessment conclusions')
 for d in [mp,report]:
  check(d['source_author']==d['audit_author']=='/root' and d['reviewer']=='/root/lean_environment/retained169_scope_check','independent original roles')
  check((d['full_theorem_assertions'],d['definition_signatures'],d['definition_body_assertions'],d['axiom_endpoints'])==(2,1,1,3),'full2/wholepredicate1 scope')
  check((d['provider_count'],d['node_count'])==(124,125),'exact peer closure')
  check(d['native_actions']==d['accepted_provider_rebuilds']==d['accepted_provider_replays']==d['source_edits']==0,'original peer has no native or edits')
 check(report['independent_authorship']['candidate_authorship_by_reviewer'] is False and report['independent_authorship']['source_edits_by_reviewer']==0,'reviewer independence')
 for row in report['inputs']:
  check(row['name'] in rows and normal(row)==normal(rows[row['name']]),'whole original input join '+row['name'])
 check(len(report['inputs'])==14 and report['review_methods']['raw_check_array_preserved'] is True,'all14 inputs and original array retained')
 check(len(C['targets'])==1 and C['targets'][0]['module']==MODULE,'single selected target')
 t=C['targets'][0];sb=owned(W,t['source_path']).read_bytes();ab=owned(W,t['audit_path']).read_bytes()
 exact(sb,t['source']);exact(ab,t['audit']);exact(sb,normal(report['source']));exact(ab,normal(report['audit']))
 check(sb==owned(Q,'source.lean.txt').read_bytes() and ab==owned(Q,'full2.audit.lean.txt').read_bytes(),'literal reviewed whole source/audit')
 pb=owned(W,'input/source_plan.selected.json').read_bytes();exact(pb,normal(report['dependency_plan']))
 check(pb==owned(Q,'dependency_plan.json').read_bytes(),'literal reviewed whole source plan')
 plan=json.loads(pb);base=json.loads(owned(Q,'references/old124_plan.json').read_bytes())
 packetb=owned(W,'input/source_packet/path_map.json').read_bytes();exact(packetb,normal(report['source_packet']))
 check(packetb==owned(Q,'source_packet.json').read_bytes(),'literal original author map')
 packet=json.loads(packetb);check(len(packet['payloads'])==6,'six original author bodies')
 for row in packet['payloads']:
  name=rel(row);qname=mp['checker_packet_bodies'][name]
  exact(owned(W,'input/source_packet/'+name).read_bytes(),normal(row))
  check(owned(W,'input/source_packet/'+name).read_bytes()==owned(Q,qname).read_bytes(),'literal author payload '+name)
 contracts=json.loads(owned(Q,'public_contracts.json').read_bytes())
 check(contracts==report['public_contracts']==json.loads(owned(W,'input/source_packet/public_contracts.json').read_bytes()),'whole original public contracts')
 src=sb.decode();audit=ab.decode();headers=contracts['full_public_headers']
 names=['previous_five_nine_five_fourteen','actual_five_nine_five_fourteen_width']
 check(list(headers)==names and re.findall(r'^theorem (\w+)',src,re.M)==names,'two whole public declarations')
 examples=re.findall(r'^example\n(.*?) :=\n\s*(\w+) t n d can head\n',audit,re.M|re.S)
 check(len(examples)==2,'two full-type audit examples')
 for name,(atype,call) in zip(names,examples):
  h=re.findall(r'^theorem '+re.escape(name)+r'(.*?) := by',src,re.M|re.S)
  check(len(h)==1 and h[0]==headers[name] and atype.strip()==headers[name].strip() and call==name,'complete source/audit type '+name)
 pred='FiveNineFiveFourteenEarlierAt';dh='def '+pred+' (t n : Nat) (d : Nat → Nat) : Prop :=\n'
 check(src.count(dh)==1 and re.findall(r'^def (\w+)',src,re.M)==[pred],'complete predicate signature')
 a=src.index(dh)+len(dh);z=src.index('\n\ntheorem ',a);body=contracts['complete_predicate_body']
 check(src[a:z]==body,'whole source predicate body')
 eq='example (t n : Nat) (d : Nat → Nat) :\n    '+pred+' t n d = (\n'+body+') := rfl'
 check(audit.count(eq)==1 and audit.count('#check ('+pred+' : Nat → Nat → (Nat → Nat) → Prop)')==1,'whole predicate signature/body audit')
 eps=[NS+'.'+n for n in names+[pred]]
 check(re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src,re.M)==eps==re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',audit,re.M)==t['endpoints']==t['source_endpoints'],'all3 source/audit prints')
 check(t['theorem_endpoints']==eps[:2] and t['definition_endpoints']==eps[2:],'theorem/predicate inventory')
 check(plan['providers']==base['providers'] and len(plan['providers'])==124,'whole124 inherited provider records')
 check((plan['accepted_provider_count'],plan['pending_provider_count'],plan['node_count'])==(124,0,125),'zero pending providers')
 check(plan['target']['module']==MODULE and plan['target']['imports']==t['imports']==['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn'],'exact direct imports')
 for k in ['source','audit']:check(normal(plan['target'][k])==normal(t[k]),'planned target '+k)
 check(plan['topological_order'][:-1]==base['topological_order'][:-1] and plan['topological_order'][-1]==MODULE,'complete inherited order')
 graph={n:x['imports'] for n,x in plan['providers'].items()};graph[MODULE]=t['imports']
 check(graph==plan['graph'] and len(graph)==125,'whole source graph')
 check(report['graph_summary']==dict(accepted_providers=124,pending_providers=0,nodes=125,project_edges=sum(d.startswith('P196.') for ds in graph.values() for d in ds),standard_root_edges=sum(d in ('Lean','Std') for ds in graph.values() for d in ds),standard_runtime_roots=['Lean','Std']),'original source-edge counts')
 return dict(status='EXISTING566_CHECK_26_ASSESSMENT_PEER_BOUND',native_actions=0,old_check_arrays_reexecuted=False,new_mathematical_review=False)
