"""Exact full5 imported theorem assertions and minimal129/130 source graph."""
import json,re
def verify_scope(C,P,W,NAMES,imports,target_paths,exact,need):
 need((C['full_theorem_assertions'],C['definition_signatures'],C['definition_body_assertions'],C['axiom_endpoint_count'])==(5,0,0,5),'five full theorem assertions, zero predicates')
 need(C['execution_owner']==C['control_author']=='/root/lean_environment','sole native owner')
 from source_peer import verify_source_peers
 verify_source_peers(C,W,exact,need)
 for p in C['current_recovery']['files'].values():
  from pathlib import Path
  exact(Path(p['path']).read_bytes(),p)
 t=C['targets'][0];b=(W/t['source_plan_path']).read_bytes();exact(b,t['plan']);plan=json.loads(b);a=plan['target']
 source,audit=target_paths(t);src=source.read_bytes();aud=audit.read_bytes();exact(src,t['source']);exact(aud,t['audit']);s=src.decode();u=aud.decode()
 need(imports(src)==a['imports']==t['imports'] and imports(aud)==[t['module']],'literal source and audit imports')
 ns='Direct196Overflow.'+t['module'].rsplit('.',1)[1]
 need(re.findall(r'^namespace (.+)$',s,re.M)==[ns] and re.findall(r'^end (.+)$',s,re.M)==[ns],'whole namespace')
 th=[ns+'.'+n for n in re.findall(r'^theorem (\w+)',s,re.M)]
 need(th==t['theorem_endpoints'] and len(th)==5 and not re.findall(r'^def (\w+)',s,re.M) and t['definition_endpoints']==[],'complete public theorem inventory')
 compact=lambda x:re.sub(r'\s+','',x)
 for x in a['theorem_endpoints']:
  local=x['name'].rsplit('.',1)[1];match=re.search(r'^theorem '+re.escape(local)+r'(.*?)\s*:=',s,re.M|re.S)
  need(match is not None and compact(match[1])==compact(x['raw_type']),'whole public type '+local)
 expected=[]
 for x,(head,conclusion) in zip(a['theorem_endpoints'][:4],[('3=[6,5,9]','9≤columnSum d n 3'),('3=[12,10,18]','columnSum d n 3=18'),('3=[3,4,10]','columnSum d n 3=18'),('3=[6,9,0]','False')]):
  expected.append('example : ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) '+head+' → '+conclusion+' := _root_.'+x['name'])
 expected.append('example : ∀ (t n v : Nat) (d : Nat → Nat), v<2 → Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[12,18,v] → False := _root_.'+a['theorem_endpoints'][4]['name'])
 examples=re.findall(r'^example\b.*?(?=\n(?:example|#print)|\Z)',u,re.M|re.S)
 need([compact(x) for x in examples]==[compact(x) for x in expected],'all five complete imported theorem assertions')
 qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
 se=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',s,re.M)];ae=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',u,re.M)]
 need(se==ae==t['endpoints']==th,'exact source/audit axiom endpoints')
 need(not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',s),'no proof escape')
 need(P['providers']==plan['providers'],'all129 whole provider rows literal')
 graph={n:p['imports'] for n,p in P['providers'].items()};graph[t['module']]=t['imports']
 need(graph==plan['graph']==json.loads((W/'input/dependency_graph.json').read_bytes()),'complete selected import graph')
 order=P['topological_order']+[t['module']];need(order==plan['topological_order'] and len(set(order))==130,'exact topological order')
 seen=set();roots=set()
 for n in order:
  need(all(d in seen or d in ('Lean','Std') for d in graph[n]),'closed earlier imports '+n);seen.add(n)
 reached=set()
 def reach(n):
  if n in ('Lean','Std'):roots.add(n);return
  if n in reached:return
  reached.add(n)
  for d in graph[n]:reach(d)
 reach(t['module'])
 need(reached==seen and roots=={'Lean','Std'},'all129 suppliers reachable, exact runtime roots')
 actual=dict(existing_accepted_providers=129,targets=1,nodes=130,project_provider_edges=sum(d.startswith('P196.') for n in P['providers'] for d in graph[n]),project_total_edges=sum(d.startswith('P196.') for ds in graph.values() for d in ds))
 need(C['closure']==actual and C['fixed_order']==list(NAMES) and C['fixed_graph_count']==130,'exact context counts')
