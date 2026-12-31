"""Complete selected source/type/predicate contracts and minimal128/131 union."""
import json,re
def verify_scope(C,P,W,NAMES,imports,target_paths,exact,need):
 need((C['full_theorem_assertions'],C['definition_signatures'],C['definition_body_assertions'],C['axiom_endpoint_count'])==(7,1,1,8),'full7 and one complete predicate')
 need(C['execution_owner']==C['control_author']=='/root/lean_environment','sole invocation owner')
 from source_peer import verify_source_peers
 verify_source_peers(C,W,exact,need)
 graph={};seen=set()
 for n in P['topological_order']:
  ds=P['providers'][n]['imports'];need(n not in seen and all(d in seen or d in ('Std','Lean') for d in ds),'provider topological order');graph[n]=ds;seen.add(n)
 for t in C['targets']:
  plan=json.loads((W/t['source_plan_path']).read_bytes());a=plan['target'];source,audit=target_paths(t);src=source.read_bytes();aud=audit.read_bytes();exact(src,t['source']);exact(aud,t['audit'])
  need(imports(src)==a['imports']==t['imports'] and imports(aud)==[t['module']],'complete source/audit imports')
  ns='Direct196Overflow.'+t['module'].rsplit('.',1)[1]
  need(re.findall(r'^namespace (.+)$',src.decode(),re.M)==[ns] and re.findall(r'^end (.+)$',src.decode(),re.M)==[ns],'exact target namespace')
  th=[ns+'.'+n for n in re.findall(r'^theorem (\w+)',src.decode(),re.M)];defs=[ns+'.'+n for n in re.findall(r'^def (\w+)',src.decode(),re.M)]
  need(th==t['theorem_endpoints'] and defs==t['definition_endpoints'],'complete public inventory')
  qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
  sourceeps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)]
  auditeps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)]
  need(sourceeps==auditeps==t['endpoints']==a['axiom_endpoints'] and set(th+defs)==set(sourceeps),'literal original print order and all endpoints')
  need(len(re.findall(r'^example\b',aud.decode(),re.M))==len(th)+2*len(defs),'full theorem and predicate signature/body examples')
  compact=lambda s:re.sub(r'\s+','',s)
  for x in a['theorem_endpoints']:
   raw=x['raw_type'];name=x['name'].rsplit('.',1)[1]
   found=re.search(r'^theorem '+re.escape(name)+r'(.*?)\s*:=',src.decode(),re.M|re.S);need(found is not None and compact(found[1])==compact(raw),'whole public theorem header '+name)
   need(compact('example'+raw+':=') in compact(aud.decode()),'complete caller type '+name)
  for x in a['definition_endpoints']:
   need(compact(x['raw_body']) in compact(src.decode()) and compact(x['raw_body']) in compact(aud.decode()),'literal full predicate body')
   need(':= rfl' in aud.decode() and compact(x['signature']) in compact(aud.decode()),'predicate signature and rfl body')
  need(not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b',src),'forbidden proof construct')
  need(all(x in seen or x in ('Std','Lean') for x in t['imports']),'all current imports accepted')
  need(t['module'] not in seen,'new target not already accepted');seen.add(t['module']);graph[t['module']]=t['imports']
 reached=set();roots=set()
 def visit(n):
  if n in ('Std','Lean'):roots.add(n);return
  if n in reached:return
  need(n in graph,'no missing import');reached.add(n)
  for d in graph[n]:visit(d)
 for n in NAMES:visit(n)
 need(reached==seen==set(graph) and len(graph)==131 and len(P['providers'])==128 and roots=={'Std','Lean'},'minimal128/131 union')
 actual_closure=dict(existing_accepted_providers=len(P['providers']),targets=len(NAMES),nodes=len(graph),project_provider_edges=sum(d.startswith('P196.') for n in P['providers'] for d in graph[n]),project_total_edges=sum(d.startswith('P196.') for ds in graph.values() for d in ds))
 need(C['closure']==actual_closure,'current closure declaration equals actual graph')
 need(C['fixed_order']==list(NAMES) and C['fixed_graph_count']==131,'fixed independent order')
 need(json.loads((W/'input/dependency_graph.json').read_bytes())==graph,'whole actual dependency graph')
 p=json.loads((W/'input/source_graph_plan.json').read_bytes());need(p['graph']==graph and p['provider_order']==P['topological_order'] and p['target_order']==list(NAMES),'literal graph plan')
