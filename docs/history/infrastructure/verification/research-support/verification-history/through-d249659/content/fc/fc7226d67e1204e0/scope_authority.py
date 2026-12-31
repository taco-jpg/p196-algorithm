"""Complete unchanged three-target API and exact minimal132/135 dependency graph."""
import json,re
def verify_scope(C,P,W,NAMES,imports,target_paths,exact,need):
 need((C['full_theorem_assertions'],C['definition_signatures'],C['definition_body_assertions'],C['axiom_endpoint_count'])==(3,3,3,6),'full3 plus three complete predicates')
 need(C['execution_owner']==C['control_author']=='/root/lean_environment','sole invocation owner')
 from source_peer import verify_source_peers
 verify_source_peers(C,W,exact,need)
 inventory=json.loads((W/'input/dependency_intake/inventory.json').read_bytes())
 need(inventory['passed']==3259 and inventory['failed']==0 and inventory['source_plan_bytes_unchanged'] is True,'completed dependency intake without source-plan edits')
 graph={};seen=set()
 for n in P['topological_order']:
  ds=P['providers'][n]['imports'];need(n not in seen and all(d in seen or d in ('Std','Lean') for d in ds),'provider topological order')
  graph[n]=ds;seen.add(n)
 compact=lambda x:re.sub(r'\s+','',x)
 for t in C['targets']:
  b=(W/t['source_plan_path']).read_bytes();exact(b,t['plan']);plan=json.loads(b);a=plan['target'];source,audit=target_paths(t)
  src=source.read_bytes();aud=audit.read_bytes();exact(src,t['source']);exact(aud,t['audit']);s=src.decode();u=aud.decode()
  need(a['module']==t['module'] and imports(src)==a['imports']==t['imports'] and imports(aud)==[t['module']],'complete unchanged target and audit imports')
  ns='Direct196Overflow.'+t['module'].rsplit('.',1)[1]
  need(re.findall(r'^namespace (.+)$',s,re.M)==[ns] and re.findall(r'^end (.+)$',s,re.M)==[ns],'exact target namespace')
  th=[ns+'.'+n for n in re.findall(r'^theorem (\w+)',s,re.M)];defs=[ns+'.'+n for n in re.findall(r'^def (\w+)',s,re.M)]
  need(th==t['theorem_endpoints'] and defs==t['definition_endpoints'] and len(th)==len(defs)==1,'complete public inventory one theorem and one predicate')
  qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
  sourceeps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',s,re.M)]
  auditeps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',u,re.M)]
  need(sourceeps==auditeps==t['endpoints'] and set(th+defs)==set(sourceeps),'literal print order and complete endpoints')
  if t['short']=='generic15915':
   contracts=json.loads((W/'input/public_contracts/generic15915.json').read_bytes())
   theorem_rows=[dict(name=th[0],raw_type=contracts['header'])]
   definition_rows=[dict(name=defs[0],signature='Nat → Nat → (Nat → Nat) → Prop',raw_body=contracts['rhs'])]
   need(a['theorem_endpoints']==th and a['definition_endpoints']==defs and a['full_theorem_count']==a['definition_count']==1,'original generic contract schema preserved')
   need(len(re.findall(r'^example\b',u,re.M))==2 and len(re.findall(r'^#check\b',u,re.M))==1,'generic full type plus predicate signature and body')
   need(compact('#check ('+defs[0].rsplit('.',1)[1]+' : Nat → Nat → (Nat → Nat) → Prop)') in compact(u),'generic exact predicate signature check')
  else:
   theorem_rows=a['theorem_endpoints'];definition_rows=a['definition_endpoints']
   need(sourceeps==a['axiom_endpoints'] and len(re.findall(r'^example\b',u,re.M))==3,'literal one full theorem and two predicate examples')
  for x in theorem_rows:
   name=x['name'].rsplit('.',1)[1];found=re.search(r'^theorem '+re.escape(name)+r'(.*?)\s*:=',s,re.M|re.S)
   need(found is not None and compact(found[1])==compact(x['raw_type']),'entire public theorem type '+name)
   need(compact('example'+x['raw_type']+':=') in compact(u),'entire caller example '+name)
  for x in definition_rows:
   name=x['name'].rsplit('.',1)[1]
   match=re.search(r'^def '+re.escape(name)+r'[^\n]*:=\n(.*?)(?=\n(?:theorem |#print ))',s,re.M|re.S)
   need(match is not None and compact(match[1])==compact(x['raw_body']),'entire selected predicate definition')
   need(compact(x['raw_body']) in compact(u) and ':= rfl' in u and compact(x['signature']) in compact(u),'literal full predicate body and signature in audit')
  need(not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b',src),'no forbidden proof construct')
  need(all(x in seen or x in ('Std','Lean') for x in t['imports']),'imports are existing suppliers or earlier fixed targets')
  need(t['module'] not in seen,'new target not already accepted')
  graph[t['module']]=t['imports'];seen.add(t['module'])
  for n,row in plan['providers'].items():
   need(n in graph or n in P['providers'],'every frozen source-plan provider is available')
   need(set(x for x in plan['graph'][n] if x.startswith('P196.'))==set(x for x in row['imports'] if x.startswith('P196.')),'frozen graph retains exact project dependency edges')
 reached=set();roots=set()
 def visit(n):
  if n in ('Std','Lean'):roots.add(n);return
  if n in reached:return
  need(n in graph,'no missing current import');reached.add(n)
  for d in graph[n]:visit(d)
 for n in NAMES:visit(n)
 need(reached==seen==set(graph) and len(graph)==135 and len(P['providers'])==132 and roots=={'Std','Lean'},'minimal132 providers and135 nodes')
 actual=dict(existing_accepted_providers=len(P['providers']),targets=len(NAMES),nodes=len(graph),project_provider_edges=sum(d.startswith('P196.') for n in P['providers'] for d in graph[n]),project_total_edges=sum(d.startswith('P196.') for ds in graph.values() for d in ds))
 need(C['closure']==actual==dict(existing_accepted_providers=132,targets=3,nodes=135,project_provider_edges=204,project_total_edges=210),'current closure equals exact import graph')
 need(C['fixed_order']==list(NAMES) and C['fixed_graph_count']==135,'fixed three-target order')
 need(graph==json.loads((W/'input/dependency_graph.json').read_bytes())==inventory['canonical_import_graph'],'whole independently recorded actual graph')
 p=json.loads((W/'input/source_graph_plan.json').read_bytes())
 need(p['graph']==graph and p['provider_order']==P['topological_order'] and p['target_order']==list(NAMES),'whole current graph plan')
 need(C['terminal_exclusion_claimed'] is False and inventory['terminal_exclusion']['provided_by_these_four'] is False,'three history results do not claim a terminal exclusion')
