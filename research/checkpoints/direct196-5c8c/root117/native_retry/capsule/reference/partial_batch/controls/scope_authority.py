"""Validate the exact three-target minimal union and unchanged full contracts."""
import json,re
def verify_scope(C,P,W,NAMES,imports,target_paths,exact,need):
 need((C['full_theorem_assertions'],C['definition_signatures'],C['definition_body_assertions'],C['axiom_endpoint_count'])==(8,0,0,8),'full8/zero predicates accounting')
 need(C['execution_owner']=='/root' and C['control_author']=='/root/lean_environment' and C['source_authors']=={'P196.Direct196Overflow.BSixEightSevenFourthBound': '/root', 'P196.Direct196Overflow.BTwoEightNineFourthBound': '/root/issue_frontier', 'P196.Direct196Overflow.BOneFiveTenFourthLowerBound': '/root/issue_frontier'},'execution/control/source roles')
 need(C['source_peer_authors']==['/root/lean_environment/retained169_scope_check','/root'],'original distinct source peer roles')
 for x in C['source_packet_maps']+C['source_peers']+C['source_packet_payloads']+C['source_peer_payloads']:exact((W/x['relative_path']).read_bytes(),x)
 from source_peer import verify_source_peers
 verify_source_peers(C,W,exact,need)
 seen=set();graph={}
 for n in P['topological_order']:
  ds=P['providers'][n]['imports'];need(n not in seen and all(d in seen or d in ('Std','Lean') for d in ds),'accepted provider topological order');seen.add(n);graph[n]=ds
 for t in C['targets']:
  author=json.loads((W/t['source_plan_path']).read_bytes());source,audit=target_paths(t);src=source.read_bytes();aud=audit.read_bytes();exact(src,t['source']);exact(aud,t['audit'])
  need(imports(src)==t['imports']==author['target']['imports'] and all(d in seen or d in ('Std','Lean') for d in t['imports']) and imports(aud)==[t['module']],'exact target and audit imports in sequential order')
  ns='Direct196Overflow.'+t['module'].rsplit('.',1)[1]
  need(re.findall(r'^namespace (.+)$',src.decode(),re.M)==[ns] and re.findall(r'^end (.+)$',src.decode(),re.M)==[ns],'target namespace inventory')
  theorem=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
  qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
  inline=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)];eps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)]
  need(inline==eps==theorem+defs==t['endpoints']==t['source_endpoints'] and theorem==t['theorem_endpoints'] and defs==t['definition_endpoints'],'whole theorem/predicate endpoint inventory')
  need(len(theorem)==t['full_theorem_assertions'] and len(defs)==t['definition_signatures']==t['definition_body_assertions'],'per-target theorem/predicate counts')
  checked=[qualify(x) for x in re.findall(r'#check\s*\(\s*([A-Za-z0-9_.]+)\s*:',aud.decode())]
  examples=['Direct196Overflow.'+x if x.startswith(ns.rsplit('.',1)[1]+'.') else qualify(x) for x in re.findall(r':=\s*\n\s*([A-Za-z0-9_.]+)\b',aud.decode())]
  if t['audit_form']=='full_type_checks':
   need(t['short'] in ('late1213','early1213') and checked==theorem and defs==[] and len(re.findall(r'^#check\b',aud.decode(),re.M))==len(theorem) and not re.search(r'^example\b',aud.decode(),re.M),'whole theorem #check audit inventory')
  else:
   need(checked==defs and examples==theorem and len(re.findall(r'^#check\b',aud.decode(),re.M))==len(defs) and len(re.findall(r'^example\b',aud.decode(),re.M))==len(theorem)+len(defs) and len(re.findall(r':=\s*rfl\b',aud.decode()))==len(defs),'whole theorem examples and predicate signature/body audits')
  need(not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b',src),'forbidden proof construct')
  need(t['module'] not in graph,'new target distinct from accepted providers');graph[t['module']]=t['imports'];seen.add(t['module'])
 needed=set();roots=set()
 def visit(n):
  if n in ('Std','Lean'):roots.add(n);return
  if n in needed:return
  need(n in graph,'all transitive imports resolved');needed.add(n)
  for d in graph[n]:visit(d)
 for n in NAMES:visit(n)
 need(needed==seen==set(graph) and len(graph)==127 and roots=={'Lean','Std'},'minimal124/127 source union')
 need(C['fixed_order']==list(NAMES) and C['fixed_graph_count']==127,'fixed sequential order')
 need(json.loads((W/'input/dependency_graph.json').read_bytes())==graph,'whole source graph literal')
 exact((W/'input/source_graph_plan.json').read_bytes(),C['source_graph_plan']);p=json.loads((W/'input/source_graph_plan.json').read_bytes())
 need(p['graph']==graph and p['provider_order']==P['topological_order'] and p['target_order']==list(NAMES) and p['standard_runtime_roots']==['Lean','Std'] and p['provider_count']==124 and p['node_count']==127,'complete minimal union plan')
