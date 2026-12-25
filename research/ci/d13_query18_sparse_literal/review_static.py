from pathlib import Path
import ast,hashlib,json,re,yaml
r=Path(__file__).parent;b=r.parent/'baseline';checks=[]
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def j(p):return json.loads(p.read_text())
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
p=j(r/'source_pins_chain.json');old=j(b/'source_pins_chain.json');ctx=j(r/'accepted_context287.json');ctx286=j(r.parent/'ACCEPTED_CONTEXT286.json');plan=j(r/'COPY_PLAN.json')
m='P196.UniformSixRelaxationProbe.FourSixEighteenProductCycle';lit='P196.UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle';t=p['targets'][m]
ck('canonical caller status',p['status']=='PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT')
ck('one new target',p['target_order']==[m] and set(p['targets'])=={m})
ck('287/754/755/175/14 counts',(len(p['modules']),len(ctx['files']),len(p['files']),p['target_reachable_project_dependency_count'],len(t['endpoints']))==(287,754,755,175,14))
ck('same context modules',p['modules']==ctx['modules'])
for k,v in ctx286['modules'].items():ck('preserve286:'+k,ctx['modules'][k]==v)
for k,v in ctx286['files'].items():ck('preserve752:'+k,ctx['files'][k]==v)
ck('Literal17 sole addition',set(ctx['modules'])-set(ctx286['modules'])=={lit})
for k,v in old['public_files'].items():ck('old public:'+k,p['public_files'][k]==v)
ck('old caller exact',h(b/'source_pins_chain.json')==plan['base_caller']['sha256'])
ck('old helper exact',h(b/'restore_accepted281.py')==plan['base_wrapper']['sha256'])
ck('old five-source staging exact',p['historical_native05_target_order']==old['target_order'] and p['historical_native05_targets']==old['targets'])
ck('old caller binding exact',p['base281_plan']==plan['base_caller'])
ck('old helper/context bindings',p['base281_restoration_helper']==old['restoration_helper'] and p['base281_context']==old['accepted_context'])
src=(r/'FourSixEighteenProductCycle.lean').read_text();audit=(r/'AUDIT.lean').read_text();fr=j(r/'ACTUAL_FORMATTER_SOURCE07_RESULT.json')
ck('first formatter exact source/audit',fr['source']==src and fr['audit']==audit)
ck('source hash',h(r/'FourSixEighteenProductCycle.lean')==t['source_sha256']=='1001678a2ba2eb5fb15de3d430024662ef9b065e10707d49489bd2e9c762bc83')
ck('source size',(r/'FourSixEighteenProductCycle.lean').stat().st_size==t['source_bytes']==46062)
ck('audit hash',h(r/'AUDIT.lean')=='517611a091140750e7bc10f2bf16d93b2abce5a2d3d8be96cc7bade0a173543d')
imps=re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',src,re.M)
ck('exact imports',imps==t['imports'])
for x in imps:ck('accepted direct import:'+x,x in ctx['modules'])
names=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src,re.M);ns=t['audit_namespace']
names=[x if x.startswith(ns+'.') else ns+'.'+x for x in names]
ck('all14 source selectors',names==t['endpoints'] and len(names)==14)
ck('frozen generated audit equality',audit=='import '+m+'\n'+''.join('#print axioms '+x+'\n' for x in names))
seen=set()
def visit(x):
 if x in seen:return
 ck('accepted closure:'+x,x in ctx['modules']);seen.add(x)
 for y in ctx['modules'][x]['imports']:
  if y.startswith('P196.'):visit(y)
for x in imps:visit(x)
ck('exact175 closure',sorted(seen)==p['target_reachable_project_dependencies']==j(r/'IMPORT_CLOSURE.json')['accepted_modules'])
trees={}
for n in ['restore_accepted287.py','gate.py','make_report.py','publish_lane.py']:
 trees[n]=ast.parse((r/n).read_text());ck('AST:'+n,True)
oldtree=ast.parse((b/'gate.py').read_text())
def assigns(tree):
 out={}
 for n in tree.body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
   try:out[n.targets[0].id]=ast.literal_eval(n.value)
   except (ValueError,TypeError):pass
 return out
g=assigns(trees['gate.py'])
for key,want in [('TARGET_SOURCE_PINS',{m:t['source_sha256']}),('TARGET_ENDPOINTS',{m:names}),('TARGET_AUDIT_NAMESPACES',{m:ns}),('LANE_TARGETS',{'chain':[m]})]:ck('gate map:'+key,g[key]==want)
ck('gate context hash',g['CONTEXT_SHA']==h(r/'accepted_context287.json')==p['accepted_context']['sha256'])
ck('gate digest',p['controller_sha256']==h(r/'gate.py'))
for n in ['sha','utc','atomic','query','imports','run','audit_axioms','download_pinned_artifact','verify_input_files','run_targets']:
 a=next(x for x in trees['gate.py'].body if isinstance(x,ast.FunctionDef) and x.name==n)
 z=next(x for x in oldtree.body if isinstance(x,ast.FunctionDef) and x.name==n)
 ck('unchanged proof routine:'+n,ast.get_source_segment((r/'gate.py').read_text(),a)==ast.get_source_segment((b/'gate.py').read_text(),z))
def val(s):return s[s.index("    for group in c['accepted_after"):s.index('    assert set(recovered) == ADDED')]
a=val((r/'restore_accepted287.py').read_text());z=val((b/'restore_accepted281.py').read_text())
ck('unchanged8534 validator except key',len(z.encode())==8534 and a==z.replace('accepted_after275_groups','accepted_after281_groups'))
wf=yaml.load((r/'workflow.yml').read_text(),Loader=yaml.BaseLoader);v=wf['jobs']['verify']
ck('workflow branch',wf['on']['push']['branches']==[p['branch']] and v['env']['EXPECTED_BRANCH']==p['branch'])
ck('workflow caller',v['strategy']['matrix']['include']==[{'lane':'chain','pins':h(r/'source_pins_chain.json')}])
ck('workflow original limits',v['timeout-minutes']=='165' and v['env']['LEAN_NUM_THREADS']=='1')
first=next(x for x in v['steps'] if x.get('name')=='Verify all frozen inputs before restoration')['run']
for n in ['make_report.py','publish_lane.py','CONTROLLER_DELTA.json']:
 expected=re.search(r'assert digest\(root/"'+re.escape(n)+r'"\)=="([0-9a-f]{64})"',first).group(1)
 ck('direct workflow hash:'+n,expected==h(r/n))
step=next(x for x in v['steps'] if x.get('name')=='Verify only the new Query18 literal')
ck('native original limits',step['timeout-minutes']=='155' and 'ulimit -v 8388608' in step['run'])
roots=set()
def collect(x):
 if isinstance(x,dict):
  if isinstance(x.get('original_output'),str):roots.add(x['original_output'])
  for a in x.values():collect(a)
 elif isinstance(x,list):
  for a in x:collect(a)
collect(p)
ck('new output isolated','/home/runner/work/_temp/d13-query18-sparse-literal-chain' not in roots)
for n in ['gate.py','make_report.py','publish_lane.py','workflow.yml']:ck('consistent output:'+n,'d13-query18-sparse-literal-' in (r/n).read_text())
for group in p['accepted_after281_groups']:
 ck('group master pin:'+group['label'],group['records']['strict-object-verification.json']['sha256']==group['master_sha256'])
 for name in group['modules']:
  row=ctx['modules'][name];pair=group['pairs'][name]
  ck('group source:'+name,pair['source']['sha256']==row['source_sha256'])
  ck('group object:'+name,pair['object_sha256']==row['object_sha256'] and pair['object_bytes']==row['object_bytes'])
  ck('original provenance:'+name,row['provenance']['source_commit']==group['original_source_commit'] and row['provenance']['receipt_commit']==group['original_receipt_commit'] and row['provenance']['master_status']==group['original_master_status'])
ck('failed Literal17 master preserved',p['accepted_after281_groups'][1]['original_master_status']=='failed' and p['accepted_after281_groups'][1]['modules']==[lit])
for k,pin in p['public_files'].items():ck('safe public:'+k,not Path(k).is_absolute() and '..' not in Path(k).parts and len(pin['sha256'])==64 and isinstance(pin['bytes'],int))
for k in ['dependency_compilation_permitted','dependency_replay_repeated','main_mutation_permitted']:ck('prohibited:'+k,p[k] is False)
out={'schema':'p196.query18-literal-native-static-review.v1','status':'PASS','count':len(checks),'checks':checks,'counts':plan['counts'],'original_roots_preserved':sorted(roots),'operations':{'helper_calls':0,'proof_calls':0,'decoder_calls':0,'query_calls':0,'formatter_calls':0,'ref_updates':0}}
(r/'STATIC_REVIEW.json').write_text(json.dumps(out,indent=2)+'\n')
(r/'PARSE_ONLY.json').write_text(json.dumps({'status':'AST_YAML_SYNTAX_ONLY_PASS','python_files':4,'yaml_files':1,'runtime_imports':0,'proof_calls':0},indent=2)+'\n')
print(json.dumps({'status':'PASS','checks':len(checks),'counts':plan['counts']}))
