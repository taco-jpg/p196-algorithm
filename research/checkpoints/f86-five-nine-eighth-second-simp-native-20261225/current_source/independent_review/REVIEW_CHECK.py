#!/usr/bin/env python3
"""Independent source/data review. No Lean, model, controller or project helper execution."""
import hashlib,json,pathlib,re,sys
ROOT=pathlib.Path(__file__).resolve().parent
I=json.loads((ROOT/'REVIEW_INPUTS.json').read_text())
checks=[]
def ck(name,condition,detail=None):
 checks.append({'name':name,'passed':bool(condition),'detail':detail})
def pins(s):
 b=s.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()}
def j(b,k): return json.loads(b[k])
C=I['current']['bodies']; P=I['prior18']['bodies']; O=I['prior102']['bodies']
srcpath='draft/OuterElevenFiveNineEighthSecondSupport.lean.txt'
auditpath='draft/FullTypeAudit.lean.txt'
S=C[srcpath]; PS=P[srcpath]; OS=O[srcpath]; BASE=O['historical_source/'+srcpath]; A=C[auditpath]
for label,part,n in [('current',I['current'],17),('prior18',I['prior18'],18),('prior102',I['prior102'],102)]:
 bodies=part['bodies']; tree=part['tree']
 rows={x['path']:x for x in tree['tree'] if x['type']=='blob'}
 ck(label+'.complete_count',len(bodies)==n and len(rows)==n and set(bodies)==set(rows))
 ck(label+'.tree_complete',tree.get('truncated') is False)
 for path,body in bodies.items():
  row=rows[path]; p=pins(body)
  ck(label+'.body.'+path,row['sha']==p['git_blob_sha1'] and row['size']==p['bytes'] and row['mode']=='100644',p)
cr=I['current']['commit']; cmp=I['current']['compare']
ck('commit.identity',cr['sha']==I['candidate']['commit'] and cr['commit']['tree']['sha']==I['candidate']['tree'])
ck('commit.sole_parent',[x['sha'] for x in cr['parents']]==[I['candidate']['sole_parent']])
ck('commit.exact_additions',len(cmp['files'])==17 and all(x['status']=='added' and x['filename']==I['candidate']['root']+'/'+x['filename'].split(I['candidate']['root']+'/')[1] for x in cmp['files']))
local={x['path']:x for x in I['current']['local_inventory']}
ck('local.file_set',set(local)==set(C))
for path,b in C.items():
 p=pins(b); q=local[path]
 ck('local.body.'+path,all(q[k]==v for k,v in p.items()) and q['mode']==420 and not q['symlink'])
manifest=j(C,'SOURCE_MANIFEST.json')
ck('manifest.file_set',set(manifest['files'])==set(C)-{'SOURCE_MANIFEST.json'})
for path,q in manifest['files'].items():
 ck('manifest.'+path,all(q[k]==v for k,v in pins(C[path]).items()) and q['mode']=='100644')
d=j(C,'PROOF_DELTA.json'); d1=j(P,'PROOF_DELTA.json'); d0=j(O,'PROOF_DELTA.json')
ck('current_delta.unique',PS.count(d['before'])==1 and S.count(d['after'])==1)
ck('current_delta.forward',PS.replace(d['before'],d['after'],1)==S)
ck('current_delta.inverse',S.replace(d['after'],d['before'],1)==PS)
ck('current_delta.source_pins',all(d['source'][k]==v for k,v in pins(S).items()) and all(d['prior_source'][k]==v for k,v in pins(PS).items()))
ck('prior18.original_copy',C['prior_source/OuterElevenFiveNineEighthSecondSupport.lean.txt']==PS and C['prior_source/SOURCE_MANIFEST.json']==P['SOURCE_MANIFEST.json'])
ck('prior18_delta.forward',OS.count(d1['before'])==1 and OS.replace(d1['before'],d1['after'],1)==PS)
ck('prior18_delta.inverse',PS.count(d1['after'])==1 and PS.replace(d1['after'],d1['before'],1)==OS)
w=BASE
for i,x in enumerate(d0['spans']):
 ck('initial_delta.unique.'+str(i),w.count(x['before'])==1)
 w=w.replace(x['before'],x['after'],1)
 ck('initial_delta.hash.'+str(i),pins(w)['sha256']==x['after_sha256'])
ck('initial_delta.complete_forward',w==OS)
for x in reversed(d0['spans']): w=w.replace(x['after'],x['before'],1)
ck('initial_delta.complete_inverse',w==BASE)
def headers(s): return re.findall(r'^(?:private )?theorem [\s\S]*? := by',s,re.M)
H=headers(S)
ck('headers.count',len(H)==17)
for label,s in [('initial',BASE),('cc566',OS),('39535',PS)]:
 ck('headers.exact.'+label,headers(s)==H)
 ck('definitions.exact.'+label,s[s.index('def SecondEighthPairs'):s.index('private theorem bit_cases')]==S[S.index('def SecondEighthPairs'):S.index('private theorem bit_cases')])
 ck('public_suffix.exact.'+label,s[s.index('theorem actual196_'):]==S[S.index('theorem actual196_'):])
 ck('imports_options.exact.'+label,re.findall(r'^(?:import|open|set_option|namespace|end) .*$',s,re.M)==re.findall(r'^(?:import|open|set_option|namespace|end) .*$',S,re.M))
public=j(C,'PUBLIC_TYPES.json')
name=public['endpoint'].split('.')[-1]
full=S.split('theorem '+name,1)[1].split(' := by',1)[0]
telescope=full.split(' :\n',1)[0]
suffix=S[S.index('theorem actual196_'):]
ck('public.full_type',full==public['full_type'])
ck('public.telescope',telescope==public['public_telescope'])
ck('public.original_19_16',len(re.findall(r'\((\w+)\s*:',telescope))==19 and public['original_binders']==19 and public['original_premises']==16)
ck('public.suffix_pin',len(suffix.encode())==3518 and pins(suffix)['sha256']=='78278970daa8925531c40d854c34ff824f0718454c7a8d40426262da191366da')
ck('public.literal_audit',A.split('example',1)[1].split(' :=\n',1)[0]==public['full_literal_type'])
ck('public.audit_application',public['endpoint']+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hFifth hSixth' in A)
ck('public.audit_all_prior',A==P[auditpath]==O[auditpath]==O['historical_source/'+auditpath])
ck('public.only_conclusion_branch','(columnSum d L 6 = 5 →' in full and 'columnSum d L 6 = 5' not in telescope)
ck('public.only_new_endpoint',len(re.findall(r'^theorem ',S,re.M))==1 and public['new_modules']==1 and public['new_endpoints']==1)
for term in ['sorry','admit','native_decide','unsafe','axiom']:
 ck('source.no_'+term,not re.search(r'\b'+term+r'\b',S))
ck('source.only_accepted_import',re.findall(r'^import (.*)$',S,re.M)==['P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport'])
prior_review=j(O,'historical_source/INDEPENDENT_SOURCE_REVIEW.json')
ck('genuine_prior_review.schema',prior_review['schema']==1 and prior_review['status']=='PASS_UNCOMPILED' and prior_review['source']['sha256']==pins(BASE)['sha256'] and prior_review['audit']['sha256']==pins(A)['sha256'])
ck('genuine_prior_review.types',prior_review['public_telescope']==telescope and prior_review['full_type']==full and prior_review['full_literal_type']==public['full_literal_type'])
u=j(C,'INPUT_BINDINGS38.json'); up=j(P,'INPUT_BINDINGS38.json'); uo=j(O,'INPUT_BINDINGS38.json')
def without_source(q):
 q=json.loads(json.dumps(q));del q['current_target']['source'];return q
ck('inputs.only_target_source_change',without_source(u)==without_source(up)==without_source(uo))
ck('inputs.current_source',u['current_target']['source']==pins(S))
ck('inputs.pending_restoration',u['enabled'] is False and u['pending_current_restoration'] is True and u['no_native_input_admission_fabricated'] is True)
records=u['original37_records']+[u['additional_accepted_component']]
ck('inputs.count_and_unique',len(records)==38 and len({r['module'] for r in records})==38 and u['accepted_inputs']==38)
accepted_prefix='historical_source/reference/accepted_sources/'
for r in records:
 path=accepted_prefix+r['module'].replace('.','/')+'.lean.txt'
 ck('accepted_source.'+r['module'],path in O and pins(O[path])['sha256']==r['source']['sha256'] and pins(O[path])['bytes']==r['source']['bytes'])
ck('accepted_seventh.null_trace_key',u['additional_accepted_component']['trace'] is None and u['additional_accepted_component']['canonical_replay_key'] is None)
ck('accepted_seventh.original_three_stages',len(u['additional_accepted_component']['original_acceptance']['stages'])==3 and all(x['returncode']==0 and x['status']=='passed' for x in u['additional_accepted_component']['original_acceptance']['stages']))
ck('accepted_seventh.object_identity',u['additional_accepted_component']['object']['sha256']=='5334999956f407c3c0d48694b38b89d34018a75f5ef01fa0c3b4359027b873e2')
g=j(C,'EXACT_SOURCE_CLOSURE.json');graph=g['graph'];target=public['module']
ck('closure.all_prior_exact',C['EXACT_SOURCE_CLOSURE.json']==P['EXACT_SOURCE_CLOSURE.json']==O['EXACT_SOURCE_CLOSURE.json'])
ck('closure.counts',len(graph)==39 and g['accepted_inputs']==38 and g['new_modules']==1 and g['new_endpoints']==1 and g['project_edges']==68 and g['Std_edges']==5)
ck('closure.node_set',set(graph)=={r['module'] for r in records}|{target})
project_edges=0;std_edges=0
for module,deps in graph.items():
 source=S if module==target else O[accepted_prefix+module.replace('.','/')+'.lean.txt']
 imports=re.findall(r'^import\s+(\S+)\s*$',source,re.M)
 ck('closure.direct_imports.'+module,imports==deps)
 project_edges+=sum(x in graph for x in deps);std_edges+=sum(x=='Std' for x in deps)
ck('closure.actual_edges',project_edges==68 and std_edges==5)
seen=set()
def visit(n):
 if n in seen:return
 seen.add(n)
 for x in graph[n]:
  if x in graph:visit(x)
visit(target)
ck('closure.reachable',seen==set(graph))
order=g['topological_order'];rank={x:i for i,x in enumerate(order)}
ck('closure.topological',set(order)==set(graph) and all(rank[d]<rank[n] for n,ds in graph.items() for d in ds if d in graph))
ck('calculation_custody.unchanged',C['CALCULATION_CUSTODY.json']==P['CALCULATION_CUSTODY.json']==O['CALCULATION_CUSTODY.json'])
calc=j(O,'historical_source/calculation/RESULT.json')
ck('retained_rows.not_recomputed',calc['assignment_count']==304 and len(calc['rows'])==304 and calc['triple_count']==61 and len(calc['triples'])==61)
pairdef=S.split('def SecondEighthPairs',1)[1].split('def SecondEighthPorts',1)[0]
literal=[]
for part in re.split(r'\(p = ',pairdef)[1:]:
 p=int(re.match(r'\d+',part).group())
 for m in re.finditer(r'x = (\d+)\s*∧\s*\((q = [^()]*)\)',part):
  x=int(m.group(1))
  literal.extend([p,x,int(q)] for q in re.findall(r'q = (\d+)',m.group(2)))
ck('literal_pairs.count',len(literal)==61 and len({tuple(x) for x in literal})==61)
ck('literal_pairs.recorded_exact',sorted(literal)==sorted(calc['triples']))
ck('initial_repair.small_closed_decide','all_goals decide' in S.split('private theorem sixth_ports',1)[1].split('private theorem scalar_second_eighth',1)[0])
scalar=S.split('private theorem scalar_second_eighth',1)[1].split('private theorem actual_growing_adjacent',1)[0]
ck('scalar.substitution_order',re.findall(r'^  subst (\w+)$',scalar,re.M)==['a','y','b','z','c','p','q','k','d','h','v','w'])
ck('scalar.fixed_variable_splits',len(re.findall(r'rcases digit_cases',scalar))==1 and len(re.findall(r'rcases bit_cases',scalar))==4)
ck('scalar.revert_exact','all_goals revert hpCases hCompatible5 hCompatible6' in scalar)
ck('scalar.no_global_simp_or_decide',not re.search(r'\b(simp_all|decide|unfold)\b',scalar))
end=scalar.split('  all_goals simp only [',1)[1].split(']',1)[0]
names=[x.strip() for x in end.split(',')]
expected=['SecondEighthPorts','SecondEighthPairs','Compatible','labelClass','Nat.reduceAdd','Nat.reduceMul','Nat.reduceDiv','Nat.reduceMod','Nat.reduceLT','Nat.reduceLeDiff','Nat.reduceEqDiff','Nat.le_refl','eq_self','ne_eq','true_and','and_true','false_and','and_false','true_or','or_true','false_or','or_false','false_implies','true_implies','implies_true','ite_true','ite_false','not_true_eq_false','not_false_eq_true']
ck('scalar.exact_whitelist',names==expected)
ck('scalar.goal_only',not re.search(r'\bsimp only \[[\s\S]*\]\s+at\b',scalar))
Q=I['primary']['bodies']
for path,body in Q.items():
 ck('primary.pin.'+path,pins(body)==I['primary']['pins'][path])
nat=Q['src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean']
prop=Q['src/Init/SimpLemmas.lean']
for name in expected[4:11]:
 ck('primary.simproc.'+name, bool(re.search(r'builtin_(?:d)?simproc \[simp, seval\]\s+'+name.split('.')[-1]+r'\b',nat)))
ck('primary.Nat.le_refl','attribute [simp] Nat.le_refl' in Q['src/Init/Data/Nat/Basic.lean'])
for name in expected[12:]:
 ck('primary.prop.'+name,bool(re.search(r'\btheorem '+re.escape(name)+r'\b',prop)))
simp=Q['src/Lean/Elab/Tactic/Simp.lean']
ck('primary.simp_builtin_names','Simp.isBuiltinSimproc name' in simp and 'return .simproc name' in simp)
ck('primary.simp_only_clears_sets','let simprocs ← if simpOnly then pure {} else Simp.getSimprocs' in simp and 'simpOnlyBuiltins' in simp)
ck('primary.simp_goal_location','simpLocation ctx simprocs discharge? (expandOptLocation stx[5])' in simp and 'Location.targets hyps simplifyTarget' in simp)
ck('primary.revert_API','evalRevert' in Q['src/Lean/Elab/Tactic/BuiltinTactic.lean'])
basic=O[accepted_prefix+'P196/Actual196NongrowthAdjacency/Basic.lean.txt']
ck('compatibility.definition_exact','def labelClass (x : Nat) : Nat :=' in basic and 'def Compatible (x y : Nat) : Prop :=' in basic and 'instance (x y : Nat) : Decidable (Compatible x y)' in basic)
ck('current_target.still_uncompiled',public['current_compiled_object'] is None and public['current_axioms'] is None and public['current_native_acceptance'] is None)
ck('boundary.no_execution',all(v is False for k,v in I['boundaries'].items() if k!='data_only'))
out={'schema':1,'status':'PASS' if all(x['passed'] for x in checks) else 'FAIL','check_count':len(checks),'passed':sum(x['passed'] for x in checks),'failed':sum(not x['passed'] for x in checks),'checks':checks,'facts':{'current_files':17,'prior18_full_bodies':18,'retained_prior102_full_bodies':102,'official_primary_bodies':len(Q),'source_theorem_headers':17,'original_binders':19,'original_premises':16,'literal_triples':len(literal),'stored_assignments_not_rerun':304,'source_status':'UNCOMPILED'},'execution_boundary':I['boundaries']}
(ROOT/'REVIEW_CHECK_RESULT.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':out['status'],'checks':len(checks),'failed':[x for x in checks if not x['passed']]}))
