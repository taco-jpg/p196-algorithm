from pathlib import Path
import ast,hashlib,json,re
R=Path('/workspace/scratch/e102c19e4b8e/repair018_f19');O=R/'history/f19';N=R/'current';REL=Path('lean/P196/FoldedDFAMonitor/Native22Refutation');FILE='SavedRupRemaining19848_19909.lean';P='Agent104.DFASafety.Native22Refutation.RupComposition'
h=lambda b:hashlib.sha256(b).hexdigest();sha=lambda p:h(Path(p).read_bytes());load=lambda p:json.loads(Path(p).read_text());checks=[]
def ck(n,v):
 checks.append(n)
 if not v:raise ValueError(n)
def blocks(t):return {m[1]:m[0] for m in re.finditer(r'^namespace (\S+)\n[\s\S]*?^end \1(?=\n|$)',t,re.M)}
def decls(t):
 result={}
 for m in re.finditer(r'^(def|theorem) (\w+)\b',t,re.M):
  tail=t[m.start():];stop=re.search(r'\n(?:private |def |theorem |#print |end )',tail);s=tail[:stop.start()] if stop else tail;head,body=s.split(':=',1);result[m[2]]=(m[1],head,body,s)
 return result
old=(O/REL/FILE).read_text();new=(N/REL/FILE).read_text();ob,nb=blocks(old),blocks(new)
ck('old pin',sha(O/REL/FILE)=='f19f53de51cd5ba934234cc0dfb975c09b380b5e2f06bcb6fe0f3fcee4bac499');ck('new pin',sha(N/REL/FILE)=='5538ee9d7670c4f2fc85ec1f3c0f33b6162f26a1191e7fc6d089644cb7883edb');ck('23 same namespaces',list(ob)==list(nb) and len(ob)==23)
ck('same imports',re.findall(r'^import .*$',old,re.M)==re.findall(r'^import .*$',new,re.M));modified=[];statements=[];defs=0;expected=old
def proof(names):
 terms=['sortedFormula','sortedClause','CNF.relabel','CNF.Clause.relabel','negUnits','rename','localFormula','savedHints','savedLearned']+names+['SavedStep19853Direct.'+n for n in ['localFormula','savedHints','savedLearned']+[f'hint{i:03d}' for i in range(46)]]+['List.mergeSort','List.merge']
 return 'by\n'+'\n'.join(('  simp [' if i==0 else '    ')+', '.join(terms[i:i+3])+('] <;> decide +kernel' if i+3>=len(terms) else ',') for i in range(0,len(terms),3))
helper='    rw [clause_eval_of_perm a (List.mergeSort_perm c _), ih]\n'
for ns in ob:
 od,nd=decls(ob[ns]),decls(nb[ns]);ck('inventory '+ns,list(od)==list(nd))
 for name in od:
  a,b=od[name],nd[name];ck('statement '+ns+'.'+name,a[1]==b[1])
  if a[0]=='def':defs+=1;ck('definition '+ns+'.'+name,a[3]==b[3]);continue
  statements.append((ns+'.'+name,a[1]))
  if a[3]==b[3]:continue
  modified.append(ns+'.'+name)
  if ns.endswith('.ClausePermutationTransport'):
   ck('helper exact insertion',name=='sortedFormula_eval' and a[3].replace(helper,'    unfold sortedClause\n'+helper)==b[3])
  else:
   sid=int(re.fullmatch(re.escape(P)+r'\.SavedStep(\d+)Direct',ns)[1]);ck('permutation endpoint',sid in range(19898,19910) and name=='localFormula_relabel_perm');ck('old decide',a[2].strip()=='by\n  decide +kernel')
   names=[n for n,d in nd.items() if re.fullmatch(r'hint\d+',n) and d[0]=='def'];ck('46 target hints',names==[f'hint{i:03d}' for i in range(46)]);ck('exact simp proof',b[2].strip()==proof(names))
 expected=expected.replace(ob[ns],nb[ns])
ck('outside bytes unchanged',expected==new);ck('13 proof bodies',set(modified)=={P+'.ClausePermutationTransport.sortedFormula_eval'}|{P+f'.SavedStep{i}Direct.localFormula_relabel_perm' for i in range(19898,19910)});ck('83 statements',len(statements)==83)
ck('no bypass',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|ofReduceBool)\b|#eval|decide\s+\+native',new))
p=load(N/'verification_plan.json');op=load(O/'verification_plan.json');m=p['modules'][0];om=op['modules'][0]
ck('plan pin',sha(N/'verification_plan.json')=='ccdc3c4273cc5db4ef67619eea2a1f50e5e7f809dcbc593970f448f2621f5fb0');ck('installation plan bytes',(N/'verification_plan.json').read_bytes()==(N/'data/generation_remaining_combined.json').read_bytes())
for k in ['module','path','kind','saved_actions','representative_saved_ids','endpoints','imports','steps','status']:ck('plan '+k,m[k]==om[k])
ck('one module/83 endpoints',len(p['modules'])==1 and len(m['endpoints'])==len(set(m['endpoints']))==83);ck('actual endpoints',m['endpoints']==[name for name,head in statements]);ck('source plan actual pin',m['source_sha256']==sha(N/REL/FILE) and m['source_bytes']==len(new.encode()));ck('uncompiled status',p['status']==m['status']=='GENERATED_UNCOMPILED')
bm=load(N/'body_equality_report.json');raw=new.encode()
for b in bm['body_bindings']:
 path=Path(b['source_path']);seg=raw[b['combined_start_byte']:b['combined_end_byte_exclusive']]
 ck('standalone hash '+b['module'],sha(path)==b['source_sha256']);ck('body hash/offset '+b['module'],len(seg)==b['body_bytes'] and h(seg)==b['body_sha256']);ck('standalone body bytes '+b['module'],seg in path.read_bytes())
ck('23 complete bindings',len(bm['body_bindings'])==23 and bm['endpoint_count']==83 and bm['accepted_targets_included']==[])
plans=['generation_internal_split.json','generation_literal.json','generation_external19600_19665.json','generation_permutation.json'];standalone=[];changed=[]
for plan in plans:
 d=load(N/'data'/plan)
 for x in d['modules']:
  path=N/x['path'];ck('union source pin '+x['module'],sha(path)==x['source_sha256'] and path.stat().st_size==x['source_bytes']);standalone.append(x)
  if path.read_bytes()!=(O/x['path']).read_bytes():changed.append(x['module'])
ck('65 standalone presentations',len(standalone)==65 and len({e for x in standalone for e in x['endpoints']})==201)
ck('only13 changed standalone sources',set(changed)=={'P196.FoldedDFAMonitor.Native22Refutation.SavedRupClausePermutationTransport'}|{f'P196.FoldedDFAMonitor.Native22Refutation.SavedRupPermutationTransport{i}' for i in range(19898,19910)})
ck('accepted42 plan unchanged',(N/'data/generation_internal_split.json').read_bytes()==(O/'data/generation_internal_split.json').read_bytes())
for x in p['input_plans']:ck('input plan hash',sha(x['path'])==x['sha256'])
go=(O/'generate_permutation_transports.py').read_text();gn=(N/'generate_permutation_transports.py').read_text();ast.parse(go);ast.parse(gn);start=gn.index('def permutation_proof_lines(');end=gn.index('def main():',start)
reverse=(gn[:start]+gn[end:]).replace('*permutation_proof_lines(steps[sid],steps[19853])',"'  decide +kernel'")
ck('generator only adds proof renderer and call',reverse==go)
ck('generator plan pin',load(N/'data/generation_permutation.json')['generator_sha256']==sha(N/'generate_permutation_transports.py'))
for f in ['combine_pending.py','generate_sources.py','generate_transports.py','generate_split_transports.py','donor_direct.py']:ck('other generator unchanged '+f,(N/f).read_bytes()==(O/f).read_bytes())
ao=(O/'publication/aggregate_acceptance.py').read_text();an=(N/'publication/aggregate_acceptance.py').read_text();ast.parse(ao);ast.parse(an)
ck('aggregator only changes exact hash/byte constants',ao.replace('f19f53de51cd5ba934234cc0dfb975c09b380b5e2f06bcb6fe0f3fcee4bac499','5538ee9d7670c4f2fc85ec1f3c0f33b6162f26a1191e7fc6d089644cb7883edb').replace('combined["source_bytes"] == 128891','combined["source_bytes"] == 155255')==an)
ck('runner unchanged',(N/'verify_bundle.py').read_bytes()==(O/'verify_bundle.py').read_bytes() and sha(N/'verify_bundle.py')=='741973f699698796d727a7ea3b321fb201d8409d8ccd905f95a3af2f4321fef2')
ck('combined emitter source pin',p['generator_sha256']==sha(N/'combine_pending.py'))
sourcebase=Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/src/lean')
primary=[]
for rel in ['Init/Data/List/Sort/Basic.lean','Init/Data/List/Sort/Lemmas.lean','Init/Data/List/Perm.lean','Init/Tactics.lean','Lean/Elab/Tactic/ElabTerm.lean','Std/Sat/CNF/Relabel.lean']:
 path=sourcebase/rel;primary.append({'path':str(path),'sha256':sha(path)})
report={'schema':'p196-r31-native018-equation-repair-independent-review-v1','status':'SOURCE_DELTA_PASS_UNCOMPILED_NOT_INSTALLED','candidate':{'path':str(N/REL/FILE),'sha256':sha(N/REL/FILE),'bytes':len(new.encode()),'plan_path':str(N/'verification_plan.json'),'plan_sha256':sha(N/'verification_plan.json'),'endpoint_count':83},'old_source_sha256':sha(O/REL/FILE),'minimal_delta_sha256':sha(R/'minimal_delta.json'),'body_map_sha256':sha(N/'body_equality_report.json'),'review_script':{'path':str(Path(__file__).resolve()),'sha256':sha(__file__)},'mathematical_delta':{'changed_theorem_bodies':modified,'unchanged_definition_count':defs,'endpoint_statements_byte_identical':True,'literal_clauses_renamings_and_sort_definitions_unchanged':True,'other_ten_action_bodies_unchanged':True,'other_four_helper_proofs_unchanged':True,'new_imports':[]},'reproduction_checks':{'standalone_sources':65,'changed_standalone_sources':changed,'unchanged_standalone_sources':52,'combined_namespace_bodies':23,'generator_changes_limited_to_proof_text':True,'generator_sha256':sha(N/'generate_permutation_transports.py'),'combined_emitter_unchanged':True,'aggregator_changes_only_source_pin_and_size':True,'aggregator_sha256':sha(N/'publication/aggregate_acceptance.py'),'runner_sha256':sha(N/'verify_bundle.py')},'proof_mechanism':['The helper explicitly unfolds sortedClause before applying the existing mergeSort permutation-evaluation equality.','Each of the twelve concrete proofs exposes its 46 target hints 和 the 46 accepted19853 hints, raw formulas, rename 和 negated units.','simp uses existing mergeSort/merge equation theorems 和 imported splitInTwo/list simplification lemmas. The final decide +kernel is retained for the normalized concrete List.Perm proposition.','These tactics produce ordinary proof terms for kernel checking. This review does not establish that elaboration or bounded compilation will succeed.'],'primary_sources':primary,'check_count':len(checks),'defects':[],'scope':{'native_invocations':0,'generator_or_aggregator_executions':0,'active_bundle_mutations':0,'newly_accepted_actions':0,'prior_accepted_actions_unchanged':42,'prior_accepted_endpoints_unchanged':118,'failed_attempt_preservation_index_sha256':'922e6512dcde592daf4591bd4c23fca6b38ede51906e06db832ed6d5474ab660','failed_sorryAx_output_accepted':False,'required_gate':'Root must install exact reviewed files, verify preservation guards, then run the full module compile/replay/imported audit under active018. No success claim is made here.'}}
out=R/'independent_review.json';out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n');print(json.dumps({'status':report['status'],'path':str(out),'sha256':sha(out),'checks':len(checks),'unchanged_definitions':defs,'changed_proofs':len(modified)},ensure_ascii=False))
