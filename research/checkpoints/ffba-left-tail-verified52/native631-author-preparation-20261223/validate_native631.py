"""Static data and source-shape checks only; no subject imports or execution."""
from common import *
import ast
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)})
 require(v,n)
spec=read_json(ROOT/'provider/copy630_spec.json');plan=read_json(ROOT/'controls/target_plan.json')
provider=text(ROOT/'provider/copy_original630_selected300.py');old_provider=text(OLD/'provider/copy_original629_selected294.py')
harness=text(ROOT/'controls/run_new_targets.py');runtime=text(ROOT/'controls/restore_runtime36.py');workflow=text(ROOT/'controls/workflow.template.yml.txt')
for folder,n in [('provider','copy_original630_selected300.py'),*[("controls",n) for n in ['run_new_targets.py','restore_runtime36.py','validate_static.py','trusted_build.py','install_runtime36.py','historical_inventory_downloader.py']]]:
 ast.parse(text(ROOT/folder/n));ck('AST parse only:'+n,True)
ck('Current635 core literal',text(ROOT/'controls/core635.json')==CORE_TEXT)
ck('Root scope literal',text(ROOT/'controls/root_authority/ROOT_SCOPE.json')==SCOPE_TEXT)
ck('Closure literal pairs',read_json(ROOT/'controls/accepted300_closure.json')['pairs']==SCOPE['accepted_closure'])
ck('Closure unchanged old294 plus six',PAIRS[:-6]==read_json(OLD/'controls/accepted294_closure.json')['pairs'] and [r['ordinal'] for r in PAIRS[-6:]]==list(range(630,636)))
ck('Core old629 prefix literal',CORE['pairs'][:-6]==read_json(OLD/'controls/core629.json')['pairs'])
ck('Acceptance exact six prefix',ACCEPTANCE['status']=='ACCEPTED_EXACT_SIX_ORIGINAL_PREFIX_BATCH_FAILED' and ACCEPTANCE['accepted_ordinals']==list(range(630,636)) and ACCEPTANCE['new_pairs']==CORE['pairs'][629:635])
ck('Original seventh failed and excluded',ACCEPTANCE['failed_target']['position']==7 and ACCEPTANCE['failed_target']['module'] not in AUTHORITY)
ck('Actual executed630 identity',CANDIDATE['candidate']==ORIGINAL_HEAD and CANDIDATE['original_commit']['sha']==ORIGINAL_HEAD and CANDIDATE['tree']==CANDIDATE['original_commit']['tree']['sha'])
for n,pin in spec['input_pins'].items():ck('Provider input:'+n,identity((ROOT/'provider'/n).read_bytes())==pin)
ck('Original plan literal',text(ROOT/'provider/original630_target_plan.json')==OLD_PLAN_TEXT)
ck('Original selected294 literal',text(ROOT/'provider/prior_selected294_pairs.json')==OLD_SELECTED_TEXT)
ck('Original provider spec literal',text(ROOT/'provider/prior_copy629_spec.json')==text(OLD/'provider/copy629_spec.json'))
for n,oldn in [('original_workflow.yml.txt','workflow.template.yml.txt'),('original_run_new_targets.py.txt','run_new_targets.py'),('original_restore_runtime36.py.txt','restore_runtime36.py')]:ck('Actual executed evidence:'+n,text(ROOT/'provider/evidence'/n)==text(OLD/'controls'/oldn))
ck('Artifact exact',spec['artifact']['id']==ARTIFACT_ID and spec['artifact']['size_in_bytes']==ARTIFACT_BYTES and spec['artifact']['sha256']==ARTIFACT_SHA and spec['artifact']['workflow_run']==SCOPE['artifact']['workflow_run'])
ck('Original run/job/head', (spec['original']['run'],spec['original']['job'],spec['original']['attempt'],spec['original']['head'])==(ORIGINAL_RUN,ORIGINAL_JOB,1,ORIGINAL_HEAD))
ck('Selection groups',spec['selected_groups']=={'ORIGINAL630_SELECTED294_INPUT':294,'ORIGINAL630_ACCEPTED_PREFIX_TARGET':6})
ck('Exact300 unique ordered pairs',len(SELECTED)==300 and len({r['module'] for r in SELECTED})==300 and [r['ordinal'] for r in SELECTED]==[r['ordinal'] for r in PAIRS])
prior_by={r['module']:r for r in OLD_SELECTED};success_by={r['module']:r for r in successes};oldtargets={r['module']:r for r in OLD_PLAN['targets'][:6]}
seen=set();total=0
for row in SELECTED:
 name=row['module'];a=AUTHORITY[name];prior=prior_by.get(name);succ=success_by.get(name)
 ck('Current full tuple:'+name,all(row[k]==a[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']))
 ck('Accepted topological order:'+name,all(not d.startswith('P196.') or d in seen for d in row['imports']))
 ck('Retained work root:'+name,row['original_location']==MAIN_ROOT)
 ck('Provenance:'+name,row['provenance']==('ORIGINAL630_SELECTED294_INPUT' if prior else 'ORIGINAL630_ACCEPTED_PREFIX_TARGET'))
 if prior:ck('Prior full tuple literal:'+name,all(row[k]==prior[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']))
 else:
  ck('Six appended original tuple:'+name,succ is not None and row['ordinal']==629+succ['position'] and oldtargets[name]['direct_imports']==row['imports'] and succ['source_sha256']==row['source_sha256'] and succ['object_sha256']==row['object_sha256'])
 for kind,ext in [('source','.lean'),('object','.olean')]:
  item=row[kind];rel=name.replace('.','/')+ext
  ck('Exact member suffix:'+rel,item['relative']==rel and item['archive_suffix']==MAIN_ROOT+'/'+rel and item['original_absolute_path']=='/home/runner/work/_temp/'+MAIN_ROOT+'/'+rel)
  ck('Full member pins:'+rel,item['sha256']==a[kind+'_sha256'] and 0<item['bytes']<=67108864 and item['mode']=='0444' and item['full_archive_member'] is None)
  size=prior[kind]['bytes'] if prior else oldtargets[name]['source_bytes'] if kind=='source' else succ['object_bytes']
  ck('Preserved exact member bytes:'+rel,item['bytes']==size)
  if succ:ck('Original result path:'+rel,item['original_absolute_path']==(succ['original_builder_result']['source'] if kind=='source' else succ['object_path']))
  total+=item['bytes']
 seen.add(name)
ck('Exact transitive closure set',seen=={r['module'] for r in PAIRS})
ck('Proof/runtime size totals',total==PAIR_BYTES==202850250 and total+RUNTIME_BYTES==TOTAL_BYTES==763266828)
ck('600 plus one bodies',spec['selected_source_object_members']==600 and spec['opened_member_body_limit']==601)
ck('Unobserved prefix and CRC',spec['member_identity']['full_zip_prefix_observed'] is False and spec['member_identity']['crc32_observed'] is False)
ck('Runtime historical suffix',spec['auxiliary_runtime_archive']['archive_suffix']==RUNTIME_SUFFIX and RUNTIME_SUFFIX=='p196_native630_original629_copy294/runtime/P196_Completion36_Runtime_51818078399.zip')
ck('Runtime exact body',spec['auxiliary_runtime_archive']['bytes']==560416578 and spec['auxiliary_runtime_archive']['sha256']=='52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38')
oldspec=read_json(OLD/'provider/copy629_spec.json')
for k,v in oldspec['guards'].items():
 if k not in ['max_archive_expanded_bytes','transport_disk_free_minimum_bytes']:ck('Literal transport guard:'+k,spec['guards'][k]==v)
ck('Exact enclosing/expanded bound',spec['guards']['max_archive_expanded_bytes']==ARTIFACT_BYTES==961084896)
ck('Exact free disk bound',spec['guards']['transport_disk_free_minimum_bytes']==ARTIFACT_BYTES+TOTAL_BYTES+64*1024*1024==1791460588)
def constants(src):
 result={}
 for n in ast.parse(src).body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
   try:result[n.targets[0].id]=ast.literal_eval(n.value)
   except (ValueError,TypeError):pass
 return result
pc=constants(provider)
for k,v in {'ARTIFACT_ID':ARTIFACT_ID,'ARTIFACT_BYTES':ARTIFACT_BYTES,'ARTIFACT_SHA':ARTIFACT_SHA,'CORE_SHA':CORE_SHA,'SPEC_SHA':identity(text(ROOT/'provider/copy630_spec.json'))['sha256'],'PAIR_BYTES':PAIR_BYTES,'MAX_TOTAL':TOTAL_BYTES,'RUNTIME_BYTES':560416578,'RUNTIME_SHA':spec['auxiliary_runtime_archive']['sha256'],'MAIN_ROOT':MAIN_ROOT,'RUNTIME_SUFFIX':RUNTIME_SUFFIX,'ORIGINAL_HEAD':ORIGINAL_HEAD}.items():ck('Provider constant:'+k,pc[k]==v)
provider_fields=['acceptance["accepted_ordinals"] == [630, 631, 632, 633, 634, 635]','core["pairs"][629:635]','plan["accepted_catalog_unchanged"] == 629','len(plan["targets"]) == 24','== 103,','len(prior) == 294','prior_spec["selected_pair_bytes"] == 189866654','len(originals) == 6','[row["position"] for row in originals] == [1, 2, 3, 4, 5, 6]','plan["targets"][:6]','acceptance["failed_target"]["position"] == 7','ordinal == 629 + origin["position"]','"ORIGINAL630_SELECTED294_INPUT": 294, "ORIGINAL630_ACCEPTED_PREFIX_TARGET": 6','spec["selected_source_object_members"] == 600','spec["opened_member_body_limit"] == 601','len(resolved) == 601','"copied_source_files": 300, "copied_object_files": 300','plan["providers"][0]["id"] == "original629"','download = work / "'+DOWNLOAD_NAME+'"']
for v in provider_fields:ck('Provider exact migration field:'+v,v in provider)
def functions(src):return {n.name:ast.get_source_segment(src,n) for n in ast.parse(src).body if isinstance(n,ast.FunctionDef)}
for n in ['require','sha','encoded','file_sha','canonical_local','member_name','read_pinned_json','safe_error']:ck('Literal utility:'+n,functions(provider)[n]==functions(old_provider)[n])
class Shape(ast.NodeTransformer):
 def visit_Constant(self,n):
  if isinstance(n.value,str):return ast.copy_location(ast.Constant(value='STRING'),n)
  if isinstance(n.value,int) and not isinstance(n.value,bool):return ast.copy_location(ast.Constant(value=0),n)
  return n
 def visit_List(self,n):
  # Only two explicit lists expand: exact accepted ordinals and prefix positions.
  if n.elts and all(isinstance(x,ast.Constant) and isinstance(x.value,int) and not isinstance(x.value,bool) for x in n.elts):
   n.elts=[ast.Constant(value=0)];return n
  return self.generic_visit(n)
 def visit_Name(self,n):
  if n.id in ['copy629','copy630']:n.id='copy_successor'
  return n
 def visit_Attribute(self,n):
  self.generic_visit(n)
  if n.attr in ['copy629_work','copy630_work']:n.attr='copy_successor_work'
  return n
 def visit_FunctionDef(self,n):
  self.generic_visit(n)
  if n.name in ['copy629','copy630']:n.name='copy_successor'
  return n
def shape(src):return ast.dump(Shape().visit(ast.parse(src)),include_attributes=False)
ck('Provider execution shape unchanged except bound literals',shape(provider)==shape(old_provider))
def integer_lists(src):return [[x.value for x in n.elts] for n in ast.walk(ast.parse(src)) if isinstance(n,ast.List) and n.elts and all(isinstance(x,ast.Constant) and isinstance(x.value,int) and not isinstance(x.value,bool) for x in n.elts)]
ck('Only two integer-list guards expand',integer_lists(old_provider)==[[629],[1]] and integer_lists(provider)==[list(range(630,636)),list(range(1,7))])
execution=read_json(ROOT/'preparation/execution_delta.json');pd=read_json(ROOT/'provider/source_delta.json')
for n,d in [('provider',pd['line_inverse']),*execution['files'].items()]:
 a=old_provider if n=='provider' else text(OLD/'controls'/n);b=provider if n=='provider' else text(ROOT/'controls'/n)
 forward=a.splitlines(keepends=True);reverse=b.splitlines(keepends=True)
 for e in d['edits']:
  ck('Reversible line:'+n+':'+str(e['line']),forward[e['line']-1]==e['before'] and reverse[e['line']-1]==e['after'])
  forward[e['line']-1]=e['after'];reverse[e['line']-1]=e['before']
 ck('Whole forward/inverse:'+n,''.join(forward)==b and ''.join(reverse)==a)
for n,code in [('run_new_targets.py',harness),('restore_runtime36.py',runtime)]:
 ck('Control execution shape:'+n,shape(code)==shape(text(OLD/'controls'/n)))
 ck('Plan pin:'+n,constants(code)['PLAN_SHA']==identity(text(ROOT/'controls/target_plan.json'))['sha256'])
ck('Core pin:harness',constants(harness)['CORE_SHA']==CORE_SHA)
for n,pin in execution['unchanged_execution_files'].items():ck('Executed immutable tool:'+n,text(ROOT/'controls'/n)==text(OLD/'controls'/n) and identity(text(ROOT/'controls'/n))==pin)
ck('Native resources literal',plan['resources']==OLD_PLAN['resources'])
ck('Acceptance rules literal',plan['acceptance']==OLD_PLAN['acceptance'])
ck('Runtime unchanged except transport',{k:v for k,v in plan['runtime'].items() if k!='transport'}=={k:v for k,v in OLD_PLAN['runtime'].items() if k!='transport'})
for v in ['len(targets) == 18','== 88,','== 202850250,','len(actual_staged) == 600','== 300,','"PASS_18_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"','"all300_provider_pairs_runtime_zip_and_receipts_unchanged"','"all300_and18_sources_tools_and_verified_prefix_unchanged"','"ORIGINAL630_PROVIDER_SAVED_RUNTIME_ZIP"']:ck('Harness exact field:'+v,v in harness)
for v in ['"ORIGINAL630_PROVIDER_SAVED_RUNTIME_ZIP"','17939186893','accepted_catalog_unchanged=635','--copy630-work']:ck('Runtime custody field:'+v,v in runtime)
ck('Fixed18/88/300',len(plan['targets'])==18 and sum(len(t['expected_audits']) for t in plan['targets'])==88 and plan['authority']['accepted_pairs']==300)
ck('Literal original8-24 records',plan['targets'][1:]==OLD_PLAN['targets'][7:])
emitted={r['module'] for r in PAIRS};target_names=set()
for i,t in enumerate(plan['targets'],1):
 n=t['module'];s=text(ROOT/'controls'/t['source_file'])
 ck('Exact source:'+n,identity(s)=={'bytes':t['source_bytes'],'sha256':t['source_sha256'],'git_blob':t['source_git_blob']})
 ck('No accepted/duplicate target:'+n,n not in AUTHORITY and n not in target_names)
 imports=re.findall(r'^import (\S+)\s*$',s,re.M)
 ck('Complete imports:'+n,imports==t['direct_imports'])
 ck('Topological target order:'+n,all(not d.startswith('P196.') or d in emitted for d in imports))
 ns=[];audits=[]
 for line in s.splitlines():
  if line.startswith('namespace '):ns.append(line.split()[1])
  elif line=='end' or line.startswith('end '):
   if ns:ns.pop()
  elif line.startswith('#print axioms '):
   a=line[len('#print axioms '):].strip();audits.append(a if a.startswith('UniformCapLeftTailDynamics.') else '.'.join(ns+[a]))
 ck('Exact audits:'+n,audits==t['expected_audits'])
 ck('Complete body count:'+n,len(re.findall(r'^(?:private )?theorem ',s,re.M))==t['theorem_body_count'])
 ck('Unchanged Lean options:'+n,'set_option autoImplicit false' in s and 'set_option maxHeartbeats 4000000' in s)
 ck('No placeholders:'+n,not re.search(r'\b(sorry|admit|axiom)\b',s))
 if i>1:ck('Literal later source:'+n,s==text(OLD/'controls'/t['source_file']))
 emitted.add(n);target_names.add(n)
ck('Sole first repaired source',text(ROOT/'controls'/plan['targets'][0]['source_file'])==REPAIR)
ck('Exact source total243440',sum(t['source_bytes'] for t in plan['targets'])==243440)
catalog=read_json(ROOT/'controls/provider_catalog.json')
ck('One exact provider union',catalog['providers']=={'original630':SELECTED} and catalog['union_pairs']==catalog['selected_pairs']==300 and catalog['excluded_superset_modules']==[])
ck('Provider manifest hash',identity(text(ROOT/'controls/provider_inputs/original630.json'))['sha256']==plan['providers'][0]['input_manifest_sha256'])
for r in read_json(ROOT/'controls/provider_inputs/original630.json')['files']:ck('Full provider sibling:'+r['path'],identity((ROOT/'provider'/r['path']).read_bytes())=={k:r[k] for k in ['bytes','sha256','git_blob']})
rec=plan['providers'][0]['receipt_expected']
for k,v in {'provider_authority_count':635,'artifact_id':ARTIFACT_ID,'artifact_run_id':ORIGINAL_RUN,'artifact_head':ORIGINAL_HEAD,'expected_zip_sha256':ARTIFACT_SHA,'actual_zip_sha256':ARTIFACT_SHA,'expected_zip_bytes':ARTIFACT_BYTES,'core635_sha256':CORE_SHA,'copied_pairs':300,'copied_source_files':300,'copied_object_files':300,'copied_runtime_archives':1,'selected_pair_bytes':PAIR_BYTES,'selected_bytes':TOTAL_BYTES,'opened_archive_member_bodies':601,'new_acceptance_claim':False,'ready_for_new_proof_gate':False}.items():ck('Receipt expected:'+k,rec[k]==v)
ck('Receipt schema/status literal',rec['schema'] in provider and rec['status'] in provider)
ck('Provider source in plan',plan['providers'][0]['script_sha256']==identity(provider)['sha256'])
ck('Provider spec in plan',rec['copy_spec_sha256']==identity(text(ROOT/'provider/copy630_spec.json'))['sha256'])
for row in read_json(ROOT/'controls/controls_manifest.json')['files']:
 b=(ROOT/'controls'/row['path']).read_bytes();ck('Execution manifest:'+row['path'],len(b)==row['bytes'] and identity(b)['sha256']==row['sha256'])
ck('Workflow manifest pin','--manifest-sha '+identity(text(ROOT/'controls/controls_manifest.json'))['sha256'] in workflow)
ck('One guarded job',workflow.count('  original_ordered:')==1 and 'github.run_attempt == 1' in workflow and "github.repository == 'taco-jpg/p196-algorithm'" in workflow)
ck('Only proposed branch',workflow.count(BRANCH)==2 and OLD_PLAN['activation_branch'] not in workflow)
ck('Checkout SHA/no persisted credentials','ref: ${{ github.sha }}' in workflow and 'persist-credentials: false' in workflow)
ck('Two actual sparse siblings',PREFIX+CONTROL_PREFIX in workflow and PREFIX+PROVIDER_PREFIX in workflow)
exclusion='            !'+'$'+'{{ runner.temp }}/'+NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME+'\n'
ck('One exact upload exclusion',workflow.count(exclusion)==1 and len(re.findall(r'^\s*!',workflow,re.M))==1)
ck('Exclusion actual download destination','download = work / "'+DOWNLOAD_NAME+'"' in provider)
oldworkflow=text(OLD/'controls/workflow.template.yml.txt')
for line in ['        if: always()','          include-hidden-files: true','          compression-level: 0','          retention-days: 90','    timeout-minutes: 120','        timeout-minutes: 45']:ck('Literal workflow retention/resource:'+line,line in workflow and line in oldworkflow)
for p in ['p196_native631_preflight',NEW_PROVIDER_WORK,'p196_native631_runtime36_restore',NEW_TARGET_WORK]:ck('Full evidence upload:'+p,'            $'+'{{ runner.temp }}/'+p+'\n' in workflow)
ck('Action pins literal',re.findall(r'uses: (\S+)',workflow)==re.findall(r'uses: (\S+)',oldworkflow))
inv=read_json(ROOT/'controls/inherited63_workflow_inventory.json');observed=read_json(ROOT/'preparation/root_authority/actual_base63_workflow_inventory.json')
ck('Exact Root current63 observation',identity(text(ROOT/'preparation/root_authority/actual_base63_workflow_inventory.json'))['sha256']=='201cafe284ae494134ee989684db698511fb2222b4bdcb1e1690255255d103f5')
ck('Actual base commit/tree',observed['base_commit']==AUTHORITY_COMMIT and observed['base_tree']==AUTHORITY_TREE)
normal=[{'path':r['path'],'git_blob':r['sha'],'bytes':r['size']} for r in observed['workflows']]
ck('Exact63 current-tree identity rows',inv['files']==normal and inv['count']==len(normal)==63 and len({r['path'] for r in normal})==63)
prior={r['path']:(r['git_blob'],r['bytes']) for r in read_json(OLD/'controls/inherited62_workflow_inventory.json')['files']}
expected={**prior,'.github/workflows/ffba-prefix-ports-native630.yml':(identity(oldworkflow)['git_blob'],identity(oldworkflow)['bytes'])}
ck('Actual63 equals prior62 plus executed630',{r['path']:(r['git_blob'],r['bytes']) for r in normal}==expected)
ck('No inferred628 or current631 inherited','.github/workflows/ffba-target-pairs-native628.yml' not in expected and WORKFLOW_PATH not in expected)
ck('One new631 expected total64',inv['expected_total_after_one_new631_workflow']==64)
ck('Final source peer attached',REPAIR_PEER is not None and plan['targets'][0]['source_review']['status']=='COMPLETE_INDEPENDENT_REPAIR_REVIEW_ATTACHED')
ck('Exact Root48 peer',identity(text(ROOT/'controls/adopted_peers/target_01_repair_root_peer.json'))==REPAIR_PEER['report'])
put('preparation/author_validation.json',{'schema':'p196-native631-static-author-validation/v1','status':'PASS','checks':len(checks),'failed':0,'results':checks,'independent_repair_peer_attached':True,'subject_imports':0,'provider_execution':0,'archive':0,'native':0,'lean':0,'checker':0,'original_log':0,'ref':0})
put('preparation/migration_field_checklist.json',{'schema':'p196-native631-migration-field-checklist/v1','status':'PASS','current_authority':635,'old_authority':629,'restored_ordinals':list(range(630,636)),'old_prefix_count':6,'old_failed_position':7,'original_run':ORIGINAL_RUN,'original_job':ORIGINAL_JOB,'original_head':ORIGINAL_HEAD,'artifact':{'id':ARTIFACT_ID,'bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA},'selected_pairs':300,'proof_files':600,'proof_bytes':PAIR_BYTES,'selected_bodies':601,'selected_total_bytes':TOTAL_BYTES,'disk_free_minimum':MINIMUM_FREE,'targets':18,'audits':88,'source_bytes':243440,'main_root':MAIN_ROOT,'runtime_suffix':RUNTIME_SUFFIX,'new_provider_destination':NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME,'base':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'inherited_workflows':63,'expected_workflows_after631':64,'provider_migration_fields':provider_fields,'resources_literal':plan['resources'],'subject_execution':False})
print(js({'status':'PASS','checks':len(checks),'targets':18,'audits':88,'pairs':300,'provider':identity(provider),'harness':identity(harness),'runtime':identity(runtime),'workflow':identity(workflow)}))
