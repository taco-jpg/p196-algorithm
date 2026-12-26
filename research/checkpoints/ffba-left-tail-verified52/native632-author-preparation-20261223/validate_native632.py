"""Static metadata/source/inverse checks; never import a subject tool."""
from common import *
import ast
checks=[]
def ck(name,value):
 checks.append({'name':name,'pass':bool(value)})
 require(value,name)
spec=read_json(ROOT/'provider/copy631_spec.json');plan=read_json(ROOT/'controls/target_plan.json')
provider=text(ROOT/'provider/copy_original631_selected301.py');old_provider=text(OLD/'provider/copy_original630_selected300.py')
harness=text(ROOT/'controls/run_new_targets.py');runtime=text(ROOT/'controls/restore_runtime36.py');workflow=text(ROOT/'controls/workflow.template.yml.txt');oldworkflow=text(OLD/'controls/workflow.template.yml.txt')
for folder,name in [('provider','copy_original631_selected301.py'),*[('controls',n) for n in ['run_new_targets.py','restore_runtime36.py','validate_static.py','trusted_build.py','install_runtime36.py','historical_inventory_downloader.py']]]:
 ast.parse(text(ROOT/folder/name));ck('AST parse only:'+name,True)
ck('Exact current636 core',text(ROOT/'controls/core636.json')==CORE_TEXT)
ck('Exact Root scope',text(ROOT/'controls/root_authority/ROOT_SCOPE.json')==SCOPE_TEXT)
ck('Exact standalone closure',read_json(ROOT/'controls/accepted301_closure.json')==CLOSURE)
ck('Old300 plus accepted636',PAIRS[:-1]==read_json(OLD/'controls/accepted300_closure.json')['pairs'] and PAIRS[-1]['ordinal']==636)
ck('Literal old635 catalog',CORE['pairs'][:-1]==read_json(OLD/'controls/core635.json')['pairs'])
ck('Exact one prefix acceptance',ACCEPTANCE['status']=='ACCEPTED_EXACT_ONE_ORIGINAL_PREFIX_BATCH_FAILED' and ACCEPTANCE['accepted_ordinals']==[636] and ACCEPTANCE['new_pairs']==CORE['pairs'][635:636])
ck('Whole batch unaccepted',ACCEPTANCE['whole_batch_passed'] is False and ACCEPTANCE['whole_batch_acceptance'] is False)
ck('Failed second excluded',ACCEPTANCE['failed_target']['position']==2 and ACCEPTANCE['failed_target']['module'] not in AUTHORITY)
ck('Executed631 candidate',ACTUAL['candidate']==ORIGINAL_HEAD and ACTUAL['workflows']==64 and CANDIDATE['run']['head_sha']==ORIGINAL_HEAD)
for name,pin in spec['input_pins'].items():ck('Pinned provider input:'+name,identity((ROOT/'provider'/name).read_bytes())==pin)
for current,old in [('original631_target_plan.json',OLD/'controls/target_plan.json'),('prior_selected300_pairs.json',OLD/'provider/selected300_pairs.json'),('prior_copy630_spec.json',OLD/'provider/copy630_spec.json'),('evidence/original_workflow.yml.txt',OLD/'controls/workflow.template.yml.txt'),('evidence/original_run_new_targets.py.txt',OLD/'controls/run_new_targets.py'),('evidence/original_restore_runtime36.py.txt',OLD/'controls/restore_runtime36.py')]:ck('Literal executed evidence:'+current,text(ROOT/'provider'/current)==text(old))
ck('Full actual candidate binding',text(ROOT/'provider/evidence/original_candidate_binding.json')==CANDIDATE_TEXT)
ck('Exact artifact',spec['artifact']=={'id':ARTIFACT_ID,'size_in_bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA,'workflow_run':SCOPE['original_artifact']['workflow_run']})
ck('Original run/job/head/attempt',(spec['original']['run'],spec['original']['job'],spec['original']['head'],spec['original']['attempt'])==(ORIGINAL_RUN,ORIGINAL_JOB,ORIGINAL_HEAD,1))
ck('Exact selection groups',spec['selected_groups']=={'ORIGINAL631_SELECTED300_INPUT':300,'ORIGINAL631_ACCEPTED_PREFIX_TARGET':1})
ck('Unique ordered301',len(SELECTED)==301 and len({r['module'] for r in SELECTED})==301 and [r['ordinal'] for r in SELECTED]==[r['ordinal'] for r in PAIRS])
prior_by={r['module']:r for r in OLD_SELECTED};success_by={r['module']:r for r in successes};oldtargets={r['module']:r for r in OLD_PLAN['targets'][:1]}
seen=set();total=0
for row in SELECTED:
 name=row['module'];a=AUTHORITY[name];prior=prior_by.get(name);succ=success_by.get(name)
 ck('Full current tuple:'+name,all(row[k]==a[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']))
 ck('Accepted import order:'+name,all(not d.startswith('P196.') or d in seen for d in row['imports']))
 ck('Actual root:'+name,row['original_location']==MAIN_ROOT)
 ck('Provenance:'+name,row['provenance']==('ORIGINAL631_SELECTED300_INPUT' if prior else 'ORIGINAL631_ACCEPTED_PREFIX_TARGET'))
 if prior:ck('Literal prior tuple:'+name,all(row[k]==prior[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']))
 else:ck('Accepted636 original tuple:'+name,succ is not None and row['ordinal']==635+succ['position'] and oldtargets[name]['direct_imports']==row['imports'] and succ['source_sha256']==row['source_sha256'] and succ['object_sha256']==row['object_sha256'])
 for kind,ext in [('source','.lean'),('object','.olean')]:
  item=row[kind];relative=name.replace('.','/')+ext
  ck('Selected suffix:'+relative,item['relative']==relative and item['archive_suffix']==MAIN_ROOT+'/'+relative and item['original_absolute_path']=='/home/runner/work/_temp/'+MAIN_ROOT+'/'+relative)
  ck('Hash/mode/unobserved member:'+relative,item['sha256']==a[kind+'_sha256'] and 0<item['bytes']<=67108864 and item['mode']=='0444' and item['full_archive_member'] is None)
  size=prior[kind]['bytes'] if prior else oldtargets[name]['source_bytes'] if kind=='source' else succ['object_bytes']
  ck('Preserved exact size:'+relative,item['bytes']==size)
  if succ:ck('Original result path:'+relative,item['original_absolute_path']==(succ['original_builder_result']['source'] if kind=='source' else succ['object_path']))
  total+=item['bytes']
 seen.add(name)
ck('Exact transitive set',seen=={r['module'] for r in PAIRS})
ck('Exact proof/runtime totals',total==PAIR_BYTES==203501013 and total+RUNTIME_BYTES==TOTAL_BYTES==763917591)
ck('602 plus one bodies',spec['selected_source_object_members']==602 and spec['opened_member_body_limit']==603)
ck('Prefix and CRC unobserved',spec['member_identity']['full_zip_prefix_observed'] is False and spec['member_identity']['crc32_observed'] is False)
ck('Historical runtime suffix',spec['auxiliary_runtime_archive']['archive_suffix']==RUNTIME_SUFFIX and RUNTIME_SUFFIX=='p196_native631_original630_copy300/runtime/P196_Completion36_Runtime_51818078399.zip')
ck('Runtime exact bytes',spec['auxiliary_runtime_archive']['bytes']==560416578 and spec['auxiliary_runtime_archive']['sha256']=='52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38')
oldspec=read_json(OLD/'provider/copy630_spec.json')
for key,value in oldspec['guards'].items():
 if key not in ['max_archive_expanded_bytes','transport_disk_free_minimum_bytes']:ck('Literal guard:'+key,spec['guards'][key]==value)
ck('Exact enclosing/expanded cap',spec['guards']['max_archive_expanded_bytes']==ARTIFACT_BYTES==974848941)
ck('Derived disk floor',spec['guards']['transport_disk_free_minimum_bytes']==ARTIFACT_BYTES+TOTAL_BYTES+67108864==1805875396)
def constants(src):
 result={}
 for n in ast.parse(src).body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
   try:result[n.targets[0].id]=ast.literal_eval(n.value)
   except (ValueError,TypeError):pass
 return result
pc=constants(provider)
for key,value in {'ARTIFACT_ID':ARTIFACT_ID,'ARTIFACT_BYTES':ARTIFACT_BYTES,'ARTIFACT_SHA':ARTIFACT_SHA,'CORE_SHA':CORE_SHA,'SPEC_SHA':identity(text(ROOT/'provider/copy631_spec.json'))['sha256'],'PAIR_BYTES':PAIR_BYTES,'MAX_TOTAL':TOTAL_BYTES,'RUNTIME_BYTES':RUNTIME_BYTES,'RUNTIME_SHA':spec['auxiliary_runtime_archive']['sha256'],'MAIN_ROOT':MAIN_ROOT,'RUNTIME_SUFFIX':RUNTIME_SUFFIX,'ORIGINAL_HEAD':ORIGINAL_HEAD}.items():ck('Provider constant:'+key,pc[key]==value)
provider_fields=['acceptance["accepted_ordinals"] == [636]','acceptance["whole_batch_acceptance"] is False','core["pairs"][635:636]','plan["accepted_catalog_unchanged"] == 635','len(plan["targets"]) == 18','== 88,','len(prior) == 300','prior_spec["selected_pair_bytes"] == 202850250','len(originals) == 1','[row["position"] for row in originals] == [1]','plan["targets"][:1]','acceptance["failed_target"]["position"] == 2','ordinal == 635 + origin["position"]','"ORIGINAL631_SELECTED300_INPUT": 300, "ORIGINAL631_ACCEPTED_PREFIX_TARGET": 1','spec["selected_source_object_members"] == 602','spec["opened_member_body_limit"] == 603','len(resolved) == 603','"copied_source_files": 301, "copied_object_files": 301','plan["providers"][0]["id"] == "original630"','download = work / "'+DOWNLOAD_NAME+'"']
for value in provider_fields:ck('Provider migration field:'+value,value in provider)
def functions(src):return {n.name:ast.get_source_segment(src,n) for n in ast.parse(src).body if isinstance(n,ast.FunctionDef)}
for name in ['require','sha','encoded','file_sha','canonical_local','member_name','read_pinned_json','safe_error']:ck('Literal utility:'+name,functions(provider)[name]==functions(old_provider)[name])
class Shape(ast.NodeTransformer):
 def visit_Constant(self,n):
  if isinstance(n.value,str):return ast.copy_location(ast.Constant(value='STRING'),n)
  if isinstance(n.value,int) and not isinstance(n.value,bool):return ast.copy_location(ast.Constant(value=0),n)
  return n
 def visit_List(self,n):
  if n.elts and all(isinstance(x,ast.Constant) and isinstance(x.value,int) and not isinstance(x.value,bool) for x in n.elts):n.elts=[ast.Constant(value=0)];return n
  return self.generic_visit(n)
 def visit_Name(self,n):
  if n.id in ['copy630','copy631']:n.id='copy_successor'
  return n
 def visit_Attribute(self,n):
  self.generic_visit(n)
  if n.attr in ['copy630_work','copy631_work']:n.attr='copy_successor_work'
  return n
 def visit_FunctionDef(self,n):
  self.generic_visit(n)
  if n.name in ['copy630','copy631']:n.name='copy_successor'
  return n
def shape(src):return ast.dump(Shape().visit(ast.parse(src)),include_attributes=False)
normal_old=old_provider.replace('acceptance["whole_batch_acceptance"] is None','acceptance["whole_batch_acceptance"] is False')
ck('One explicit receipt boolean delta',old_provider.count('acceptance["whole_batch_acceptance"] is None')==1 and provider.count('acceptance["whole_batch_acceptance"] is False')==1)
ck('Provider shape unchanged outside exact receipt/literals',shape(provider)==shape(normal_old))
def integer_lists(src):return [[x.value for x in n.elts] for n in ast.walk(ast.parse(src)) if isinstance(n,ast.List) and n.elts and all(isinstance(x,ast.Constant) and isinstance(x.value,int) and not isinstance(x.value,bool) for x in n.elts)]
ck('Only exact accepted and position lists changed',integer_lists(old_provider)==[list(range(630,636)),list(range(1,7))] and integer_lists(provider)==[[636],[1]])
execution=read_json(ROOT/'preparation/execution_delta.json');pd=read_json(ROOT/'provider/source_delta.json')
for name,delta in [('provider',pd['line_inverse']),*execution['files'].items()]:
 before=old_provider if name=='provider' else text(OLD/'controls'/name);after=provider if name=='provider' else text(ROOT/'controls'/name)
 fwd=before.splitlines(keepends=True);rev=after.splitlines(keepends=True)
 for edit in delta['edits']:
  ck('Inverse line:'+name+':'+str(edit['line']),fwd[edit['line']-1]==edit['before'] and rev[edit['line']-1]==edit['after'])
  fwd[edit['line']-1]=edit['after'];rev[edit['line']-1]=edit['before']
 ck('Whole forward/inverse:'+name,''.join(fwd)==after and ''.join(rev)==before)
for name,code in [('run_new_targets.py',harness),('restore_runtime36.py',runtime)]:
 ck('Control execution shape:'+name,shape(code)==shape(text(OLD/'controls'/name)))
 ck('Plan pin:'+name,constants(code)['PLAN_SHA']==identity(text(ROOT/'controls/target_plan.json'))['sha256'])
ck('Harness core pin',constants(harness)['CORE_SHA']==CORE_SHA)
for name,pin in execution['unchanged_execution_files'].items():ck('Fixed executed tool:'+name,text(ROOT/'controls'/name)==text(OLD/'controls'/name) and identity(text(ROOT/'controls'/name))==pin)
ck('Native guards literal',plan['resources']==OLD_PLAN['resources'])
ck('Acceptance criteria literal',plan['acceptance']==OLD_PLAN['acceptance'])
ck('Runtime unchanged outside transport',{k:v for k,v in plan['runtime'].items() if k!='transport'}=={k:v for k,v in OLD_PLAN['runtime'].items() if k!='transport'})
for value in ['len(targets) == 17','== 84,','== 203501013,','len(actual_staged) == 602','== 301,','"PASS_17_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"','"all301_provider_pairs_runtime_zip_and_receipts_unchanged"','"all301_and17_sources_tools_and_verified_prefix_unchanged"','"ORIGINAL631_PROVIDER_SAVED_RUNTIME_ZIP"']:ck('Harness field:'+value,value in harness)
for value in ['"ORIGINAL631_PROVIDER_SAVED_RUNTIME_ZIP"','17940148702','accepted_catalog_unchanged=636','--copy631-work']:ck('Runtime field:'+value,value in runtime)
ck('Fixed17/84/301',len(plan['targets'])==17 and sum(len(t['expected_audits']) for t in plan['targets'])==84 and plan['authority']['accepted_pairs']==301)
ck('Literal original631 targets3-18',plan['targets'][1:]==OLD_PLAN['targets'][2:])
emitted={r['module'] for r in PAIRS};target_names=set()
for index,target in enumerate(plan['targets'],1):
 name=target['module'];src=text(ROOT/'controls'/target['source_file'])
 ck('Exact source:'+name,identity(src)=={'bytes':target['source_bytes'],'sha256':target['source_sha256'],'git_blob':target['source_git_blob']})
 ck('Unique new target:'+name,name not in AUTHORITY and name not in target_names)
 imports=re.findall(r'^import (\S+)\s*$',src,re.M)
 ck('Complete imports:'+name,imports==target['direct_imports'])
 ck('Target order:'+name,all(not d.startswith('P196.') or d in emitted for d in imports))
 namespaces=[];audits=[]
 for line in src.splitlines():
  if line.startswith('namespace '):namespaces.append(line.split()[1])
  elif line=='end' or line.startswith('end '):
   if namespaces:namespaces.pop()
  elif line.startswith('#print axioms '):
   audit=line[len('#print axioms '):].strip();audits.append(audit if audit.startswith('UniformCapLeftTailDynamics.') else '.'.join(namespaces+[audit]))
 ck('Complete audits:'+name,audits==target['expected_audits'])
 ck('Complete body count:'+name,len(re.findall(r'^(?:private )?theorem ',src,re.M))==target['theorem_body_count'])
 ck('Lean options:'+name,'set_option autoImplicit false' in src and 'set_option maxHeartbeats 4000000' in src)
 ck('No placeholders:'+name,not re.search(r'\b(sorry|admit|axiom)\b',src))
 if index>1:ck('Literal later source:'+name,src==text(OLD/'controls'/target['source_file']))
 emitted.add(name);target_names.add(name)
ck('Sole repaired source',text(ROOT/'controls'/plan['targets'][0]['source_file'])==REPAIR)
ck('Exact235178 source bytes',sum(t['source_bytes'] for t in plan['targets'])==235178)
catalog=read_json(ROOT/'controls/provider_catalog.json')
ck('Single301 provider union',catalog['providers']=={'original631':SELECTED} and catalog['union_pairs']==catalog['selected_pairs']==301 and catalog['excluded_superset_modules']==[])
ck('Provider manifest pin',identity(text(ROOT/'controls/provider_inputs/original631.json'))['sha256']==plan['providers'][0]['input_manifest_sha256'])
for row in read_json(ROOT/'controls/provider_inputs/original631.json')['files']:ck('Provider full sibling:'+row['path'],identity((ROOT/'provider'/row['path']).read_bytes())=={k:row[k] for k in ['bytes','sha256','git_blob']})
receipt=plan['providers'][0]['receipt_expected']
for key,value in {'provider_authority_count':636,'artifact_id':ARTIFACT_ID,'artifact_run_id':ORIGINAL_RUN,'artifact_head':ORIGINAL_HEAD,'expected_zip_sha256':ARTIFACT_SHA,'actual_zip_sha256':ARTIFACT_SHA,'expected_zip_bytes':ARTIFACT_BYTES,'core636_sha256':CORE_SHA,'copied_pairs':301,'copied_source_files':301,'copied_object_files':301,'copied_runtime_archives':1,'selected_pair_bytes':PAIR_BYTES,'selected_bytes':TOTAL_BYTES,'opened_archive_member_bodies':603,'new_acceptance_claim':False,'ready_for_new_proof_gate':False}.items():ck('Receipt expectation:'+key,receipt[key]==value)
ck('Receipt schema/status',receipt['schema'] in provider and receipt['status'] in provider)
ck('Provider source pin',plan['providers'][0]['script_sha256']==identity(provider)['sha256'])
ck('Provider spec pin',receipt['copy_spec_sha256']==identity(text(ROOT/'provider/copy631_spec.json'))['sha256'])
for row in read_json(ROOT/'controls/controls_manifest.json')['files']:
 data=(ROOT/'controls'/row['path']).read_bytes();ck('Execution manifest:'+row['path'],len(data)==row['bytes'] and identity(data)['sha256']==row['sha256'])
ck('Workflow manifest pin','--manifest-sha '+identity(text(ROOT/'controls/controls_manifest.json'))['sha256'] in workflow)
ck('Single guarded job',workflow.count('  original_ordered:')==1 and 'github.run_attempt == 1' in workflow and "github.repository == 'taco-jpg/p196-algorithm'" in workflow)
ck('Only fixed new branch',workflow.count(BRANCH)==2 and OLD_PLAN['activation_branch'] not in workflow)
ck('Trigger checkout no persisted credentials','ref: ${{ github.sha }}' in workflow and 'persist-credentials: false' in workflow)
ck('Two actual sparse siblings',PREFIX+CONTROL_PREFIX in workflow and PREFIX+PROVIDER_PREFIX in workflow)
exclusion='            !'+'$'+'{{ runner.temp }}/'+NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME+'\n'
ck('One enclosing-ZIP exclusion',workflow.count(exclusion)==1 and len(re.findall(r'^\s*!',workflow,re.M))==1)
ck('Actual download basename','download = work / "'+DOWNLOAD_NAME+'"' in provider)
for line in ['        if: always()','          include-hidden-files: true','          compression-level: 0','          retention-days: 90','    timeout-minutes: 120','        timeout-minutes: 45']:ck('Literal retention/guard:'+line,line in workflow and line in oldworkflow)
for path in ['p196_native632_preflight',NEW_PROVIDER_WORK,'p196_native632_runtime36_restore',NEW_TARGET_WORK]:ck('Complete retention root:'+path,'            $'+'{{ runner.temp }}/'+path+'\n' in workflow)
ck('Actions unchanged',re.findall(r'uses: (\S+)',workflow)==re.findall(r'uses: (\S+)',oldworkflow))
inventory=read_json(ROOT/'controls/inherited64_workflow_inventory.json');observed=read_json(ROOT/'preparation/root_authority/actual_base64_workflow_inventory.json')
ck('Exact Root64 identity',identity(text(ROOT/'preparation/root_authority/actual_base64_workflow_inventory.json'))['sha256']=='b550479107d80765357218e7fa2a7727dd43a459b79376fd18673efd53361ed9')
ck('Actual parent',observed['base_commit']==AUTHORITY_COMMIT and observed['base_tree']==AUTHORITY_TREE)
normal=[{'path':r['path'],'git_blob':r['sha'],'bytes':r['size']} for r in observed['workflows']]
ck('All64 current rows',inventory['files']==normal and inventory['count']==len(normal)==64 and len({r['path'] for r in normal})==64)
prior={r['path']:(r['git_blob'],r['bytes']) for r in read_json(OLD/'controls/inherited63_workflow_inventory.json')['files']}
expected={**prior,'.github/workflows/ffba-two-zero-following-native631.yml':(identity(oldworkflow)['git_blob'],identity(oldworkflow)['bytes'])}
ck('Actual64 equals prior63 plus631',{r['path']:(r['git_blob'],r['bytes']) for r in normal}==expected)
ck('No unobserved628/current632 inherited','.github/workflows/ffba-target-pairs-native628.yml' not in expected and WORKFLOW_PATH not in expected)
ck('One new workflow total65',inventory['expected_total_after_one_new632_workflow']==65)
ck('Full repair peer attached',REPAIR_PEER is not None and plan['targets'][0]['source_review']['status']=='COMPLETE_INDEPENDENT_REPAIR_REVIEW_ATTACHED')
ck('Full Cap95 exact',identity(text(ROOT/'controls/adopted_peers/target_01_repair_cap_peer.json'))==REPAIR_PEER['report'])
ck('Full Cap2847 literal',read_json(ROOT/'controls/adopted_peers/native631_cap_full_review.json')==CANDIDATE['complete_cap_report'])
ck('Prior24 path findings',plan['providers'][0]['peer']['prior_full_native631_cap_peer']['full_code_path_findings']==24)
put('preparation/author_validation.json',{'schema':'p196-native632-static-author-validation/v1','status':'PASS','checks':len(checks),'failed':0,'results':checks,'independent_repair_peer_attached':True,'subject_imports':0,'provider_execution':0,'archive':0,'native':0,'lean':0,'checker':0,'original_endpoint':0,'ref':0})
put('preparation/migration_field_checklist.json',{'schema':'p196-native632-exact-migration-checklist/v1','status':'PASS','current_authority':636,'previous_authority':635,'restored_ordinals':[636],'old_prefix_count':1,'old_failed_position':2,'original_run':ORIGINAL_RUN,'original_job':ORIGINAL_JOB,'original_head':ORIGINAL_HEAD,'artifact':spec['artifact'],'selected_pairs':301,'proof_files':602,'proof_bytes':PAIR_BYTES,'selected_bodies':603,'selected_total_bytes':TOTAL_BYTES,'disk_free_minimum':MINIMUM_FREE,'targets':17,'audits':84,'source_bytes':235178,'main_root':MAIN_ROOT,'runtime_suffix':RUNTIME_SUFFIX,'new_provider_destination':NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME,'base':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'inherited_workflows':64,'candidate_workflows':65,'provider_migration_fields':provider_fields,'resources_literal':plan['resources'],'subject_execution':False})
print(js({'status':'PASS','checks':len(checks),'targets':17,'audits':84,'pairs':301,'provider':identity(provider),'harness':identity(harness),'runtime':identity(runtime),'workflow':identity(workflow)}))
