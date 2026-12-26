"""Independent static data/code-shape checks. Never imports subject code."""
from common import *
import ast
checks=[]
def ck(name,ok):
 checks.append({'name':name,'pass':bool(ok)})
 require(ok,name)
spec=read_json(ROOT/'provider/copy628_spec.json')
plan=read_json(ROOT/'controls/target_plan.json')
provider=text(ROOT/'provider/copy_original628_selected293.py')
harness=text(ROOT/'controls/run_new_targets.py')
runtime=text(ROOT/'controls/restore_runtime36.py')
workflow=text(ROOT/'controls/workflow.template.yml.txt')
for folder,filename in [('provider','copy_original628_selected293.py'),('controls','run_new_targets.py'),('controls','restore_runtime36.py'),('controls','validate_static.py'),('controls','trusted_build.py'),('controls','install_runtime36.py'),('controls','historical_inventory_downloader.py')]:
 ast.parse(text(ROOT/folder/filename)); ck('Python AST only:'+filename,True)
ck('Root closure serialized exactly',text(ROOT/'controls/accepted293_closure.json')==CLOSURE_TEXT)
ck('Root scope serialized exactly',text(ROOT/'controls/root_authority/ROOT_SCOPE.json')==SCOPE_TEXT)
ck('Current628 core literal',text(ROOT/'controls/core628.json')==CORE_TEXT)
ck('Current628 old627 prefix literal',CORE['pairs'][:-1]==read_json(OLD/'controls/core627.json')['pairs'])
ck('Accepted prefix exactly628',ACCEPTANCE['accepted_ordinals']==[628] and ACCEPTANCE['new_pairs']==CORE['pairs'][627:628])
ck('Original failed target excluded',ACCEPTANCE['failed_target']['position']==2 and ACCEPTANCE['failed_target']['module'] not in AUTHORITY)
ck('Artifact exact',spec['artifact']['id']==ARTIFACT_ID and spec['artifact']['size_in_bytes']==ARTIFACT_BYTES and spec['artifact']['sha256']==ARTIFACT_SHA)
ck('Original metadata binding',(spec['original']['run'],spec['original']['job'],spec['original']['attempt'],spec['original']['head'])==(ORIGINAL_RUN,ORIGINAL_JOB,1,ORIGINAL_HEAD))
for name,pin in spec['input_pins'].items():
 ck('Provider pinned input:'+name,identity((ROOT/'provider'/name).read_bytes())==pin)
ck('Prior provider spec literal',text(ROOT/'provider/prior_copy627_spec.json')==text(OLD/'provider/copy627_spec.json'))
ck('Prior292 selection literal',text(ROOT/'provider/prior_selected292_pairs.json')==OLD_SELECTED_TEXT)
ck('Original executed plan literal',text(ROOT/'provider/original628_target_plan.json')==OLD_PLAN_TEXT)
ck('Original executed code evidence literal',text(ROOT/'provider/evidence/original_run_new_targets.py.txt')==text(OLD/'controls/run_new_targets.py'))
ck('Original executed workflow evidence literal',text(ROOT/'provider/evidence/original_workflow.yml.txt')==text(OLD/'controls/workflow.template.yml.txt'))
ck('Original compression0','          compression-level: 0\n' in text(ROOT/'provider/evidence/original_workflow.yml.txt'))
ck('Exactly293 selection',len(SELECTED)==spec['selected_pairs']==293 and len({r['module'] for r in SELECTED})==293)
seen=set(); total=0
for row in SELECTED:
 name=row['module']; ordinal=row['ordinal']; authority=AUTHORITY[name]
 ck('Current tuple:'+name,all(row[k]==authority[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']))
 ck('Closure tuple:'+name,row['ordinal']==next(r['ordinal'] for r in PAIRS if r['module']==name))
 ck('Accepted topological imports:'+name,all(not d.startswith('P196.') or d in seen for d in row['imports']))
 ck('Actual source root:'+name,row['original_location']==MAIN_ROOT)
 prior_row=next((r for r in OLD_SELECTED if r['module']==name),None)
 ck('Exact provenance:'+name,row['provenance']==('ORIGINAL628_SELECTED292_INPUT' if prior_row else 'ORIGINAL628_ACCEPTED_PREFIX_TARGET'))
 if prior_row:
  ck('Old292 tuple literal:'+name,all(row[k]==prior_row[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']))
 else:
  ck('Only accepted628 addition:'+name,ordinal==628 and name==success['module'])
 for kind,ext in [('source','.lean'),('object','.olean')]:
  item=row[kind]; relative=name.replace('.','/')+ext
  ck('Selected suffix:'+name+ext,item['relative']==relative and item['archive_suffix']==MAIN_ROOT+'/'+relative and item['original_absolute_path']=='/home/runner/work/_temp/'+MAIN_ROOT+'/'+relative)
  ck('Selected bytes/hash/mode:'+name+ext,item['sha256']==authority[kind+'_sha256'] and 0<item['bytes']<=67108864 and item['mode']=='0444' and item['full_archive_member'] is None)
  size=prior_row[kind]['bytes'] if prior_row else (OLD_PLAN['targets'][0]['source_bytes'] if kind=='source' else success['object_bytes'])
  ck('Exact preserved size:'+name+ext,item['bytes']==size)
  total+=item['bytes']
 seen.add(name)
ck('Selection exact closure',{r['module'] for r in SELECTED}=={r['module'] for r in PAIRS})
ck('Proof/total byte sums',total==185330882==spec['selected_pair_bytes'] and total+560416578==745747460==spec['selected_total_bytes'])
ck('586 proof files587 total bodies',spec['selected_source_object_members']==586 and spec['opened_member_body_limit']==587)
ck('Runtime exact historical suffix',spec['auxiliary_runtime_archive']['archive_suffix']==RUNTIME_SUFFIX)
ck('Runtime exact established bytes',spec['auxiliary_runtime_archive']['bytes']==560416578 and spec['auxiliary_runtime_archive']['sha256']=='52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38')
old_guards=read_json(OLD/'provider/copy627_spec.json')['guards']
for k,v in old_guards.items():
 if k not in ['max_archive_expanded_bytes','transport_disk_free_minimum_bytes']: ck('Literal transport guard:'+k,spec['guards'][k]==v)
ck('Exact enclosing/expanded934934469',spec['guards']['max_archive_expanded_bytes']==ARTIFACT_BYTES==934934469)
ck('Exact free disk1747790793',spec['guards']['transport_disk_free_minimum_bytes']==ARTIFACT_BYTES+TOTAL_BYTES+64*1024*1024==1747790793)
def constants(source):
 out={}
 for node in ast.parse(source).body:
  if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
   try: out[node.targets[0].id]=ast.literal_eval(node.value)
   except (ValueError,TypeError): pass
 return out
pc=constants(provider)
for key,value in {'ARTIFACT_ID':17935010808,'ARTIFACT_BYTES':934934469,'ARTIFACT_SHA':ARTIFACT_SHA,'CORE_SHA':CORE_SHA,'SPEC_SHA':identity(text(ROOT/'provider/copy628_spec.json'))['sha256'],'PAIR_BYTES':185330882,'MAX_TOTAL':745747460,'RUNTIME_BYTES':560416578,'RUNTIME_SHA':spec['auxiliary_runtime_archive']['sha256'],'MAIN_ROOT':MAIN_ROOT,'RUNTIME_SUFFIX':RUNTIME_SUFFIX,'ORIGINAL_HEAD':ORIGINAL_HEAD}.items():
 ck('Provider executable constant:'+key,pc[key]==value)
for snippet in ['acceptance["accepted_ordinals"] == [628]','core["pairs"][627:628]','plan["accepted_catalog_unchanged"] == 627','len(plan["targets"]) == 26','== 107,','len(prior) == 292','prior_spec["selected_pair_bytes"] == 181483281','"ORIGINAL628_SELECTED292_INPUT": 292, "ORIGINAL628_ACCEPTED_PREFIX_TARGET": 1','spec["selected_source_object_members"] == 586','spec["opened_member_body_limit"] == 587','len(resolved) == 587','"copied_source_files": 293, "copied_object_files": 293','plan["providers"][0]["id"] == "original627"','download = work / "'+DOWNLOAD_NAME+'"']:
 ck('Provider migration field:'+snippet,snippet in provider)
ck('Historical runtime root retained in executable','"p196_native628_original627_copy292"' in provider)
def function_texts(source):
 tree=ast.parse(source)
 return {n.name:ast.get_source_segment(source,n) for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
old_provider=text(OLD/'provider/copy_original627_selected292.py')
of=function_texts(old_provider); nf=function_texts(provider)
for name in ['require','sha','encoded','file_sha','canonical_local','member_name','read_pinned_json','safe_error']:
 ck('Literal provider utility:'+name,of[name]==nf[name])
class Shape(ast.NodeTransformer):
 def visit_Constant(self,node):
  if isinstance(node.value,str): return ast.copy_location(ast.Constant(value='STRING'),node)
  if isinstance(node.value,int) and not isinstance(node.value,bool): return ast.copy_location(ast.Constant(value=0),node)
  return node
 def visit_Name(self,node):
  if node.id in ['copy627','copy628']: node.id='copy_successor'
  return node
 def visit_Attribute(self,node):
  self.generic_visit(node)
  if node.attr in ['copy627_work','copy628_work']: node.attr='copy_successor_work'
  return node
 def visit_FunctionDef(self,node):
  self.generic_visit(node)
  if node.name in ['copy627','copy628']: node.name='copy_successor'
  return node
def shape(source): return ast.dump(Shape().visit(ast.parse(source)),include_attributes=False)
ck('Provider nonliteral execution structure unchanged',shape(provider)==shape(old_provider))
execution=read_json(ROOT/'preparation/execution_delta.json')
provider_delta=read_json(ROOT/'provider/source_delta.json')
for label,d in [('provider',provider_delta['line_inverse']),*execution['files'].items()]:
 oldtext=old_provider if label=='provider' else text(OLD/'controls'/label)
 newtext=provider if label=='provider' else text(ROOT/'controls'/label)
 a=oldtext.splitlines(keepends=True); b=newtext.splitlines(keepends=True)
 for e in d['edits']:
  ck('Forward/inverse line:'+label+':'+str(e['line']),a[e['line']-1]==e['before'] and b[e['line']-1]==e['after'])
  a[e['line']-1]=e['after']; b[e['line']-1]=e['before']
 ck('Whole inverse:'+label,''.join(a)==newtext and ''.join(b)==oldtext)
for name,code in [('run_new_targets.py',harness),('restore_runtime36.py',runtime)]:
 ck('Control nonliteral execution structure:'+name,shape(code)==shape(text(OLD/'controls'/name)))
 ck('Pinned plan hash:'+name,constants(code)['PLAN_SHA']==identity(text(ROOT/'controls/target_plan.json'))['sha256'])
ck('Pinned core hash:harness',constants(harness)['CORE_SHA']==CORE_SHA)
for name,pin in execution['unchanged_execution_files'].items():
 ck('Literal executed tool:'+name,text(ROOT/'controls'/name)==text(OLD/'controls'/name) and identity(text(ROOT/'controls'/name))==pin)
ck('Native resource guards literal',plan['resources']==OLD_PLAN['resources'])
ck('Acceptance/stop rules literal',plan['acceptance']==OLD_PLAN['acceptance'])
ck('Runtime definition literal except transport',{k:v for k,v in plan['runtime'].items() if k!='transport'}=={k:v for k,v in OLD_PLAN['runtime'].items() if k!='transport'})
for snippet in ['len(targets) == 25','== 105,','== 185330882,','len(actual_staged) == 586','== 293,','"PASS_25_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"','"all293_provider_pairs_runtime_zip_and_receipts_unchanged"','"all293_and25_sources_tools_and_verified_prefix_unchanged"','"ORIGINAL628_PROVIDER_SAVED_RUNTIME_ZIP"']:
 ck('Harness migration field:'+snippet,snippet in harness)
for snippet in ['"ORIGINAL628_PROVIDER_SAVED_RUNTIME_ZIP"','17935010808','accepted_catalog_unchanged=628','--copy628-work']:
 ck('Runtime custody field:'+snippet,snippet in runtime)
ck('Fixed25/105/293',len(plan['targets'])==25 and sum(len(t['expected_audits']) for t in plan['targets'])==105 and plan['authority']['accepted_pairs']==293)
ck('Literal old3-26 records',plan['targets'][1:]==OLD_PLAN['targets'][2:])
emitted={r['module'] for r in PAIRS}; target_names=set()
for index,target in enumerate(plan['targets'],1):
 name=target['module']; source=text(ROOT/'controls'/target['source_file'])
 ck('New source identity:'+name,identity(source)['sha256']==target['source_sha256'] and identity(source)['bytes']==target['source_bytes'] and identity(source)['git_blob']==target['source_git_blob'])
 ck('No accepted/duplicate target:'+name,name not in AUTHORITY and name not in target_names)
 imports=re.findall(r'^import (\S+)\s*$',source,re.M)
 ck('Complete imports:'+name,imports==target['direct_imports'])
 ck('Target order:'+name,all(not d.startswith('P196.') or d in emitted for d in imports))
 namespace=[]; audits=[]
 for line in source.splitlines():
  if line.startswith('namespace '): namespace.append(line.split()[1])
  elif line.startswith('end') and (line=='end' or line.startswith('end ')):
   if namespace: namespace.pop()
  elif line.startswith('#print axioms '):
   value=line[len('#print axioms '):].strip()
   audits.append(value if value.startswith('UniformCapLeftTailDynamics.') else '.'.join(namespace+[value]))
 ck('Exact actual audits:'+name,audits==target['expected_audits'])
 ck('Complete body count:'+name,len(re.findall(r'^(?:private )?theorem ',source,re.M))==target['theorem_body_count'])
 ck('Unchanged proof resource options:'+name,'set_option autoImplicit false' in source and 'set_option maxHeartbeats 4000000' in source)
 ck('No placeholder:'+name,not re.search(r'\b(sorry|admit|axiom)\b',source))
 if index>1: ck('Literal later source:'+name,source==text(OLD/'controls'/target['source_file']))
 emitted.add(name); target_names.add(name)
ck('Sole first source repair',text(ROOT/'controls'/plan['targets'][0]['source_file'])==REPAIR)
ck('Exact source total326059',sum(t['source_bytes'] for t in plan['targets'])==326059)
catalog=read_json(ROOT/'controls/provider_catalog.json')
ck('One provider exact union',catalog['providers']=={'original628':SELECTED} and catalog['union_pairs']==catalog['selected_pairs']==293)
ck('No provider surplus',catalog['excluded_superset_modules']==[])
ck('Provider input manifest hash',identity(text(ROOT/'controls/provider_inputs/original628.json'))['sha256']==plan['providers'][0]['input_manifest_sha256'])
input_manifest=read_json(ROOT/'controls/provider_inputs/original628.json')
for row in input_manifest['files']:
 ck('Sparse provider input:'+row['path'],identity((ROOT/'provider'/row['path']).read_bytes())=={k:row[k] for k in ['bytes','sha256','git_blob']})
receipt=plan['providers'][0]['receipt_expected']
for key,val in {'provider_authority_count':628,'artifact_id':ARTIFACT_ID,'artifact_run_id':ORIGINAL_RUN,'artifact_head':ORIGINAL_HEAD,'expected_zip_sha256':ARTIFACT_SHA,'actual_zip_sha256':ARTIFACT_SHA,'expected_zip_bytes':ARTIFACT_BYTES,'core628_sha256':CORE_SHA,'copied_pairs':293,'copied_source_files':293,'copied_object_files':293,'copied_runtime_archives':1,'selected_pair_bytes':185330882,'selected_bytes':745747460,'opened_archive_member_bodies':587,'new_acceptance_claim':False,'ready_for_new_proof_gate':False}.items():
 ck('Receipt expected field:'+key,receipt[key]==val)
ck('Receipt schema/status implementation',receipt['schema'] in provider and receipt['status'] in provider)
ck('Provider source SHA in plan',plan['providers'][0]['script_sha256']==identity(provider)['sha256'])
ck('Provider spec SHA in plan',receipt['copy_spec_sha256']==identity(text(ROOT/'provider/copy628_spec.json'))['sha256'])
manifest=read_json(ROOT/'controls/controls_manifest.json')
for row in manifest['files']:
 b=(ROOT/'controls'/row['path']).read_bytes()
 ck('Execution manifest:'+row['path'],len(b)==row['bytes'] and identity(b)['sha256']==row['sha256'])
ck('Workflow exact manifest pin','--manifest-sha '+identity(text(ROOT/'controls/controls_manifest.json'))['sha256'] in workflow)
ck('One guarded job/attempt1',workflow.count('  original_ordered:')==1 and "github.run_attempt == 1" in workflow and "github.repository == 'taco-jpg/p196-algorithm'" in workflow)
ck('Only proposed fresh branch',workflow.count(BRANCH)==2 and OLD_PLAN['activation_branch'] not in workflow)
ck('Checkout exact SHA/no persisted credentials','ref: ${{ github.sha }}' in workflow and 'persist-credentials: false' in workflow)
ck('Both sparse siblings present',PREFIX+CONTROL_PREFIX in workflow and PREFIX+PROVIDER_PREFIX in workflow)
ck('Runtime and provider fresh destinations',NEW_PROVIDER_WORK in workflow and NEW_TARGET_WORK in workflow)
exclusion='            !'+'$'+'{{ runner.temp }}/'+NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME+'\n'
ck('One exact upload-only exclusion',workflow.count(exclusion)==1 and len(re.findall(r'^\s*!',workflow,re.M))==1)
ck('Provider destination agrees with upload exclusion','download = work / "'+DOWNLOAD_NAME+'"' in provider)
for line in ['        if: always()','          include-hidden-files: true','          compression-level: 0','          retention-days: 90','    timeout-minutes: 120','        timeout-minutes: 45']:
 ck('Literal workflow retention/resource:'+line,line in workflow and line in text(OLD/'controls/workflow.template.yml.txt'))
for path in ['p196_native629_preflight',NEW_PROVIDER_WORK,'p196_native629_runtime36_restore',NEW_TARGET_WORK]:
 ck('Full evidence upload:'+path,'            $'+'{{ runner.temp }}/'+path+'\n' in workflow)
ck('Same pinned actions',re.findall(r'uses: (\S+)',workflow)==re.findall(r'uses: (\S+)',text(OLD/'controls/workflow.template.yml.txt')))
inventory=read_json(ROOT/'controls/inherited61_workflow_inventory.json')
base_observation=read_json(ROOT/'preparation/root_authority/actual_base61_workflow_inventory.json')
ck('Exact Root live61 observation',identity(text(ROOT/'preparation/root_authority/actual_base61_workflow_inventory.json'))['sha256']=='30ae007c9859bc1198a149c45b2c49fd274674889664c5dbeb39f41eb8d7e2ac')
ck('Literal61 actual-base workflow entries',inventory['files']==base_observation['files'])
old61=read_json(OLD/'controls/inherited61_workflow_inventory.json')['files']
ck('All61 prior identities match actual base',{r['path']:(r['git_blob'],r['bytes']) for r in inventory['files']}=={r['path']:(r['git_blob'],r['bytes']) for r in old61})
ck('Executed628 workflow not inherited','.github/workflows/ffba-target-pairs-native628.yml' not in {r['path'] for r in inventory['files']})
ck('All61 unique inherited workflow identities',inventory['count']==len(inventory['files'])==len({r['path'] for r in inventory['files']})==61)
ck('Only one new629 gives62 total',inventory['expected_total_after_one_new629_workflow']==62)
if REPAIR_PEER:
 ck('Current complete independent repair peer',plan['targets'][0]['source_review']['status']=='COMPLETE_INDEPENDENT_REPAIR_REVIEW_ATTACHED')
 ck('Repair report exact local binding',identity(text(ROOT/'controls/adopted_peers/target_01_repair_tail_peer.json'))==REPAIR_PEER['report'])
status='PASS' if REPAIR_PEER else 'PASS_STATIC_DATA_SOURCE_PEER_ATTACHMENT_PENDING'
put('preparation/author_validation.json',{'schema':'p196-native629-static-author-validation/v1','status':status,'checks':len(checks),'failed':0,'results':checks,'independent_repair_peer_attached':bool(REPAIR_PEER),'subject_imports':0,'provider_execution':0,'archive':0,'native':0,'lean':0,'checker':0,'original_log':0,'ref':0})
print(js({'status':status,'checks':len(checks),'failed':0,'targets':25,'audits':105,'pairs':293,'provider':identity(provider),'harness':identity(harness),'runtime':identity(runtime),'workflow':identity(workflow)}))
