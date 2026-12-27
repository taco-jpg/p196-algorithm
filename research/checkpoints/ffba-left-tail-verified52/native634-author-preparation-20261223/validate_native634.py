"""Static data/source/inverse validation. Never import a subject tool."""
from common import *
import ast
checks = []
def ck(name, value):
    checks.append({'name': name, 'pass': bool(value)})
    require(value, name)
spec = read_json(ROOT/'provider/copy633_spec.json'); plan = read_json(ROOT/'controls/target_plan.json')
provider = text(ROOT/'provider/copy_original633_selected310.py'); old_provider = text(OLD/'provider/copy_original632_selected309.py')
harness = text(ROOT/'controls/run_new_targets.py'); runtime = text(ROOT/'controls/restore_runtime36.py')
workflow = text(ROOT/'controls/workflow.template.yml.txt'); oldworkflow = text(OLD/'controls/workflow.template.yml.txt')
for folder,name in [('provider','copy_original633_selected310.py'),*[('controls',n) for n in ['run_new_targets.py','restore_runtime36.py','validate_static.py','trusted_build.py','install_runtime36.py','historical_inventory_downloader.py']]]:
    ast.parse(text(ROOT/folder/name)); ck('AST parse only:'+name,True)
ck('Exact current645 core',text(ROOT/'controls/core645.json') == CORE_TEXT)
ck('Exact full Root scope',text(ROOT/'controls/root_authority/ROOT_SCOPE.json') == SCOPE_TEXT)
ck('Exact standalone310 closure',read_json(ROOT/'controls/accepted310_closure.json') == CLOSURE)
ck('Literal previous644 catalog',CORE['pairs'][:-1] == read_json(OLD/'controls/core644.json')['pairs'])
ck('Exactly one645 added',ACCEPTANCE['accepted_ordinals'] == [645] and ACCEPTANCE['new_pairs'] == CORE['pairs'][644:645])
ck('Unaccepted failed batch',ACCEPTANCE['whole_batch_passed'] is False and ACCEPTANCE['whole_batch_acceptance'] is False)
ck('Failed second excluded',ACCEPTANCE['failed_target']['position'] == 2 and ACCEPTANCE['failed_target']['module'] not in AUTHORITY)
ck('Actual executed633',ACTUAL['candidate'] == ORIGINAL_HEAD and ACTUAL['tree'] == ORIGINAL_TREE and ACTUAL['workflow_count'] == 66)
for name,pin in spec['input_pins'].items(): ck('Pinned provider input:'+name,identity((ROOT/'provider'/name).read_bytes()) == pin)
for name,path in [('original633_target_plan.json',OLD/'controls/target_plan.json'),('prior_selected309_pairs.json',OLD/'provider/selected309_pairs.json'),('prior_copy632_spec.json',OLD/'provider/copy632_spec.json'),('evidence/original_workflow.yml.txt',OLD/'controls/workflow.template.yml.txt'),('evidence/original_run_new_targets.py.txt',OLD/'controls/run_new_targets.py'),('evidence/original_restore_runtime36.py.txt',OLD/'controls/restore_runtime36.py')]:
    ck('Literal executed evidence:'+name,text(ROOT/'provider'/name) == text(path))
ck('Whole executed Root binding',text(ROOT/'provider/evidence/original_candidate_binding.json') == CANDIDATE_TEXT)
ck('Exact retained artifact',spec['artifact'] == {'id':ARTIFACT_ID,'size_in_bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA,'workflow_run':INTAKE_SCOPE['original_artifact']['workflow_run']})
ck('Original run/job/attempt/head',(spec['original']['run'],spec['original']['job'],spec['original']['attempt'],spec['original']['head']) == (ORIGINAL_RUN,ORIGINAL_JOB,1,ORIGINAL_HEAD))
ck('Exact groups',spec['selected_groups'] == {'ORIGINAL633_SELECTED309_INPUT':309,'ORIGINAL633_ACCEPTED_PREFIX_TARGET':1})
ck('Unique310 ordered tuples',len(SELECTED) == 310 and len({r['module'] for r in SELECTED}) == 310 and [r['ordinal'] for r in SELECTED] == [r['ordinal'] for r in PAIRS])
prior_by = {r['module']:r for r in OLD_SELECTED}; success_by = {r['module']:r for r in successes}; prefix_plans = {r['module']:r for r in OLD_PLAN['targets'][:1]}
seen = set(); total = 0
for row in SELECTED:
    name = row['module']; authority = AUTHORITY[name]; prior = prior_by.get(name); success = success_by.get(name)
    ck('Full current tuple:'+name,all(row[k] == authority[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']))
    ck('Accepted import order:'+name,all(not d.startswith('P196.') or d in seen for d in row['imports']))
    ck('Actual original633 root:'+name,row['original_location'] == MAIN_ROOT)
    ck('Exact provenance:'+name,row['provenance'] == ('ORIGINAL633_SELECTED309_INPUT' if prior else 'ORIGINAL633_ACCEPTED_PREFIX_TARGET'))
    if prior:
        ck('Literal prior309 tuple:'+name,all(row[k] == prior[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']))
    else:
        ck('Original accepted prefix tuple:'+name,success is not None and row['ordinal'] == 644+success['position'] and prefix_plans[name]['direct_imports'] == row['imports'] and success['source_sha256'] == row['source_sha256'] and success['object_sha256'] == row['object_sha256'])
    for kind,ext in [('source','.lean'),('object','.olean')]:
        item = row[kind]; relative = name.replace('.','/')+ext
        ck('Exact member suffix:'+relative,item['relative'] == relative and item['archive_suffix'] == MAIN_ROOT+'/'+relative and item['original_absolute_path'] == '/home/runner/work/_temp/'+MAIN_ROOT+'/'+relative)
        ck('Member hash/mode/unobserved:'+relative,item['sha256'] == authority[kind+'_sha256'] and 0 < item['bytes'] <= 67108864 and item['mode'] == '0444' and item['full_archive_member'] is None)
        size = prior[kind]['bytes'] if prior else prefix_plans[name]['source_bytes'] if kind == 'source' else success['object_bytes']
        ck('Exact saved member size:'+relative,item['bytes'] == size)
        if success: ck('Exact original result path:'+relative,item['original_absolute_path'] == (success['original_builder_result']['source'] if kind == 'source' else success['object_path']))
        total += item['bytes']
    seen.add(name)
ck('Exact transitive set',seen == {r['module'] for r in PAIRS})
ck('All old309 plus one pair',PAIRS[:-1] == read_json(OLD/'controls/accepted309_closure.json')['pairs'] and [r['ordinal'] for r in PAIRS[-1:]] == [645])
ck('Exact byte totals',total == PAIR_BYTES == 226184290 and total+RUNTIME_BYTES == TOTAL_BYTES == 786600868)
ck('620 proof bodies plus runtime',spec['selected_source_object_members'] == 620 and spec['opened_member_body_limit'] == 621)
ck('Prefix/CRC unobserved',spec['member_identity']['full_zip_prefix_observed'] is False and spec['member_identity']['crc32_observed'] is False)
ck('True historical runtime suffix',spec['auxiliary_runtime_archive']['archive_suffix'] == RUNTIME_SUFFIX == 'p196_native633_original632_copy309/runtime/P196_Completion36_Runtime_51818078399.zip')
ck('Exact unchanged runtime ZIP',spec['auxiliary_runtime_archive']['bytes'] == 560416578 and spec['auxiliary_runtime_archive']['sha256'] == '52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38')
oldspec = read_json(OLD/'provider/copy632_spec.json')
for key,value in oldspec['guards'].items():
    if key not in ['max_archive_expanded_bytes','transport_disk_free_minimum_bytes']: ck('Unchanged guard:'+key,spec['guards'][key] == value)
ck('Exact enclosing/expanded cap',spec['guards']['max_archive_expanded_bytes'] == ARTIFACT_BYTES == 1019885159)
ck('Exact derived disk floor',spec['guards']['transport_disk_free_minimum_bytes'] == ARTIFACT_BYTES+TOTAL_BYTES+67108864 == 1873594891)
def constants(src):
    result = {}
    for node in ast.parse(src).body:
        if isinstance(node,ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0],ast.Name):
            try: result[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError,TypeError): pass
    return result
pc = constants(provider)
for key,value in {'ARTIFACT_ID':ARTIFACT_ID,'ARTIFACT_BYTES':ARTIFACT_BYTES,'ARTIFACT_SHA':ARTIFACT_SHA,'CORE_SHA':CORE_SHA,'SPEC_SHA':identity(text(ROOT/'provider/copy633_spec.json'))['sha256'],'PAIR_BYTES':PAIR_BYTES,'MAX_TOTAL':TOTAL_BYTES,'RUNTIME_BYTES':RUNTIME_BYTES,'RUNTIME_SHA':spec['auxiliary_runtime_archive']['sha256'],'MAIN_ROOT':MAIN_ROOT,'RUNTIME_SUFFIX':RUNTIME_SUFFIX,'ORIGINAL_HEAD':ORIGINAL_HEAD}.items():
    ck('Provider constant:'+key,pc[key] == value)
provider_fields = ['acceptance["accepted_ordinals"] == [645]','acceptance["whole_batch_acceptance"] is False','core["pairs"][644:645]','plan["accepted_catalog_unchanged"] == 644','len(plan["targets"]) == 9','== 44,','len(prior) == 309','prior_spec["selected_pair_bytes"] == 225087055','len(originals) == 1','[row["position"] for row in originals] == [1]','plan["targets"][:1]','acceptance["failed_target"]["position"] == 2','ordinal == 644 + origin["position"]','"ORIGINAL633_SELECTED309_INPUT": 309, "ORIGINAL633_ACCEPTED_PREFIX_TARGET": 1','spec["selected_source_object_members"] == 620','spec["opened_member_body_limit"] == 621','len(resolved) == 621','"copied_source_files": 310, "copied_object_files": 310','plan["providers"][0]["id"] == "original632"','download = work / "'+DOWNLOAD_NAME+'"']
for value in provider_fields: ck('Exact provider migration field:'+value,value in provider)
def functions(src): return {n.name:ast.get_source_segment(src,n) for n in ast.parse(src).body if isinstance(n,ast.FunctionDef)}
for name in ['require','sha','encoded','file_sha','canonical_local','member_name','read_pinned_json','safe_error']:
    ck('Literal provider utility:'+name,functions(provider)[name] == functions(old_provider)[name])
class Shape(ast.NodeTransformer):
    def visit_Constant(self,node):
        if isinstance(node.value,str): return ast.copy_location(ast.Constant(value='STRING'),node)
        if isinstance(node.value,int) and not isinstance(node.value,bool): return ast.copy_location(ast.Constant(value=0),node)
        return node
    def visit_List(self,node):
        if node.elts and all(isinstance(x,ast.Constant) and isinstance(x.value,int) and not isinstance(x.value,bool) for x in node.elts):
            node.elts = [ast.Constant(value=0)]; return node
        return self.generic_visit(node)
    def visit_Name(self,node):
        if node.id in ['copy632','copy633']: node.id = 'copy_successor'
        return node
    def visit_Attribute(self,node):
        self.generic_visit(node)
        if node.attr in ['copy632_work','copy633_work']: node.attr = 'copy_successor_work'
        return node
    def visit_FunctionDef(self,node):
        self.generic_visit(node)
        if node.name in ['copy632','copy633']: node.name = 'copy_successor'
        return node
def shape(src): return ast.dump(Shape().visit(ast.parse(src)),include_attributes=False)
ck('Literal provider control flow',shape(provider) == shape(old_provider))
def integer_lists(src): return [[x.value for x in n.elts] for n in ast.walk(ast.parse(src)) if isinstance(n,ast.List) and n.elts and all(isinstance(x,ast.Constant) and isinstance(x.value,int) and not isinstance(x.value,bool) for x in n.elts)]
ck('Exact only two integer-list changes',integer_lists(old_provider) == [list(range(637,645)),list(range(1,9))] and integer_lists(provider) == [[645],[1]])
execution = read_json(ROOT/'preparation/execution_delta.json'); pd = read_json(ROOT/'provider/source_delta.json')
for name,delta in [('provider',pd['line_inverse']),*execution['files'].items()]:
    before = old_provider if name == 'provider' else text(OLD/'controls'/name)
    after = provider if name == 'provider' else text(ROOT/'controls'/name)
    ck('Complete delta identities:'+name,delta['before'] == identity(before) and delta['after'] == identity(after))
    fwd = before.splitlines(keepends=True); rev = after.splitlines(keepends=True)
    for edit in delta['edits']:
        ck('Actual inverse line:'+name+':'+str(edit['line']),fwd[edit['line']-1] == edit['before'] and rev[edit['line']-1] == edit['after'])
        fwd[edit['line']-1] = edit['after']; rev[edit['line']-1] = edit['before']
    ck('Whole forward and inverse:'+name,''.join(fwd) == after and ''.join(rev) == before)
for name,code in [('run_new_targets.py',harness),('restore_runtime36.py',runtime)]:
    ck('Literal executable control flow:'+name,shape(code) == shape(text(OLD/'controls'/name)))
    ck('Exact plan pin:'+name,constants(code)['PLAN_SHA'] == identity(text(ROOT/'controls/target_plan.json'))['sha256'])
ck('Harness current core pin',constants(harness)['CORE_SHA'] == CORE_SHA)
regex_lines = [line for line in harness.splitlines() if 'imports = re.findall' in line]
old_regex_lines = [line for line in text(OLD/'controls/run_new_targets.py').splitlines() if 'imports = re.findall' in line]
ck('Exact import-regex literal preserved',regex_lines == old_regex_lines and len(regex_lines) == 1 and "[A-Za-z_0-9.']*" in regex_lines[0])
for name,pin in execution['unchanged_execution_files'].items():
    ck('Unchanged actual executed tool:'+name,text(ROOT/'controls'/name) == text(OLD/'controls'/name) and identity(text(ROOT/'controls'/name)) == pin)
ck('Native resources literal',plan['resources'] == OLD_PLAN['resources'])
ck('Acceptance criteria literal',plan['acceptance'] == OLD_PLAN['acceptance'])
ck('Runtime unchanged outside transport',{k:v for k,v in plan['runtime'].items() if k != 'transport'} == {k:v for k,v in OLD_PLAN['runtime'].items() if k != 'transport'})
for value in ['len(targets) == 8','== 39,','== 226184290,','len(actual_staged) == 620','== 310,','"PASS_8_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"','"all310_provider_pairs_runtime_zip_and_receipts_unchanged"','"all310_and8_sources_tools_and_verified_prefix_unchanged"','"ORIGINAL633_PROVIDER_SAVED_RUNTIME_ZIP"']:
    ck('Exact harness migration field:'+value,value in harness)
for value in ['"ORIGINAL633_PROVIDER_SAVED_RUNTIME_ZIP"','17941749672','accepted_catalog_unchanged=645','--copy633-work']:
    ck('Exact runtime migration field:'+value,value in runtime)
ck('Fixed8/39/310',len(plan['targets']) == 8 and sum(len(t['expected_audits']) for t in plan['targets']) == 39 and plan['authority']['accepted_pairs'] == 310)
ck('Literal old633 target3-9 records',plan['targets'][1:] == OLD_PLAN['targets'][2:])
emitted = {r['module'] for r in PAIRS}; target_names = set()
for index,target in enumerate(plan['targets'],1):
    name = target['module']; src = text(ROOT/'controls'/target['source_file'])
    ck('Full target source identity:'+name,identity(src) == {'bytes':target['source_bytes'],'sha256':target['source_sha256'],'git_blob':target['source_git_blob']})
    ck('Unique unaccepted target:'+name,name not in AUTHORITY and name not in target_names)
    imports = re.findall(r'^import (\S+)\s*$',src,re.M)
    ck('Complete direct imports:'+name,imports == target['direct_imports'])
    ck('Dependency ordering:'+name,all(not d.startswith('P196.') or d in emitted for d in imports))
    namespaces = []; audits = []
    for line in src.splitlines():
        if line.startswith('namespace '): namespaces.append(line.split()[1])
        elif line == 'end' or line.startswith('end '):
            if namespaces: namespaces.pop()
        elif line.startswith('#print axioms '):
            audit = line[len('#print axioms '):].strip()
            audits.append(audit if audit.startswith('UniformCapLeftTailDynamics.') else '.'.join(namespaces+[audit]))
    ck('All exact audits:'+name,audits == target['expected_audits'])
    ck('Full body count:'+name,len(re.findall(r'^(?:private )?theorem ',src,re.M)) == target['theorem_body_count'])
    ck('Required literal Lean options:'+name,'set_option autoImplicit false' in src and 'set_option maxHeartbeats 4000000' in src)
    ck('No proof placeholders:'+name,not re.search(r'\b(sorry|admit|axiom)\b',src))
    if index > 1: ck('Literal later Lean source:'+name,src == text(OLD/'controls'/target['source_file']))
    emitted.add(name); target_names.add(name)
ck('Only repairedae1c first source',text(ROOT/'controls'/plan['targets'][0]['source_file']) == REPAIR)
ck('Exact74064 source bytes',sum(t['source_bytes'] for t in plan['targets']) == 74064)
catalog = read_json(ROOT/'controls/provider_catalog.json')
ck('Exact single310 provider union',catalog['providers'] == {'original633':SELECTED} and catalog['union_pairs'] == catalog['selected_pairs'] == 310 and catalog['excluded_superset_modules'] == [])
ck('Provider input-manifest pin',identity(text(ROOT/'controls/provider_inputs/original633.json'))['sha256'] == plan['providers'][0]['input_manifest_sha256'])
for row in read_json(ROOT/'controls/provider_inputs/original633.json')['files']:
    ck('Complete provider input:'+row['path'],identity((ROOT/'provider'/row['path']).read_bytes()) == {k:row[k] for k in ['bytes','sha256','git_blob']})
receipt = plan['providers'][0]['receipt_expected']
for key,value in {'provider_authority_count':645,'artifact_id':ARTIFACT_ID,'artifact_run_id':ORIGINAL_RUN,'artifact_head':ORIGINAL_HEAD,'expected_zip_sha256':ARTIFACT_SHA,'actual_zip_sha256':ARTIFACT_SHA,'expected_zip_bytes':ARTIFACT_BYTES,'core645_sha256':CORE_SHA,'copied_pairs':310,'copied_source_files':310,'copied_object_files':310,'copied_runtime_archives':1,'selected_pair_bytes':PAIR_BYTES,'selected_bytes':TOTAL_BYTES,'opened_archive_member_bodies':621,'new_acceptance_claim':False,'ready_for_new_proof_gate':False}.items():
    ck('Exact receipt expectation:'+key,receipt[key] == value)
ck('Provider receipt schema/status',receipt['schema'] in provider and receipt['status'] in provider)
ck('Provider script pin',plan['providers'][0]['script_sha256'] == identity(provider)['sha256'])
ck('Provider spec pin',receipt['copy_spec_sha256'] == identity(text(ROOT/'provider/copy633_spec.json'))['sha256'])
for row in read_json(ROOT/'controls/controls_manifest.json')['files']:
    raw = (ROOT/'controls'/row['path']).read_bytes()
    ck('Execution manifest input:'+row['path'],len(raw) == row['bytes'] and identity(raw)['sha256'] == row['sha256'])
ck('Workflow manifest pin','--manifest-sha '+identity(text(ROOT/'controls/controls_manifest.json'))['sha256'] in workflow)
ck('Single repository/branch/attempt job',workflow.count('  original_ordered:') == 1 and 'github.run_attempt == 1' in workflow and "github.repository == 'taco-jpg/p196-algorithm'" in workflow)
ck('Only reserved new branch',workflow.count(BRANCH) == 2 and OLD_PLAN['activation_branch'] not in workflow)
ck('Exact triggering checkout','ref: ${{ github.sha }}' in workflow and 'persist-credentials: false' in workflow)
ck('Both sparse siblings',PREFIX+CONTROL_PREFIX in workflow and PREFIX+PROVIDER_PREFIX in workflow)
exclusion = '            !'+'$'+'{{ runner.temp }}/'+NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME+'\n'
ck('One exact upload-only exclusion',workflow.count(exclusion) == 1 and len(re.findall(r'^\s*!',workflow,re.M)) == 1)
ck('Actual download basename','download = work / "'+DOWNLOAD_NAME+'"' in provider)
for line in ['        if: always()','          include-hidden-files: true','          compression-level: 0','          retention-days: 90','    timeout-minutes: 120','        timeout-minutes: 45']:
    ck('Literal workflow guard/retention:'+line,line in workflow and line in oldworkflow)
for path in ['p196_native634_preflight',NEW_PROVIDER_WORK,'p196_native634_runtime36_restore',NEW_TARGET_WORK]:
    ck('Complete retained work root:'+path,'            $'+'{{ runner.temp }}/'+path+'\n' in workflow)
ck('Exact unchanged action pins',re.findall(r'uses: (\S+)',workflow) == re.findall(r'uses: (\S+)',oldworkflow))
inventory = read_json(ROOT/'controls/inherited66_workflow_inventory.json')
observed = read_json(ROOT/'preparation/root_authority/actual_base66_workflow_inventory.json')
raw_observed = read_json(ROOT/'preparation/root_authority/actual_base66_workflow_inventory_raw.json')
ck('Original actual Root array preserved',raw_observed == observed['workflows'] and text(ROOT/'preparation/root_authority/actual_base66_workflow_inventory_raw.json') == text(BASE/'root105_checkpoint/actual_accepted645_workflow_inventory.json'))
ck('Actual immutable parent',observed['base_commit'] == AUTHORITY_COMMIT == '1094d26a54f9fa650ec6b1413d8babaf385e964c' and observed['base_tree'] == AUTHORITY_TREE == '7524827d61dd206fd507002a7f59c9f3310a76f3')
normal = [{'path':r['path'],'git_blob':r['sha'],'bytes':r['size']} for r in observed['workflows']]
ck('All66 exact workflow identities',inventory['files'] == normal and inventory['count'] == len(normal) == 66 and len({r['path'] for r in normal}) == 66)
prior = {r['path']:(r['git_blob'],r['bytes']) for r in read_json(OLD/'controls/inherited65_workflow_inventory.json')['files']}
expected = {**prior,'.github/workflows/ffba-phase40-sources-native633.yml':(identity(oldworkflow)['git_blob'],identity(oldworkflow)['bytes'])}
ck('Actual66 equals prior65 plus633',{r['path']:(r['git_blob'],r['bytes']) for r in normal} == expected)
ck('No invented628 or already634 workflow','.github/workflows/ffba-target-pairs-native628.yml' not in expected and WORKFLOW_PATH not in expected)
ck('One added workflow gives67',inventory['expected_total_after_one_new634_workflow'] == 67)
for row in normal:
    ck('Ancestry path actual:'+row['path'],row['git_blob'] == expected[row['path']][0] and row['bytes'] == expected[row['path']][1])
ck('Full Cap89 source peer attached',REPAIR_PEER is not None and plan['targets'][0]['source_review']['status'] == 'COMPLETE_INDEPENDENT_REPAIR_REVIEW_ATTACHED')
ck('Full source peer report exact',identity(text(ROOT/'controls/adopted_peers/target_01_repair_cap_peer.json')) == REPAIR_PEER['report'])
ck('Full Cap2830 predecessor literal',read_json(ROOT/'controls/adopted_peers/native633_cap_full_review.json') == CANDIDATE['complete_cap_report'])
ck('Twenty-four predecessor findings',len(CANDIDATE['complete_cap_report']['complete_execution_path_findings']) == 24)
ck('Complete Root718 report literal',text(ROOT/'controls/adopted_peers/native633_root_gate.json') == text(BASE/'native633_root_peer/review.json'))
ck('Explicit repaired position2',plan['targets'][0]['source_review']['prior_failed_source']['position'] == 2)
ck('No extra research sources',plan['scope_revision']['additional_research_sources'] == 0)
put('preparation/author_validation.json',{'schema':'p196-native634-static-author-validation/v1','status':'PASS','checks':len(checks),'failed':0,'results':checks,'independent_repair_peer_attached':True,'subject_imports':0,'provider_execution':0,'archive':0,'native':0,'lean':0,'checker':0,'original_endpoint':0,'ref':0})
put('preparation/migration_field_checklist.json',{'schema':'p196-native634-exact-migration-checklist/v1','status':'PASS','current_authority':645,'previous_authority':644,'restored_ordinals':[645],'old_prefix_count':1,'old_failed_position':2,'original_run':ORIGINAL_RUN,'original_job':ORIGINAL_JOB,'original_head':ORIGINAL_HEAD,'artifact':spec['artifact'],'selected_pairs':310,'proof_files':620,'proof_bytes':PAIR_BYTES,'selected_bodies':621,'selected_total_bytes':TOTAL_BYTES,'disk_free_minimum':MINIMUM_FREE,'targets':8,'audits':39,'source_bytes':74064,'main_root':MAIN_ROOT,'runtime_suffix':RUNTIME_SUFFIX,'new_provider_destination':NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME,'base':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'inherited_workflows':66,'candidate_workflows':67,'provider_migration_fields':provider_fields,'resources_literal':plan['resources'],'subject_execution':False})
print(js({'status':'PASS','checks':len(checks),'targets':8,'audits':39,'pairs':310,'provider':identity(provider),'harness':identity(harness),'runtime':identity(runtime),'workflow':identity(workflow)}))
