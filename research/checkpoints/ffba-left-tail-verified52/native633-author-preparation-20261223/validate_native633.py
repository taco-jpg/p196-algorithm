"""Static data/source/inverse validation. Never import a subject tool."""
from common import *
import ast
checks = []
def ck(name, value):
    checks.append({'name': name, 'pass': bool(value)})
    require(value, name)
spec = read_json(ROOT/'provider/copy632_spec.json'); plan = read_json(ROOT/'controls/target_plan.json')
provider = text(ROOT/'provider/copy_original632_selected309.py'); old_provider = text(OLD/'provider/copy_original631_selected301.py')
harness = text(ROOT/'controls/run_new_targets.py'); runtime = text(ROOT/'controls/restore_runtime36.py')
workflow = text(ROOT/'controls/workflow.template.yml.txt'); oldworkflow = text(OLD/'controls/workflow.template.yml.txt')
for folder,name in [('provider','copy_original632_selected309.py'),*[('controls',n) for n in ['run_new_targets.py','restore_runtime36.py','validate_static.py','trusted_build.py','install_runtime36.py','historical_inventory_downloader.py']]]:
    ast.parse(text(ROOT/folder/name)); ck('AST parse only:'+name,True)
ck('Exact current644 core',text(ROOT/'controls/core644.json') == CORE_TEXT)
ck('Exact full Root scope',text(ROOT/'controls/root_authority/ROOT_SCOPE.json') == SCOPE_TEXT)
ck('Exact standalone309 closure',read_json(ROOT/'controls/accepted309_closure.json') == CLOSURE)
ck('Literal previous636 catalog',CORE['pairs'][:-8] == read_json(OLD/'controls/core636.json')['pairs'])
ck('Exactly eight637-644 added',ACCEPTANCE['accepted_ordinals'] == list(range(637,645)) and ACCEPTANCE['new_pairs'] == CORE['pairs'][636:644])
ck('Unaccepted failed batch',ACCEPTANCE['whole_batch_passed'] is False and ACCEPTANCE['whole_batch_acceptance'] is False)
ck('Failed ninth excluded',ACCEPTANCE['failed_target']['position'] == 9 and ACCEPTANCE['failed_target']['module'] not in AUTHORITY)
ck('Actual executed632',ACTUAL['candidate'] == ORIGINAL_HEAD and ACTUAL['tree'] == ORIGINAL_TREE and ACTUAL['workflows'] == 65)
for name,pin in spec['input_pins'].items(): ck('Pinned provider input:'+name,identity((ROOT/'provider'/name).read_bytes()) == pin)
for name,path in [('original632_target_plan.json',OLD/'controls/target_plan.json'),('prior_selected301_pairs.json',OLD/'provider/selected301_pairs.json'),('prior_copy631_spec.json',OLD/'provider/copy631_spec.json'),('evidence/original_workflow.yml.txt',OLD/'controls/workflow.template.yml.txt'),('evidence/original_run_new_targets.py.txt',OLD/'controls/run_new_targets.py'),('evidence/original_restore_runtime36.py.txt',OLD/'controls/restore_runtime36.py')]:
    ck('Literal executed evidence:'+name,text(ROOT/'provider'/name) == text(path))
ck('Whole executed Root binding',text(ROOT/'provider/evidence/original_candidate_binding.json') == CANDIDATE_TEXT)
ck('Exact retained artifact',spec['artifact'] == {'id':ARTIFACT_ID,'size_in_bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA,'workflow_run':INTAKE_SCOPE['original_artifact']['workflow_run']})
ck('Original run/job/attempt/head',(spec['original']['run'],spec['original']['job'],spec['original']['attempt'],spec['original']['head']) == (ORIGINAL_RUN,ORIGINAL_JOB,1,ORIGINAL_HEAD))
ck('Exact groups',spec['selected_groups'] == {'ORIGINAL632_SELECTED301_INPUT':301,'ORIGINAL632_ACCEPTED_PREFIX_TARGET':8})
ck('Unique309 ordered tuples',len(SELECTED) == 309 and len({r['module'] for r in SELECTED}) == 309 and [r['ordinal'] for r in SELECTED] == [r['ordinal'] for r in PAIRS])
prior_by = {r['module']:r for r in OLD_SELECTED}; success_by = {r['module']:r for r in successes}; prefix_plans = {r['module']:r for r in OLD_PLAN['targets'][:8]}
seen = set(); total = 0
for row in SELECTED:
    name = row['module']; authority = AUTHORITY[name]; prior = prior_by.get(name); success = success_by.get(name)
    ck('Full current tuple:'+name,all(row[k] == authority[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']))
    ck('Accepted import order:'+name,all(not d.startswith('P196.') or d in seen for d in row['imports']))
    ck('Actual original632 root:'+name,row['original_location'] == MAIN_ROOT)
    ck('Exact provenance:'+name,row['provenance'] == ('ORIGINAL632_SELECTED301_INPUT' if prior else 'ORIGINAL632_ACCEPTED_PREFIX_TARGET'))
    if prior:
        ck('Literal prior301 tuple:'+name,all(row[k] == prior[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']))
    else:
        ck('Original accepted prefix tuple:'+name,success is not None and row['ordinal'] == 636+success['position'] and prefix_plans[name]['direct_imports'] == row['imports'] and success['source_sha256'] == row['source_sha256'] and success['object_sha256'] == row['object_sha256'])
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
ck('All old301 plus eight pairs',PAIRS[:-8] == read_json(OLD/'controls/accepted301_closure.json')['pairs'] and [r['ordinal'] for r in PAIRS[-8:]] == list(range(637,645)))
ck('Exact byte totals',total == PAIR_BYTES == 225087055 and total+RUNTIME_BYTES == TOTAL_BYTES == 785503633)
ck('618 proof bodies plus runtime',spec['selected_source_object_members'] == 618 and spec['opened_member_body_limit'] == 619)
ck('Prefix/CRC unobserved',spec['member_identity']['full_zip_prefix_observed'] is False and spec['member_identity']['crc32_observed'] is False)
ck('True historical runtime suffix',spec['auxiliary_runtime_archive']['archive_suffix'] == RUNTIME_SUFFIX == 'p196_native632_original631_copy301/runtime/P196_Completion36_Runtime_51818078399.zip')
ck('Exact unchanged runtime ZIP',spec['auxiliary_runtime_archive']['bytes'] == 560416578 and spec['auxiliary_runtime_archive']['sha256'] == '52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38')
oldspec = read_json(OLD/'provider/copy631_spec.json')
for key,value in oldspec['guards'].items():
    if key not in ['max_archive_expanded_bytes','transport_disk_free_minimum_bytes']: ck('Unchanged guard:'+key,spec['guards'][key] == value)
ck('Exact enclosing/expanded cap',spec['guards']['max_archive_expanded_bytes'] == ARTIFACT_BYTES == 997355313)
ck('Exact derived disk floor',spec['guards']['transport_disk_free_minimum_bytes'] == ARTIFACT_BYTES+TOTAL_BYTES+67108864 == 1849967810)
def constants(src):
    result = {}
    for node in ast.parse(src).body:
        if isinstance(node,ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0],ast.Name):
            try: result[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError,TypeError): pass
    return result
pc = constants(provider)
for key,value in {'ARTIFACT_ID':ARTIFACT_ID,'ARTIFACT_BYTES':ARTIFACT_BYTES,'ARTIFACT_SHA':ARTIFACT_SHA,'CORE_SHA':CORE_SHA,'SPEC_SHA':identity(text(ROOT/'provider/copy632_spec.json'))['sha256'],'PAIR_BYTES':PAIR_BYTES,'MAX_TOTAL':TOTAL_BYTES,'RUNTIME_BYTES':RUNTIME_BYTES,'RUNTIME_SHA':spec['auxiliary_runtime_archive']['sha256'],'MAIN_ROOT':MAIN_ROOT,'RUNTIME_SUFFIX':RUNTIME_SUFFIX,'ORIGINAL_HEAD':ORIGINAL_HEAD}.items():
    ck('Provider constant:'+key,pc[key] == value)
provider_fields = ['acceptance["accepted_ordinals"] == [637, 638, 639, 640, 641, 642, 643, 644]','acceptance["whole_batch_acceptance"] is False','core["pairs"][636:644]','plan["accepted_catalog_unchanged"] == 636','len(plan["targets"]) == 17','== 84,','len(prior) == 301','prior_spec["selected_pair_bytes"] == 203501013','len(originals) == 8','[row["position"] for row in originals] == [1, 2, 3, 4, 5, 6, 7, 8]','plan["targets"][:8]','acceptance["failed_target"]["position"] == 9','ordinal == 636 + origin["position"]','"ORIGINAL632_SELECTED301_INPUT": 301, "ORIGINAL632_ACCEPTED_PREFIX_TARGET": 8','spec["selected_source_object_members"] == 618','spec["opened_member_body_limit"] == 619','len(resolved) == 619','"copied_source_files": 309, "copied_object_files": 309','plan["providers"][0]["id"] == "original631"','download = work / "'+DOWNLOAD_NAME+'"']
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
        if node.id in ['copy631','copy632']: node.id = 'copy_successor'
        return node
    def visit_Attribute(self,node):
        self.generic_visit(node)
        if node.attr in ['copy631_work','copy632_work']: node.attr = 'copy_successor_work'
        return node
    def visit_FunctionDef(self,node):
        self.generic_visit(node)
        if node.name in ['copy631','copy632']: node.name = 'copy_successor'
        return node
def shape(src): return ast.dump(Shape().visit(ast.parse(src)),include_attributes=False)
ck('Literal provider control flow',shape(provider) == shape(old_provider))
def integer_lists(src): return [[x.value for x in n.elts] for n in ast.walk(ast.parse(src)) if isinstance(n,ast.List) and n.elts and all(isinstance(x,ast.Constant) and isinstance(x.value,int) and not isinstance(x.value,bool) for x in n.elts)]
ck('Exact only two integer-list changes',integer_lists(old_provider) == [[636],[1]] and integer_lists(provider) == [list(range(637,645)),list(range(1,9))])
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
for name,pin in execution['unchanged_execution_files'].items():
    ck('Unchanged actual executed tool:'+name,text(ROOT/'controls'/name) == text(OLD/'controls'/name) and identity(text(ROOT/'controls'/name)) == pin)
ck('Native resources literal',plan['resources'] == OLD_PLAN['resources'])
ck('Acceptance criteria literal',plan['acceptance'] == OLD_PLAN['acceptance'])
ck('Runtime unchanged outside transport',{k:v for k,v in plan['runtime'].items() if k != 'transport'} == {k:v for k,v in OLD_PLAN['runtime'].items() if k != 'transport'})
for value in ['len(targets) == 9','== 44,','== 225087055,','len(actual_staged) == 618','== 309,','"PASS_9_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"','"all309_provider_pairs_runtime_zip_and_receipts_unchanged"','"all309_and9_sources_tools_and_verified_prefix_unchanged"','"ORIGINAL632_PROVIDER_SAVED_RUNTIME_ZIP"']:
    ck('Exact harness migration field:'+value,value in harness)
for value in ['"ORIGINAL632_PROVIDER_SAVED_RUNTIME_ZIP"','17941591868','accepted_catalog_unchanged=644','--copy632-work']:
    ck('Exact runtime migration field:'+value,value in runtime)
ck('Fixed9/44/309',len(plan['targets']) == 9 and sum(len(t['expected_audits']) for t in plan['targets']) == 44 and plan['authority']['accepted_pairs'] == 309)
ck('Literal old632 target10-17 records',plan['targets'][1:] == OLD_PLAN['targets'][9:])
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
ck('Only repaired74f5 first source',text(ROOT/'controls'/plan['targets'][0]['source_file']) == REPAIR)
ck('Exact89065 source bytes',sum(t['source_bytes'] for t in plan['targets']) == 89065)
catalog = read_json(ROOT/'controls/provider_catalog.json')
ck('Exact single309 provider union',catalog['providers'] == {'original632':SELECTED} and catalog['union_pairs'] == catalog['selected_pairs'] == 309 and catalog['excluded_superset_modules'] == [])
ck('Provider input-manifest pin',identity(text(ROOT/'controls/provider_inputs/original632.json'))['sha256'] == plan['providers'][0]['input_manifest_sha256'])
for row in read_json(ROOT/'controls/provider_inputs/original632.json')['files']:
    ck('Complete provider input:'+row['path'],identity((ROOT/'provider'/row['path']).read_bytes()) == {k:row[k] for k in ['bytes','sha256','git_blob']})
receipt = plan['providers'][0]['receipt_expected']
for key,value in {'provider_authority_count':644,'artifact_id':ARTIFACT_ID,'artifact_run_id':ORIGINAL_RUN,'artifact_head':ORIGINAL_HEAD,'expected_zip_sha256':ARTIFACT_SHA,'actual_zip_sha256':ARTIFACT_SHA,'expected_zip_bytes':ARTIFACT_BYTES,'core644_sha256':CORE_SHA,'copied_pairs':309,'copied_source_files':309,'copied_object_files':309,'copied_runtime_archives':1,'selected_pair_bytes':PAIR_BYTES,'selected_bytes':TOTAL_BYTES,'opened_archive_member_bodies':619,'new_acceptance_claim':False,'ready_for_new_proof_gate':False}.items():
    ck('Exact receipt expectation:'+key,receipt[key] == value)
ck('Provider receipt schema/status',receipt['schema'] in provider and receipt['status'] in provider)
ck('Provider script pin',plan['providers'][0]['script_sha256'] == identity(provider)['sha256'])
ck('Provider spec pin',receipt['copy_spec_sha256'] == identity(text(ROOT/'provider/copy632_spec.json'))['sha256'])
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
for path in ['p196_native633_preflight',NEW_PROVIDER_WORK,'p196_native633_runtime36_restore',NEW_TARGET_WORK]:
    ck('Complete retained work root:'+path,'            $'+'{{ runner.temp }}/'+path+'\n' in workflow)
ck('Exact unchanged action pins',re.findall(r'uses: (\S+)',workflow) == re.findall(r'uses: (\S+)',oldworkflow))
inventory = read_json(ROOT/'controls/inherited65_workflow_inventory.json')
observed = read_json(ROOT/'preparation/root_authority/actual_base65_workflow_inventory.json')
raw_observed = read_json(ROOT/'preparation/root_authority/actual_base65_workflow_inventory_raw.json')
ck('Original actual Root array preserved',raw_observed == observed['workflows'] and text(ROOT/'preparation/root_authority/actual_base65_workflow_inventory_raw.json') == text(BASE/'native633_root_peer/actual_base_workflow_inventory.json'))
ck('Actual immutable parent',observed['base_commit'] == AUTHORITY_COMMIT == '1417e38ee6c77dfac50ddfdcac0d2ff0fccda7d0' and observed['base_tree'] == AUTHORITY_TREE == '3b4c565cdc3153a773255e73826d8f2cb22837d4')
normal = [{'path':r['path'],'git_blob':r['sha'],'bytes':r['size']} for r in observed['workflows']]
ck('All65 exact workflow identities',inventory['files'] == normal and inventory['count'] == len(normal) == 65 and len({r['path'] for r in normal}) == 65)
prior = {r['path']:(r['git_blob'],r['bytes']) for r in read_json(OLD/'controls/inherited64_workflow_inventory.json')['files']}
expected = {**prior,'.github/workflows/ffba-two-late-zero-native632.yml':(identity(oldworkflow)['git_blob'],identity(oldworkflow)['bytes'])}
ck('Actual65 equals prior64 plus632',{r['path']:(r['git_blob'],r['bytes']) for r in normal} == expected)
ck('No invented628 or already633 workflow','.github/workflows/ffba-target-pairs-native628.yml' not in expected and WORKFLOW_PATH not in expected)
ck('One added workflow gives66',inventory['expected_total_after_one_new633_workflow'] == 66)
for row in normal:
    ck('Ancestry path actual:'+row['path'],row['git_blob'] == expected[row['path']][0] and row['bytes'] == expected[row['path']][1])
ck('Full Cap148 source peer attached',REPAIR_PEER is not None and plan['targets'][0]['source_review']['status'] == 'COMPLETE_INDEPENDENT_REPAIR_REVIEW_ATTACHED')
ck('Full source peer report exact',identity(text(ROOT/'controls/adopted_peers/target_01_repair_cap_peer.json')) == REPAIR_PEER['report'])
ck('Full Cap2854 predecessor literal',read_json(ROOT/'controls/adopted_peers/native632_cap_full_review.json') == CANDIDATE['complete_cap_report'])
ck('Twenty-four predecessor findings',len(CANDIDATE['complete_cap_report']['complete_execution_path_findings']) == 24)
ck('Complete Root1702 report literal',text(ROOT/'controls/adopted_peers/native632_root_gate.json') == text(BASE/'native632_root_peer/review.json'))
ck('Explicit repaired position9',plan['targets'][0]['source_review']['prior_failed_source']['position'] == 9)
ck('No extra research sources',plan['scope_revision']['additional_research_sources'] == 0)
put('preparation/author_validation.json',{'schema':'p196-native633-static-author-validation/v1','status':'PASS','checks':len(checks),'failed':0,'results':checks,'independent_repair_peer_attached':True,'subject_imports':0,'provider_execution':0,'archive':0,'native':0,'lean':0,'checker':0,'original_endpoint':0,'ref':0})
put('preparation/migration_field_checklist.json',{'schema':'p196-native633-exact-migration-checklist/v1','status':'PASS','current_authority':644,'previous_authority':636,'restored_ordinals':list(range(637,645)),'old_prefix_count':8,'old_failed_position':9,'original_run':ORIGINAL_RUN,'original_job':ORIGINAL_JOB,'original_head':ORIGINAL_HEAD,'artifact':spec['artifact'],'selected_pairs':309,'proof_files':618,'proof_bytes':PAIR_BYTES,'selected_bodies':619,'selected_total_bytes':TOTAL_BYTES,'disk_free_minimum':MINIMUM_FREE,'targets':9,'audits':44,'source_bytes':89065,'main_root':MAIN_ROOT,'runtime_suffix':RUNTIME_SUFFIX,'new_provider_destination':NEW_PROVIDER_WORK+'/'+DOWNLOAD_NAME,'base':AUTHORITY_COMMIT,'tree':AUTHORITY_TREE,'inherited_workflows':65,'candidate_workflows':66,'provider_migration_fields':provider_fields,'resources_literal':plan['resources'],'subject_execution':False})
print(js({'status':'PASS','checks':len(checks),'targets':9,'audits':44,'pairs':309,'provider':identity(provider),'harness':identity(harness),'runtime':identity(runtime),'workflow':identity(workflow)}))
