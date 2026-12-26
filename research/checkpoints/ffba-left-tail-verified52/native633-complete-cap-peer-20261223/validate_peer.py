"""Independent native633 static review. No subject imports or execution."""
from pathlib import Path
import ast, collections, hashlib, json, re
ROOT = Path(__file__).resolve().parent.parent
P = ROOT / 'native633'
O = Path(__file__).resolve().parent
checks = []
def pin(value):
    b=value.encode() if isinstance(value,str) else value
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),computed_git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def load(path): return json.loads(path.read_text())
def save(name,value):
    path=O/name;path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(value if isinstance(value,str) else json.dumps(value,indent=2)+'\n')
def check(group,label,condition):
    checks.append(dict(group=group,check=label,passed=bool(condition)))
    if not condition:raise AssertionError(group+': '+label)
def same_pin(b,row):
    q=pin(b)
    return q['bytes']==row['bytes'] and q['sha256']==row['sha256'] and q['computed_git_blob']==row.get('computed_git_blob',row.get('git_blob',q['computed_git_blob']))
anchors=load(O/'anchors.json')
mapbytes=(P/'COMPLETE_RECOVERY_MAP.json').read_bytes()
bindingbytes=(P/'LOCAL_BINDING.json').read_bytes()
check('frozen','author map handoff',same_pin(mapbytes,anchors['author_map']))
check('frozen','author binding handoff',same_pin(bindingbytes,anchors['author_binding']))
mp,binding=json.loads(mapbytes),json.loads(bindingbytes)
check('map','complete binding text',mp['binding_text'].encode()==bindingbytes and mp['binding']==binding)
check('map','binding identity',same_pin(bindingbytes,mp['binding_identity']))
check('map','exact section count',len(binding['files'])==binding['exact_file_count']==anchors['file_count'])
seen,total=set(),0
for row in binding['files']:
    section,name=row['section'],row['path'];key=section+'/'+name;b=(P/section/name).read_bytes()
    check('fresh_file',key,same_pin(b,row))
    check('complete_map_body',key,mp['sections'][section]['files'][name].encode()==b)
    check('unique_path',key,key not in seen);seen.add(key);total+=len(b)
check('map','exact section bytes',total==binding['exact_file_bytes']==anchors['file_bytes'])
check('map','complete path sets',seen=={s+'/'+n for s,v in mp['sections'].items() for n in v['files']})
for section in ('provider','controls','preparation'):
    d=load(P/section/'SECTION_MANIFEST.json')
    check('section',section+' count',d['file_count_excluding_manifest']==len(d['files']))
    for row in d['files']:check('section',section+'/'+row['path'],same_pin((P/section/row['path']).read_bytes(),row))
sparse=load(P/'preparation/sparse_checkout_attachment_readback.json')
check('sparse','actual sibling count',sparse['file_count']==len(sparse['files'])==anchors['sparse_files'])
for row in sparse['files']:
    b=Path(row['local_preview_path']).read_bytes();section=row['section']
    name=row['publication_path'].removeprefix(mp['sections'][section]['prefix']+'/')
    check('sparse_file',row['publication_path'],same_pin(b,row))
    check('sparse_attachment',row['publication_path'],name in mp['sections'][section]['files'] and b==mp['sections'][section]['files'][name].encode())

core=load(P/'provider/core644.json');authority={r['module']:r for r in core['pairs']}
spec=load(P/'provider/copy632_spec.json');selected=load(P/'provider/selected309_pairs.json')
prior=load(P/'provider/prior_selected301_pairs.json');priorby={r['module']:r for r in prior}
acc=load(P/'provider/original632_acceptance.json');oldplan=load(P/'provider/original632_target_plan.json')
plan=load(P/'controls/target_plan.json');closure=load(P/'controls/accepted309_closure.json')
catalog=load(P/'controls/provider_catalog.json');scope=load(P/'preparation/root_authority/ROOT_SCOPE.json')
check('authority','644 exact current core',len(authority)==len(core['pairs'])==core['accepted_count']==644 and pin((P/'provider/core644.json').read_bytes())['sha256']=='d0be56e01fead8520a07103508baa8285c0d8d9a4e7632651327bfa841146003')
check('authority','control and supplied intake core identical',(P/'controls/core644.json').read_bytes()==(P/'provider/core644.json').read_bytes()==(ROOT/'native632_original_intake/core644.json').read_bytes())
check('authority','first636 tuples literal',core['pairs'][:636]==load(ROOT/'native632/provider/core636.json')['pairs'])
check('authority','eight accepted prefix tuples',acc['accepted_ordinals']==list(range(637,645)) and acc['previous_accepted_count']==636 and acc['accepted_count']==644 and acc['new_pairs']==core['pairs'][636:] and acc['whole_batch_passed'] is False and acc['whole_batch_acceptance'] is False)
check('authority','complete supplied acceptance identity',(P/'provider/original632_acceptance.json').read_bytes()==(ROOT/'native632_original_intake/acceptance644.json').read_bytes() and pin((P/'provider/original632_acceptance.json').read_bytes())['sha256']=='ae480eaacc7f5e2024c4c77a6d155c72a52e9d0f2ddae88021da7194687fe5d8')
check('authority','original run job attempt candidate',(acc['run'],acc['job'],acc['attempt'],acc['original_candidate'])==(52023951421,160854501706,1,'70f83148cc11fb2fd234fdeaed9bdf8b8ebd9e27'))
check('authority','failed ninth target excluded',acc['failed_target']['position']==9 and acc['failed_target']['module'] not in authority)
check('authority','eight successful original positions',[r['position'] for r in acc['successful_targets']]==list(range(1,9)))
successful={r['module']:r for r in acc['successful_targets']}
for i,observed in enumerate(acc['successful_targets']):
    t,a=oldplan['targets'][i],core['pairs'][636+i]
    check('accepted_prefix','exact original position '+str(i+1),observed['module']==t['module']==a['module'] and observed['source_sha256']==t['source_sha256']==a['source_sha256'] and observed['object_sha256']==a['object_sha256'] and observed['expected_audits']==t['expected_audits'])
artifact=load(P/'provider/retained_artifact_metadata.json')['artifacts'][0]
check('artifact','exact immutable identity',(artifact['id'],artifact['size_in_bytes'],artifact['digest'])==(17941591868,997355313,'sha256:451deebeaccfd820386d213ec9507ba555fc16c461845d56b06007f8069c8e0c'))
check('artifact','original run and head',artifact['workflow_run']['id']==acc['run'] and artifact['workflow_run']['head_sha']==acc['original_candidate'])
for name,row in spec['input_pins'].items():check('provider_pin',name,same_pin((P/'provider'/name).read_bytes(),row))
inputs=load(P/'controls/provider_inputs/original632.json')
for row in inputs['files']:check('consumer_input',row['path'],same_pin((P/'provider'/row['path']).read_bytes(),row))
check('selection','exact309 catalog',len(selected)==len(prior)+8==309 and catalog['providers']['original632']==selected and catalog['union_pairs']==309 and catalog['excluded_superset_modules']==[])
pairbytes,emitted=0,set()
for row in selected:
    module,ordinal=row['module'],row['ordinal'];a=core['pairs'][ordinal-1]
    check('tuple',module,all(row[k]==a[k] for k in ['module','imports','source_sha256','object_sha256']))
    check('tuple_order',module,module not in emitted and all(not x.startswith('P196.') or x in emitted for x in row['imports']));emitted.add(module)
    if module in priorby:
        prev=priorby[module]
        check('prior301',module,all(row[k]==prev[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']) and row['provenance']=='ORIGINAL632_SELECTED301_INPUT')
    else:
        new=successful[module];t=oldplan['targets'][new['position']-1]
        check('accepted637_644',module,ordinal==636+new['position'] and 637<=ordinal<=644 and module==t['module'] and row['provenance']=='ORIGINAL632_ACCEPTED_PREFIX_TARGET')
    for kind,ext in [('source','.lean'),('object','.olean')]:
        item=row[kind];relative=module.replace('.','/')+ext;suffix='p196_native632_two_late_zero_remaining/lean/'+relative
        size=priorby[module][kind]['bytes'] if module in priorby else (t['source_bytes'] if kind=='source' else new['object_bytes'])
        check('member',module+'/'+kind,item['relative']==relative and item['archive_suffix']==suffix and item['original_absolute_path']=='/home/runner/work/_temp/'+suffix and item['bytes']==size and 0<size<=67108864 and item['sha256']==row[kind+'_sha256'] and item['mode']=='0444' and item['full_archive_member'] is None)
        pairbytes+=size
check('selection','exact bytes and bodies',pairbytes==spec['selected_pair_bytes']==225087055 and pairbytes+560416578==spec['selected_total_bytes']==785503633 and spec['opened_member_body_limit']==619)
check('selection','monotonic ordinals',[r['ordinal'] for r in selected]==sorted(set(r['ordinal'] for r in selected)))
runtime=spec['auxiliary_runtime_archive'];expected_suffix='p196_native632_original631_copy301/runtime/P196_Completion36_Runtime_51818078399.zip'
check('runtime','actual historical retained root',runtime['archive_suffix']==expected_suffix and runtime['original_absolute_path']=='/home/runner/work/_temp/'+expected_suffix and runtime['bytes']==560416578 and runtime['sha256']=='52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38' and runtime['full_archive_member'] is None)
guards=spec['guards'];authorization=load(P/'provider/transport_bound_authorization.json')
check('guards','artifact-specific transport bounds',guards['max_archive_members']==10000 and guards['max_archive_expanded_bytes']==authorization['max_expanded_member_bytes']==artifact['size_in_bytes']==997355313 and guards['max_accepted_source_or_object_member_bytes']==67108864 and guards['runtime_archive_exact_size_exception']==560416578 and not guards['encrypted_members_allowed'])
check('guards','exact disk bound',guards['transport_disk_free_minimum_bytes']==997355313+785503633+64*1048576)
check('resources','literal prior complete resource dictionary',plan['resources']==oldplan['resources']==authorization['proof_guards_unchanged'])
check('cohort','9 targets44 audits309 inputs',len(plan['targets'])==9 and sum(len(t['expected_audits']) for t in plan['targets'])==44 and len(closure['pairs'])==309 and closure['accepted_count']==644 and closure['targets']==[t['module'] for t in plan['targets']])
check('cohort','old targets10 through17 literal',plan['targets'][1:]==oldplan['targets'][9:])
check('cohort','first repair only',plan['targets'][0]['module']==oldplan['targets'][8]['module'] and plan['targets'][0]['source_sha256']=='74f5c428d81f3ba32b48ff79b03f514cc8db94384dbf1f60d8ba2f1a8109767b')
check('cohort','Root scope whole old9 records',scope['targets']==oldplan['targets'][8:] and scope['accepted_count']==644 and scope['accepted_closure']==closure['pairs'])
for field in ['module','direct_imports','expected_audits','theorem_body_count','autoImplicit_false','max_heartbeats','source_file']:
    check('repair_interface',field,plan['targets'][0][field]==oldplan['targets'][8][field])
prior_targets,reachable=set(),set()
def visit(name):
    if not name.startswith('P196.') or name in reachable:return
    check('reachable',name,name in authority);reachable.add(name)
    for child in authority[name]['imports']:visit(child)
for t in plan['targets']:
    b=(P/'controls'/t['source_file']).read_bytes();s=b.decode();module=t['module']
    check('target_source',module,len(b)==t['source_bytes'] and pin(b)['sha256']==t['source_sha256'] and pin(b)['computed_git_blob']==t['source_git_blob'])
    check('target_imports',module,re.findall(r'^import (.+)$',s,re.M)==t['direct_imports'])
    check('target_audits',module,[x.split('.')[-1] for x in re.findall(r'^#print axioms (.+)$',s,re.M)]==[x.split('.')[-1] for x in t['expected_audits']])
    check('target_options',module,'set_option maxHeartbeats 4000000' in s and 'set_option autoImplicit false' in s)
    check('target_order',module,module not in authority and module not in prior_targets)
    for dep in t['direct_imports']:
        if dep not in prior_targets:visit(dep)
    prior_targets.add(module)
check('closure','exact transitive accepted closure',reachable==emitted=={x['module'] for x in closure['pairs']})
check('closure','all complete tuples',[{k:r[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']} for r in selected]==closure['pairs'])
check('cohort','all source bytes',sum(t['source_bytes'] for t in plan['targets'])==binding['scope']['source_bytes']==89065)
repair_path=P/'controls/adopted_peers/target_01_repair_cap_peer.json';repair=load(repair_path)
priorreview=load(P/'provider/adopted_peers/native632_cap_full_review.json')
check('repair_peer','full Cap148 exact',repair_path.read_bytes()==(ROOT/'phase40_sources_repairca075_cap_peer/review.json').read_bytes() and pin(repair_path.read_bytes())['sha256']=='250d79db3e408aa39499a72c4c06366aba0074a463628f2b0ce6d8fc59c20d03' and repair['validation']['count']==148 and repair['current_source']['sha256']==plan['targets'][0]['source_sha256'])
check('repair_peer','first target attachment',plan['targets'][0]['source_review']['sha256']==pin(repair_path.read_bytes())['sha256'] and plan['targets'][0]['source_review']['checks']==148)
check('repair_peer','full original Env463',pin((P/'controls/adopted_peers/target_01_prior_env463.json').read_bytes())['sha256']=='d06920918024b08b15902bb176c90684f9a7258c8b87ebbb28330418ad82b50d')
check('prior_peer','full Cap2854 and24 findings',pin((P/'provider/adopted_peers/native632_cap_full_review.json').read_bytes())['sha256']=='741309943e7820d495517af42bb9ba187fa28757de57766c32ab686cbb81a226' and (P/'provider/adopted_peers/native632_cap_full_review.json').read_bytes()==(ROOT/'native632_cap_peer/review.json').read_bytes() and priorreview['independent_validation']['checks']==2854 and len(priorreview['complete_execution_path_findings'])==24)
check('prior_peer','full Root1702',pin((P/'provider/adopted_peers/native632_root_gate.json').read_bytes())['sha256']=='ee2b4adfce6f940129fe10d21446127027bf36625b338fe190d056373f043016' and load(P/'provider/adopted_peers/native632_root_gate.json')['independent_static_checks']==1702)
pd=load(P/'provider/source_delta.json');ed=load(P/'preparation/execution_delta.json')
baseline={
 'provider':(P/'provider/history/copy_original631_selected301.py').read_text(),
 'run_new_targets.py':(P/'provider/evidence/original_run_new_targets.py.txt').read_text(),
 'restore_runtime36.py':(P/'provider/evidence/original_restore_runtime36.py.txt').read_text(),
 'workflow.template.yml.txt':(P/'provider/evidence/original_workflow.yml.txt').read_text()}
current={k:((P/'provider/copy_original632_selected309.py') if k=='provider' else P/'controls'/k).read_text() for k in baseline}
inverse_counts={}
for name,delta in [('provider',pd['line_inverse'])]+list(ed['files'].items()):
    old,new=baseline[name],current[name];a,b=old.splitlines(True),new.splitlines(True)
    check('inverse','before pin '+name,same_pin(old,delta['before']))
    check('inverse','after pin '+name,same_pin(new,delta['after']))
    check('inverse','same line count '+name,len(a)==len(b))
    actual={i+1 for i,(x,y) in enumerate(zip(a,b)) if x!=y};declared={x['line'] for x in delta['edits']}
    check('inverse','complete diff coverage '+name,actual==declared and len(declared)==len(delta['edits']))
    forward,reverse=a[:],b[:]
    for row in delta['edits']:
        i=row['line']-1
        check('inverse',name+'/'+str(i+1),a[i]==row['before'] and b[i]==row['after'])
        forward[i]=row['after'];reverse[i]=row['before']
    check('inverse','whole forward '+name,''.join(forward)==new)
    check('inverse','whole inverse '+name,''.join(reverse)==old)
    inverse_counts[name]=len(delta['edits'])
check('inverse','exact delta cardinalities',inverse_counts=={'provider':81,'run_new_targets.py':42,'restore_runtime36.py':10,'workflow.template.yml.txt':32})
oldbinding=load(P/'provider/evidence/original_candidate_binding.json')
actual_candidate_path=ROOT/'native633_root_scope/executed632_candidate_binding.json'
actual_wrapper=load(actual_candidate_path);actual_candidate=actual_wrapper['candidate']
check('baseline','complete actual executed wrapper',(P/'provider/evidence/original_candidate_binding.json').read_bytes()==actual_candidate_path.read_bytes() and oldbinding['status']=='PASS_COMPLETE_FIXED_CANDIDATE_AND_ONCE_EXECUTION_BINDING')
check('baseline','actual executed candidate',actual_candidate['candidate']==acc['original_candidate']==pd['baseline']['commit']==ed['baseline_candidate']=='70f83148cc11fb2fd234fdeaed9bdf8b8ebd9e27' and actual_candidate['status']=='PASS_ACTUAL_FIXED_CANDIDATE' and actual_candidate['checks']==218)
check('baseline','exact tree and parent',(actual_candidate['tree'],actual_candidate['parent'])==('aa1d42813f034f11532ffa78f1215178b097c06d','0a5fcaf3cc16fe04a7c3813cccda0d068c2caf09'))
check('baseline','complete predecessor peer adopted',actual_wrapper['complete_cap_report']==priorreview and actual_wrapper['root_static_report']==load(P/'provider/adopted_peers/native632_root_gate.json') and actual_wrapper['root_static_validation']['checks']==1702)
for name,old in baseline.items():
    if name=='provider':targetpath='research/checkpoints/ffba-left-tail-verified52/original631-selected301-byte-provider-20261223/copy_original631_selected301.py'
    elif name=='workflow.template.yml.txt':targetpath='.github/workflows/ffba-two-late-zero-native632.yml'
    else:targetpath='research/checkpoints/ffba-left-tail-verified52/native632-two-late-zero-runtime-controls-20261223/'+name
    row=actual_candidate['actual_files'][targetpath]
    check('baseline','actual full body '+name,pin(old)['bytes']==row['size'] and pin(old)['computed_git_blob']==row['sha'] and row['mode']=='100644')

def functions(s):
    return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
f_old,f_new=functions(baseline['provider']),functions(current['provider'])
for n in pd['unchanged_utility_names']:check('utility',n,f_old[n]==f_new[n])
check('AST','provider12 complete functions',len(f_new)==12)
check('AST','harness17 complete functions',len(functions(current['run_new_targets.py']))==17)
check('AST','runtime7 complete functions',len(functions(current['restore_runtime36.py']))==7)
for n,row in ed['unchanged_execution_files'].items():
    b=(P/'controls'/n).read_bytes();check('unchanged_execution',n,same_pin(b,row))
    check('unchanged_execution','executed632 identity '+n,b==(ROOT/'native632/controls'/n).read_bytes())
    if n.endswith('.py'):ast.parse(b.decode());check('AST',n,True)
check('resources','literal complete mechanisms',ed['resources_literal']==oldplan['resources']==plan['resources'])
for n,digest in anchors['execution_sha256'].items():
    check('frozen_execution',n,pin((P/n).read_bytes())['sha256']==digest)
manifest=load(P/'controls/controls_manifest.json')
for row in manifest['files']:check('controls_manifest',row['path'],same_pin((P/'controls'/row['path']).read_bytes(),row))
for name in manifest['python_asts']:ast.parse((P/'controls'/name).read_text());check('AST','manifest '+name,True)
check('pins','harness plan',re.search(r'^PLAN_SHA = "([a-f0-9]+)"',current['run_new_targets.py'],re.M).group(1)==pin((P/'controls/target_plan.json').read_bytes())['sha256'])
check('pins','runtime plan',re.search(r'^PLAN_SHA = "([a-f0-9]+)"',current['restore_runtime36.py'],re.M).group(1)==pin((P/'controls/target_plan.json').read_bytes())['sha256'])
check('pins','provider spec',re.search(r'^SPEC_SHA = "([a-f0-9]+)"',current['provider'],re.M).group(1)==pin((P/'provider/copy632_spec.json').read_bytes())['sha256'])
workflow=current['workflow.template.yml.txt']
check('workflow','manifest pin',re.search(r'--manifest-sha ([a-f0-9]+)',workflow).group(1)==pin((P/'controls/controls_manifest.json').read_bytes())['sha256'])
check('workflow','single exact enclosing ZIP upload exclusion',re.findall(r'^\s+!(.+)$',workflow,re.M)==['${{ runner.temp }}/p196_native633_original632_copy309/P196_Original632_52023951421.zip'])
check('workflow','attempt1 exact repository and branch',"github.repository == 'taco-jpg/p196-algorithm' && github.ref == 'refs/heads/ci/ffba-phase40-sources-repair633-20261223' && github.run_attempt == 1" in workflow)
check('workflow','permissions read only','permissions:\n  contents: read\n  actions: read\n' in workflow)
check('workflow','execution ordering',workflow.index('validate_static.py')<workflow.index('copy_original632_selected309.py')<workflow.index('restore_runtime36.py')<workflow.index('run_new_targets.py')<workflow.index('if: always()'))
check('workflow','timeouts unchanged',re.findall(r'timeout-minutes: \d+',workflow)==re.findall(r'timeout-minutes: \d+',baseline['workflow.template.yml.txt']))
check('workflow','pinned actions literal',re.findall(r'uses: (.+)',workflow)==re.findall(r'uses: (.+)',baseline['workflow.template.yml.txt']))
check('workflow','triggering SHA and no persisted credentials','ref: ${{ github.sha }}' in workflow and 'persist-credentials: false' in workflow and 'fetch-depth: 1' in workflow)
check('workflow','retention unchanged','cancel-in-progress: false' in workflow and 'compression-level: 0' in workflow and 'include-hidden-files: true' in workflow and 'retention-days: 90' in workflow)
check('workflow','both actual sparse prefixes',all(v['prefix'] in workflow for s,v in mp['sections'].items() if s in ['provider','controls']))
inv=load(P/'controls/inherited65_workflow_inventory.json')
obs=load(P/'preparation/root_authority/actual_base65_workflow_inventory.json')
check('ancestry','actual base identity',inv['commit']==obs['base_commit']==binding['candidate']['parent']=='1417e38ee6c77dfac50ddfdcac0d2ff0fccda7d0' and inv['tree']==obs['base_tree']==binding['candidate']['parent_tree']=='3b4c565cdc3153a773255e73826d8f2cb22837d4')
check('ancestry','65 unchanged plus one',inv['count']==len(inv['files'])==len(obs['workflows'])==65 and inv['expected_total_after_one_new633_workflow']==binding['candidate']['expected_total_with_one_new_workflow']==66)
rawobs=load(P/'preparation/root_authority/actual_base65_workflow_inventory_raw.json')
check('ancestry','whole exact Root array',obs['workflows']==rawobs and len(rawobs)==65 and (P/'preparation/root_authority/actual_base65_workflow_inventory_raw.json').read_bytes()==(ROOT/'native633_root_scope/actual_base65_workflow_inventory_raw.json').read_bytes())
observed={r['path']:r for r in obs['workflows']}
for row in inv['files']:
    check('ancestry_row',row['path'],row['bytes']==observed[row['path']]['size'] and row['git_blob']==observed[row['path']]['sha'] and observed[row['path']]['type']=='file')
check('ancestry','executed632 present and no633',any('native632' in p for p in observed) and not any('native633' in p for p in observed))
check('ancestry','exact Root observed evidence',same_pin((P/'preparation/root_authority/actual_base65_workflow_inventory.json').read_bytes(),inv['root_actual_observation']))
check('ancestry','actual Root file unchanged',(P/'preparation/root_authority/actual_base65_workflow_inventory.json').read_bytes()==(ROOT/'native633_root_scope/actual_base65_workflow_inventory.json').read_bytes())
oldinv=load(ROOT/'native632/controls/inherited64_workflow_inventory.json')
check('ancestry','prior64 exact path Git byte subset',all({k:r[k] for k in ['path','git_blob','bytes']} in inv['files'] for r in oldinv['files']))
added={r['path'] for r in inv['files']}-{r['path'] for r in oldinv['files']}
check('ancestry','only actual632 added',added=={'.github/workflows/ffba-two-late-zero-native632.yml'})
check('ancestry','actual632 workflow identical to executed source',observed[next(iter(added))]['sha']==pin(baseline['workflow.template.yml.txt'])['computed_git_blob'])
check('scope','new research excluded',not {'47231878d6de4161d2b0b1667faa3a1f04609d83a013b12e2da215d01cac0d5b','71501ecddcdf67d06a0fe14f6ce33694d8791242355807cfa554b69f180a17ed','6b6b35378d9eb40c23da8e813712e84cbe55f8e88f5337771b81dcb0ce028ce1'} & {t['source_sha256'] for t in plan['targets']})
summary=dict(status='PASS',checks=len(checks),passed=sum(x['passed'] for x in checks),failed=0,
    groups=dict(collections.Counter(x['group'] for x in checks)),source_inverse_counts=inverse_counts,
    scope=binding['scope'],execution=dict(subject_import=0,subject_execution=0,author_validator=0,
    provider=0,payload=0,native=0,original_endpoint=0,log=0,ref=0),checks_detail=checks)
save('validation.json',summary)
save('fixed_inputs.json',dict(author_map=pin(mapbytes),author_binding=pin(bindingbytes),provider=binding['provider'],controls=binding['controls'],scope=binding['scope'],authority=binding['authority'],artifact=binding['artifact'],candidate=binding['candidate']))
save('adopted_native632_full_review.json',(P/'provider/adopted_peers/native632_cap_full_review.json').read_text())
save('adopted_native632_root_gate.json',(P/'provider/adopted_peers/native632_root_gate.json').read_text())
save('adopted_74f5_repair_review.json',repair_path.read_text())
save('adopted_original_ca075_env463.json',(P/'controls/adopted_peers/target_01_prior_env463.json').read_text())
save('exact_author_binding.json',bindingbytes.decode())
save('actual_ancestry_evidence.json',obs)
save('adopted_executed632_actual_candidate.json',actual_candidate_path.read_text())
save('provider_source_delta.json',pd)
save('execution_delta.json',ed)
save('source_read_scope.json',dict(provider=list(f_new),harness=list(functions(current['run_new_targets.py'])),runtime=list(functions(current['restore_runtime36.py'])),workflow_full=True,unchanged_execution_adopted_by_exact_identity=list(ed['unchanged_execution_files']),full_current_execution_texts_read=True))
for name,text in current.items():save('reviewed_execution/'+('copy_original632_selected309.py' if name=='provider' else name),text)
save('reviewed_execution/copy632_spec.json',(P/'provider/copy632_spec.json').read_text())
for name in ['target_plan.json','controls_manifest.json']:save('reviewed_execution/'+name,(P/'controls'/name).read_text())
print(json.dumps({k:v for k,v in summary.items() if k!='checks_detail'},indent=2))
