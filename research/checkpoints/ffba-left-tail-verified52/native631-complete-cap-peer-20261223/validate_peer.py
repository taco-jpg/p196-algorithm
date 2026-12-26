"""Independent static metadata review. Never imports or runs subject code."""
from pathlib import Path
import ast, collections, hashlib, json, re
ROOT = Path(__file__).resolve().parent.parent
P = ROOT / 'native631'
O = Path(__file__).resolve().parent
checks = []
def pin(value):
    b = value.encode() if isinstance(value, str) else value
    return dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest(), computed_git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def load(path): return json.loads(path.read_text())
def check(group, label, condition):
    checks.append(dict(group=group, check=label, passed=bool(condition)))
    if not condition: raise AssertionError(group + ': ' + label)
def same_pin(b, row):
    q=pin(b)
    return q['bytes']==row['bytes'] and q['sha256']==row['sha256'] and q['computed_git_blob']==row.get('computed_git_blob',row.get('git_blob',q['computed_git_blob']))
def save(name, value):
    path=O/name; path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(value if isinstance(value,str) else json.dumps(value,indent=2)+'\n')
mapbytes=(P/'COMPLETE_RECOVERY_MAP.json').read_bytes()
bindingbytes=(P/'LOCAL_BINDING.json').read_bytes()
check('frozen','author map',pin(mapbytes)['sha256']=='d8d904a9671d89cc9552101001935df9fee3bed9cea6225dbc2218c5101a07a4')
check('frozen','author binding',pin(bindingbytes)['sha256']=='c24ee24eaf8fbe08c735d2bbcf57e2fc9ef852b00e254c48e97719140f7c3b5c')
mp,binding=json.loads(mapbytes),json.loads(bindingbytes)
check('map','complete binding text',mp['binding_text'].encode()==bindingbytes and mp['binding']==binding)
check('map','binding identity',same_pin(bindingbytes,mp['binding_identity']))
check('map','96 section files',len(binding['files'])==binding['exact_file_count']==96)
seen,total=set(),0
for row in binding['files']:
    section,name=row['section'],row['path'];key=section+'/'+name;b=(P/section/name).read_bytes()
    check('fresh_file',key,same_pin(b,row))
    check('complete_map_body',key,mp['sections'][section]['files'][name].encode()==b)
    check('unique_path',key,key not in seen);seen.add(key);total+=len(b)
check('map','exact bytes',total==binding['exact_file_bytes']==5357269)
check('map','complete path sets',seen=={s+'/'+n for s,v in mp['sections'].items() for n in v['files']})
for section in ('provider','controls','preparation'):
    d=load(P/section/'SECTION_MANIFEST.json')
    check('section',section+' count',d['file_count_excluding_manifest']==len(d['files']))
    for row in d['files']: check('section',section+'/'+row['path'],same_pin((P/section/row['path']).read_bytes(),row))
sparse=load(P/'preparation/sparse_checkout_attachment_readback.json')
check('sparse','67 actual sibling bodies',sparse['file_count']==len(sparse['files'])==67)
for row in sparse['files']:
    b=Path(row['local_preview_path']).read_bytes();section=row['section']
    name=row['publication_path'].removeprefix(mp['sections'][section]['prefix']+'/')
    check('sparse_file',row['publication_path'],same_pin(b,row))
    check('sparse_attachment',row['publication_path'],name in mp['sections'][section]['files'] and b==mp['sections'][section]['files'][name].encode())
core=load(P/'provider/core635.json');authority={r['module']:r for r in core['pairs']}
spec=load(P/'provider/copy630_spec.json');selected=load(P/'provider/selected300_pairs.json')
prior=load(P/'provider/prior_selected294_pairs.json');priorby={r['module']:r for r in prior}
acc=load(P/'provider/original630_acceptance.json');oldplan=load(P/'provider/original630_target_plan.json')
plan=load(P/'controls/target_plan.json');closure=load(P/'controls/accepted300_closure.json')
catalog=load(P/'controls/provider_catalog.json');scope=load(P/'preparation/root_authority/ROOT_SCOPE.json')
check('authority','635 exact current core',len(authority)==len(core['pairs'])==core['accepted_count']==635 and pin((P/'provider/core635.json').read_bytes())['sha256']=='dc603d29c1ffbc1ed6b1b58c506c2407211d5c5fd5deff440df7693785d7fff2')
check('authority','control and original intake core identical',(P/'controls/core635.json').read_bytes()==(P/'provider/core635.json').read_bytes()==(ROOT/'native630_original_intake/core635.json').read_bytes())
check('authority','first629 tuples literal',core['pairs'][:629]==load(ROOT/'native630/provider/core629.json')['pairs'])
check('authority','six accepted prefix tuples',acc['accepted_ordinals']==list(range(630,636)) and acc['previous_accepted_count']==629 and acc['accepted_count']==635 and acc['new_pairs']==core['pairs'][629:] and not acc['whole_batch_passed'] and acc['whole_batch_acceptance'] is None)
check('authority','original run job attempt candidate',(acc['run'],acc['job'],acc['attempt'],acc['original_candidate'])==(52016707711,160831334931,1,'1c4af2851b48a854915ecfd8cf47d2435cf45940'))
check('authority','failed seventh target excluded',acc['failed_target']['position']==7 and acc['failed_target']['module'] not in authority)
check('authority','six consecutive successful positions',[r['position'] for r in acc['successful_targets']]==list(range(1,7)))
successful={r['module']:r for r in acc['successful_targets']}
for i,observed in enumerate(acc['successful_targets']):
    t,a=oldplan['targets'][i],core['pairs'][629+i]
    check('accepted_prefix',str(i+1),observed['module']==t['module']==a['module'] and observed['source_sha256']==t['source_sha256']==a['source_sha256'] and observed['object_sha256']==a['object_sha256'] and observed['expected_audits']==t['expected_audits'])
artifact=load(P/'provider/retained_artifact_metadata.json')['artifacts'][0]
check('artifact','exact immutable identity',(artifact['id'],artifact['size_in_bytes'],artifact['digest'])==(17939186893,961084896,'sha256:7c538ec8bd05716ab8c8faf3ea788df0c944fb5f88a4df486502f33877ce1547'))
check('artifact','original run and head',artifact['workflow_run']['id']==acc['run'] and artifact['workflow_run']['head_sha']==acc['original_candidate'])
for name,row in spec['input_pins'].items():check('provider_pin',name,same_pin((P/'provider'/name).read_bytes(),row))
inputs=load(P/'controls/provider_inputs/original630.json')
for row in inputs['files']:check('consumer_input',row['path'],same_pin((P/'provider'/row['path']).read_bytes(),row))
check('selection','exact300 catalog',len(selected)==len(prior)+6==300 and catalog['providers']['original630']==selected and catalog['union_pairs']==300 and catalog['excluded_superset_modules']==[])
pairbytes,emitted=0,set()
for row in selected:
    module,ordinal=row['module'],row['ordinal'];a=core['pairs'][ordinal-1]
    check('tuple',module,all(row[k]==a[k] for k in ['module','imports','source_sha256','object_sha256']))
    check('tuple_order',module,module not in emitted and all(not x.startswith('P196.') or x in emitted for x in row['imports']));emitted.add(module)
    if module in priorby:
        prev=priorby[module]
        check('prior294',module,all(row[k]==prev[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']) and row['provenance']=='ORIGINAL630_SELECTED294_INPUT')
    else:
        new=successful[module];t=oldplan['targets'][new['position']-1]
        check('accepted630_635',module,ordinal==629+new['position'] and module==t['module'] and row['provenance']=='ORIGINAL630_ACCEPTED_PREFIX_TARGET')
    for kind,ext in [('source','.lean'),('object','.olean')]:
        item=row[kind];relative=module.replace('.','/')+ext;suffix='p196_native630_prefix_ports_remaining/lean/'+relative
        size=priorby[module][kind]['bytes'] if module in priorby else (t['source_bytes'] if kind=='source' else new['object_bytes'])
        check('member',module+'/'+kind,item['relative']==relative and item['archive_suffix']==suffix and item['original_absolute_path']=='/home/runner/work/_temp/'+suffix and item['bytes']==size and 0<size<=67108864 and item['sha256']==row[kind+'_sha256'] and item['mode']=='0444' and item['full_archive_member'] is None)
        pairbytes+=size
check('selection','exact bytes and bodies',pairbytes==spec['selected_pair_bytes']==202850250 and pairbytes+560416578==spec['selected_total_bytes']==763266828 and spec['opened_member_body_limit']==601)
check('selection','monotonic ordinals',[r['ordinal'] for r in selected]==sorted(set(r['ordinal'] for r in selected)))
runtime=spec['auxiliary_runtime_archive'];expected_suffix='p196_native630_original629_copy294/runtime/P196_Completion36_Runtime_51818078399.zip'
check('runtime','actual historical retained root',runtime['archive_suffix']==expected_suffix and runtime['original_absolute_path']=='/home/runner/work/_temp/'+expected_suffix and runtime['bytes']==560416578 and runtime['sha256']=='52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38' and runtime['full_archive_member'] is None)
guards=spec['guards'];authorization=load(P/'provider/transport_bound_authorization.json')
check('guards','exact authorized transport bounds',guards['max_archive_members']==10000 and guards['max_archive_expanded_bytes']==authorization['max_expanded_member_bytes']==artifact['size_in_bytes']==961084896 and guards['max_accepted_source_or_object_member_bytes']==67108864 and guards['runtime_archive_exact_size_exception']==560416578 and not guards['encrypted_members_allowed'])
check('guards','exact disk bound',guards['transport_disk_free_minimum_bytes']==961084896+763266828+64*1048576)
check('resources','literal prior full resource dictionary',plan['resources']==oldplan['resources']==authorization['proof_guards_unchanged'])
check('cohort','18 targets88 audits300 inputs',len(plan['targets'])==18 and sum(len(t['expected_audits']) for t in plan['targets'])==88 and len(closure['pairs'])==300 and closure['accepted_count']==635 and closure['targets']==[t['module'] for t in plan['targets']])
check('cohort','old targets8 through24 literal',plan['targets'][1:]==oldplan['targets'][7:])
check('cohort','first repair only',plan['targets'][0]['module']==oldplan['targets'][6]['module'] and plan['targets'][0]['source_sha256']=='10c46555cb0e037735b9ae74be09dddc336908dd00d76d0043874bb9a22bfb4a')
check('cohort','Root scope whole old18 records',scope['targets']==oldplan['targets'][6:] and scope['accepted_count']==635 and scope['accepted_closure_count']==300)
for field in ['module','direct_imports','expected_audits','theorem_body_count','autoImplicit_false','max_heartbeats','source_file']:
    check('repair_interface',field,plan['targets'][0][field]==oldplan['targets'][6][field])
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
check('cohort','exact all source bytes',sum(t['source_bytes'] for t in plan['targets'])==binding['scope']['source_bytes']==243440)
repair_path=P/'controls/adopted_peers/target_01_repair_root_peer.json';repair=load(repair_path)
priorreview=load(P/'provider/adopted_peers/native630_cap_full_review.json')
check('repair_peer','full Root48 exact',repair_path.read_bytes()==(ROOT/'two_zero_following_repair_root_peer/review.json').read_bytes() and repair['validation']['independent_checks']==48 and repair['subject']['sha256']==plan['targets'][0]['source_sha256'])
check('repair_peer','first target attachment',plan['targets'][0]['source_review']['sha256']==pin(repair_path.read_bytes())['sha256'] and plan['targets'][0]['source_review']['checks']==48)
check('repair_peer','full original Cap287',pin((P/'controls/adopted_peers/target_01_prior_cap287.json').read_bytes())['sha256']=='6671d8a671518987886842ebdf88227bce017318e26dd9d1135dd6f6ebf3c340')
check('prior_peer','full Cap2871 and24 findings',pin((P/'provider/adopted_peers/native630_cap_full_review.json').read_bytes())['sha256']=='01d8a63a23a04bf455fa2dc61f3cf7e648951ee083f9c4c4b610c93da0a0fdff' and (P/'provider/adopted_peers/native630_cap_full_review.json').read_bytes()==(ROOT/'native630_cap_peer/review.json').read_bytes() and priorreview['independent_validation']['checks']==2871 and len(priorreview['complete_execution_path_findings'])==24)
check('prior_peer','full Root1655',pin((P/'provider/adopted_peers/native630_root_gate.json').read_bytes())['sha256']=='5c600dedcd2b721fc980abf95e8a4b73bdcd6981cfc928ce460086467a13b06b' and load(P/'provider/adopted_peers/native630_root_gate.json')['root_checks']['count']==1655)
pd=load(P/'provider/source_delta.json');ed=load(P/'preparation/execution_delta.json')
baseline={
 'provider':(P/'provider/history/copy_original629_selected294.py').read_text(),
 'run_new_targets.py':(P/'provider/evidence/original_run_new_targets.py.txt').read_text(),
 'restore_runtime36.py':(P/'provider/evidence/original_restore_runtime36.py.txt').read_text(),
 'workflow.template.yml.txt':(P/'provider/evidence/original_workflow.yml.txt').read_text()}
current={k:((P/'provider/copy_original630_selected300.py') if k=='provider' else P/'controls'/k).read_text() for k in baseline}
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
oldbinding=load(P/'provider/evidence/original_candidate_binding.json')
actual_candidate_path=ROOT/'native630_root_peer/actual_candidate_authentication.json'
actual_candidate=load(actual_candidate_path)
check('baseline','actual executed candidate',oldbinding['status']=='PASS' and oldbinding['candidate']==acc['original_candidate']==pd['baseline']['commit']==ed['baseline_candidate']==actual_candidate['candidate'] and actual_candidate['status']=='PASS')
check('baseline','candidate tree and single parent',oldbinding['tree']==actual_candidate['tree']==oldbinding['original_commit']['tree']['sha'] and [p['sha'] for p in oldbinding['original_commit']['parents']]==[actual_candidate['parent']])
for name,old in baseline.items():
    if name=='provider':targetpath='research/checkpoints/ffba-left-tail-verified52/original629-selected294-byte-provider-20261223/copy_original629_selected294.py'
    elif name=='workflow.template.yml.txt':targetpath='.github/workflows/ffba-prefix-ports-native630.yml'
    else:targetpath='research/checkpoints/ffba-left-tail-verified52/native630-prefix-ports-runtime-controls-20261223/'+name
    rows=[r for r in actual_candidate['bindings'] if r['path']==targetpath]
    check('baseline','actual full body '+name,len(rows)==1 and same_pin(old,rows[0]))
def functions(s):
    return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
f_old,f_new=functions(baseline['provider']),functions(current['provider'])
for n in pd['unchanged_utility_names']:check('utility',n,f_old[n]==f_new[n])
check('AST','provider12 complete functions',len(f_new)==12)
check('AST','harness17 complete functions',len(functions(current['run_new_targets.py']))==17)
check('AST','runtime7 complete functions',len(functions(current['restore_runtime36.py']))==7)
for n,row in ed['unchanged_execution_files'].items():
    b=(P/'controls'/n).read_bytes();check('unchanged_execution',n,same_pin(b,row))
    check('unchanged_execution','executed630 identity '+n,b==(ROOT/'native630/controls'/n).read_bytes())
    if n.endswith('.py'):ast.parse(b.decode());check('AST',n,True)
check('resources','literal complete mechanisms',ed['resources_literal']==oldplan['resources']==plan['resources'])
manifest=load(P/'controls/controls_manifest.json')
for row in manifest['files']:check('controls_manifest',row['path'],same_pin((P/'controls'/row['path']).read_bytes(),row))
for name in manifest['python_asts']:ast.parse((P/'controls'/name).read_text());check('AST','manifest '+name,True)
check('pins','harness plan',re.search(r'^PLAN_SHA = "([a-f0-9]+)"',current['run_new_targets.py'],re.M).group(1)==pin((P/'controls/target_plan.json').read_bytes())['sha256'])
check('pins','runtime plan',re.search(r'^PLAN_SHA = "([a-f0-9]+)"',current['restore_runtime36.py'],re.M).group(1)==pin((P/'controls/target_plan.json').read_bytes())['sha256'])
check('pins','provider spec',re.search(r'^SPEC_SHA = "([a-f0-9]+)"',current['provider'],re.M).group(1)==pin((P/'provider/copy630_spec.json').read_bytes())['sha256'])
workflow=current['workflow.template.yml.txt']
check('workflow','manifest pin',re.search(r'--manifest-sha ([a-f0-9]+)',workflow).group(1)==pin((P/'controls/controls_manifest.json').read_bytes())['sha256'])
check('workflow','single exact enclosing ZIP upload exclusion',re.findall(r'^\s+!(.+)$',workflow,re.M)==['${{ runner.temp }}/p196_native631_original630_copy300/P196_Original630_52016707711.zip'])
check('workflow','attempt1 exact repository and branch',"github.repository == 'taco-jpg/p196-algorithm' && github.ref == 'refs/heads/ci/ffba-two-zero-following-repair631-20261223' && github.run_attempt == 1" in workflow)
check('workflow','permissions read only','permissions:\n  contents: read\n  actions: read\n' in workflow)
check('workflow','execution ordering',workflow.index('validate_static.py')<workflow.index('copy_original630_selected300.py')<workflow.index('restore_runtime36.py')<workflow.index('run_new_targets.py')<workflow.index('if: always()'))
check('workflow','timeouts unchanged',re.findall(r'timeout-minutes: \d+',workflow)==re.findall(r'timeout-minutes: \d+',baseline['workflow.template.yml.txt']))
check('workflow','pinned actions literal',re.findall(r'uses: (.+)',workflow)==re.findall(r'uses: (.+)',baseline['workflow.template.yml.txt']))
check('workflow','triggering SHA and no persisted credentials','ref: ${{ github.sha }}' in workflow and 'persist-credentials: false' in workflow and 'fetch-depth: 1' in workflow)
check('workflow','retention unchanged','cancel-in-progress: false' in workflow and 'compression-level: 0' in workflow and 'include-hidden-files: true' in workflow and 'retention-days: 90' in workflow)
check('workflow','both actual sparse prefixes',all(v['prefix'] in workflow for s,v in mp['sections'].items() if s in ['provider','controls']))
inv=load(P/'controls/inherited63_workflow_inventory.json')
obs=load(P/'preparation/root_authority/actual_base63_workflow_inventory.json')
check('ancestry','actual base identity',inv['commit']==obs['base_commit']==binding['candidate']['parent']=='4f63fe36f617404d5f5a03d9a2604026bf37861e' and inv['tree']==obs['base_tree']==binding['candidate']['parent_tree']=='db51878efb81482b5544b06739df218d621a880d')
check('ancestry','63 unchanged plus one',inv['count']==len(inv['files'])==len(obs['workflows'])==obs['workflow_count']==63 and inv['expected_total_after_one_new631_workflow']==binding['candidate']['expected_total_with_one_new_workflow']==64)
observed={r['path']:r for r in obs['workflows']}
for row in inv['files']:
    check('ancestry_row',row['path'],row['bytes']==observed[row['path']]['size'] and row['git_blob']==observed[row['path']]['sha'] and observed[row['path']]['type']=='file')
check('ancestry','executed630 present and no631',any('native630' in p for p in observed) and not any('native631' in p for p in observed))
check('ancestry','exact Root observed evidence',same_pin((P/'preparation/root_authority/actual_base63_workflow_inventory.json').read_bytes(),inv['root_actual_observation']))
oldinv=load(ROOT/'native630/controls/inherited62_workflow_inventory.json')
check('ancestry','prior62 exact path Git byte subset',all({k:r[k] for k in ['path','git_blob','bytes']} in inv['files'] for r in oldinv['files']))
added={r['path'] for r in inv['files']}-{r['path'] for r in oldinv['files']}
check('ancestry','only actual630 added',added=={'.github/workflows/ffba-prefix-ports-native630.yml'})
check('ancestry','actual630 workflow identical to executed source',observed[next(iter(added))]['sha']==pin(baseline['workflow.template.yml.txt'])['computed_git_blob'])
check('scope','later research excluded',not {'47231878d6de4161d2b0b1667faa3a1f04609d83a013b12e2da215d01cac0d5b','71501ecddcdf67d06a0fe14f6ce33694d8791242355807cfa554b69f180a17ed','45204ca9dc298a711c2048b07c5ac2e84f66883ef9e674e91ecb1ca81aaa2ba1'} & {t['source_sha256'] for t in plan['targets']})
summary=dict(status='PASS',checks=len(checks),passed=sum(x['passed'] for x in checks),failed=0,groups=dict(collections.Counter(x['group'] for x in checks)),source_inverse_counts=inverse_counts,scope=binding['scope'],execution=dict(subject_import=0,subject_execution=0,author_validator=0,provider=0,payload=0,native=0,original_endpoint=0,log=0,ref=0),checks_detail=checks)
save('validation.json',summary)
save('fixed_inputs.json',dict(author_map=pin(mapbytes),author_binding=pin(bindingbytes),provider=binding['provider'],controls=binding['controls'],scope=binding['scope'],authority=binding['authority'],artifact=binding['artifact'],candidate=binding['candidate']))
save('adopted_native630_full_review.json',(P/'provider/adopted_peers/native630_cap_full_review.json').read_text())
save('adopted_native630_root_gate.json',(P/'provider/adopted_peers/native630_root_gate.json').read_text())
save('adopted_10c4_repair_review.json',repair_path.read_text())
save('adopted_original_fb88_cap287.json',(P/'controls/adopted_peers/target_01_prior_cap287.json').read_text())
save('exact_author_binding.json',bindingbytes.decode())
save('actual_ancestry_evidence.json',obs)
save('adopted_executed630_actual_candidate.json',actual_candidate_path.read_text())
save('provider_source_delta.json',pd)
save('execution_delta.json',ed)
save('source_read_scope.json',dict(provider=list(f_new),harness=list(functions(current['run_new_targets.py'])),runtime=list(functions(current['restore_runtime36.py'])),workflow_full=True,unchanged_execution_adopted_by_exact_identity=list(ed['unchanged_execution_files']),full_current_execution_texts_read=True))
for name,text in current.items():
    save('reviewed_execution/'+('copy_original630_selected300.py' if name=='provider' else name),text)
for name in ['copy630_spec.json']:
    save('reviewed_execution/'+name,(P/'provider'/name).read_text())
for name in ['target_plan.json','controls_manifest.json']:
    save('reviewed_execution/'+name,(P/'controls'/name).read_text())
print(json.dumps({k:v for k,v in summary.items() if k!='checks_detail'},indent=2))
