from pathlib import Path
import ast,json,re,hashlib,collections
ROOT=Path(__file__).resolve().parent.parent
P=ROOT/'native630';O=Path(__file__).resolve().parent
checks=[]
def pin(b):
    if isinstance(b,str):b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),computed_git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def load(p):return json.loads(p.read_text())
def check(group,label,condition):
    checks.append(dict(group=group,check=label,passed=bool(condition)))
    if not condition:raise AssertionError(group+': '+label)
def same_pin(b,row):
    q=pin(b);return q['bytes']==row['bytes'] and q['sha256']==row['sha256'] and q['computed_git_blob']==row.get('computed_git_blob',row.get('git_blob',q['computed_git_blob']))
def save(name,obj):
    p=O/name;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(obj if isinstance(obj,str) else json.dumps(obj,ensure_ascii=False,indent=2)+'\n')
mapbytes=(P/'COMPLETE_RECOVERY_MAP.json').read_bytes();bindingbytes=(P/'LOCAL_BINDING.json').read_bytes()
check('frozen','full map',pin(mapbytes)['sha256']=='f61ad9c9127aa58d22056813aff70489e1b62aa7f72ec546dbe1906461fdb913')
check('frozen','full binding',pin(bindingbytes)['sha256']=='9aa6cfb30789ff91831873f5f91b0c83c1aa11a6f0ab9a060d54a68e60a9695f')
mp=json.loads(mapbytes);binding=json.loads(bindingbytes)
check('map','complete binding text',mp['binding_text'].encode()==bindingbytes and mp['binding']==binding)
check('map','binding identity',same_pin(bindingbytes,mp['binding_identity']))
check('map','104 file scope',len(binding['files'])==binding['exact_file_count']==104)
total=0;seen=set()
for row in binding['files']:
    section,name=row['section'],row['path'];key=section+'/'+name
    check('file','fresh '+key,same_pin((P/section/name).read_bytes(),row))
    check('map_body',key,mp['sections'][section]['files'][name].encode()==(P/section/name).read_bytes())
    check('file_set',key,key not in seen);seen.add(key);total+=row['bytes']
check('map','complete bytes',total==binding['exact_file_bytes']==4360674)
check('map','exact complete path sets',seen=={s+'/'+n for s,v in mp['sections'].items() for n in v['files']})
for section in ['provider','controls','preparation']:
    d=load(P/section/'SECTION_MANIFEST.json')
    check('section','count '+section,d['file_count_excluding_manifest']==len(d['files']))
    for row in d['files']:check('section',section+'/'+row['path'],same_pin((P/section/row['path']).read_bytes(),row))
sparse=load(P/'preparation/sparse_checkout_attachment_readback.json')
check('sparse','75 sparse siblings',sparse['file_count']==len(sparse['files'])==75)
for row in sparse['files']:
    b=Path(row['local_preview_path']).read_bytes()
    check('sparse',row['publication_path'],same_pin(b,row))
    section=row['section'];prefix=mp['sections'][section]['prefix'];name=row['publication_path'].removeprefix(prefix+'/')
    check('sparse_attachment',row['publication_path'],name in mp['sections'][section]['files'] and b==mp['sections'][section]['files'][name].encode())
core=load(P/'provider/core629.json');authority={x['module']:x for x in core['pairs']}
spec=load(P/'provider/copy629_spec.json');selected=load(P/'provider/selected294_pairs.json')
prior=load(P/'provider/prior_selected293_pairs.json');priorby={r['module']:r for r in prior}
acc=load(P/'provider/original629_acceptance.json');oldplan=load(P/'provider/original629_target_plan.json')
plan=load(P/'controls/target_plan.json');closure=load(P/'controls/accepted294_closure.json');catalog=load(P/'controls/provider_catalog.json')
check('authority','629 exact core',len(authority)==len(core['pairs'])==core['accepted_count']==629 and pin((P/'provider/core629.json').read_bytes())['sha256']=='dbc909ad0df2efbc1059d4d2913b7ce024f9a28577a306bca75aa0582b5e37b9')
check('authority','control core identical',(P/'controls/core629.json').read_bytes()==(P/'provider/core629.json').read_bytes())
check('authority','one accepted prefix',acc['accepted_ordinals']==[629] and acc['previous_accepted_count']==628 and acc['accepted_count']==629 and acc['new_pairs']==core['pairs'][-1:] and not acc['whole_batch_passed'])
check('authority','original run/job/candidate',(acc['run'],acc['job'],acc['attempt'],acc['original_candidate'])==(52011750824,160815511487,1,'43028733d78a2984ec762bda19ddce06db800c3c'))
check('authority','failed module excluded',acc['failed_target']['position']==2 and acc['failed_target']['module'] not in authority)
artifact=load(P/'provider/retained_artifact_metadata.json')['artifacts'][0]
check('artifact','exact fixed artifact',(artifact['id'],artifact['size_in_bytes'],artifact['digest'])==(17937296310,943418171,'sha256:ae5daa7a8e88e44187d0f7e7c87b386d9a7cce2425123ef1d89b95425d7d0dbd'))
check('artifact','run head',artifact['workflow_run']['id']==acc['run'] and artifact['workflow_run']['head_sha']==acc['original_candidate'])
for name,row in spec['input_pins'].items():check('provider_pin',name,same_pin((P/'provider'/name).read_bytes(),row))
inputs=load(P/'controls/provider_inputs/original629.json')
for row in inputs['files']:check('consumer_pin',row['path'],same_pin((P/'provider'/row['path']).read_bytes(),row))
check('selection','exact 294 catalog',len(selected)==len(prior)+1==294 and catalog['providers']['original629']==selected and catalog['union_pairs']==294 and catalog['excluded_superset_modules']==[])
new=acc['successful_targets'][0];pairbytes=0;emitted=set()
for row in selected:
    module=row['module'];ordinal=row['ordinal'];a=core['pairs'][ordinal-1]
    check('tuple',module,all(row[k]==a[k] for k in ['module','imports','source_sha256','object_sha256']))
    check('tuple_order',module,module not in emitted and all(not x.startswith('P196.') or x in emitted for x in row['imports']));emitted.add(module)
    if module in priorby:
        prev=priorby[module];check('prior293',module,all(row[k]==prev[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']) and row['provenance']=='ORIGINAL629_SELECTED293_INPUT')
    else:
        check('accepted629',module,row['ordinal']==629 and module==new['module']==oldplan['targets'][0]['module'] and row['provenance']=='ORIGINAL629_ACCEPTED_PREFIX_TARGET')
    for kind,ext in [('source','.lean'),('object','.olean')]:
        item=row[kind];relative=module.replace('.','/')+ext;suffix='p196_native629_triple_sources_remaining/lean/'+relative
        size=priorby[module][kind]['bytes'] if module in priorby else (oldplan['targets'][0]['source_bytes'] if kind=='source' else new['object_bytes'])
        check('member',module+'/'+kind,item['relative']==relative and item['archive_suffix']==suffix and item['original_absolute_path']=='/home/runner/work/_temp/'+suffix and item['bytes']==size and 0<size<=67108864 and item['sha256']==row[kind+'_sha256'] and item['mode']=='0444' and item['full_archive_member'] is None)
        pairbytes+=size
check('selection','exact bytes/bodies',pairbytes==spec['selected_pair_bytes']==189866654 and pairbytes+560416578==spec['selected_total_bytes']==750283232 and spec['opened_member_body_limit']==589)
check('selection','monotonic ordinals',[r['ordinal'] for r in selected]==sorted(set(r['ordinal'] for r in selected)))
runtime=spec['auxiliary_runtime_archive'];expected_suffix='p196_native629_original628_copy293/runtime/P196_Completion36_Runtime_51818078399.zip'
check('runtime','actual retained root',runtime['archive_suffix']==expected_suffix and runtime['original_absolute_path']=='/home/runner/work/_temp/'+expected_suffix and runtime['bytes']==560416578 and runtime['sha256']=='52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38' and runtime['full_archive_member'] is None)
guards=spec['guards'];check('guards','exact bounds',guards['max_archive_members']==10000 and guards['max_archive_expanded_bytes']==943418171 and guards['max_accepted_source_or_object_member_bytes']==67108864 and guards['runtime_archive_exact_size_exception']==560416578 and not guards['encrypted_members_allowed'])
check('resources','literal prior resources',plan['resources']==oldplan['resources']==binding['controls']['resources'] if 'resources' in binding['controls'] else plan['resources']==oldplan['resources'])
check('cohort','24/103/294',len(plan['targets'])==24 and sum(len(t['expected_audits']) for t in plan['targets'])==103 and closure['count']==len(closure['pairs'])==294)
check('cohort','old targets3-25 literal',plan['targets'][1:]==oldplan['targets'][2:])
check('cohort','first repair only',plan['targets'][0]['module']==oldplan['targets'][1]['module'] and plan['targets'][0]['source_sha256']=='f72e0e830b675e129673ab4361d2d6c4de749b1a7f0e60c31b268c46e9bb4769')
prior_targets=set();reachable=set()
def visit(name):
    if not name.startswith('P196.') or name in reachable:return
    check('reachable',name,name in authority);reachable.add(name)
    for child in authority[name]['imports']:visit(child)
for t in plan['targets']:
    b=(P/'controls'/t['source_file']).read_bytes();s=b.decode();module=t['module']
    check('target_source',module,len(b)==t['source_bytes'] and pin(b)['sha256']==t['source_sha256'])
    check('target_imports',module,re.findall(r'^import (.+)$',s,re.M)==t['direct_imports'])
    check('target_audits',module,[x.split('.')[-1] for x in re.findall(r'^#print axioms (.+)$',s,re.M)]==[x.split('.')[-1] for x in t['expected_audits']])
    check('target_options',module,'set_option maxHeartbeats 4000000' in s and 'set_option autoImplicit false' in s)
    check('target_order',module,module not in authority and module not in prior_targets)
    for dep in t['direct_imports']:
        if dep not in prior_targets:visit(dep)
    prior_targets.add(module)
check('closure','exact target transitive closure',reachable==emitted=={x['module'] for x in closure['pairs']})
check('closure','all complete tuples',[{k:r[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']} for r in selected]==closure['pairs'])
repair_path=P/'controls/adopted_peers/target_01_repair_cap_peer.json'
repair=load(repair_path);priorreview=load(P/'provider/adopted_peers/native629_cap_full_review.json')
check('repair_peer','complete225 report',repair_path.read_bytes()==(ROOT/'prefix_ports_repair_f72e_cap_peer/review.json').read_bytes() and repair['validation']['independent_static_checks']==225)
check('repair_peer','first target attachment',plan['targets'][0]['source_review']['sha256']==pin(repair_path.read_bytes())['sha256'] and plan['targets'][0]['source_review']['checks']==225)
check('repair_peer','complete original Tail530',(P/'controls/adopted_peers/target_01_prior_tail530.json').read_bytes()==(ROOT/'prefix_ports_repair_f72e_cap_peer/adopted_tail530_review.json').read_bytes())
check('prior_peer','full2291/24 exact',pin((P/'provider/adopted_peers/native629_cap_full_review.json').read_bytes())['sha256']=='c314134bc85d9a81405f29d3220bba6acc98658bf593d8859351f7b0c2d17074' and priorreview['independent_validation']['checks']==2291 and len(priorreview['complete_execution_path_findings'])==24)
check('prior_peer','complete800 supplement',pin((P/'provider/adopted_peers/native629_ancestry61_cap_review.json').read_bytes())['sha256']=='70a1b9c42c222928fd2201bd0d1ec872c9141d77959fafd5d5b65076446f4e7a')
check('prior_peer','complete Root877',pin((P/'provider/adopted_peers/native629_root_gate.json').read_bytes())['sha256']=='aa8d1a21aca21b7af0478158c1bc87c890ee4e15aedf1d9557eb1206eefb567b')
pd=load(P/'provider/source_delta.json');ed=load(P/'preparation/execution_delta.json')
baseline={
 'provider':(P/'provider/history/copy_original628_selected293.py').read_text(),
 'run_new_targets.py':(P/'provider/evidence/original_run_new_targets.py.txt').read_text(),
 'restore_runtime36.py':(P/'provider/evidence/original_restore_runtime36.py.txt').read_text(),
 'workflow.template.yml.txt':(P/'provider/evidence/original_workflow.yml.txt').read_text()}
current={k:((P/'provider/copy_original629_selected294.py') if k=='provider' else (P/'controls'/k)).read_text() for k in baseline}
inverse_counts={}
for name,delta in [('provider',pd['line_inverse'])]+list(ed['files'].items()):
    old,new=baseline[name],current[name];a=old.splitlines(True);b=new.splitlines(True)
    check('inverse','before pin '+name,same_pin(old,delta['before']))
    check('inverse','after pin '+name,same_pin(new,delta['after']))
    check('inverse','same line count '+name,len(a)==len(b))
    actual={i+1 for i,(x,y) in enumerate(zip(a,b)) if x!=y};declared={x['line'] for x in delta['edits']}
    check('inverse','complete diff coverage '+name,actual==declared and len(declared)==len(delta['edits']))
    forward=a[:];reverse=b[:]
    for row in delta['edits']:
        i=row['line']-1
        check('inverse',name+'/'+str(i+1),a[i]==row['before'] and b[i]==row['after'])
        forward[i]=row['after'];reverse[i]=row['before']
    check('inverse','whole forward '+name,''.join(forward)==new)
    check('inverse','whole inverse '+name,''.join(reverse)==old)
    inverse_counts[name]=len(delta['edits'])
oldbinding=load(P/'provider/evidence/original_candidate_binding.json')
check('baseline','actual executed candidate',oldbinding['candidate_verified'] and oldbinding['commit']==acc['original_candidate']==pd['baseline']['commit']==ed['baseline_candidate'])
for name,old in baseline.items():
    suffix='copy_original628_selected293.py' if name=='provider' else ('.github/workflows/ffba-triple-sources-native629.yml' if name=='workflow.template.yml.txt' else name)
    rows=[r for r in oldbinding['files'] if r['path'].endswith('/'+suffix) or r['path']==suffix]
    if not rows and name=='workflow.template.yml.txt':rows=[oldbinding['workflow']]
    check('baseline','actual full body '+name,len(rows)==1 and same_pin(old,rows[0]))
def functions(s):
    tree=ast.parse(s);return {n.name:ast.get_source_segment(s,n) for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
f_old,f_new=functions(baseline['provider']),functions(current['provider'])
for n in pd['unchanged_utility_names']:check('utility',n,f_old[n]==f_new[n])
check('AST','provider full12 functions',len(f_new)==12)
check('AST','harness full17 functions',len(functions(current['run_new_targets.py']))==17)
check('AST','runtime full7 functions',len(functions(current['restore_runtime36.py']))==7)
for n,row in ed['unchanged_execution_files'].items():
    b=(P/'controls'/n).read_bytes();check('unchanged_execution',n,same_pin(b,row))
    oldfile=ROOT/'native629_ancestry61/controls'/n
    check('unchanged_execution','executed identity '+n,b==oldfile.read_bytes())
    if n.endswith('.py'):ast.parse(b.decode());check('AST',n,True)
check('resources','literal complete mechanisms',ed['resources_literal']==oldplan['resources']==plan['resources'])
manifest=load(P/'controls/controls_manifest.json')
for row in manifest['files']:check('controls_manifest',row['path'],same_pin((P/'controls'/row['path']).read_bytes(),row))
for name in manifest['python_asts']:ast.parse((P/'controls'/name).read_text());check('AST','manifest '+name,True)
check('pins','harness plan',re.search(r'^PLAN_SHA = "([a-f0-9]+)"',current['run_new_targets.py'],re.M).group(1)==pin((P/'controls/target_plan.json').read_bytes())['sha256'])
check('pins','runtime plan',re.search(r'^PLAN_SHA = "([a-f0-9]+)"',current['restore_runtime36.py'],re.M).group(1)==pin((P/'controls/target_plan.json').read_bytes())['sha256'])
check('pins','provider spec',re.search(r'^SPEC_SHA = "([a-f0-9]+)"',current['provider'],re.M).group(1)==pin((P/'provider/copy629_spec.json').read_bytes())['sha256'])
workflow=current['workflow.template.yml.txt']
check('workflow','current manifest pin',re.search(r'--manifest-sha ([a-f0-9]+)',workflow).group(1)==pin((P/'controls/controls_manifest.json').read_bytes())['sha256'])
check('workflow','single exact upload exclusion',re.findall(r'^\s+!(.+)$',workflow,re.M)==['${{ runner.temp }}/p196_native630_original629_copy294/P196_Original629_52011750824.zip'])
check('workflow','attempt1 branch and repo',"github.repository == 'taco-jpg/p196-algorithm' && github.ref == 'refs/heads/ci/ffba-prefix-ports-repair630-20261223' && github.run_attempt == 1" in workflow)
check('workflow','permissions/read only','permissions:\n  contents: read\n  actions: read\n' in workflow)
check('workflow','ordered major commands',workflow.index('validate_static.py')<workflow.index('copy_original629_selected294.py')<workflow.index('restore_runtime36.py')<workflow.index('run_new_targets.py')<workflow.index('if: always()'))
check('workflow','timeouts unchanged',re.findall(r'timeout-minutes: \d+',workflow)==re.findall(r'timeout-minutes: \d+',baseline['workflow.template.yml.txt']))
check('workflow','all actions literal',re.findall(r'uses: (.+)',workflow)==re.findall(r'uses: (.+)',baseline['workflow.template.yml.txt']))
check('workflow','checkout triggering SHA','ref: ${{ github.sha }}' in workflow and 'persist-credentials: false' in workflow and 'fetch-depth: 1' in workflow)
check('workflow','noncanceling and stored retention','cancel-in-progress: false' in workflow and 'compression-level: 0' in workflow and 'include-hidden-files: true' in workflow and 'retention-days: 90' in workflow)
inv=load(P/'controls/inherited62_workflow_inventory.json');obs=load(P/'preparation/root_authority/actual_base62_workflow_inventory.json')
check('ancestry','actual base identity',inv['commit']==obs['base']==binding['candidate']['parent']=='9f4df081973112834df014ea3e84cd6cff86c93b' and inv['tree']==obs['tree']==binding['candidate']['parent_tree'])
check('ancestry','62 plus one',inv['count']==len(inv['files'])==len(obs['workflows'])==62 and inv['expected_total_after_one_new630_workflow']==binding['candidate']['expected_total_with_one_new_workflow']==63)
observed={r['path']:r for r in obs['workflows']}
for row in inv['files']:check('ancestry_row',row['path'],row['bytes']==observed[row['path']]['bytes'] and row['git_blob']==observed[row['path']]['sha'])
check('ancestry','executed629 present, no628 or630',any('native629' in p for p in observed) and not any('native628' in p or 'native630' in p for p in observed))
check('ancestry','actual observation exact',same_pin((P/'preparation/root_authority/actual_base62_workflow_inventory.json').read_bytes(),inv['root_actual_observation']))
oldinv=load(ROOT/'native629_ancestry61/controls/inherited61_workflow_inventory.json')
check('ancestry','prior61 exact path Git byte subset',all({k:r[k] for k in ['path','git_blob','bytes']} in inv['files'] for r in oldinv['files']))
check('ancestry','only actual629 added',len({r['path'] for r in inv['files']}-{r['path'] for r in oldinv['files']})==1)
check('workflow','sparse published prefixes',all(s['prefix'] in workflow for name,s in mp['sections'].items() if name in ['provider','controls']))
check('scope','new research not included',not {'35be6af37b8968473beec6b0d63a6177d69f6050da44c3e3c88d5f78c9c0a6e8','8dab464eafda302c5ecacb86b04964da5ad1e74d0fff5ab633f4659e6a5c5ddb','45204ca9dc298a711c2048b07c5ac2e84f66883ef9e674e91ecb1ca81aaa2ba1'} & {t['source_sha256'] for t in plan['targets']})
summary=dict(status='PASS',checks=len(checks),passed=sum(x['passed'] for x in checks),failed=0,groups=dict(collections.Counter(x['group'] for x in checks)),source_inverse_counts=inverse_counts,scope=binding['scope'],execution=dict(subject_import=0,subject_execution=0,provider=0,native=0,original_endpoint=0,log=0,ref=0),checks_detail=checks)
save('validation.json',summary)
save('fixed_inputs.json',dict(author_map=pin(mapbytes),author_binding=pin(bindingbytes),provider=binding['provider'],controls=binding['controls'],scope=binding['scope'],authority=binding['authority'],artifact=binding['artifact'],candidate=binding['candidate']))
save('adopted_native629_full_review.json',(P/'provider/adopted_peers/native629_cap_full_review.json').read_text())
save('adopted_native629_ancestry_review.json',(P/'provider/adopted_peers/native629_ancestry61_cap_review.json').read_text())
save('adopted_native629_root_gate.json',(P/'provider/adopted_peers/native629_root_gate.json').read_text())
save('adopted_f72e_repair_review.json',repair_path.read_text())
save('exact_author_binding.json',bindingbytes.decode())
save('actual_ancestry_evidence.json',obs)
save('provider_source_delta.json',pd)
save('execution_delta.json',ed)
save('source_read_scope.json',dict(provider=list(f_new),harness=list(functions(current['run_new_targets.py'])),runtime=list(functions(current['restore_runtime36.py'])),workflow_full=True,unchanged_execution_adopted_by_exact_identity=list(ed['unchanged_execution_files']),full_changed_execution_texts_read=True))
print(json.dumps({k:v for k,v in summary.items() if k!='checks_detail'},indent=2))
