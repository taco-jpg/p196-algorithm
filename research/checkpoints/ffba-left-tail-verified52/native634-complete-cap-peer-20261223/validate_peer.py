"""Independent native634 static byte/API/execution-path validation.
Only this reviewer-owned validator executes. Subject and author code are read
as text or parsed as ASTs, never imported, compiled, evaluated or executed.
"""
from pathlib import Path
import ast, collections, hashlib, json, re
ROOT=Path(__file__).resolve().parent.parent
P=ROOT/'native634'; O=Path(__file__).resolve().parent
checks=[]
def pin(v):
    b=v.encode() if isinstance(v,str) else v
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'computed_git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def load(p): return json.loads(p.read_text())
def save(n,v):
    p=O/n;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(v if isinstance(v,str) else json.dumps(v,indent=2)+'\n')
def check(g,n,c):
    checks.append({'group':g,'check':n,'passed':bool(c)})
    if not c: raise AssertionError(g+': '+n)
def same_pin(v,r):
    p=pin(v)
    return p['bytes']==r['bytes'] and p['sha256']==r['sha256'] and p['computed_git_blob']==r.get('computed_git_blob',r.get('git_blob_computed',r.get('git_blob',p['computed_git_blob'])))
def functions(s):
    return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
anchors=load(O/'anchors.json')
mb=(P/'COMPLETE_RECOVERY_MAP.json').read_bytes();bb=(P/'LOCAL_BINDING.json').read_bytes()
check('frozen','complete map handoff',same_pin(mb,anchors['author_map']))
check('frozen','complete binding handoff',same_pin(bb,anchors['author_binding']))
mp=json.loads(mb);binding=json.loads(bb)
check('map','exact full binding',mp['binding_text'].encode()==bb and mp['binding']==binding and same_pin(bb,mp['binding_identity']))
check('map','109 exact paths',len(binding['files'])==binding['exact_file_count']==109)
seen=set();total=0
for r in binding['files']:
    section,n=r['section'],r['path'];k=section+'/'+n;b=(P/section/n).read_bytes()
    check('fresh_file',k,same_pin(b,r))
    check('full_map_body',k,mp['sections'][section]['files'][n].encode()==b)
    check('unique_path',k,k not in seen);seen.add(k);total+=len(b)
check('map','complete payload bytes',total==binding['exact_file_bytes']==anchors['file_bytes'])
check('map','complete map path set',seen=={s+'/'+n for s,v in mp['sections'].items() for n in v['files']})
for section in ['provider','controls','preparation']:
    d=load(P/section/'SECTION_MANIFEST.json')
    check('section',section+' count',d['file_count_excluding_manifest']==len(d['files']))
    for r in d['files']:check('section',section+'/'+r['path'],same_pin((P/section/r['path']).read_bytes(),r))
sparse=load(P/'preparation/sparse_checkout_attachment_readback.json')
check('sparse','57 actual sibling attachments',sparse['file_count']==len(sparse['files'])==57)
for r in sparse['files']:
    b=Path(r['local_preview_path']).read_bytes();section=r['section']
    n=r['publication_path'].removeprefix(mp['sections'][section]['prefix']+'/')
    check('sparse_file',r['publication_path'],same_pin(b,r))
    check('sparse_attachment',r['publication_path'],n in mp['sections'][section]['files'] and b==mp['sections'][section]['files'][n].encode())

core=load(P/'provider/core645.json');authority={r['module']:r for r in core['pairs']}
spec=load(P/'provider/copy633_spec.json');selected=load(P/'provider/selected310_pairs.json')
prior=load(P/'provider/prior_selected309_pairs.json');priorby={r['module']:r for r in prior}
acc=load(P/'provider/original633_acceptance.json');oldplan=load(P/'provider/original633_target_plan.json')
plan=load(P/'controls/target_plan.json');closure=load(P/'controls/accepted310_closure.json')
catalog=load(P/'controls/provider_catalog.json');scope=load(P/'preparation/root_authority/ROOT_SCOPE.json')
check('authority','current645 full core',len(authority)==len(core['pairs'])==core['accepted_count']==645 and pin((P/'provider/core645.json').read_bytes())['sha256']=='c1a5ba983ff03ee44129113151bd166c6d2a1c5fd07f445dd3e405f5fb918c37')
check('authority','same full provider/control/intake core',(P/'controls/core645.json').read_bytes()==(P/'provider/core645.json').read_bytes()==(ROOT/'native633_original_intake/core645.json').read_bytes())
check('authority','first644 tuples unchanged',core['pairs'][:644]==load(ROOT/'native633/provider/core644.json')['pairs'])
check('authority','single accepted645 prefix',acc['accepted_ordinals']==[645] and acc['previous_accepted_count']==644 and acc['accepted_count']==645 and acc['new_pairs']==core['pairs'][644:] and acc['whole_batch_passed'] is False and acc['whole_batch_acceptance'] is False)
check('authority','exact retained acceptance',(P/'provider/original633_acceptance.json').read_bytes()==(ROOT/'native633_original_intake/acceptance645.json').read_bytes() and pin((P/'provider/original633_acceptance.json').read_bytes())['sha256']=='504f4c60ee598f2d5d9beaa329c8a95d5da8c67a34fd771dc972d0bf53747682')
check('authority','exact original run job attempt candidate',(acc['run'],acc['job'],acc['attempt'],acc['original_candidate'])==(52027504426,160865820227,1,'daec48b1e631a7fa79a9b517548d2fad3923a981'))
check('authority','failed second excluded',acc['failed_target']['position']==2 and acc['failed_target']['module'] not in authority)
check('authority','one successful first position',[r['position'] for r in acc['successful_targets']]==[1])
successful={r['module']:r for r in acc['successful_targets']}
for i,r in enumerate(acc['successful_targets']):
    t=oldplan['targets'][i];a=core['pairs'][644+i]
    check('accepted_prefix','exact position '+str(i+1),r['module']==t['module']==a['module'] and r['source_sha256']==t['source_sha256']==a['source_sha256'] and r['object_sha256']==a['object_sha256'] and r['expected_audits']==t['expected_audits'])
artifact=load(P/'provider/retained_artifact_metadata.json')['artifacts'][0]
check('artifact','exact633 artifact',(artifact['id'],artifact['size_in_bytes'],artifact['digest'])==(17941749672,1019885159,'sha256:113b1c5de6f27ca0b7c36123cd615662a15985268c85f3794963081391cb7de8'))
check('artifact','original run and head',artifact['workflow_run']['id']==acc['run'] and artifact['workflow_run']['head_sha']==acc['original_candidate'])
for n,r in spec['input_pins'].items():check('provider_pin',n,same_pin((P/'provider'/n).read_bytes(),r))
for r in load(P/'controls/provider_inputs/original633.json')['files']:check('consumer_input',r['path'],same_pin((P/'provider'/r['path']).read_bytes(),r))
check('selection','exact310 selected',len(selected)==len(prior)+1==310 and catalog['providers']['original633']==selected and catalog['union_pairs']==310 and catalog['excluded_superset_modules']==[])
pairbytes=0;emitted=set()
for r in selected:
    m,ordinal=r['module'],r['ordinal'];a=core['pairs'][ordinal-1]
    check('tuple',m,all(r[k]==a[k] for k in ['module','imports','source_sha256','object_sha256']))
    check('tuple_order',m,m not in emitted and all(not d.startswith('P196.') or d in emitted for d in r['imports']));emitted.add(m)
    if m in priorby:
        prev=priorby[m]
        check('prior309',m,all(r[k]==prev[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']) and r['provenance']=='ORIGINAL633_SELECTED309_INPUT')
    else:
        new=successful[m];t=oldplan['targets'][new['position']-1]
        check('accepted645',m,ordinal==644+new['position']==645 and m==t['module'] and r['provenance']=='ORIGINAL633_ACCEPTED_PREFIX_TARGET')
    for kind,ext in [('source','.lean'),('object','.olean')]:
        item=r[kind];relative=m.replace('.','/')+ext;suffix='p196_native633_phase40_sources_remaining/lean/'+relative
        size=priorby[m][kind]['bytes'] if m in priorby else (t['source_bytes'] if kind=='source' else new['object_bytes'])
        check('member',m+'/'+kind,item['relative']==relative and item['archive_suffix']==suffix and item['original_absolute_path']=='/home/runner/work/_temp/'+suffix and item['bytes']==size and 0<size<=67108864 and item['sha256']==r[kind+'_sha256'] and item['mode']=='0444' and item['full_archive_member'] is None)
        pairbytes+=size
check('selection','exact byte and body totals',pairbytes==spec['selected_pair_bytes']==226184290 and pairbytes+560416578==spec['selected_total_bytes']==786600868 and spec['opened_member_body_limit']==621)
check('selection','monotonic ordinals',[r['ordinal'] for r in selected]==sorted(set(r['ordinal'] for r in selected)))
runtime=spec['auxiliary_runtime_archive'];runtime_suffix='p196_native633_original632_copy309/runtime/P196_Completion36_Runtime_51818078399.zip'
check('runtime','exact historical runtime suffix',runtime['archive_suffix']==runtime_suffix and runtime['original_absolute_path']=='/home/runner/work/_temp/'+runtime_suffix and runtime['bytes']==560416578 and runtime['sha256']=='52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38' and runtime['full_archive_member'] is None)
guards=spec['guards'];authorization=load(P/'provider/transport_bound_authorization.json')
check('guards','same mechanism exact enclosing bound',guards['max_archive_members']==10000 and guards['max_archive_expanded_bytes']==authorization['max_expanded_member_bytes']==artifact['size_in_bytes']==1019885159 and guards['max_accepted_source_or_object_member_bytes']==67108864 and guards['runtime_archive_exact_size_exception']==560416578 and not guards['encrypted_members_allowed'])
check('guards','exact1873594891 disk bound',guards['transport_disk_free_minimum_bytes']==1019885159+786600868+64*1048576==1873594891)
check('resources','literal executed633 resources',plan['resources']==oldplan['resources']==authorization['proof_guards_unchanged'])

check('cohort','fixed8 targets39 audits310 inputs',len(plan['targets'])==8 and sum(len(t['expected_audits']) for t in plan['targets'])==39 and len(closure['pairs'])==310 and closure['accepted_count']==645 and closure['targets']==[t['module'] for t in plan['targets']])
check('cohort','old633 targets3 through9 literal',plan['targets'][1:]==oldplan['targets'][2:])
check('cohort','only failed target2 repaired',plan['targets'][0]['module']==oldplan['targets'][1]['module'] and plan['targets'][0]['source_sha256']=='ae1c4976fa370d2baaaf4ee0938c8df81212d67343a9c6ec004cbde5d2619a30')
check('cohort','Root remaining8 and complete closure',scope['targets']==oldplan['targets'][1:] and scope['accepted_count']==645 and scope['accepted_closure']==closure['pairs'])
for k in ['module','direct_imports','expected_audits','theorem_body_count','autoImplicit_false','max_heartbeats','source_file']:
    check('repair_interface',k,plan['targets'][0][k]==oldplan['targets'][1][k])
prior_targets=set();reachable=set()
def visit(n):
    if not n.startswith('P196.') or n in reachable:return
    check('reachable',n,n in authority);reachable.add(n)
    for d in authority[n]['imports']:visit(d)
for t in plan['targets']:
    b=(P/'controls'/t['source_file']).read_bytes();s=b.decode();m=t['module']
    check('target_source',m,len(b)==t['source_bytes'] and pin(b)['sha256']==t['source_sha256'] and pin(b)['computed_git_blob']==t['source_git_blob'])
    check('target_imports',m,re.findall(r'^import (.+)$',s,re.M)==t['direct_imports'])
    check('target_audits',m,[n.split('.')[-1] for n in re.findall(r'^#print axioms (.+)$',s,re.M)]==[n.split('.')[-1] for n in t['expected_audits']])
    check('target_options',m,'set_option maxHeartbeats 4000000' in s and 'set_option autoImplicit false' in s)
    check('target_order',m,m not in authority and m not in prior_targets)
    for d in t['direct_imports']:
        if d not in prior_targets:visit(d)
    prior_targets.add(m)
check('closure','exact reachable310',reachable==emitted=={r['module'] for r in closure['pairs']})
check('closure','whole tuple list',[{k:r[k] for k in ['ordinal','module','imports','source_sha256','object_sha256']} for r in selected]==closure['pairs'])
check('cohort','source bytes74064',sum(t['source_bytes'] for t in plan['targets'])==binding['scope']['source_bytes']==74064)
repair_path=P/'controls/adopted_peers/target_01_repair_cap_peer.json';repair=load(repair_path)
check('repair_peer','full Cap89 exact',repair_path.read_bytes()==(ROOT/'phase42_preimages_repair926395_cap_peer/review.json').read_bytes() and pin(repair_path.read_bytes())['sha256']=='0920547b2059b9d1b322e442255e7c3874c3f15f0121cf6fa4bf65638365b8d2' and repair['validation']['independent_checks']==89 and repair['subject']['sha256']==plan['targets'][0]['source_sha256'])
check('repair_peer','complete first target attachment',plan['targets'][0]['source_review']['sha256']==pin(repair_path.read_bytes())['sha256'] and plan['targets'][0]['source_review']['checks']==89)
check('repair_peer','full prior Cap318',pin((P/'controls/adopted_peers/target_01_prior_cap318.json').read_bytes())['sha256']=='bb82164b4bb2f0d9897cb346fc02011b8b57c11eed852348f5ebf9faf3fb5d64')
rmraw=(P/'preparation/adopted_source_peer/COMPLETE_PEER_MAP.json').read_bytes();rm=json.loads(rmraw)
check('repair_peer','complete exact repair map',same_pin(rmraw,{'bytes':157138,'sha256':'d8cfe568db04867c11cadffdc59721d9530879513a80d59d4ebefbc7d653e77a','computed_git_blob':'ea3142a87c1eab9b6da76add61942189baac748a'}) and len(rm['files'])==rm['file_count']==23)
for n,t in rm['files'].items():check('repair_peer_file',n,t.encode()==(ROOT/'phase42_preimages_repair926395_cap_peer'/n).read_bytes())
check('repair_peer','exact copied report and binding',rm['files']['review.json'].encode()==repair_path.read_bytes() and rm['files']['LOCAL_BINDING.json'].encode()==(P/'preparation/adopted_source_peer/LOCAL_BINDING.json').read_bytes())
prior_path=P/'provider/adopted_peers/native633_cap_full_review.json';priorreview=load(prior_path)
root_prior_path=P/'provider/adopted_peers/native633_root_gate.json';root_prior=load(root_prior_path)
check('prior_peer','full Cap2830 and24 findings',prior_path.read_bytes()==(ROOT/'native633_cap_peer/review.json').read_bytes() and pin(prior_path.read_bytes())['sha256']=='7ab17ff0a615e272be2875ba492786064dbf79ccf4c0d2494493aa533ea1fb80' and priorreview['independent_validation']['checks']==2830 and len(priorreview['complete_execution_path_findings'])==24)
check('prior_peer','full Root718',pin(root_prior_path.read_bytes())['sha256']=='d6abac39aede72f4c62fda1181b544911758a871326a9b089ab81f75e4034cdd' and root_prior['independent_static_checks']==718)

pd=load(P/'provider/source_delta.json');ed=load(P/'preparation/execution_delta.json')
baseline={'provider':(P/'provider/history/copy_original632_selected309.py').read_text(),'run_new_targets.py':(P/'provider/evidence/original_run_new_targets.py.txt').read_text(),'restore_runtime36.py':(P/'provider/evidence/original_restore_runtime36.py.txt').read_text(),'workflow.template.yml.txt':(P/'provider/evidence/original_workflow.yml.txt').read_text()}
current={n:((P/'provider/copy_original633_selected310.py') if n=='provider' else P/'controls'/n).read_text() for n in baseline}
inverse_counts={}
for n,d in [('provider',pd['line_inverse'])]+list(ed['files'].items()):
    old,new=baseline[n],current[n];a,b=old.splitlines(True),new.splitlines(True)
    check('inverse','old pin '+n,same_pin(old,d['before']))
    check('inverse','new pin '+n,same_pin(new,d['after']))
    check('inverse','same line count '+n,len(a)==len(b))
    actual={i+1 for i,(x,y) in enumerate(zip(a,b)) if x!=y};declared={r['line'] for r in d['edits']}
    check('inverse','complete line coverage '+n,actual==declared and len(declared)==len(d['edits']))
    forward,reverse=a[:],b[:]
    for r in d['edits']:
        i=r['line']-1
        check('inverse',n+'/'+str(i+1),a[i]==r['before'] and b[i]==r['after'])
        forward[i]=r['after'];reverse[i]=r['before']
    check('inverse','whole forward '+n,''.join(forward)==new)
    check('inverse','whole inverse '+n,''.join(reverse)==old)
    inverse_counts[n]=len(d['edits'])
check('inverse','exact81/42/10/32',inverse_counts=={'provider':81,'run_new_targets.py':42,'restore_runtime36.py':10,'workflow.template.yml.txt':32})
actual_path=P/'provider/evidence/original_candidate_binding.json';actual_wrapper=load(actual_path);actual_candidate=actual_wrapper['candidate']
check('baseline','whole executed633 evidence',same_pin(actual_path.read_bytes(),{'bytes':224556,'sha256':'e12d78c6adf23638d8c62aef1d9a5231c90a20e66e2f0e93c77d42f21e0e9ea8','computed_git_blob':'a2efdb108e00dfd410a6f884283ff5bd8b0ea605'}) and actual_path.read_bytes()==(P/'preparation/root_authority/executed633_candidate_binding.json').read_bytes())
check('baseline','exact executed candidate',actual_candidate['candidate']==acc['original_candidate']==pd['baseline']['commit']==ed['baseline_candidate']=='daec48b1e631a7fa79a9b517548d2fad3923a981' and actual_candidate['status']=='PASS' and all(r['pass'] for r in actual_candidate['checks']))
check('baseline','exact executed tree/parent',(actual_candidate['tree'],actual_candidate['parent'])==('63b45716971ad8ff5a8340c32906803b97c8f149','1417e38ee6c77dfac50ddfdcac0d2ff0fccda7d0'))
check('baseline','complete prior reports in actual wrapper',actual_wrapper['complete_cap_report']==priorreview and actual_wrapper['root_static_report']==root_prior)
for n,t in baseline.items():
    if n=='provider':path='research/checkpoints/ffba-left-tail-verified52/original632-selected309-byte-provider-20261223/copy_original632_selected309.py'
    elif n=='workflow.template.yml.txt':path='.github/workflows/ffba-phase40-sources-native633.yml'
    else:path='research/checkpoints/ffba-left-tail-verified52/native633-phase40-sources-runtime-controls-20261223/'+n
    r=actual_candidate['files'][path]
    check('baseline','actual full body '+n,pin(t)['bytes']==r['size'] and pin(t)['computed_git_blob']==r['sha'])
fold,fnew=functions(baseline['provider']),functions(current['provider'])
for n in pd['unchanged_utility_names']:check('utility',n,fold[n]==fnew[n])
check('AST','provider12 functions',len(fnew)==12)
check('AST','harness17 functions',len(functions(current['run_new_targets.py']))==17)
check('AST','runtime7 functions',len(functions(current['restore_runtime36.py']))==7)
for n,r in ed['unchanged_execution_files'].items():
    b=(P/'controls'/n).read_bytes();check('unchanged_execution',n,same_pin(b,r))
    check('unchanged_execution','executed633 '+n,b==(ROOT/'native633/controls'/n).read_bytes())
    if n.endswith('.py'):ast.parse(b.decode());check('AST',n,True)
check('resources','whole resource dictionary unchanged',ed['resources_literal']==oldplan['resources']==plan['resources'])
for n,h in anchors['execution_sha256'].items():check('frozen_execution',n,pin((P/n).read_bytes())['sha256']==h)
manifest=load(P/'controls/controls_manifest.json')
for r in manifest['files']:check('controls_manifest',r['path'],same_pin((P/'controls'/r['path']).read_bytes(),r))
for n in manifest['python_asts']:ast.parse((P/'controls'/n).read_text());check('AST','manifest '+n,True)
for n in ['run_new_targets.py','restore_runtime36.py']:
    check('pins',n+' plan',re.search(r'^PLAN_SHA = "([a-f0-9]+)"',current[n],re.M).group(1)==pin((P/'controls/target_plan.json').read_bytes())['sha256'])
check('pins','provider spec',re.search(r'^SPEC_SHA = "([a-f0-9]+)"',current['provider'],re.M).group(1)==pin((P/'provider/copy633_spec.json').read_bytes())['sha256'])

workflow=current['workflow.template.yml.txt']
check('workflow','exact manifest literal',re.search(r'--manifest-sha ([a-f0-9]+)',workflow).group(1)==pin((P/'controls/controls_manifest.json').read_bytes())['sha256'])
check('workflow','one exact enclosing ZIP upload exclusion',re.findall(r'^\s+!(.+)$',workflow,re.M)==['${{ runner.temp }}/p196_native634_original633_copy310/P196_Original633_52027504426.zip'])
check('workflow','exact attempt1 repository/ref',"github.repository == 'taco-jpg/p196-algorithm' && github.ref == 'refs/heads/ci/ffba-phase42-preimages-repair634-20261223' && github.run_attempt == 1" in workflow)
check('workflow','read-only permissions','permissions:\n  contents: read\n  actions: read\n' in workflow)
check('workflow','preflight copy runtime native retention order',workflow.index('validate_static.py')<workflow.index('copy_original633_selected310.py')<workflow.index('restore_runtime36.py')<workflow.index('run_new_targets.py')<workflow.index('if: always()'))
check('workflow','unchanged timeouts',re.findall(r'timeout-minutes: \d+',workflow)==re.findall(r'timeout-minutes: \d+',baseline['workflow.template.yml.txt']))
check('workflow','unchanged action pins',re.findall(r'uses: (.+)',workflow)==re.findall(r'uses: (.+)',baseline['workflow.template.yml.txt']))
check('workflow','exact triggering SHA and no credentials','ref: ${{ github.sha }}' in workflow and 'persist-credentials: false' in workflow and 'fetch-depth: 1' in workflow)
check('workflow','retention and concurrency unchanged','cancel-in-progress: false' in workflow and 'compression-level: 0' in workflow and 'include-hidden-files: true' in workflow and 'retention-days: 90' in workflow)
check('workflow','both actual sparse prefixes',all(v['prefix'] in workflow for s,v in mp['sections'].items() if s in ['provider','controls']))
inv=load(P/'controls/inherited66_workflow_inventory.json');obs=load(P/'preparation/root_authority/actual_base66_workflow_inventory.json')
rawpath=P/'preparation/root_authority/actual_base66_workflow_inventory_raw.json';rawobs=load(rawpath)
check('ancestry','exact actual645 base/tree',inv['commit']==obs['base_commit']==binding['candidate']['parent']=='1094d26a54f9fa650ec6b1413d8babaf385e964c' and inv['tree']==obs['base_tree']==binding['candidate']['parent_tree']=='7524827d61dd206fd507002a7f59c9f3310a76f3')
check('ancestry','66 unchanged plus one',inv['count']==len(inv['files'])==len(obs['workflows'])==66 and inv['expected_total_after_one_new634_workflow']==binding['candidate']['expected_total_with_one_new_workflow']==67)
check('ancestry','complete actual Root array',obs['workflows']==rawobs and len(rawobs)==66 and same_pin(rawpath.read_bytes(),obs['raw_root_file']))
check('ancestry','same actual Root original file',rawpath.read_bytes()==(ROOT/obs['raw_root_file']['path']).read_bytes())
observed={r['path']:r for r in rawobs}
for r in inv['files']:
    a=observed[r['path']]
    check('ancestry_row',r['path'],r['bytes']==a['size'] and r['git_blob']==a['sha'] and a['type']=='file' and a['mode']=='100644' and a['observed_commit']==inv['commit'])
check('ancestry','actual633 present and no634',any('native633' in n for n in observed) and not any('native634' in n for n in observed))
check('ancestry','exact observation wrapper',same_pin((P/'preparation/root_authority/actual_base66_workflow_inventory.json').read_bytes(),inv['root_actual_observation']))
oldinv=load(ROOT/'native633/controls/inherited65_workflow_inventory.json')
check('ancestry','whole prior65 identity subset',all({k:r[k] for k in ['path','git_blob','bytes']} in inv['files'] for r in oldinv['files']))
added=set(observed)-{r['path'] for r in oldinv['files']}
check('ancestry','only executed633 workflow added',added=={'.github/workflows/ffba-phase40-sources-native633.yml'})
check('ancestry','full executed633 workflow identity',observed[next(iter(added))]['sha']==pin(baseline['workflow.template.yml.txt'])['computed_git_blob'])
pub=load(P/'preparation/root_authority/PUBLICATION_AUTHENTICATION645.json')
check('authority','645 immutable publication identity',pub['commit']==binding['candidate']['parent'] and pub['tree']==binding['candidate']['parent_tree'] and pub['workflow_count']==66 and all(r['ok'] for r in pub['checks']))

history=P/'preparation/history/import_regex_migration'
finding=load(history/'finding.json');draft=(history/'controls/run_new_targets.py').read_text()
oldregex=next(x for x in baseline['run_new_targets.py'].splitlines() if 'imports = re.findall' in x)
newregex=next(x for x in current['run_new_targets.py'].splitlines() if 'imports = re.findall' in x)
draftregex=next(x for x in draft.splitlines() if 'imports = re.findall' in x)
check('history','exact predecessor0-9 regex restored',newregex==oldregex and '[A-Za-z_0-9.' in newregex and '[A-Za-z_0-8.' in draftregex)
check('history','only one harness literal repaired',draft.count(draftregex)==1 and draft.replace(draftregex,newregex,1)==current['run_new_targets.py'])
check('history','draft defect and incomplete PASS explicitly preserved',finding['status']=='UNEXECUTED_DRAFT_DEFECT_FOUND_BY_COMPLETE_LINE_REVIEW' and finding['subject_execution'] is False and 'incomplete' in finding['previous_validator_limit'])
draft_validation=load(history/'preparation/author_validation.json')
check('history','earlier incomplete author PASS preserved',draft_validation['status']=='PASS' and draft_validation['subject_imports']==0 and draft_validation['provider_execution']==0 and draft_validation['native']==0)
check('history','no native claim in validator syntax correction',load(history/'validator_syntax_adapter.json')['subject_changed'] is False)
check('history','publication-schema adapter is metadata only',load(P/'preparation/history/root_publication_schema/failure.json')['subject_execution'] is False and load(P/'preparation/history/root_publication_schema/failure.json')['root_evidence_unchanged'] is True)
save('author_history_qualification.json',{'draft_finding':finding,'earlier_incomplete_validator_identity':pin((history/'preparation/author_validation.json').read_bytes()),'actual_import_regex':newregex,'complete_harness_one_literal_inverse':True,'validator_syntax_history':load(history/'validator_syntax_adapter.json'),'publication_adapter_history':load(P/'preparation/history/root_publication_schema/failure.json'),'current_code_defect':False,'native_failure_claim':False})
check('scope','only exact old633 remaining source cohort',set(t['module'] for t in plan['targets'])==set(t['module'] for t in oldplan['targets'][1:]) and all(t['module'] not in authority for t in plan['targets']))

for k in ['owner','resources','acceptance']:check('plan','unchanged complete '+k,plan[k]==oldplan[k])
check('plan','same whole builder apart from count and scope',{k:v for k,v in plan['builder'].items() if k not in ['invocation_count','invocation_scope']}=={k:v for k,v in oldplan['builder'].items() if k not in ['invocation_count','invocation_scope']})
check('plan','same full runtime apart from transport',{k:v for k,v in plan['runtime'].items() if k!='transport'}=={k:v for k,v in oldplan['runtime'].items() if k!='transport'})
provider=plan['providers'][0]
check('plan','literal provider zero counters',provider['zero_counters']==oldplan['providers'][0]['zero_counters'])
check('plan','exact runtime pin',provider['runtime_archive']==spec['auxiliary_runtime_archive'])
check('plan','exact provider source',same_pin((P/'provider'/provider['script']).read_bytes(),provider['source_identity']) and provider['script_sha256']==anchors['execution_sha256']['provider/copy_original633_selected310.py'])
for path,digest in [(plan['authority']['closure_file'],plan['authority']['closure_sha256']),(plan['authority']['core_file_in_packet'],plan['authority']['core_sha256']),(plan['provider_catalog']['file'],plan['provider_catalog']['sha256']),(provider['input_manifest_file'],provider['input_manifest_sha256']),(plan['builder']['file'],plan['builder']['sha256'])]:
    check('plan_input_pin',path,pin((P/'controls'/path).read_bytes())['sha256']==digest)
check('plan','exact reused acceptance',plan['authority']['current_native_acceptance_sha256']==pin((P/'provider/original633_acceptance.json').read_bytes())['sha256'] and plan['authority']['current_native_acceptance_commit']==binding['candidate']['parent'])
def complete_data_delta(x,y,path=''):
    if type(x)!=type(y):return [{'path':path,'before':x,'after':y}]
    if isinstance(x,dict):
        out=[]
        for k in sorted(set(x)|set(y)):
            if path=='' and k=='targets':continue
            if k not in x or k not in y:out.append({'path':path+'/'+k,'before_present':k in x,'after_present':k in y,'before':x.get(k),'after':y.get(k)})
            else:out+=complete_data_delta(x[k],y[k],path+'/'+k)
        return out
    if isinstance(x,list):
        if len(x)!=len(y):return [{'path':path,'before':x,'after':y}]
        return sum((complete_data_delta(a,b,path+'/'+str(i)) for i,(a,b) in enumerate(zip(x,y))),[])
    return [] if x==y else [{'path':path,'before':x,'after':y}]
save('complete_plan_delta_read.json',{'status':'ALL_NON_TARGET_FIELD_CHANGES_READ','baseline':pin((P/'provider/original633_target_plan.json').read_bytes()),'current':pin((P/'controls/target_plan.json').read_bytes()),'changes':complete_data_delta(oldplan,plan),'target_record_delta_separately_checked':True,'unchanged_resource_and_acceptance_mechanisms':True})

summary={'status':'PASS','checks':len(checks),'passed':sum(r['passed'] for r in checks),'failed':0,'groups':dict(collections.Counter(r['group'] for r in checks)),'source_inverse_counts':inverse_counts,'scope':binding['scope'],'execution':{'subject_import':0,'subject_execution':0,'author_validator':0,'provider':0,'payload':0,'native':0,'original_endpoint':0,'log':0,'ref':0},'checks_detail':checks}
save('validation.json',summary)
save('fixed_inputs.json',{'author_map':pin(mb),'author_binding':pin(bb),'provider':binding['provider'],'controls':binding['controls'],'scope':binding['scope'],'authority':binding['authority'],'artifact':binding['artifact'],'candidate':binding['candidate']})
save('adopted_native633_full_review.json',prior_path.read_text())
save('adopted_native633_root_gate.json',root_prior_path.read_text())
save('adopted_ae1c_repair_review.json',repair_path.read_text())
save('adopted_original926_cap318.json',(P/'controls/adopted_peers/target_01_prior_cap318.json').read_text())
save('exact_author_binding.json',bb.decode())
save('actual_ancestry_evidence.json',obs)
save('adopted_executed633_actual_candidate.json',actual_path.read_text())
save('provider_source_delta.json',pd);save('execution_delta.json',ed)
save('source_read_scope.json',{'provider':list(fnew),'harness':list(functions(current['run_new_targets.py'])),'runtime':list(functions(current['restore_runtime36.py'])),'workflow_full':True,'unchanged_execution_adopted_by_exact_identity':list(ed['unchanged_execution_files']),'full_current_execution_texts_read':True})
for n,t in current.items():save('reviewed_execution/'+('copy_original633_selected310.py' if n=='provider' else n),t)
save('reviewed_execution/copy633_spec.json',(P/'provider/copy633_spec.json').read_text())
for n in ['target_plan.json','controls_manifest.json']:save('reviewed_execution/'+n,(P/'controls'/n).read_text())
print(json.dumps({k:v for k,v in summary.items() if k!='checks_detail'},indent=2))
