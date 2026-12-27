"""Independent native637 data/AST review. Never import or execute subjects."""
from pathlib import Path,PurePosixPath
import ast,hashlib,json,re
from collections import Counter
B=Path('/workspace/scratch/ffba608bf883/ffba_recovery91')
A=B/'native637';O=B/'native637_cap_peer';C=A/'controls';P=A/'provider';S=A/'provider614'
checks=[];inputs={};delta_results={};function_review={}
def ident(data):return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob_computed':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}
def read(path):
    data=path.read_bytes();inputs[str(path.relative_to(B))]=ident(data);return data
def j(path):return json.loads(read(path))
def txt(path):return read(path).decode()
def ck(name,test,evidence=None):checks.append({'name':name,'pass':bool(test),'evidence':evidence})
def pin(data,row):
    actual=ident(data);aliases={'git_blob':'git_blob_computed','computed_git':'git_blob_computed','git_blob_sha':'git_blob_computed','computed_git_blob':'git_blob_computed'}
    return all(actual[aliases.get(k,k)]==v for k,v in row.items() if aliases.get(k,k) in actual and v is not None)
def safe_path(path):
    p=PurePosixPath(path);return not p.is_absolute() and '..' not in p.parts and str(p)==path and '\\' not in path
def save(name,value):
    q=O/name;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')
author_raw=read(A/'COMPLETE_AUTHOR_MAP.json');author=json.loads(author_raw)
ck('fixed full author map',pin(author_raw,{'bytes':15111110,'sha256':'ffe76b6e3c975e24507a2deaa124c455c2a2084c921d0a9d5a494a3d99b25462','git_blob':'79b5cfa5853052868d5b18a72cc43e190b76bff0'}))
binding_raw=read(A/'LOCAL_BINDING.json');binding=json.loads(binding_raw)
ck('fixed full binding',pin(binding_raw,{'bytes':52709,'sha256':'22a9868f8b6f49ecf862f5b3ec373160eaf442808469214135f668e7310193a8'}))
fresh=j(A/'FRESH_READBACK.json')
ck('fixed fresh readback',pin(read(A/'FRESH_READBACK.json'),{'bytes':59156,'sha256':'5799f8741f9a7e642074fad274e98ec0d6c85764cfe1f730eb6e15561d8a50e0'}))
ck('208 author payload files and210 map entries',binding['file_count']==len(binding['files'])==208 and author['file_count']==len(author['files'])==210)
for name,value in author['files'].items():
    ck('canonical author path '+name,safe_path(name))
    ck('full current author map equality '+name,read(A/name)==value.encode())
for row in binding['files']:
    ck('full current author file identity '+row['path'],pin(read(A/row['path']),row))
ck('exact author payload total',sum(r['bytes'] for r in binding['files'])==binding['bytes']==13800684)
ck('author binding and readback equality',pin(binding_raw,author['binding']) and pin(read(A/'FRESH_READBACK.json'),author['fresh_readback']) and pin(binding_raw,fresh['binding']))
ck('fresh208 rows match immutable binding',len(fresh['files'])==208 and all({k:r[k] for k in ['path','bytes','sha256','git_blob']}==br and r['full_readback_exact'] for r,br in zip(fresh['files'],binding['files'])))
early=j(O/'EARLY_READ_BOUNDARY.json')
for name,row in early['files'].items():ck('earlier full source-read bytes unchanged '+name,pin(read(A/name),row))
plan=j(C/'target_plan.json');scope=j(C/'root_authority/ROOT_SCOPE.json');core=j(C/'core653.json')
closure=j(C/'accepted319_closure.json');catalog=j(C/'provider_catalog.json');selection=j(C/'source_selection.json')
authority={r['module']:r for r in core['pairs']}
ck('fixed actual653 base',scope['candidate_base']==author['base_commit']==binding['base_commit']=='ddb56ad63905c00da5e9a1c4b7a6c75606862b99' and scope['candidate_base_tree']==binding['base_tree']=='dc0f3473ef11c9959baa169432045bcf242effb9')
ck('current653 catalog exact',len(core['pairs'])==len(authority)==core['accepted_count']==scope['authority_count']==653 and pin(read(C/'core653.json'),{'bytes':280590,'sha256':'4a344ff9f4a2de1f499fda053e43ba25cade051131d3bab3492ecee72c7685f0','git_blob':'d0274b942e06ea864b3e027593783454c620883c'}))
ck('same exact authority files',read(C/'core653.json')==read(P/'core653.json')==read(B/'native636_original_intake/core653.json'))
ck('same Root scope in both packets',read(C/'root_authority/ROOT_SCOPE.json')==read(P/'root_authority/ROOT_SCOPE.json'))
ck('fixed40/413/242/319 scope',[scope[k] for k in ['target_count','theorem_bodies','audits','accepted_pairs']]==[40,413,242,319])
ck('exact Root closure pin',pin(read(C/'accepted319_closure.json'),scope['closure']) and read(C/'accepted319_closure.json')==read(P/'root_authority/accepted319_closure.json'))
ck('exact plan source/control scope',plan['accepted_catalog_unchanged']==653 and len(plan['targets'])==40 and sum(len(t['expected_audits']) for t in plan['targets'])==242 and plan['authority']['accepted_pairs']==319)
ck('exact two ordered providers',[p['id'] for p in plan['providers']]==['original636','original614'] and set(catalog['providers'])=={'original636','original614'})
ck('current authority pin in plan',plan['authority']['core_sha256']==ident(read(C/'core653.json'))['sha256'] and plan['authority']['closure_sha256']==ident(read(C/'accepted319_closure.json'))['sha256'])

ordered=j(C/'adopted_plan/ordered_sources_reviewed.json')
ck('40-target exact approved order',[t['module'] for t in plan['targets']]==[t['module'] for t in ordered])
ck('source selection exactly matches target plan',selection['targets']==plan['targets'])
emitted=set();target_modules={t['module'] for t in plan['targets']};source_rows=[]
for i,(target,old) in enumerate(zip(plan['targets'],ordered),1):
    data=read(C/target['source_file']);source=data.decode();imports=re.findall(r'^import[ \t]+([A-Za-z_][A-Za-z_0-9.\']*)[ \t]*$',source,re.M)
    ck('approved target identity '+str(i),pin(data,old['source']) and ident(data)['sha256']==target['source_sha256'] and len(data)==target['source_bytes'] and ident(data)['git_blob_computed']==target['source_git_blob'])
    ck('approved target imports '+str(i),imports==target['direct_imports']==old['imports'])
    ck('new target absent from accepted catalog '+str(i),target['module'] not in authority and target['module'] not in emitted)
    ck('pending dependencies already emitted '+str(i),all(dep not in target_modules or dep in emitted for dep in imports))
    ck('target body audit counts retained '+str(i),target['theorem_body_count']==old['theorem_bodies'] and len(target['expected_audits'])==old['audits'])
    ck('full audit command names retained '+str(i),re.findall(r'^#print axioms (\S+)$',source,re.M)==target['expected_audits'])
    ck('source original heartbeats unchanged '+str(i),'set_option maxHeartbeats 4000000' in source and 'set_option autoImplicit false' in source)
    peer=target['source_review'];report_raw=read(C/peer['path'])
    ck('complete source peer binding '+str(i),pin(report_raw,peer) and pin(report_raw,old['peer_report']))
    ck('source peer stays pending native '+str(i),peer['complete_report_retained'] is True and peer['native_acceptance'] is False)
    source_rows.append({'order':i,'module':target['module'],'source':ident(data),'direct_imports':imports,'full_peer':ident(report_raw),'theorem_bodies':target['theorem_body_count'],'audit_count':len(target['expected_audits'])})
    emitted.add(target['module'])
ck('40 sources exact total735074/413/242',sum(r['source']['bytes'] for r in source_rows)==735074 and sum(r['theorem_bodies'] for r in source_rows)==413 and sum(r['audit_count'] for r in source_rows)==242)
plan_peer_map=j(A/'preparation/adopted_peers/next40_cap_complete_map.json')
exact_exclusions=json.loads(plan_peer_map['files']['exclusions.json'])
ck('exact diagnostic-only leaves excluded',not(target_modules & set(exact_exclusions['optional_window_only'])),exact_exclusions['optional_window_only'])
pairs=closure['pairs'];closure_modules={r['module'] for r in pairs};seen=set()
ck('319 unique selected tuples',len(pairs)==len(closure_modules)==closure['pair_count']==319)
for i,row in enumerate(pairs,1):
    current=authority.get(row['module'])
    ck('exact current closure tuple '+str(i),current is not None and set(row)==set(current)|{'ordinal'} and {k:row[k] for k in current}==current and 1<=row['ordinal']<=653 and core['pairs'][row['ordinal']-1]==current)
    ck('accepted closure dependency order '+str(i),all(not dep.startswith('P196.') or dep in seen for dep in row['imports']))
    seen.add(row['module'])
pending_by={t['module']:t for t in plan['targets']};reached_pending=set();needed=set()
def visit(module):
    if not module.startswith('P196.'):return
    if module in pending_by:
        if module in reached_pending:return
        reached_pending.add(module)
        for child in pending_by[module]['direct_imports']:visit(child)
    else:
        if module in needed:return
        if module not in authority:raise ValueError('Unknown imported module '+module)
        needed.add(module)
        for child in authority[module]['imports']:visit(child)
visit(plan['targets'][-1]['module'])
ck('final endpoint reaches all40 pending sources',reached_pending==target_modules)
ck('exact minimal accepted closure319',needed==closure_modules)
ck('actual653 and separate614 retained',core['pairs'][652]['module'] in needed and core['pairs'][613]['module'] in needed and closure['accepted614_included'] is True)

selected=j(P/'selected318_pairs.json');prior=j(P/'prior_selected317_pairs.json');old_by={r['module']:r for r in prior};selected_by={r['module']:r for r in selected}
ck('318 primary selected pairs',len(selected)==len(selected_by)==318 and len(prior)==len(old_by)==317)
ck('primary catalog rows literal',catalog['providers']['original636']==selected)
secondary=catalog['providers']['original614'];ck('one separate614 row',len(secondary)==1 and secondary[0]['ordinal']==614 and secondary[0]['module']==core['pairs'][613]['module'])
all_rows=selected+secondary;combined={r['module']:r for r in all_rows}
ck('exact disjoint provider union',len(combined)==319 and set(combined)==closure_modules and not(set(selected_by)&{r['module'] for r in secondary}))
ck('no provider extras',catalog['excluded_superset_modules']==[] and catalog['union_pairs']==catalog['selected_pairs']==319)
pair_bytes=0;primary_bytes=0;last_ordinal=0
for row in all_rows:
    mod=row['module'];ordinal=row['ordinal'];current=authority[mod]
    ck('provider current tuple '+mod,all(row[k]==current[k] for k in ['module','imports','source_sha256','object_sha256']) and core['pairs'][ordinal-1]['module']==mod)
    if mod in selected_by:
        ck('primary ordinal order '+mod,last_ordinal<ordinal<=653);last_ordinal=ordinal
        ck('primary exact original636 root '+mod,row['original_location']=='p196_native636_five_exclusion_remaining/lean')
        if mod in old_by:ck('prior317 tuple remains literal '+mod,all(row[k]==old_by[mod][k] for k in ['ordinal','module','imports','source_sha256','object_sha256']) and all(row[k]['bytes']==old_by[mod][k]['bytes'] for k in ['source','object']))
        else:ck('only appended original653 target '+mod,ordinal==653 and mod==core['pairs'][652]['module'])
    for kind,extension in [('source','.lean'),('object','.olean')]:
        v=row[kind];relative=mod.replace('.','/')+extension
        ck('selected exact relative and suffix '+mod+':'+kind,v['relative']==relative and v['archive_suffix']==row['original_location']+'/'+relative and v['original_absolute_path']=='/home/runner/work/_temp/'+v['archive_suffix'])
        ck('selected byte hash mode bound '+mod+':'+kind,0<v['bytes']<=64*1024*1024 and v['sha256']==row[kind+'_sha256'] and v['mode']=='0444' and v['full_archive_member'] is None)
        pair_bytes+=v['bytes']
        if mod in selected_by:primary_bytes+=v['bytes']
ck('exact proof byte counts',primary_bytes==231647079 and pair_bytes==232051416 and sum(r[k]['bytes'] for r in secondary for k in ['source','object'])==404337)
ck('exact proof plus runtime bodies',len(all_rows)*2==638 and scope['selected_bodies']==639 and pair_bytes+560416578==scope['selected_total_bytes']==792467994)

execution=j(A/'preparation/execution_delta.json');provider_delta=j(P/'source_delta.json')
old_paths={'run_new_targets.py':A/'preparation/baseline/controls/run_new_targets.py','restore_runtime36.py':A/'preparation/baseline/controls/restore_runtime36.py','validate_static.py':A/'preparation/baseline/controls/validate_static.py','workflow.template.yml.txt':A/'preparation/baseline/controls/workflow.template.yml.txt','copy_original636_selected318.py':A/'preparation/baseline/provider/copy_original635_selected317.py'}
new_paths={name:(P/name if name.startswith('copy_') else C/name) for name in old_paths}
def reconstruct(before,changes,reverse=False):
    original=before.splitlines(keepends=True);pieces=[];cursor=0
    for index,row in enumerate(changes):
        start=row['new_start'] if reverse else row['old_start']
        old=row['after'] if reverse else row['before'];new=row['before'] if reverse else row['after']
        old_lines=old.splitlines(keepends=True)
        ck(('inverse' if reverse else 'forward')+' exact hunk '+active_delta+':'+str(index),start>=cursor and ''.join(original[start:start+len(old_lines)])==old)
        pieces.extend(original[cursor:start]);pieces.append(new);cursor=start+len(old_lines)
    pieces.extend(original[cursor:]);return ''.join(pieces)
for name,record in execution['records'].items():
    old=txt(old_paths[name]);new=txt(new_paths[name]);active_delta=name
    ck('whole baseline executable identity '+name,pin(old.encode(),record['baseline']))
    ck('whole current executable identity '+name,pin(new.encode(),record['current']))
    forward=reconstruct(old,record['changes']);inverse=reconstruct(new,record['changes'],True)
    ck('whole executable forward exact '+name,forward==new)
    ck('whole executable inverse exact '+name,inverse==old)
    delta_results[name]={'baseline':ident(old.encode()),'current':ident(new.encode()),'hunks':len(record['changes']),'whole_forward_exact':forward==new,'whole_inverse_exact':inverse==old}
    if name.endswith('.py'):
        ot=ast.parse(old,filename='baseline/'+name);nt=ast.parse(new,filename='current/'+name)
        of={n.name:ast.get_source_segment(old,n) for n in ot.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))};nf={n.name:ast.get_source_segment(new,n) for n in nt.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
        function_review[name]={'current_function_count':len(nf),'new_functions':sorted(set(nf)-set(of)),'removed_functions':sorted(set(of)-set(nf)),'unchanged':[n for n in nf if nf[n]==of.get(n)],'changed':[n for n in nf if n in of and nf[n]!=of[n]],'current_functions':{n:ident(s.encode()) for n,s in nf.items()}}
ck('provider full delta is the same recorded executable delta',provider_delta==execution['records']['copy_original636_selected318.py'])
ck('exact five executable deltas',set(execution['records'])==set(old_paths))
ck('sole preflight change',len(execution['records']['validate_static.py']['changes'])==1 and function_review['validate_static.py']['changed']==['main'])
helper=execution['new_helper'];harness=txt(C/'run_new_targets.py');harness_tree=ast.parse(harness)
helper_node=next(n for n in harness_tree.body if isinstance(n,ast.FunctionDef) and n.name=='verify_original614')
ck('new614 helper full text exact',ast.get_source_segment(harness,helper_node).strip()==helper['full_source'].strip())
ck('new614 helper sole additional harness function',function_review['run_new_targets.py']['new_functions']==['verify_original614'] and function_review['run_new_targets.py']['removed_functions']==[])
old_provider=txt(old_paths['copy_original636_selected318.py']);new_provider=txt(P/'copy_original636_selected318.py')
old_ast=ast.parse(old_provider);new_ast=ast.parse(new_provider)
of={n.name:ast.get_source_segment(old_provider,n) for n in old_ast.body if isinstance(n,ast.FunctionDef)}
nf={n.name:ast.get_source_segment(new_provider,n) for n in new_ast.body if isinstance(n,ast.FunctionDef)}
utilities=['require','sha','encoded','file_sha','canonical_local','member_name','read_pinned_json','safe_error']
for name in utilities:ck('eight literal provider utility '+name,nf[name]==of[name])
ck('primary provider twelve function boundary',len(nf)==12 and set(nf)-set(of)=={'copy636'} and set(of)-set(nf)=={'copy635'})
baseplan=j(A/'preparation/baseline/controls/target_plan.json')
ck('all native resource guards literal',plan['resources']==baseplan['resources']==scope['resources'])
ck('fixed native process guards',plan['resources']['rlimit_as_bytes']==8589934592 and plan['resources']['rlimit_cpu_seconds']==plan['resources']['subprocess_wall_timeout_seconds']==1200 and plan['resources']['max_heartbeats']==4000000 and plan['resources']['lean_threads']==plan['resources']['cpu_affinity_slots']==1 and plan['resources']['lean_flag']=='-j1')
for name,row in execution['unchanged_subjects'].items():
    ck('literal established executable/input '+name,pin(read(C/name),row) and read(C/name)==read(A/'preparation/baseline/controls'/name))
ck('literal secondary provider complete map',pin(read(S/'COMPLETE_AUTHOR_MAP.json'),execution['literal_secondary_provider']['full_packet']))
secondary_map=j(S/'COMPLETE_AUTHOR_MAP.json')
for name,value in secondary_map['files'].items():ck('literal614 packet body '+name,read(S/name)==value.encode())
ck('literal secondary provider code',pin(read(S/'copy_original614_pair.py'),execution['literal_secondary_provider']['source']) and read(S/'copy_original614_pair.py')==read(B/'original614_one_pair_provider/copy_original614_pair.py'))
ck('literal secondary provider spec',read(S/'copy614_spec.json')==read(B/'original614_one_pair_provider/copy614_spec.json'))

spec=j(P/'copy636_spec.json');acceptance=j(P/'original636_acceptance.json');retained=j(P/'retained_artifact_metadata.json');original_plan=j(P/'original636_target_plan.json')
for name,row in spec['input_pins'].items():
    ck('primary spec metadata pin '+name,safe_path(name) and pin(read(P/name),row))
ck('selected318 manifest spec pin',pin(read(P/spec['selected_manifest']['path']),spec['selected_manifest']))
ck('exact original complete-one admission shape',acceptance['status']=='ACCEPTED_EXACT_ONE_ORIGINAL_COMPLETE_BATCH' and acceptance['previous_accepted_count']==652 and acceptance['accepted_count']==653 and acceptance['accepted_ordinals']==[653] and acceptance['whole_batch_passed'] is True and acceptance['whole_batch_acceptance'] is True and acceptance['new_pairs']==core['pairs'][652:653] and acceptance['accepted_prefix_unchanged'] is True)
ck('exact original636 occurrence',(acceptance['run'],acceptance['job'],acceptance['attempt'],acceptance['original_candidate'])==(52043100876,160916229485,1,'9442ed9b121e1ca874be0883c2f0a35d6359d7fc'))
ck('saved original636 artifact exact',retained==acceptance['original_artifact'] and retained['id']==17948323791 and retained['size_in_bytes']==1030339069 and retained['digest']=='sha256:aeef9f66eaeb85811b267fd88660df6a9f0896fd676953807ed10c7dbe7eb864' and retained['workflow_run']['head_sha']==acceptance['original_candidate'])
ck('complete original has no failed/unattempted target',len(acceptance['successful_targets'])==1 and acceptance['failed_target'] is None and acceptance['unattempted_targets']==[])
ck('original one-target eight-audit plan',original_plan['accepted_catalog_unchanged']==652 and len(original_plan['targets'])==1 and sum(len(t['expected_audits']) for t in original_plan['targets'])==8)
origin=acceptance['successful_targets'][0];original_target=original_plan['targets'][0];newrow=selected_by[core['pairs'][652]['module']]
ck('actual653 source/object identities',origin['module']==newrow['module']==original_target['module'] and origin['source_sha256']==newrow['source_sha256']==original_target['source_sha256'] and origin['object_sha256']==newrow['object_sha256'] and origin['object_bytes']==newrow['object']['bytes'] and original_target['source_bytes']==newrow['source']['bytes'])
command=origin['original_builder_result']['steps'][0]['command']
ck('actual original653 retained byte paths',command[-3]=='-o' and command[-1]==newrow['source']['original_absolute_path'] and command[-2]==origin['object_path']==newrow['object']['original_absolute_path'])
ck('exact primary selected cardinalities',spec['selected_pairs']==318 and spec['selected_source_object_members']==636 and spec['opened_member_body_limit']==637 and spec['selected_pair_bytes']==231647079 and spec['selected_total_bytes']==792063657)
ck('actual main root in original plan',original_plan['paths']['new_target_work_child']+'/lean'=='p196_native636_five_exclusion_remaining/lean' and original_plan['paths']['provider_work_children']['original635']=='p196_native636_original635_copy317')
runtime=spec['auxiliary_runtime_archive'];runtime_suffix='p196_native636_original635_copy317/runtime/P196_Completion36_Runtime_51818078399.zip'
ck('actual saved runtime historical root',runtime['archive_suffix']==runtime_suffix and runtime['original_absolute_path']=='/home/runner/work/_temp/'+runtime_suffix and runtime['bytes']==560416578 and runtime['sha256']=='52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38' and runtime['full_archive_member'] is None and runtime['mode']=='0444')
ck('original provider runtime identity retained',original_plan['providers'][0]['id']=='original635' and all(original_plan['providers'][0]['runtime_archive'][k]==runtime[k] for k in ['relative','bytes','sha256']))
guards=spec['guards'];old_spec=j(P/'prior_copy635_spec.json')
ck('explicit primary archive count/member guards',guards['max_archive_members']==10000 and guards['max_accepted_source_or_object_member_bytes']==67108864 and guards['max_archive_expanded_bytes']==scope['original636_enclosing_expanded_limit']==1030339069)
ck('runtime exact exception only',guards['runtime_archive_exact_size_exception']==560416578 and guards['transport_disk_free_minimum_bytes']==1030339069+792063657+64*1024*1024)
for key in ['max_archive_members','max_accepted_source_or_object_member_bytes','runtime_archive_exact_size_exception','download_attempts','fresh_work','single_posix_root','no_symlink_ancestry','no_overwrite','source_object_mode','runtime_archive_mode','partial_evidence_retained','original_proof_or_intake_reexecution','all_archive_member_names_canonical_and_unique','all_archive_member_types_regular_or_directory','encrypted_members_allowed']:
    ck('primary unchanged guard '+key,guards[key]==old_spec['guards'][key])
ck('unobserved archive prefix and CRC stay explicit',spec['member_identity']['full_zip_prefix_observed'] is False and spec['member_identity']['crc32_observed'] is False)
original_workflow=txt(P/'evidence/original_workflow.yml.txt')
ck('original compression0 and actual retained roots','compression-level: 0' in original_workflow and all('${{ runner.temp }}/'+x in original_workflow for x in ['p196_native636_five_exclusion_remaining','p196_native636_original635_copy317']))

manifest=j(C/'controls_manifest.json');section_manifests={}
for name,row in [('controls',C),('provider',P)]:
    section=j(row/'SECTION_MANIFEST.json');section_manifests[name]=section
    ck('section manifest count '+name,len(section['files'])==section['file_count'])
    for r in section['files']:ck('section manifest pin '+name+':'+r['path'],safe_path(r['path']) and pin(read(row/r['path']),r))
for row in manifest['files']:ck('complete control manifest pin '+row['path'],safe_path(row['path']) and pin(read(C/row['path']),row))
ast_records=[]
for name in manifest['python_asts']:
    source=txt(C/name);parsed=ast.parse(source,filename=name)
    ast_records.append({'section':'controls','path':name,'identity':ident(source.encode()),'top_level_functions':[n.name for n in parsed.body if isinstance(n,ast.FunctionDef)]})
    ck('control AST parse only '+name,isinstance(parsed,ast.Module))
provider_paths={'original636':P,'original614':S}
for prov in plan['providers']:
    root=provider_paths[prov['id']];provider_manifest=j(C/prov['input_manifest_file'])
    ck('provider input manifest exact '+prov['id'],ident(read(C/prov['input_manifest_file']))['sha256']==prov['input_manifest_sha256'])
    ck('provider executable exact '+prov['id'],ident(read(root/prov['script']))['sha256']==prov['script_sha256'])
    for row in provider_manifest['files']:ck('provider input manifest file '+prov['id']+':'+row['path'],safe_path(row['path']) and pin(read(root/row['path']),row))
    for name in provider_manifest['python_asts']:
        source=txt(root/name);parsed=ast.parse(source,filename=name)
        ast_records.append({'section':prov['id'],'path':name,'identity':ident(source.encode()),'top_level_functions':[n.name for n in parsed.body if isinstance(n,ast.FunctionDef)]})
        ck('provider AST parse only '+prov['id']+':'+name,isinstance(parsed,ast.Module))
    for name,digest in [('copy_spec_sha256','copy636_spec.json' if prov['id']=='original636' else 'copy614_spec.json'),('historical_downloader_sha256','historical_inventory_downloader.py')]:
        ck('exact receipt metadata pin '+prov['id']+':'+name,prov['receipt_expected'][name]==ident(read(root/digest))['sha256'])
ck('both provider receipt status boundaries',[p['receipt_expected']['status'] for p in plan['providers']]==['PASS_BYTE_COPY_ORIGINAL636_SELECTED318_AND_RUNTIME_ONLY','PASS_BYTE_COPY_ORIGINAL614_PAIR_ONLY'])
ck('secondary648 authority compared to current653',plan['providers'][1]['receipt_expected']['provider_authority_count']==648 and plan['providers'][1]['current_authority_comparison']==653 and all(j(S/'core648.json')['pairs'][613][k]==core['pairs'][613][k] for k in ['module','imports','source_sha256','object_sha256']))
ck('runtime comes only from primary','runtime_archive' in plan['providers'][0] and 'runtime_archive' not in plan['providers'][1] and plan['runtime']['transport']['provider_id']=='original636' and plan['runtime']['transport']['additional_downloads']==0)

def literal_assignments(source):
    out={}
    for node in ast.parse(source).body:
        if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
            try:out[node.targets[0].id]=ast.literal_eval(node.value)
            except (ValueError,TypeError):pass
    return out
pc=literal_assignments(new_provider);hc=literal_assignments(harness);rc=literal_assignments(txt(C/'restore_runtime36.py'))
for key,value in {'ARTIFACT_ID':17948323791,'ARTIFACT_BYTES':1030339069,'ARTIFACT_SHA':'aeef9f66eaeb85811b267fd88660df6a9f0896fd676953807ed10c7dbe7eb864','CORE_SHA':plan['authority']['core_sha256'],'SPEC_SHA':ident(read(P/'copy636_spec.json'))['sha256'],'PAIR_BYTES':231647079,'MAX_TOTAL':792063657,'RUNTIME_BYTES':560416578,'RUNTIME_SUFFIX':runtime_suffix,'MAIN_ROOT':'p196_native636_five_exclusion_remaining/lean','ORIGINAL_HEAD':acceptance['original_candidate']}.items():ck('exact primary executable constant '+key,pc[key]==value)
for label,constants in [('harness',hc),('runtime',rc)]:ck('exact hardcoded plan pin '+label,constants['PLAN_SHA']==ident(read(C/'target_plan.json'))['sha256'])
ck('exact hardcoded current core pin',hc['CORE_SHA']==plan['authority']['core_sha256'])
ck('existing axiom allowlist literal',hc['ALLOWED']=={'propext','Quot.sound','Classical.choice'})
for key,field in [('ZIP_BYTES','zip_bytes'),('ZIP_SHA','zip_sha256'),('INSTALLER_SHA','installer_sha256'),('MANIFEST_SHA','manifest_sha256'),('LEAN_SHA','lean_sha256'),('CHECKER_SHA','checker_sha256'),('FILE_BYTES','regular_file_bytes')]:ck('runtime pinned constant '+key,rc[key]==plan['runtime'][field])
workflow=txt(C/'workflow.template.yml.txt');old_workflow=txt(A/'preparation/baseline/controls/workflow.template.yml.txt')
ck('workflow exact manifest hash','--manifest-sha '+ident(read(C/'controls_manifest.json'))['sha256'] in workflow)
ck('workflow sole fixed push branch','on:\n  push:\n    branches:\n      - '+scope['branch']+'\n' in workflow and 'workflow_dispatch' not in workflow and 'schedule:' not in workflow)
ck('workflow fixed repository/ref/attempt1',"if: github.repository == 'taco-jpg/p196-algorithm' && github.ref == 'refs/heads/"+scope['branch']+"' && github.run_attempt == 1" in workflow)
ck('readonly workflow permissions','permissions:\n  contents: read\n  actions: read\n' in workflow and 'write\n' not in workflow)
ck('pinned workflow actions unchanged',re.findall(r'uses: (\S+)',workflow)==re.findall(r'uses: (\S+)',old_workflow))
ck('workflow concurrency no cancellation','cancel-in-progress: false' in workflow)
ck('workflow control isolation and token scopes',workflow.count('python3 -I ')==5 and workflow.count('P196_GITHUB_TOKEN: ${{ github.token }}')==2 and workflow.count('set -euo pipefail')==5)
ck('workflow exact two provider invocation paths',workflow.count('/copy_original636_selected318.py')==1 and workflow.count('/copy_original614_pair.py')==1 and '--copy636-work "$RUNNER_TEMP/p196_native637_original636_copy318"' in workflow and '--copy614-work "$RUNNER_TEMP/p196_native637_original614_copy1"' in workflow)
exclusions=re.findall(r'^\s+!\$\{\{ runner.temp \}\}/(.+)$',workflow,re.M)
ck('only two Root-authorized upload exclusions',exclusions==scope['upload_only_exclusions']==plan['upload_only_exclusions']==manifest['upload_only_exclusions'] and len(exclusions)==2)
ck('always-run original retention controls literal','if: always()' in workflow and 'include-hidden-files: true' in workflow and 'compression-level: 0' in workflow and 'retention-days: 90' in workflow)
for key,path in plan['paths'].items():
    if key.endswith('_child'):ck('workflow actual retained root '+key,'${{ runner.temp }}/'+path in workflow)
for name,path in plan['paths']['provider_work_children'].items():ck('workflow actual provider retention '+name,'${{ runner.temp }}/'+path in workflow)
for marker in ['"automatic_catalog_append": False','"automatic_retry": False','"accepted_compile_targets": []','"accepted_checker_targets": []','"root_intake_pending": True']:
    ck('passive intake status '+marker,marker in harness)
ck('stop-on-failure one original target loop','for index, target in enumerate(plan["targets"]):' in harness and harness.count('builder.build(target["module"])')==1)
ck('full original prefix projection retained',all(s in harness for s in ['"completed_targets": report["completed_targets"]','"active_target": report.get("active_target")','"original_result_sha256": sha(output)','"all319_provider_pairs_runtime_zip_and_receipts_unchanged"','"all319_and40_sources_tools_and_verified_prefix_unchanged"']))
ck('exact native commands still verified',function_review['run_new_targets.py']['unchanged'].count('verify_success')==1)
ck('token removed before native child execution','builder.ENV.pop("P196_GITHUB_TOKEN", None)' in harness and 'builder.ENV.pop("GITHUB_TOKEN", None)' in harness)

inventory=j(C/'inherited69_workflow_inventory.json');pub=j(C/'adopted_authority/publication_authentication.json')
ck('actual base inventory authority',inventory['base_commit']==pub['commit']==scope['candidate_base'] and inventory['tree']==pub['tree']==scope['candidate_base_tree'] and inventory['files']==pub['actual_workflow_inventory'])
ck('exact Root captured inventory evidence',pin(read(C/'adopted_authority/publication_authentication.json'),inventory['source_evidence']) and read(C/'adopted_authority/publication_authentication.json')==read(B/'native636_original_intake/PUBLICATION_AUTHENTICATION.json'))
ck('69 unchanged inherited plus one prospective',inventory['workflow_count']==len(inventory['files'])==69 and inventory['candidate_workflows_after_one_new_workflow']==70 and inventory['existing_workflow_changes']==0)
ck('new workflow absent from inherited inventory',scope['workflow'] not in {r['path'] for r in inventory['files']})
sparse=j(A/'preparation/sparse_candidate_mapping.json')
ck('exact160 sparse sibling manifest',pin(read(A/'preparation/sparse_candidate_mapping.json'),binding['sparse_siblings']['mapping']) and len(sparse['files'])==sparse['file_count']==160 and sum(r['bytes'] for r in sparse['files'].values())==sparse['bytes']==5737164)
prefix='research/checkpoints/ffba-left-tail-verified52/'
section_names={'native637-whole-ten-exclusion-runtime-controls-20261223':C,'original636-selected318-byte-provider-20261223':P,'original614-one-pair-byte-provider-20261223':S}
for path,row in sparse['files'].items():
    ck('safe sparse destination '+path,safe_path(path) and path.startswith(prefix))
    rel=path[len(prefix):];section,inner=rel.split('/',1)
    actual=read(A/'sparse_snapshot'/path);supplied=read(section_names[section]/inner)
    ck('actual sparse sibling exact '+path,pin(actual,row) and actual==supplied)
ck('all three sparse siblings present',set(path[len(prefix):].split('/',1)[0] for path in sparse['files'])==set(section_names) and all(prefix+name in workflow for name in section_names))
ck('candidate remains inactive in author data',author['actual_candidate_created'] is False and sparse['actual_candidate_created'] is False and binding['candidate']['actual_candidate_exists'] is False)

adoptions=[]
adopt_specs=[
 ('native636_cap_complete_map.json','controls/adopted_peers/native636_cap_review.json',2558341,'24f30ef563f6d73ca9eb22cff328dc9443f8f89b0a80fa95d805d1d74bec39c5',6402),
 ('next40_cap_complete_map.json','controls/adopted_plan/review.json',2351632,'eec4f22048fb7d3e748f73e862b67eea2807ec554d4eccab13c3d61373ee398e',2491),
 ('original614_cap505_complete_map.json','controls/adopted_peers/original614_cap505_review.json',272155,'91a44e366328ad36f2c57c1c2b6d7f7ead466924db10fd5dee1cafdc2ce2ed4f',505)]
for name,report_path,size,digest,old_checks in adopt_specs:
    data=read(A/'preparation/adopted_peers'/name);m=json.loads(data);report_data=read(A/report_path)
    ck('complete established peer map '+name,pin(data,{'bytes':size,'sha256':digest}))
    ck('complete established peer report '+name,m['files']['review.json'].encode()==report_data)
    adoptions.append({'map_path':'preparation/adopted_peers/'+name,'map_identity':ident(data),'report_path':report_path,'report_identity':ident(report_data),'established_check_count':old_checks,'scope':'Full prior review adopted exactly. Current review independently checks the new delta and integration; no prior mathematical proof is repeated.'})
ck('prior full6402 report unchanged',read(C/'adopted_peers/native636_cap_review.json')==read(P/'adopted_peers/native636_cap_review.json')==read(B/'native636_cap_peer/review.json'))
ck('full2491 plan report unchanged',read(C/'adopted_plan/review.json')==read(B/'ten_exclusion_next_native_plan_cap_peer/review.json'))
ck('full505 secondary provider report unchanged',read(C/'adopted_peers/original614_cap505_review.json')==read(B/'original614_one_pair_provider_cap_peer/review.json'))
ck('author review subject execution absent',author['all_original_log_endpoints_remain_closed'] is True and binding['no_subject_execution'] is True and fresh['provider_or_native_execution'] is False and fresh['candidate_or_ref_actions'] is False)

# Required direct consumer contracts are read from complete text, not tested
# by executing mocked provider or harness functions.
consumer_clauses={
 'one exact614 pair and no runtime':['provider["pairs"] == 1','provider["bytes"] == 404337','"runtime_archive" not in provider and "runtime_archive" not in receipt'],
 'same current653 tuple':['expected["ordinal"] == observed["accepted_ordinal"] == 614','module in authority and module not in origins','expected[key] == authority[module][key]'],
 'observed archive metadata':['0 < receipt["archive_directory_entries"] <= 10000','0 < receipt["archive_expanded_bytes_from_directory"] <= 2 * 1024 * 1024 * 1024','actual["archive_mode_raw"] == actual["archive_external_attr"] >> 16','stat.S_IFMT(actual["archive_mode_raw"]) in (0, stat.S_IFREG)'],
 'exact copied-file inventory':['actual["destination_mode"] == "0444"','stat.S_IMODE(path.stat().st_mode) == 0o444','actual_paths == expected_paths and len(actual_paths) == 2 and total == 404337'],
 'same actual prefix and CRC':['member[:-len(suffix)] == receipt["first_observed_archive_prefix"]','receipt["first_observed_member_names"][kind] == member','actual["crc32_status"] == "OBSERVED_IN_EXACT_ZIP"'],
 'receipt job and typed zero counters':['type(receipt.get(key)) is type(expected)','type(receipt.get(key)) is int and receipt[key] == 0','receipt["new_job"] == job'],
 'disjoint exact319 union':['len(origins) == catalog["union_pairs"] == 319','len(set(origins) - selected) == 0','selected_bytes == plan["provider_catalog"]["selected_bytes"] == 232051416'],
 'accepted input-only execution':['target["module"] not in authority','len(report["completed_targets"]) == index','not os.path.lexists(source.with_suffix(".olean"))'],
 'before-after evidence binding':['inspect_pairs(root, pairs) == report["staged_pairs_before"]','inspect_sources(packet, root, plan["targets"]) == report["sources_before"]','inspect_completed(root, report["completed_targets"]) == prior_objects','after == report["provider_evidence_before"]']}
for name,clauses in consumer_clauses.items():
    for index,clause in enumerate(clauses,1):ck('reviewed consumer contract '+name+':'+str(index),clause in harness)
secondary_text=txt(S/'copy_original614_pair.py')
for marker in ['"accepted_ordinal": 614','"destination_mode": format(stat.S_IMODE(destination.stat().st_mode), "04o")','"archive_external_attr": info.external_attr','"archive_mode_raw": mode','"archive_mode_status": "OBSERVED_RAW_VALUE_NOT_A_PRIOR_PIN"','"crc32_status": "OBSERVED_IN_EXACT_ZIP"','receipt["archive_directory_entries"] = len(infos)','receipt["archive_expanded_bytes_from_directory"] = expanded']:
    ck('literal614 producer supplies consumer field '+marker,marker in secondary_text)
ck('source import parser unchanged digit class','[A-Za-z_][A-Za-z_0-9.\']*' in harness)
ck('native637 fixed sources unchanged after checks',all(pin(read(A/name),row) for name,row in early['files'].items()))
for row in binding['files']:ck('final current author file unchanged '+row['path'],pin(read(A/row['path']),row))

result={'schema':'p196-cap-native637-independent-static-validation/v1','status':'PASS' if all(r['pass'] for r in checks) else 'FAIL','checks':len(checks),'passed':sum(r['pass'] for r in checks),'all_pass':all(r['pass'] for r in checks),'author_files':208,'sparse_sibling_files':160,'source_modules':40,'theorem_bodies':413,'audits':242,'accepted_pairs':319,'proof_files':638,'proof_bytes':232051416,'total_selected_bodies':639,'total_selected_bytes':792467994,'author_map':ident(author_raw),'author_binding':ident(binding_raw),'subject_execution':False,'proof_reviews_repeated':False,'failures':[r for r in checks if not r['pass']],'results':checks}
save('independent_validation.json',result)
save('input_authentication.json',inputs)
save('executable_delta_review.json',delta_results)
save('function_boundary_review.json',function_review)
save('adopted_full_reviews.json',adoptions)
save('ordered_sources_bound.json',source_rows)
save('ast_only_readback.json',{'subject_imports':0,'subject_execution':0,'python_files':ast_records})
save('new614_consumer_contracts.json',{'new_helper':helper,'reviewed_clauses':consumer_clauses,'same_authority':653,'historical614_authority':648,'runtime_from_secondary':False,'mock_or_subject_execution':False})
print(json.dumps({k:result[k] for k in ['status','checks','passed','all_pass','author_files','sparse_sibling_files']},ensure_ascii=False))
if result['failures']:print(json.dumps({'failure_count':len(result['failures']),'first_failures':result['failures'][:12]},ensure_ascii=False))
if not result['all_pass']:raise SystemExit(1)
