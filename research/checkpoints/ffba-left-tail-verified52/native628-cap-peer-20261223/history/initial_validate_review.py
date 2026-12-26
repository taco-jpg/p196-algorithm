#!/usr/bin/env python3
"""Independent data/AST checks. Never import or execute a reviewed subject."""
import ast, collections, hashlib, json, re
from pathlib import Path, PurePosixPath
B=Path('/workspace/scratch/ffba608bf883/ffba_recovery91/native628')
O=Path(__file__).resolve().parent
C=[]; R={}
def pin(x):
    if isinstance(x,str): x=x.encode()
    return dict(bytes=len(x),sha256=hashlib.sha256(x).hexdigest(),computed_git_blob=hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest())
def text(p):
    x=(B/p).read_bytes(); s=x.decode(); assert s.encode()==x
    R[p]=dict(path=p,**pin(x),full_read=True)
    return s
def data(p): return json.loads(text(p))
def check(g,n,q): C.append(dict(group=g,name=n,pass_check=bool(q)))
def match(x,p):
    a=pin(x); aliases={'bytes':'bytes','sha256':'sha256','computed_git_blob':'computed_git_blob','computed_git':'computed_git_blob','git_blob':'computed_git_blob'}
    return all(a[aliases[k]]==v for k,v in p.items() if k in aliases)
def filecheck(g,p,r): check(g,p,match(text(p),r))
def inverse(name,old,new,d):
    a=old.splitlines(True); b=new.splitlines(True); f=a[:]; z=b[:]
    check('inverse',name+' line count',len(a)==len(b))
    check('inverse',name+' distinct positions',[e['line'] for e in d['edits']]==sorted({e['line'] for e in d['edits']}))
    for e in d['edits']:
        i=e['line']-1
        check('inverse',name+' line '+str(i+1),a[i]==e['before'] and b[i]==e['after'] and a[i]!=b[i])
        f[i]=e['after'];z[i]=e['before']
    check('inverse',name+' full forward',''.join(f)==new)
    check('inverse',name+' full reverse',''.join(z)==old)
    check('inverse',name+' endpoint pins',match(old,d['before']) and match(new,d['after']))
def functions(s):
    lines=s.splitlines(True)
    return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def audits(s):
    ns=[]; out=[]
    for l in s.splitlines():
        l=l.strip(); m=re.fullmatch(r'namespace\s+(\S+)',l)
        if m: ns.append(m[1])
        elif re.fullmatch(r'end(?:\s+\S+)?',l) and ns: ns.pop()
        m=re.fullmatch(r'#print axioms\s+(\S+)',l)
        if m: out.append(m[1] if m[1].startswith('UniformCapLeftTailDynamics.') else '.'.join(ns+[m[1]]))
    return out
def main():
    binding=data('LOCAL_BINDING.json'); mp=data('COMPLETE_RECOVERY_MAP.json')
    filecheck('frozen','LOCAL_BINDING.json',dict(bytes=44358,sha256='0f9475f0e16326634e42f60dbf06984ab6b2a09719af850ee1688ebdadf061cc'))
    filecheck('frozen','COMPLETE_RECOVERY_MAP.json',dict(bytes=4153172,sha256='4c859e6bd977072e3350cbb391f75d582d7bd1fe8c52b268c7624d4dd1613ea0'))
    check('map','binding',mp['binding']==binding and mp['binding_text']==text('LOCAL_BINDING.json') and match(text('LOCAL_BINDING.json'),mp['binding_identity']))
    rows=binding['files']; paths=collections.defaultdict(set)
    check('map','99 files and byte sum',len(rows)==99 and sum(r['bytes'] for r in rows)==3802519 and len({(r['section'],r['path']) for r in rows})==99)
    for r in rows:
        rel=r['section']+'/'+r['path']; s=text(rel); paths[r['section']].add(r['path'])
        check('file',rel,match(s,r) and Path(r['local_path'])==B/rel)
        check('map_body',rel,mp['sections'][r['section']]['files'][r['path']]==s)
    for sec,ps in paths.items():
        check('map',sec+' exact inventory',set(mp['sections'][sec]['files'])==ps)
        m=data(sec+'/SECTION_MANIFEST.json')
        check('manifest',sec+' inventory and sums',{r['path'] for r in m['files']}==ps-{'SECTION_MANIFEST.json'} and len(m['files'])==m['file_count_excluding_manifest'] and sum(r['bytes'] for r in m['files'])==m['bytes_excluding_manifest'])
        for r in m['files']: filecheck('manifest',sec+'/'+r['path'],r)
    sp=data('preparation/sparse_checkout_attachment_readback.json')
    check('sparse','72 actual sibling paths',len(sp['files'])==sp['file_count']==72)
    expected={mp['sections'][s]['prefix']+'/'+p for s in ('provider','controls') for p in paths[s]}
    check('sparse','complete exact siblings',{r['publication_path'] for r in sp['files']}==expected)
    for r in sp['files']:
        sec=r['section']; prefix=mp['sections'][sec]['prefix']; rel=r['publication_path'].removeprefix(prefix+'/'); p=Path(r['local_preview_path']); raw=p.read_bytes()
        check('sparse',r['publication_path'],p==B/'sparse_checkout_preview'/r['publication_path'] and match(raw,r) and raw==text(sec+'/'+rel).encode())
    spec=data('provider/copy627_spec.json'); core=data('provider/core627.json'); sel=data('provider/selected292_pairs.json'); prior=data('provider/prior_selected291_pairs.json')
    acc=data('provider/original627_acceptance.json'); oldplan=data('provider/original627_target_plan.json'); plan=data('controls/target_plan.json'); closure=data('controls/accepted292_closure.json')
    art=data('provider/retained_artifact_metadata.json')['artifacts'][0]
    check('authority','current627 core',len(core['pairs'])==627 and text('provider/core627.json')==text('controls/core627.json') and pin(text('provider/core627.json'))['sha256']==spec['authority']['core_sha256']==plan['authority']['core_sha256'])
    ca={r['module']:(i+1,r) for i,r in enumerate(core['pairs'])}; sa={r['module']:r for r in sel}; pa={r['module']:r for r in prior}
    check('authority','unique accepted and selected',len(ca)==627 and len(sa)==292 and len(pa)==291)
    check('authority','only exact successful prefix',acc['accepted_count']==627 and acc['previous_accepted_count']==626 and acc['accepted_ordinals']==[627] and len(acc['successful_targets'])==1 and acc['successful_targets'][0]['position']==1 and acc['failed_target']['position']==2 and not acc['whole_batch_passed'])
    check('authority','original identity',acc['run']==52000184635 and acc['job']==160778344100 and acc['attempt']==1 and acc['original_candidate']==spec['original']['head']==art['workflow_run']['head_sha']=='2d43c20a4df3cec55ac5c0718f47bcb8999dabb9')
    check('authority','last accepted tuple',acc['new_pairs']==[core['pairs'][-1]] and core['pairs'][-1]['source_sha256']=='fe300fd4fa623a20b4cb59e1cb044d81856d90f19ac1b282ac8ad93f1c5f2fdb' and core['pairs'][-1]['object_sha256']=='35462217c9998da6e40eaf3b480cf8af366bf55a28694e359f4de87dd76fde10')
    check('authority','closed original',acc['console']['endpoint_closed'] and spec['original']['original_log_acquisition']=='PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER')
    check('artifact','complete retained identity',art['id']==spec['artifact']['id']==17931748875 and art['size_in_bytes']==spec['artifact']['size_in_bytes']==4794640486 and art['digest']=='sha256:'+spec['artifact']['sha256'] and art['workflow_run']==spec['artifact']['workflow_run'])
    for p,r in spec['input_pins'].items(): filecheck('provider_pin','provider/'+p,r)
    pm=data('controls/provider_inputs/original627.json')
    for r in pm['files']: filecheck('consumer_provider_pin','provider/'+r['path'],r)
    check('provider_pin','all fixed executable inputs',set(spec['input_pins'])|{'copy627_spec.json','copy_original627_selected292.py'}=={r['path'] for r in pm['files']})
    keys=('module','imports','source_sha256','object_sha256')
    check('selection','strict ordinal order',[r['ordinal'] for r in sel]==sorted({r['ordinal'] for r in sel}))
    for r in sel:
        m=r['module']; ordinal,a=ca[m]
        check('tuple',m,r['ordinal']==ordinal and all(r[k]==a[k] for k in keys))
        check('tuple_imports',m,all(not x.startswith('P196.') or x in sa for x in r['imports']))
        for k,suf in [('source','.lean'),('object','.olean')]:
            x=r[k]; rel=m.replace('.','/')+suf
            check('member',m+' '+k,x['relative']==rel and x['archive_suffix']=='p196_native627_trailing_pairs_remaining/lean/'+rel and x['original_absolute_path']=='/home/runner/work/_temp/'+x['archive_suffix'] and x['sha256']==r[k+'_sha256'] and 0<x['bytes']<=67108864 and x['mode']=='0444' and x['full_archive_member'] is None)
        if m in pa:
            old=pa[m]
            check('prior291',m,old['ordinal']==r['ordinal'] and all(old[k]==r[k] for k in keys) and all(all(old[k][x]==r[k][x] for x in ('relative','bytes','sha256','mode','full_archive_member')) for k in ('source','object')) and r['provenance']=='ORIGINAL627_SELECTED291_INPUT')
        else: check('added627',m,r['ordinal']==627 and r['provenance']=='ORIGINAL627_ACCEPTED_PREFIX_TARGET')
    check('selection','one accepted addition and no failed target',set(sa)-set(pa)=={core['pairs'][-1]['module']} and acc['failed_target']['module'] not in sa)
    rt=spec['auxiliary_runtime_archive']; total=sum(r[k]['bytes'] for r in sel for k in ('source','object'))
    check('selection','fixed counts and bytes',total==spec['selected_pair_bytes']==181483281 and total+rt['bytes']==spec['selected_total_bytes']==741899859 and len(sel)*2==spec['selected_source_object_members']==584 and spec['opened_member_body_limit']==585)
    check('runtime','exact historical ZIP',rt['bytes']==560416578 and rt['sha256']=='52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38' and rt['archive_suffix']=='p196_native627_original624_copy291/runtime/P196_Completion36_Runtime_51818078399.zip' and rt['mode']=='0444' and rt['full_archive_member'] is None)
    catalog=data('controls/provider_catalog.json')
    check('selection','consumer exact full catalog',catalog['providers']['original627']==sel and catalog['selected_pairs']==catalog['union_pairs']==292 and catalog['excluded_superset_modules']==[])
    g=spec['guards']
    check('guards','exact transport caps',g['max_archive_members']==10000 and g['max_accepted_source_or_object_member_bytes']==67108864 and g['max_archive_expanded_bytes']==4794640486 and g['download_attempts']==1 and g['transport_disk_free_minimum_bytes']==4794640486+741899859+67108864 and g['no_overwrite'] and g['partial_evidence_retained'] and not g['encrypted_members_allowed'])
    targets=plan['targets']; ta={t['module']:t for t in targets}
    check('cohort','26 targets 107 audits',len(targets)==len(ta)==26 and sum(len(t['expected_audits']) for t in targets)==107 and sum(t['source_bytes'] for t in targets)==341281)
    check('cohort','old targets3-27 whole records literal',targets[1:]==oldplan['targets'][2:])
    check('cohort','first only repaired target2',targets[0]['module']==oldplan['targets'][1]['module'] and targets[0]['source_sha256']=='567c25f926138a4eb689d61c98c3c5d0ff290ecc8dbb04ec9bd866e3f2ed651c' and oldplan['targets'][1]['source_sha256']=='5fe6e631ff3f793959a070955af8818da781a83bb29d3f4e4968f76df59a7325')
    for k in ('module','direct_imports','expected_audits','theorem_body_count','autoImplicit_false','max_heartbeats','source_file'):
        check('cohort','first target same '+k,targets[0][k]==oldplan['targets'][1][k])
    reach=set()
    def walk(m):
        if m in reach or not m.startswith('P196.'): return
        reach.add(m)
        imps=ta[m]['direct_imports'] if m in ta else ca[m][1]['imports']
        for x in imps: walk(x)
    for t in targets: walk(t['module'])
    check('closure','independent exact accepted reachability',reach-set(ta)==set(sa))
    check('closure','all exact closure tuples and targets',closure['pairs']==[dict(ordinal=r['ordinal'],**{k:r[k] for k in keys}) for r in sel] and closure['targets']==[t['module'] for t in targets] and closure['accepted_count']==627 and closure['count']==292)
    seen=set(sa); order=[]
    for i,t in enumerate(targets,1):
        s=text('controls/'+t['source_file']); imps=re.findall(r'^import\s+(\S+)\s*$',s,re.M)
        check('target_source',str(i)+' '+t['module'],match(s,dict(bytes=t['source_bytes'],sha256=t['source_sha256'],git_blob=t['source_git_blob'])))
        check('target_order',str(i)+' exact imports and earlier dependencies',imps==t['direct_imports'] and all(not x.startswith('P196.') or x in seen for x in imps) and t['module'] not in ca)
        check('target_audits',str(i)+' actual qualified audits',audits(s)==t['expected_audits'])
        check('target_options',str(i)+' fixed options','set_option autoImplicit false' in s and re.search(r'^set_option maxHeartbeats\s+'+str(t['max_heartbeats'])+r'\s*$',s,re.M) is not None and int(t['max_heartbeats'])<=4000000)
        seen.add(t['module']); order.append(dict(position=i,old627_position=i+1,module=t['module'],source_sha256=t['source_sha256'],audits=len(t['expected_audits']),new_predecessors=[m for m in imps if m in ta],accepted_dependencies=[m for m in imps if m in sa]))
    (O/'target_order.json').write_text(json.dumps(order,indent=2)+'\n')
    filecheck('adopted_peer','controls/adopted_peers/target_01_repair_cap_peer.json',dict(bytes=8125,sha256='808c535e8a7b43ce49919ca3807a87d0d13d976b0a98bc05792def9e8d9f3888',git_blob='ae5a2dc78a4918aab7d05a0194bfd13aded7f8e9'))
    filecheck('adopted_peer','provider/adopted_peers/native627_cap_full_review.json',dict(bytes=10164,sha256='d601aafd6fcac8e2e07cb4521e72bcc89edd0a3a5950226128bff92834d10869',git_blob='ebb781b2c5f17d5681cb5e5df8f228ec94d916ba'))
    check('adopted_peer','complete report copies literal',text('provider/adopted_peers/native627_cap_full_review.json')==text('controls/adopted_peers/native627_cap_full_review.json'))
    check('resources','entire dictionary literal',plan['resources']==oldplan['resources']==acc['resources'])
    res=plan['resources']
    check('resources','unchanged proof limits',res['rlimit_as_bytes']==8589934592 and res['rlimit_cpu_seconds']==res['subprocess_wall_timeout_seconds']==1200 and res['lean_threads']==res['cpu_affinity_slots']==1 and res['lean_flag']=='-j1' and res['max_heartbeats']==4000000 and not res['guards_changed'])
    code=text('provider/copy_original627_selected292.py'); old=text('provider/history/copy_original624_selected291.py'); d=data('provider/source_delta.json')
    inverse('provider',old,code,d['line_inverse']); fs=functions(code); os=functions(old)
    check('AST','all12 provider functions',len(fs)==len(os)==12)
    for n in d['unchanged_utility_names']: check('AST','unchanged provider utility '+n,fs[n]==os[n])
    ed=data('preparation/execution_delta.json')
    for name,priorname in [('run_new_targets.py','original_run_new_targets.py.txt'),('restore_runtime36.py','original_restore_runtime36.py.txt')]:
        inverse(name,text('provider/evidence/'+priorname),text('controls/'+name),ed['files'][name])
    wf=text('controls/workflow.template.yml.txt'); wold=text('provider/evidence/original_workflow.yml.txt'); wd=ed['files']['workflow.template.yml.txt']; line=wd['upload_only_insertion']
    exact='            !${{ runner.temp }}/p196_native628_original627_copy292/P196_Original627_52000184635.zip\n'
    check('workflow','one exact exclusion',line==exact and wf.count(line)==1 and len(re.findall(r'^\s*!',wf,re.M))==1)
    inverse('workflow metadata',wold,wf.replace(line,''),wd['metadata_line_inverse_before_single_insertion'])
    check('workflow','full endpoint pins',match(wold,wd['before']) and match(wf,wd['after']))
    for p,r in ed['unchanged_execution_files'].items(): filecheck('unchanged_execution','controls/'+p,r)
    check('unchanged_execution','full downloader copies',text('provider/historical_inventory_downloader.py')==text('controls/historical_inventory_downloader.py'))
    for p,n in [('run_new_targets.py',17),('restore_runtime36.py',7),('validate_static.py',5),('trusted_build.py',4)]: check('AST',p+' complete functions',len(functions(text('controls/'+p)))==n)
    man=data('controls/controls_manifest.json')
    for r in man['files']: filecheck('controls_manifest','controls/'+r['path'],r)
    for sec,p in [('controls',p) for p in man['python_asts']]+[('provider',p) for p in pm['python_asts']]:
        ast.parse(text(sec+'/'+p));check('AST','parsed only '+sec+'/'+p,True)
    check('workflow','actual preflight manifest pin','--manifest-sha '+pin(text('controls/controls_manifest.json'))['sha256'] in wf)
    for sec in ('controls','provider'): check('workflow','sparse '+sec,'            '+mp['sections'][sec]['prefix']+'\n' in wf)
    for token in ["github.run_attempt == 1",'ref: ${{ github.sha }}','persist-credentials: false','cancel-in-progress: false','if: always()','compression-level: 0','include-hidden-files: true','retention-days: 90','actions/checkout@11d5960a326750d5838078e36cf38b85af677262','actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02']:
        check('workflow',token,token in wf)
    check('workflow','literal all job/step timeouts',re.findall(r'timeout-minutes:\s*(\d+)',wf)==re.findall(r'timeout-minutes:\s*(\d+)',wold))
    uc=data('preparation/upload_action_contract.json'); readme=text('preparation/evidence/upload_action_README.md')
    filecheck('upload_contract','preparation/evidence/upload_action_README.md',uc['source'])
    check('upload_contract','exact action pin',uc['commit']=='ea165f8d65b6e75b540449e92b4886f43607fa02')
    check('upload_contract','negative path example','Upload using Multiple Paths and Exclusions' in readme and '!path/to/artifacts/**/*.tmp' in readme)
    check('upload_contract','absolute path contract','absolute file paths' in readme)
    fixed={
      'provider/copy_original627_selected292.py':(25277,'184ab6964a9a83a782395a71ee6b616c16f05292583175c3026951678c6e80e6'),
      'provider/copy627_spec.json':(8092,'498ac1d5c449fe4a9e306cdbc6c6a9300c32e8879f5cab62a2640077df80ba72'),
      'controls/run_new_targets.py':(35516,'5575ce87588f5f137d8ba4eb958baaae4ccfa776cf54e52dd78f7c088f9ab33c'),
      'controls/restore_runtime36.py':(11400,'0d695e780691f78e6e9e38bc068b8ec97a3cb28945b03ebb49f00de18cb24a86'),
      'controls/workflow.template.yml.txt':(4684,'44a130ebdaaaa51a3fd3e2a1644f691bf176e1d7c946ad2cd89c0879adfd5299'),
      'controls/target_plan.json':(53752,'60cbe44eba547222e801f69c2729d43b2eee560d023e9ee9ee5828f996ed9284')}
    for p,(n,h) in fixed.items(): filecheck('fixed_subject',p,dict(bytes=n,sha256=h))
    check('review_scope','no reviewed module imported or executed',True)

if __name__=='__main__':
    O.mkdir(parents=True,exist_ok=True); error=None
    try: main()
    except Exception as e:
        error=type(e).__name__+': '+str(e);check('review_adapter','validator completion',False)
    bad=[x for x in C if not x['pass_check']]
    result=dict(schema='p196-native628-independent-cap-static-review/v1',check_count=len(C),passed=len(C)-len(bad),failed=len(bad),all_pass=not bad,exception=error,groups=dict(collections.Counter(x['group'] for x in C)),checks=C,subject_execution=False)
    (O/'validation.json').write_text(json.dumps(result,indent=2)+'\n')
    (O/'input_readbacks.json').write_text(json.dumps(dict(files=list(R.values()),count=len(R),bytes=sum(x['bytes'] for x in R.values())),indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='checks'},indent=2))
    if bad: print(json.dumps(bad[:25],indent=2));raise SystemExit(1)
