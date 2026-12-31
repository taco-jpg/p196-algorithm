"""Exact old124 metadata plus the original completed621 four-gate acceptance."""
from pathlib import Path,PurePosixPath
import json,types
N='P196.Direct196Overflow.BSixTwoOneObstruction'
T='P196.Direct196Overflow.BTwelveFourTwoObstruction'
OLD='/workspace/library-files/p196-research-scratch-5c8c105226cc/root105-six-two-one-native-v1'
PARENT='/workspace/library-files/p196-research-scratch-5c8c105226cc/root107-six-two-one-normalized-ram-retry-v3'
ACTIONS=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
def normal(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
    a=C['provider_authority'];W=Path(W);saved={}
    def read(x):
        q=PurePosixPath(x['relative_path']);need(not q.is_absolute() and '..' not in q.parts,'owned parent metadata path')
        p=W/q;need(p.is_file() and not p.is_symlink(),'owned parent metadata real file')
        b=p.read_bytes();exact(b,x);saved[p]=b;return b
    old=a['immutable_old124_context'];O=Path(old['root'])
    need(str(O)==OLD and O.is_dir() and not O.is_symlink(),'immutable old124 root')
    prior={}
    for key,x in old['files'].items():
        p=O/x['relative_path'];need(p.is_file() and not p.is_symlink(),'original metadata real file '+key)
        prior[key]=p.read_bytes();exact(prior[key],x)
    oldC=json.loads(prior['config']);oldP=json.loads(prior['providers'])
    need(old['files']['config']['git_blob']=='a96836ca55bf1a7e81a31815ea924b15a376ce68','original frozen config anchor')
    need(old['files']['helper']['git_blob']=='545786bb1bb037d52127d5e7d7d64cd2ac855836','literal original124 authority helper')
    need(old['files']['providers']['git_blob']=='78ea1351b97ce7611f4d3d843a64c1040b101294','original124 provider anchor')
    need(len(oldP['providers'])==124 and set(P['providers'])==set(oldP['providers'])|{N},'only original124 plus accepted621')
    for n,x in oldP['providers'].items():need(P['providers'][n]==x,'whole original provider row literal '+n)
    for k in ('limits','runtime','allowed_axioms','historical_boundaries','runtime_paths'):need(C[k]==oldC[k],'original runtime/historical qualification '+k)
    need(C['inherited_retained_acceptances']==oldC['retained_acceptances'],'two older native qualifications remain literal')
    need({n:x for n,x in C['retained_acceptances'].items() if n!=N}==oldC['retained_acceptances'],'add exactly one current acceptance descriptor')
    need(C['accepted_proof_replays']==oldC['accepted_proof_replays']==0,'no accepted-provider replay')
    m=types.ModuleType('p196_1242_literal_old124_authority');m.__file__=str(O/old['files']['helper']['relative_path'])
    exec(compile(prior['helper'],m.__file__,'exec'),m.__dict__)
    m.verify_provider_authority(oldC,oldP,O,R,L,K,exact,need,sha,pin)
    for key,x in old['files'].items():need((O/x['relative_path']).read_bytes()==prior[key],'original metadata unchanged '+key)
    selected=json.loads(read(a['selected_plan']))
    need(selected['providers']==P['providers'] and selected['accepted_provider_count']==125 and selected['pending_provider_count']==0 and selected['node_count']==126,'selected125 accepted closure literal')
    need(P['topological_order']==oldP['topological_order']+[N]==selected['topological_order'][:-1] and selected['topological_order'][-1]==T,'exact topological125 order')
    need(selected['target']['module']==C['targets'][0]['module']==T and len(C['targets'])==1,'one new1242 target')
    for k in ('source','audit'):need(normal(selected['target'][k])==normal(C['targets'][0][k]),'unchanged target '+k)
    need(selected['target']['imports']==C['targets'][0]['imports']==['Lean',N],'only actual621 project import')
    d=C['retained_acceptances'][N];roles=d['roles'];data={}
    for x in d['files']:read(x)
    for key,x in roles.items():data[key]=read(x)
    need(d['original_context']==PARENT and d['original_status']==d['qualification']=='ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE','original621 qualification')
    need(d['accepted_dependency_replays']==0 and d['new_mathematical_credit_for_reused_provider']==0,'no new supplier credit/replay')
    expected_pins={'outcome':'59439ea5a706648d56ce957bfc3158e6fd7e8e51','registry':'637f9ed2e82b57136a92c069d7628352a7bea3ca','completion':'ce46ef86bb816f77ebe2f5d93b0a274403f73d5e','config':'25546af3a97a5fa40f5e0096faf394a13d055c49','manifest':'605b5fa8f6d9b746de3851abd9e18512ea07ac46','source':'8f6a0ea611aa8f4640d0ba7a6fb641520bc100db','audit':'5c31c07e1630108a2e4803d7d5d40156b11f2a0d','delta_map':'43dc5104d4c4cff41bcf39941944346f41dd04f7','delta_report':'a78bff0726a9c9aa90d51f063a7d55a4ac63cd10','evidence_map':'90244f2327ff187b8a9b657c18820572d800dc44','publication_receipt':'60779063c65add81b63c949ff550c17b47d4be90'}
    for k,v in expected_pins.items():need(roles[k]['git_blob']==v,'actual621 immutable '+k)
    o=json.loads(data['outcome']);reg=json.loads(data['registry']);comp=json.loads(data['completion']);pc=json.loads(data['config']);pm=json.loads(data['manifest']);pp=json.loads(data['providers'])
    row=P['providers'][N];ar=row['original_acceptance_record']
    need(list(reg)==[N] and reg[N]==ar and o['module']==N and o['status']==comp['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['all_actions']==4,'complete original621 acceptance')
    need(comp['targets']==[N] and tuple(comp[k] for k in ('full_theorem_assertions','definition_signatures','definition_body_assertions','axiom_endpoint_count','successful_proof_actions'))==(4,0,0,4,4),'original full4/no-predicate completion')
    need(comp['accepted_dependency_compilations']==comp['accepted_dependency_replays']==0 and o['accepted_dependency_compilation'] is False and o['accepted_dependency_replay'] is False,'original621 accepted dependencies not replayed')
    need(o['earlier_target_acceptances']=={} and o['definition_endpoints']==[] and o['definition_signatures']==0 and o['full_theorem_assertions']==o['axiom_endpoint_count']==4,'original single full4 endpoint scope')
    for k in ('source','object'):need(o[k]==ar[k]==row[k],'actual record and selected provider '+k)
    need(o['audit']==ar['audit'] and normal(roles['source'])==normal(o['source']) and normal(roles['audit'])==normal(o['audit']),'full accepted source and audit body identity')
    need(row['authority']['kind']=='original_scoped_four_gate_acceptance' and row['authority']['outcome_blob']==roles['outcome']['git_blob'] and row['authority']['completion_blob']==roles['completion']['git_blob'],'source-plan acceptance authority joined')
    need(normal(row['authority']['registry'])==normal(roles['registry']) and row['authority']['evidence_map']==roles['evidence_map']['git_blob'] and row['authority']['publication_receipt']==roles['publication_receipt']['git_blob'],'source-plan physical custody joined')
    need(row['imports']==o['imports']==['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn'],'accepted621 imports literal')
    need(pp==oldP and pc['runtime']==C['runtime'] and pc['limits']==C['limits'] and pc['allowed_axioms']==C['allowed_axioms'],'accepted621 exact old124/runtime/limits')
    need(pc['historical_boundaries']==o['historical_qualifications']==C['historical_boundaries'] and pc['retained_acceptances']==o['retained_provider_acceptances']==C['inherited_retained_acceptances'],'all inherited qualifications literal')
    need(pc['targets'][0]['module']==N and len(pc['targets'])==1,'original621 singleton')
    for k in ('source','audit'):need(normal(pc['targets'][0][k])==normal(o[k]),'accepted contract target '+k)
    for ok,rk in [('contract','config'),('control_manifest','manifest'),('runner','runner'),('runtime_readiness','runtime_readiness'),('input_closure','providers'),('restoration','restoration')]:need(normal(o[ok])==normal(roles[rk]),'actual621 outcome binds complete '+rk)
    need(normal(comp['accepted_registry'])==normal(roles['registry']) and normal(comp['control_manifest'])==normal(roles['manifest']),'completion binds registry and manifest')
    frozen={x['relative_path']:x for x in pm['files']}
    need(len(frozen)==len(pm['files'])==98,'whole original98-file manifest retained')
    for key,rel in d['frozen_role_paths'].items():need(normal(frozen[rel])==normal(roles[key]),'accepted manifest role '+key)
    endpoints=pc['targets'][0]['endpoints']
    need(endpoints==o['endpoints']==o['source_endpoints']==o['theorem_endpoints'] and len(endpoints)==4 and set(o['axioms'])==set(endpoints),'complete originalfour endpoint inventory')
    need(ar['axioms']==o['axioms'] and all(set(x)<=set(C['allowed_axioms']) for x in o['axioms'].values()),'original621 permitted axioms')
    u=types.ModuleType('p196_1242_axiom_parser_only');u.__file__=str(W/'controls/reference_gate_utility.py')
    utility=(W/'controls/reference_gate_utility.py').read_bytes();exact(utility,C['utility']);exec(compile(utility,u.__file__,'exec'),u.__dict__)
    actions=o['actions'];need([x['name'] for x in actions]==list(ACTIONS),'all originalfour actions ordered')
    ram=Path(pc['ram_stage']);src=ram/'sources'/Path(*N.split('.')).with_suffix('.lean');obj=ram/'lib'/Path(*N.split('.')).with_suffix('.olean');attempt=Path(ar['outcome']).parent
    commands=[[str(L),'-j1','-DwarningAsError=true','-o',str(obj),str(src)],[str(K),N],[str(L),'-j1','-DwarningAsError=true',str(attempt/'ImportedAudit.lean')],[str(L),'-j1','-DwarningAsError=true',str(attempt/'selected_audit.lean')]]
    for i,action in enumerate(actions):
        ad=d['actions'][i];ab=read(ad['record']);lb=read(ad['log'])
        need(json.loads(ab)==action and action['name']==ACTIONS[i] and action['command']==commands[i],'whole original621 action and command '+ACTIONS[i])
        need(action['status']=='passed' and action['exit_code']==0 and action['wall_timeout'] is False,'original action passed')
        need(action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1' and action['cpu_affinity']==[7],'original fixed resource limits')
        need(action['LEAN_PATH']==str(ram/'lib') and action['cwd']==str(ram/'sources') and action['log']==str(attempt/(ACTIONS[i]+'.log')),'same original source/object context')
        need(action['log_sha256']==ad['log']['sha256'],'whole log checksum')
        if i in (0,2,3):need(u.audit_axioms(lb.decode(),endpoints)==o['axioms'],'original axiom print inventory '+ACTIONS[i])
    need(data['imported_audit'].decode()=='import '+N+'\n'+''.join('#print axioms '+e+'\n' for e in endpoints),'literal complete imported audit')
    delta=json.loads(data['delta_report']);dm=json.loads(data['delta_map']);repair=json.loads(data['repair_record'])
    need(delta['passed']==33 and delta['failed']==0 and delta['assessment_count']==4 and delta['unresolved_findings']==[] and dm['passed']==33 and dm['failed']==dm['unresolved_findings']==0,'exact focused normalization review retained')
    need(normal(delta['source'])==normal(o['source']) and normal(delta['audit'])==normal(o['audit']) and delta['original_whole_peer']=='96693022a141480f0c3f796cb0ec3381e37071a5','historical whole review plus current delta')
    back=data['source'].decode()
    for e in reversed(delta['exact_edits']):need(back.count(e['after'])==1,'unique inverse normalization edit');back=back.replace(e['after'],e['before'],1)
    need(back.encode()==data['historical_source'] and len(data['source'])-len(data['historical_source'])==99,'whole +99-byte original source inverse')
    need(repair['source_delta_bytes']==99 and repair['public_headers_unchanged'] is True and repair['no_mathematical_hypothesis_change'] is True,'explicit proof-only source compatibility')
    failed=json.loads(data['failed_v2_outcome']);need(failed['status']=='FAILED_PRESERVED' and len(failed['actions'])==1 and failed['actions'][0]['status']!='passed','earlier concrete failure preserved separately')
    unknown=json.loads(data['old_unknown_outcome']);need(unknown['status']=='RUNNING' and unknown['actions']==[],'old host-loss outcome remains unknown')
    for p,b in saved.items():need(p.read_bytes()==b,'owned metadata unchanged '+str(p.relative_to(W)))
    need(a['new_scoped_native_provider_count']==1 and C['accepted_proof_replays']==0,'one actual accepted621 provider only')
    return dict(status='EXACT125_AUTHORITY_PASS',literal_old_provider_rows=124,original621_actions=4,historical_qualifications_literal=True,native_actions=0,accepted_dependency_replays=0)
