#!/usr/bin/env python3
"""Static two-endpoint gate review; all archive/preflight entry points disabled."""
from pathlib import Path
import ast, copy, hashlib, json, re, types

P=Path(__file__).resolve().parent
B,R=P.parent,P.parents[3]
OLD=B/'fourth-sixteen-control-gate'
checks=[]
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(p): return json.loads(p.read_text())
def pin(p): return {'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())}
def check(name,value,detail=None):
    assert value,name
    checks.append({'name':name,'status':'PASS',**({'detail':detail} if detail is not None else {})})
def functions(s): return {n.name:'\n'.join(s.splitlines()[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def forbid(*args,**kwargs): raise AssertionError('Archive/preflight/materialization execution forbidden')
plan,delta,intake,held,freeze,selected=[read(P/n) for n in ('plan.json','transport-delta.json','dependency-intake.json','HELD.json','source-freeze.json','selected-inputs.json')]
target='P196.Prefix10176.SeventeenBranchControl'
foundation='P196.Foundations.LychrelDigitSums'
short=['complete_seventeen_branch_control','complete_two_ancestor_seventeen_control']
endpoints=[target+'.'+n for n in short]
check('original_accepted_baseline_pins',all(sha((OLD/n).read_bytes())==h for n,h in delta['baseline_sha256'].items()))
oldpre=(OLD/'preflight_inputs.py').read_text(); pre=(P/'preflight_inputs.py').read_text()
oldcontrol=(OLD/'verify_fourthsixteen_control.py').read_text(); control=(P/'verify_seventeen_control.py').read_text()
check('preflight_exact_target_and_count_delta',pre==oldpre.replace("TARGET = 'P196.Prefix10176.FourthSixteenControl'","TARGET = '"+target+"'")
    .replace(' == 3',' == 2').replace('final three-endpoint source/audit freeze pending','final two-endpoint source/audit freeze pending').replace("'endpoint_count': 3","'endpoint_count': 2"))
check('controller_exact_three_field_delta',control==oldcontrol.replace("'new_endpoint_count':3","'new_endpoint_count':2")
    .replace('ONE_MODULE_THREE_ENDPOINTS_STRICT_PASS','ONE_MODULE_TWO_ENDPOINTS_STRICT_PASS').replace('r89-fourthsixteen-control-evidence','r89-seventeen-control-evidence'))
pf,opf,cf,ocf=functions(pre),functions(oldpre),functions(control),functions(oldcontrol)
check('all_intake_helpers_verbatim',all(pf[n]==opf[n] for n in opf if n!='preflight'),[n for n in opf if n!='preflight'])
check('all_runtime_stage_parser_collection_helpers_verbatim',all(cf[n]==ocf[n] for n in ocf if n not in ('run','main')),
    [n for n in ocf if n not in ('run','main')])
start,end='    blobs = load_selected(intake, archive_path)','    packet_bindings = {}'
check('complete_foundation_receipt_dependency_block_verbatim',pre[pre.index(start):pre.index(end)]==oldpre[oldpre.index(start):oldpre.index(end)])
for path in (P/'preflight_inputs.py',P/'verify_seventeen_control.py',P/'build_packet.py',Path(__file__)):
    ast.parse(path.read_text(),filename=str(path))
check('python_syntax_only',True)
original_intake=read(OLD/'dependency-intake.json'); expected=copy.deepcopy(original_intake)
expected['new_target_module']=target; expected['new_target_endpoint_count']=2; expected['new_gate_contract']['explicit_expected_types']=2
check('intake_only_three_target_metadata_changes',intake==expected)
check('one_foundation_four_original_members',intake['accepted_project_import_closure']==[foundation]
    and intake['accepted_project_module_count']==intake['object_install_count']==1 and intake['selected_member_count']==4)
f,=intake['modules']; entries=[f[k] for k in ('source','object','trace')]+[f['acceptance']['receipt']]
check('selected_original_four_entries_exact',selected['members']==entries and selected['archives']==original_intake['archives']
    and selected['selected_member_count']==len({e['member'] for e in entries})==4)
check('original_foundation_source_object_trace_key_preserved',intake['modules']==original_intake['modules'])
check('frozen_plan_exact_single_module_two_endpoints',plan['status']=='SOURCE_READY_UNCOMPILED' and plan['target']==target
    and plan['endpoints']==endpoints and plan['expected_example_count']==2 and plan['direct_imports']==[foundation]
    and plan['original_dependency_proofs']==0)
check('dependency_descriptor_hash_bound',plan['dependency_intake']=={'path':'dependency-intake.json','sha256':sha((P/'dependency-intake.json').read_bytes())})
check('one_new_compile_replay_audit_and_zero_old_stages',intake['new_gate_contract']=={'new_compiles':1,'new_replays':1,'new_imported_audits':1,
    'explicit_expected_types':2,'old_dependency_compiles':0,'old_dependency_replays':0})

module=types.ModuleType('seventeen_control_definitions_only'); module.__file__=str(P/'preflight_inputs.py')
exec(compile(pre,module.__file__,'exec'),module.__dict__)
for name in ('preflight','load_selected','materialize_selected'): setattr(module,name,forbid)
check('relocated_path_and_target_bindings',module.REPO==R and module.TARGETS==[target] and module.ENDPOINTS=={target:short})
helper=read(Path('/tmp/r89-fourth-gate-review-inputs.json'))['small_inputs']['research/checkpoints/serotine69-twozero-20261224/lean_source.py']['content']
check('original_pinned_lexical_helper',sha(helper.encode())==module.RULES_SHA256=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
rules=types.ModuleType('original_rules_only'); exec(compile(helper,'<pinned-lexical-helper>','exec'),rules.__dict__)
source,audit=[module.bound(R,plan[k]) for k in ('source','audit')]
for kind,path in (('source',source),('audit',audit)):
    raw=path.read_bytes()
    check(kind+'_all_frozen_pins',pin(path)=={k:plan[kind][k] for k in ('bytes','sha256')}
        and hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==plan[kind]['git_blob'] and freeze[kind]==plan[kind])
check('exact_author_frozen_bytes',plan['source']['bytes']==27567 and plan['source']['sha256']=='c0b45dee402f574ecb7f6c62d2dd3a8ce1305a92a15773a4a8feddd3f4add90a'
    and plan['audit']['bytes']==11501 and plan['audit']['sha256']=='d49d8e8ee65384df81a344e1d21ba0d93362aff41e617cbae185edad50dd982b')
author_path=module.bound(R,freeze['author_binding']); author=read(author_path)
check('actual_author_source_binding',author['module']==target and author['endpoints']==endpoints
    and author['files'][source.name]==pin(source) and author['files'][audit.name]==pin(audit))
sc,ac=module.validate_lean(rules,source,[foundation]),module.validate_lean(rules,audit,[target])
check('source_and_full_two_audits_lexical_admission',True)
check('exact_public_namespace_and_two_theorems',re.findall(r'^namespace\s+(\S+)',sc,re.M)==[target]
    and re.findall(r'^theorem\s+(\w+)',sc,re.M)==short)
headers=re.findall(r'^theorem\s+(\w+)\s*:\s*([\s\S]*?)\s*:=\s*by\b',sc,re.M)
audits=re.findall(r'^example\s*:\s*([\s\S]*?)\s*:=\s*(?:by\s+exact\s+)?@?([\w.]+)',ac,re.M)
check('two_complete_closed_headers_match_audits',len(headers)==len(audits)==2 and [n for n,t in headers]==short
    and [n for t,n in audits]==endpoints and all(t==u for (n,t),(u,k) in zip(headers,audits)))
check('audit_open_namespace_matches_source_context',re.findall(r'^open\s+(.+)$',ac,re.M)
    ==re.findall(r'^open\s+(.+)$',sc,re.M)+[target])
application=r':=\s*(?:@\s*|by\s+exact\s+@?)('+re.escape(target)+r'\.[A-Za-z_][A-Za-z_0-9]*)\b'
check('exact_original_application_and_axiom_query_rules',re.findall(application,ac)==endpoints
    and re.findall(r'^\s*#print axioms\s+(\S+)',sc,re.M)==short
    and re.findall(r'^\s*#print axioms\s+(\S+)',ac,re.M)==endpoints
    and len(re.findall(r'^\s*example\b',ac,re.M))==2)
contracts=[]
for (name,text),(seed,hit,rows) in zip(headers,[(31898566589890,8,9),(6899394700000,10,11)]):
    check(name+'_literal_canonical_first_hit_contract',len(re.findall(r'\bstep\s+\d+\s*=\s*\d+',text))==hit
        and f'Canonical (orbit {seed} t.val)' in text and f'∀ t : Fin {rows}' in text
        and f'Palindrome (orbit {seed} {hit})' in text and f'∀ t : Nat, t < {hit} → ¬ Palindrome (orbit {seed} t)' in text)
    contracts.append({'endpoint':target+'.'+name,'closed_proposition_bytes':len(text.encode()),'closed_proposition_sha256':sha(text.encode()),
        'first_hit':hit,'literal_step_equalities':hit,'canonical_rows':rows,'full_audit_verbatim':True})

workflow=(P/'workflow.yml.txt').read_text(); expected_workflow=(OLD/'workflow.yml.txt').read_text()
for sub in delta['workflow_substitutions']:
    assert expected_workflow.count(sub['before'])==sub['occurrences']; expected_workflow=expected_workflow.replace(sub['before'],sub['after'])
check('workflow_only_declared_name_path_changes',workflow==expected_workflow)
sparse=re.findall(r'^\s+(/\S+)\s*$',workflow,re.M)
check('minimal_foundation_only_sparse_checkout',sparse==['/'+str(source.parent.relative_to(R))+'/', '/'+str(P.relative_to(R))+'/',
    '/'+intake['archives']['foundation_existing_tar']['repository_path'],
    '/research/checkpoints/serotine69-twozero-20261224/producing-checker-identity.json',
    '/research/checkpoints/serotine69-twozero-20261224/lean_source.py','/'+held['prospective_live_workflow'],'/.gitignore'])
check('unchanged_cache69_toolchain_job_limit',workflow.count(module.CACHE_KEY)==2 and 'fail-on-cache-miss: true' in workflow
    and 'timeout-minutes: 15' in workflow and 'ELAN_TOOLCHAIN: leanprover/lean4:v4.19.0' in workflow
    and 'research/serotine69-predecessor-cycle-verify-20261224' in workflow)
check('strict_flags_resources_and_empty_axioms_preserved',"'-j1','-s65536','-DwarningAsError=true','-DautoImplicit=false','-DElab.async=false'" in control
    and 'RLIMIT_AS,(8*1024**3,)*2' in control and 'RLIMIT_STACK,(64*1024**2,)*2' in control and 'RLIMIT_CPU,(1200,)*2' in control
    and 'os.sched_setaffinity(0,{cpu})' in control and 'does not depend on any axioms' in cf['axiom_output'])
check('external_source_audit_intake_frozen', 'for p in [archive_path, identity_path, rules_path, source, audit, intake_path]' in pre)
check('held_without_live_workflow',held['status']=='HELD' and held['live_workflow_installed'] is False and not (R/held['prospective_live_workflow']).exists())
check('scope_excludes_later_first11_first12_probes',freeze['first_hit_times']==[8,10] and freeze['later_first11_first12_probes_included'] is False)
check('all_code_pins_match_delta',sha(pre.encode())==delta['preflight_sha256'] and sha(control.encode())==delta['controller_sha256'] and sha(workflow.encode())==delta['workflow_sha256'])
report={'status':'PASS_STATIC_TWO_ENDPOINT_FOUNDATION_GATE','checks_passed':len(checks),'checks':checks,'findings':[],
    'plan':pin(P/'plan.json'),'source_freeze':pin(P/'source-freeze.json'),'source':plan['source'],'audit':plan['audit'],
    'module':target,'endpoints':endpoints,'contracts':contracts,'accepted_import_count':1,'original_selected_member_count':4,
    'preflight':pin(P/'preflight_inputs.py'),'controller':pin(P/'verify_seventeen_control.py'),'workflow_archive':pin(P/'workflow.yml.txt'),
    'archive_present_locally':(R/intake['archives']['foundation_existing_tar']['repository_path']).exists(),
    'native_invocations':0,'archive_reads':0,'old_loader_calls':0,'full_preflight_calls':0,'materializations':0,
    'source_edits':0,'live_workflow_changes':0,'ref_mutations':0,'external_writes':0,'registry_changes':0,
    'native_acceptance_claim':False,'limitations':['Static gate/source-contract binding only; actual target native acceptance pending.',
        'Original Foundation loader and receipt validation were reused unchanged without execution.',
        'Initial baseline inspection predates source freeze; source-freeze.json supplies current author-confirmed pins.',
        'Root owns independent review, immutable publication, and activation after current Q8 and PreA gates.']}
(P/'static-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks_passed':len(checks),'findings':[],
    'plan_sha256':sha((P/'plan.json').read_bytes()),'review_sha256':sha((P/'static-review.json').read_bytes()),'native_invocations':0,'old_loader_calls':0}))
