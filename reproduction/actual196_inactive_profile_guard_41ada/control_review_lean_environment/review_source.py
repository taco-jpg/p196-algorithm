#!/usr/bin/env python3
"""Read-only source/artifact review; never imports the prepared control script."""
from pathlib import Path
import ast,hashlib,json
ROOT=Path('/workspace/scratch/41adaf5a294f')
P=ROOT/'inactive_profile_constructor/controls_preparation'
OUT=ROOT/'post_v13_environment_delta/profile_collector_control_review'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def need(ok,msg):
    if not ok:raise ValueError(msg)
PLAN='e4173512f2ffe3925274ef0a3cd36fa2f13da00ae4e15db81cb80b1b7cc69599'
SCRIPT='4381fb66541ff8ef0dbc083c811195b29855e521395461edef1f51b7da7f87a6'
NARROW='b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'
COLLECTOR='4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948'
REPORT='b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'
need(sha(P/'plan.json')==PLAN and sha(P/'run_new_guard_controls.py')==SCRIPT,'Exact plan/script')
plan=json.loads((P/'plan.json').read_bytes())
need(plan['status']=='PREPARED_SOURCE_ONLY_NOT_EXECUTED' and plan['states']==[20,21,23,36],'Scope')
need(plan['narrow_sha256']==NARROW and plan['collector_sha256']==COLLECTOR,'Adapter pins')
need(plan['limits']=={'CPU_seconds':300,'address_space_bytes':8589934592,'free_space_reserve_bytes':536870912},'Limits')
rows=[]
for p in sorted(P.rglob('*')):
    if not p.is_file():continue
    b=p.read_bytes()
    rows.append({'path':p.relative_to(P).as_posix(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
                 'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()})
need(len(rows)==14,'Exact frozen source packet')
for row in plan['files']:
    p=P/row['path'];need(not p.is_symlink() and p.stat().st_size==row['bytes'] and sha(p)==row['sha256'],'Frozen input')
    original=ROOT/row['copied_from'];need(original.read_bytes()==p.read_bytes(),'Source copy changed')
need(sha(P/'inputs/profile_verification.json')==REPORT,'Actual accepted 1/9 report')
report=json.loads((P/'inputs/profile_verification.json').read_bytes())
need(report['status']=='PASS' and report['module_count']==report['fresh_kernel_replays']==1
     and report['fresh_endpoint_audits']==9 and report['incomplete_modules']==0,'Actual acceptance')
tree=ast.parse((P/'run_new_guard_controls.py').read_bytes())
functions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
need(set(functions)=={'require','digest','write_json','exact_file','check_acceptance','load_module',
    'pool_fingerprint','fixture','coordinates','semantic_clauses','main','supported_truth','satisfies',
    'records','alias_checks','positive_case','first_key','replace_key','rejection_cases'},'Reviewed function scope')
negative=sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='case'
             for n in ast.walk(functions['rejection_cases']))
need(negative==plan['new_preflight_refusal_cases']==28,'Complete authored refusal list')
for node in ast.walk(tree):
    if isinstance(node,(ast.Import,ast.ImportFrom)):
        names=[a.name for a in node.names] if isinstance(node,ast.Import) else [node.module]
        need(not any(n in {'subprocess','pysat','z3','socket','requests'} for n in names),'External/proof/solver import')
    if isinstance(node,ast.Call) and isinstance(node.func,ast.Attribute):
        need(node.func.attr not in {'solve','step','finish','check_gate','check_run_gate','copy_gate_receipts'},'Old computation call')
for name in ['inputs/python/inactive_profile_adapter.py','inputs/python/inactive_collector_adapter.py']:
    ast.parse((P/name).read_bytes())
src=(P/'run_new_guard_controls.py').read_text()
for text in ["folded.step=forbidden;folded.finish=forbidden","not args.output.exists()",
             "resource.setrlimit(resource.RLIMIT_CPU,(300,300))","sys.dont_write_bytecode=True",
             "check_acceptance(args.profile_acceptance,args.profile_acceptance_sha256)",
             "collections.Counter(expected_narrow)","collections.Counter(expected_collectors)",
             "FAILED_OR_INCOMPLETE_NEW_CONTROLS"]:
    need(text in src,'Required execution boundary: '+text)
review={'schema':'p196-inactive-profile-collector-control-source-review-v1',
 'status':'PASS_INACTIVE_PROFILE_COLLECTOR_CONTROL_SOURCE','reviewer':'lean_environment',
 'reviewed_commit':'01e0fdc697ad342660272ca0cc1496ca3a0a3c2f',
 'reviewed_tree':'6fa0773852b3a39ed52194691b6a7ed92ec5da56',
 'reviewed_prefix':'reproduction/actual196_inactive_profile_guard_41ada/controls_preparation',
 'plan_sha256':PLAN,'script_sha256':SCRIPT,'narrow_sha256':NARROW,'collector_sha256':COLLECTOR,
 'actual_profile_report_sha256':REPORT,'source_files':rows,'new_preflight_refusal_cases':negative,
 'source_findings':[
  'The control script requires the actual source/object-bound 1/9 report, an exact source-review receipt and a fresh output directory.',
  'Synthetic IDs consume the retained quotient literal table. Only the two new guard emitters run; old step/finish calls are replaced with explicit refusals.',
  'An independent semantic clause multiset checks both DFA coordinates with diagonals deduplicated, and the raw/final unary coordinates.',
  'The independently stated formulas are (N-20)*(54*N-23) for Rc/raw and (N-20)*(636*N-299) for allocated collectors; no variables or parent clauses are created.',
  'Simultaneous supported and all-false witnesses are checked at the declared cutoff boundaries, with arbitrary witness values allowed when K=N.',
  'Every singleton group remains an Rc alias and every singleton route remains a SuZ alias; alias keys are not allocated.',
  'All 28 malformed-input cases require the intended refusal before clause or ID mutation. Each positive size also checks two repeated-application refusals.',
  'Initial clauses, ID map, top bound, allocation counter and all frozen input hashes are protected. Failure evidence and CPU/memory/reserve limits are explicit.',
  'The controls make no candidate, whole-CNF completeness, automatic collector-zero propagation or all-time196 proof claim.'
 ],
 'review_script_sha256':sha(Path(__file__)),
 'execution':{'source_and_metadata_reads':True,'AST_only':True,'adapter_imports':0,
              'controls_executed':0,'clause_emissions':0,'compiler_calls':0,'checker_calls':0,
              'native_queries':0,'solver_calls':0,'old_controls_repeated':0},
 'runtime_control_result':'NOT_EXECUTED','P196':'UNRESOLVED'}
OUT.mkdir(parents=True,exist_ok=True)
with (OUT/'independent_review.json').open('x') as f:json.dump(review,f,indent=2);f.write('\n')
print(json.dumps({'status':review['status'],'review_sha256':sha(OUT/'independent_review.json'),
                  'files':len(rows),'controls_executed':0}))
