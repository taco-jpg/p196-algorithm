from pathlib import Path
import hashlib, importlib.util, json, re

ROOT=Path('/workspace/scratch/a43c7950c7f3')
WORK=ROOT/'lean-work'
STAGE=WORK/'positive-checkpoint-stage'
DEST=STAGE/'research/checkpoints/serotine12-positive-target'
PARENT='7979f17b4c5481eaf38dc1e719e97a9f0ef6b605'
TREE='c2ef7bb94474be45aac03145fa0cb7ce532e1dd3'
NAMES=['PositiveTarget','PositiveTargetPorts','PositiveTargetExtreme','PositiveTargetTwoGain','PositiveTargetRetained']
MODULES=['P196.NeutralNineBoundaryClock.PredecessorTrace.'+x for x in NAMES]
hp=ROOT/'certificate-ci-stage/tools/lean_source.py'
spec=importlib.util.spec_from_file_location('checkpoint_lean_source',hp)
helper=importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)
reference=json.loads((ROOT/'certificate-ci-stage/research/checkpoints/serotine12-left20-literal-ci/inputs.json').read_text())
accepted=dict(reference['all_existing_accepted_sources_unchanged'])
positive_intake=json.loads((WORK/'evidence/positive_predecessor_intake/intake.json').read_text())
positive_report_path=WORK/'evidence/positive_predecessor_intake/verification.json'
positive_report=json.loads(positive_report_path.read_text())
assert hashlib.sha256(positive_report_path.read_bytes()).hexdigest()==positive_intake['original_verification_report_sha256']
assert positive_report['status']=='passed' and not positive_report['errors']
accepted[positive_intake['module']]=positive_intake['source_sha256']
sha=lambda b: hashlib.sha256(b).hexdigest()
def write_json(p,v):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
closure={}
def visit(module):
    if module in closure or not module.startswith('P196.'):
        return
    p=WORK/'lean'/(module.replace('.','/')+'.lean')
    raw=p.read_bytes()
    imports=helper.imports(raw.decode())
    record={'path':'lean/'+module.replace('.','/')+'.lean','sha256':sha(raw),'bytes':len(raw),'imports':imports}
    if module in MODULES:
        record['status']='SOURCE_ONLY_UNCOMPILED'
    else:
        pin=accepted.get(module)
        expected=pin if isinstance(pin,str) else pin.get('sha256') if isinstance(pin,dict) else None
        if sha(raw)!=expected:
            raise RuntimeError('Absent or changed accepted source binding: '+module)
        record['status']='UNCHANGED_ACCEPTED_DEPENDENCY_SOURCE'
        record['binding_source']='8caab814 genuine PositivePredecessor acceptance report' if module==positive_intake['module'] else '7979f17b inputs.json all_existing_accepted_sources_unchanged'
    closure[module]=record
    for child in imports:
        visit(child)
for module in MODULES:
    visit(module)
endpoints=[]
for name,module in zip(NAMES,MODULES):
    raw=(WORK/'lean'/(module.replace('.','/')+'.lean')).read_bytes()
    if list(helper.banned_matches(helper.strip(raw.decode()))):
        raise RuntimeError('Disallowed token in '+module)
    out=DEST/'sources/PredecessorTrace'/(name+'.lean.txt')
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_bytes(raw)
    endpoints += [{'module':module,'theorem':'NeutralNineBoundaryClock.PredecessorTrace.PositiveTarget.'+x,'source_sha256':sha(raw),'status':'SOURCE_ONLY_UNCOMPILED'} for x in re.findall(r'^#print axioms (\w+)',raw.decode(),re.M)]
for folder in ['PositiveTarget','PositiveTargetIndependentReview','PositiveTargetTwoGain']:
    for p in (WORK/'evidence'/folder).rglob('*'):
        if not p.is_file():
            continue
        rel=p.relative_to(WORK/'evidence')
        if rel.suffix=='.lean':
            rel=rel.with_name(rel.name+'.txt')
        out=DEST/'evidence'/rel
        out.parent.mkdir(parents=True,exist_ok=True)
        out.write_bytes(p.read_bytes())
write_json(DEST/'evidence/positive_predecessor_intake/intake.json',positive_intake)
write_json(DEST/'source-closure.json',{'status':'STATIC_SOURCE_BINDING_ONLY_NOT_NATIVE_ACCEPTANCE','pending_module_count':len(MODULES),'accepted_dependency_count':len(closure)-len(MODULES),'modules':closure})
write_json(DEST/'endpoints.json',{'status':'PENDING_CANONICAL_BUILD_REPLAY_AUDIT','endpoints':endpoints})
write_json(DEST/'MANIFEST.json',{'schema':'p196-r12-positive-target-checkpoint-v1','P196':'UNRESOLVED','status':'FIVE_NEW_LEAN_MODULES_SOURCE_ONLY_UNCOMPILED','parent_commit':PARENT,'active_build_changes':False,'pending_modules':MODULES,'endpoint_count':len(endpoints),'accepted_dependency_count':len(closure)-len(MODULES),'source_parser_sha256':sha(hp.read_bytes()),'native_commands_run_for_new_sources':[],'trajectory_evaluations':0,'current_separate_numerical_gate':{'source':PARENT,'run':51655106518,'job':159671326860,'status_at_checkpoint_preparation':'CANONICAL_GATE_PASSED_21_BUILD_21_REPLAY_24_AUDIT_LATER_MAINTENANCE_FAILED'},'notes':'All sources archived outside the active verified build. Exact compilation, official SAME-object replay, and imported axiom audit are pending. The explicit target run bound18 removes any dependency on pending numerical certificates.'})
note='''# Physical target linkage across positive odd absorption

P196 remains unresolved. All five new modules are complete Lean proof drafts,
archived outside the verified build. No new source has been compiled, replayed,
or axiom-audited. Full arguments and independent source reviews are under evidence.

The generic adapter retains the same actual rows, predecessor states, target
inlet, original crop, and full high guard. It derives the actual two-cell target
outputs from the accepted whole-word alignment and four-port Route equivalence.
At exact gain two, the accepted source pin identifies the absorbed block as
[4+10c,4+10c], with actual entrance low1-c and reverse exitc. Fixed-port parity,
the target strict band, and the accepted four-step pin exclude target predecessor
0 when c=0, or18 when c=1. The physical wrapper explicitly retains original hC.

The last retained source coefficient b is further forced to12 or13 when c=0,
or5 or6 when c=1. Put k=(a+i)/10, which is0 or1. For c=0 the low port1 forces
b+k>=10; b9 would give forbidden defect9, and the remaining defect formula
2*(b-10)+k in4..7 yields b12/13. For c=1, low port0 forces b+k<=9; b9 again
gives9, and formula2*b+k+1 in11..14 yields b5/6. The physical wrapper supplies
the actual block [a,12 or13,4,4] or[a,5 or6,14,14] before the original nines.

The exact dependency closure matches accepted source pins except the five new
modules. No target is invented, no independent normalization input is chosen,
and no new grammar, trajectory census, cap existence, carry clock, or P196
verdict is asserted. Target run<=18 and the refined edge remain explicit.

Separate numerical19 run51655106518/job159671326860 at7979f17b passed21 builds/replays and24 audits; the later
maintenance step failed on a historical missing script. This archival checkpoint does not alter its21-target source.
Recovery must use genuine compiler output, SAME-object official replay, and
imported axiom audits before upgrading any draft's status.
'''
(DEST/'CHECKPOINT.md').write_text(note)
files={str(p.relative_to(STAGE)):{'sha256':sha(p.read_bytes()),'bytes':p.stat().st_size} for p in sorted(DEST.rglob('*')) if p.is_file() and p.name!='FILE_HASHES.json'}
write_json(DEST/'FILE_HASHES.json',files)
entries=[{'path':str(p.relative_to(STAGE)),'mode':'100644','type':'blob','content':p.read_text()} for p in sorted(DEST.rglob('*')) if p.is_file()]
out=WORK/'positive_checkpoint_tree_payload.json'
write_json(out,{'repository_full_name':'taco-jpg/p196-algorithm','base_tree_sha':TREE,'tree_elements':entries})
delivery={'parent_commit':PARENT,'base_tree':TREE,'payload_path':str(out),'payload_sha256':sha(out.read_bytes()),'payload_bytes':out.stat().st_size,'entries':len(entries),'pending_modules':len(MODULES),'pending_endpoints':len(endpoints),'accepted_dependency_sources':len(closure)-len(MODULES),'new_native_invocations':0,'status':'STATIC_ARCHIVE_READY_NOT_NATIVE_VERIFICATION'}
write_json(WORK/'positive_checkpoint_delivery.json',delivery)
print(json.dumps(delivery,indent=2))
