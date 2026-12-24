#!/usr/bin/env python3
"""Bounded source/control review; no Lean, checker, restoration, or network."""
from pathlib import Path,PurePosixPath
import ast,hashlib,json,re,subprocess,tarfile,yaml
W=Path('/workspace/scratch/e7d374d77b0e/work59');R=W/'consumer85_ci';D=W/'consumer85_delivery'
checks=[]
def check(value,label):
    if not value:raise AssertionError(label)
    checks.append(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def record(p):
    b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
def funcs(t):return {n.name:n for n in ast.parse(t).body if isinstance(n,ast.FunctionDef)}
def same(a,b):return ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False)
d=read(D/'delivery.json');archive=Path(d['archive']['path']);workflow_path=Path(d['workflow']['path'])
check(record(archive)['sha256']=='398bd27d5de948dd36fcc8f8e01faf523e780d0b0ea4b41757a43c6fc511311c' and archive.stat().st_size==89393,'frozen archive')
check(record(workflow_path)['sha256']=='198cd9da545f35300c404753f8c597190665a49d00fd1428221a8a646b209888' and workflow_path.stat().st_size==21636,'frozen workflow')
rows={r['path']:r for r in read(R/'CONTENTS.json')['files']}
with tarfile.open(archive,'r:gz') as a:
    members=a.getmembers();names=[m.name for m in members]
    check(len(names)==len(set(names))==32 and set(names)==set(rows)|{'CONTENTS.json'},'32 exact members')
    for m in members:
        p=PurePosixPath(m.name)
        check(m.isfile() and not p.is_absolute() and '..' not in p.parts and p.as_posix()==m.name,'regular member '+m.name)
        b=a.extractfile(m).read();check(b==(R/m.name).read_bytes(),'archive identity '+m.name)
        if m.name in rows:check(len(b)==rows[m.name]['bytes'] and sha(b)==rows[m.name]['sha256'],'member pin '+m.name)
plan=read(R/'intake.json');frozen={r['path']:r for r in plan['frozen_files']}
for name,row in frozen.items():
    b=(R/name).read_bytes();check(len(b)==row['bytes'] and sha(b)==row['sha256'],'frozen pin '+name)
driver=(R/'programs/run_consumer85_ci.py').read_text();engine=(R/'programs/module_gate.py').read_text();helper=(R/'programs/consumer85_inputs.py').read_text()
check(record(R/'intake.json')['sha256']==d['intake_sha256']=='cedac3b3f2b77c4275636cabe84d447835c04beaea6369c91e0355da1f1aac73','intake identity')
check(driver==(R/'programs/run_consumer85_ci.py.in').read_text().replace('@@INTAKE_SHA256@@',d['intake_sha256']),'pinned driver instantiation')
for name,pin in [('Remaining27_ACCEPTED.json','bce9623de2afda1296b987b63861106167a72cb667cd655e0f220322fa29a123'),('Core37_ACCEPTED.json','2d35c3fa47a4e0e4ae101f02e52a6b87f666ea202b90ee8321aa48aac8261508')]:
    check(frozen[name]['sha256']==pin,'required exact descriptor '+name)
check("for row in plan['frozen_files']:\n        pin_file(ROOT, row)" in helper and 'def check_external(boundary):\n            inputs.load_plan(INTAKE_PIN)' in driver,'descriptor pins rechecked at boundaries')
check("check_external(MOD + ':' + boundary)" in engine and all(s in engine for s in ["check_inputs(stage + ':before')","check_inputs(stage + ':after')","check_inputs(stage + ':reused:after')","check_inputs('final_acceptance')"]),'executed/reused/final stage external checks')
old=(W/'remaining27_accepted_ci/programs/run_remaining27_ci.py').read_text();a,b=funcs(old),funcs(engine)
unchanged=['atomic_json','require_compiled_object','stop_process','interrupted','canonical_hash','limits','tool_environment']
for name in unchanged:check(same(a[name],b[name]),'unchanged control '+name)
start='        env = tool_environment(lean_root, envroot)';end='    except BaseException as exc:'
native=engine[engine.index(start):engine.index(end)]
check(native==old[old.index(start):old.index(end)] and len(native.encode())==5148 and sha(native.encode())=='1ff440aa5645f6a9ac0d6b2457304a374fc1a7712d1a7fe207dd84065b215d48','unchanged native/final block')
class Rename(ast.NodeTransformer):
    def visit_Name(self,n):
        if n.id=='MOD':n.id='module'
        return n
reuse=Rename().visit(a['reuse_prefix']);reuse.args.args.append(ast.arg(arg='module'))
check(same(reuse,b['reuse_prefix']),'unchanged prefix checks except module parameter')
identity=[n.value for n in ast.walk(ast.parse(driver)) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='identity' for t in n.targets)]
check(len(identity)==1 and {k.value for k in identity[0].keys}=={'module','source_sha256','object_sha256','endpoint_sequence_sha256','input_identity_sha256'},'stable cross-attempt prior identity excludes receipt path/time/hash')
check("and prior.get('module') == MOD" in engine and "prior.get('input_identity_sha256') == identity" in engine,'reuse binds exact module and inputs')
check('previous_failed_receipt.json' in engine and 'args.reuse_from = None' in engine,'failed compile object is never reused')
check(driver.index("gate.require(code == 0, 'Consumer gate failed;")<driver.index('os.link(source, destination)') and "all(entry['status'] == 'PASS' for entry in accepted_receipt['stages'])" in driver,'failure stops before promotion or later consumers')
check("'accepted_module_count': 48" in driver and "sum(row['endpoint_count'] for row in receipt['modules']) == 85" in driver,'finite final chain scope')
profiles=read(R/'profiles.json')['targets']
check([p['endpoint_count'] for p in profiles]==[81,2,2] and [p['expected_import_file_count'] for p in profiles]==[114,116,118],'85 endpoints and ordered import growth')
check(plan['limits']=={'address_space_bytes':8589934592,'wall_seconds_per_stage':1200,'cpu_seconds_per_stage':1200,'threads':1,'cpu_affinity_count':1,'stack_bytes':67108864},'exact bounded resource contract')
prior_reviews={}
for name,pin in [('accepted_core37_helper_independent_review.json','349fa48a35dff2449f260a7fcefc687e85780c2d207c0e818b6ceb39d44d8d74'),('accepted_remaining27_helper_independent_review.json','e485c0857b06ca5ffe6cb8358352df7c805453fdfa64ae965574dd001b6c50d4'),('next3_composition_source_review.json','489e7fadb290efe034c883468adac2509bd8a6ade2875e2b08a02c6ac533697d'),('next3_hint_order_api_crosscheck.json','ee6dbea3bad03fe9e147724c74842480d25c6f52342483eea1211bd1394f21c4')]:
    p=W/'reviews'/name;check(record(p)['sha256']==pin,'reused review identity '+name);prior_reviews[name]=record(p)
rr=read(W/'reviews/accepted_remaining27_helper_independent_review.json')
check(rr['helper_sha256']==frozen['programs/accepted_remaining27.py']['sha256'] and rr['binding_sha256']==frozen['Remaining27_ACCEPTED.json']['sha256'] and rr['foundation_helper_sha256']==frozen['programs/consumer85_inputs.py']['sha256'] and rr['parser_module_sha256']==frozen['programs/module_gate.py']['sha256'],'helper59 review applies to exact frozen integration')
workflow=yaml.safe_load(workflow_path.read_text());job=workflow['jobs']['consumer85']
check(workflow['permissions']=={'contents':'read','actions':'read'} and len(workflow['jobs'])==1,'single read-only workflow job')
check(job['timeout-minutes']==225 and job['steps'][-2]['timeout-minutes']==195,'225-minute job/195-minute nine-stage bound')
check(workflow['concurrency']=={'group':'p196-serotine59-native22-consumer85-abd8007c-3eb9b34b','cancel-in-progress':False},'disjoint finite concurrency')
check(job['env']['P196_ARCHIVE_SHA256']==d['archive']['sha256'] and int(job['env']['P196_ARCHIVE_BYTES'])==89393 and job['env']['P196_CONTENTS_SHA256']==d['contents_sha256'] and int(job['env']['P196_MEMBER_COUNT'])==32 and job['env']['P196_INTAKE_SHA256']==d['intake_sha256'],'workflow exact packet pins')
check(workflow['on']['push']['branches']==['research/serotine59-native22-verify-20261224'] and set(workflow['on']['push']['paths'])=={d['archive']['repository_path'],d['workflow']['repository_path']},'new workflow owned trigger scope')
shells=pyblocks=0
for step in job['steps']:
    if 'run' not in step:continue
    shells+=1;s=step['run'];result=subprocess.run(['/bin/bash','-n'],input=s,text=True,capture_output=True)
    check(result.returncode==0,'Bash syntax '+step['name'])
    for m in re.finditer(r"python3 - <<'([A-Z]+)'\n(.*?)\n\1(?:\n|$)",s,re.S):
        tree=ast.parse(m.group(2));pyblocks+=1;check(True,'embedded Python syntax '+step['name'])
        for n in ast.walk(tree):
            if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='write_text' and n.args:
                v=n.args[0]
                if isinstance(v,ast.BinOp) and isinstance(v.right,ast.Constant):check(v.right.value=='\n','decoded JSON newline')
check(shells==pyblocks==5,'all five shell and Python blocks parsed')
target=job['steps'][-2]['run']
required={'--execute-authorized','--authorization-reference','--support-intake','--remaining27-intake','--lean-root','--archives-dir','--originalbindings37-package','--core37-package','--local37-artifact','--local37-artifact-metadata','--donor19963-artifact','--donor19963-artifact-metadata','--grouped-artifact','--grouped-artifact-metadata','--remaining27-artifact','--remaining27-artifact-metadata','--work-dir','--reuse-from'}
check(set(re.findall(r'--[a-z][a-z0-9-]*',target))==required and 'p196-consumer85-reuse/chain' in target,'workflow/driver CLI and reuse root')
upload=job['steps'][-1];paths=upload['with']['path']
check(upload['if']=='always()' and upload['with']['include-hidden-files'] is True and upload['with']['overwrite'] is False and upload['with']['retention-days']==30,'unconditional immutable evidence retention')
for item in ['chain/receipt.json','chain/.chain.lock','chain/previous_chain_receipt.json','chain/restoration-evidence/','chain/prerequisite/','chain/checker_reuse/','gates/*/receipt.json','gates/*/.runner.lock','gates/*/*.log','gates/*/ImportedAudit.lean','gates/*/reused_receipt.json','gates/*/previous_failed_receipt.json']:
    check(item in paths,'retained evidence '+item)
for spec in profiles:
    stem='gates/*/lean_env/'+spec['module'].replace('.','/');check(stem+'.lean' in paths and stem+'.olean' in paths,'retained new proof pair '+spec['module'])
check('chain/accepted_imports/' not in paths and 'chain/donor_imports/' not in paths,'old large object trees excluded from upload')
report={
 'schema':'p196-r59-consumer85-independent-controller-review-v1',
 'status':'PASS_DRIVER_STAGE_BOUNDARY_WORKFLOW_REVIEW_NEW_NATIVE_GATES_PENDING',
 'reviewer':'root/bindings_closure','checks_passed':len(checks),
 'archive':record(archive),'workflow':record(workflow_path),'intake':record(R/'intake.json'),
 'driver':record(R/'programs/run_consumer85_ci.py'),'engine':record(R/'programs/module_gate.py'),
 'foundation_helper':record(R/'programs/consumer85_inputs.py'),
 'remaining27_binding':record(R/'Remaining27_ACCEPTED.json'),'core37_binding':record(R/'Core37_ACCEPTED.json'),
 'endpoint_counts':[81,2,2],'public_endpoints':85,'initial_modules':45,'initial_files':114,
 'target_import_file_counts':[114,116,118],'final_files_if_all_gates_pass':120,'final_modules_if_all_gates_pass':48,
 'native_final_block':{'bytes':5148,'sha256':sha(native.encode()),'byte_identical_to_reviewed_remaining27':True},
 'unchanged_control_function_asts':unchanged,'prior_reviews_reused_without_rerunning':prior_reviews,
 'manual_control_findings':[
  'Both prior helper caller conditions are satisfied: exact Core37 and Remaining27 descriptors occur in frozen_files; load_plan pins them; check_external repeats that check at every executed, reused and final stage boundary.',
  'The three profiles run in fixed order. Only a PASS receipt with completed strict compile, official same-object replay and exact imported audit allows a source/object pair into the next foundation. The first failure stops subsequent modules and preserves earlier success.',
  'Prior-consumer input identity uses module/source/object/endpoint/input identity, excluding fresh receipt timestamps, paths and receipt hashes. Reusing a successful earlier consumer therefore preserves downstream identity. Failed compile objects are retained as failure evidence and never reused or promoted.',
  'Each target has a separate directory, lock, receipt and import inventory. Immutable accepted inputs are hardlinked; all source/object/evidence/tool pins are checked at stage boundaries. Resource and process-termination functions are inherited unchanged.',
  'The unchanged5148-byte native/final block runs warningAsError compilation, official replay and imported audits only for the three new target modules. Restoration of accepted dependencies and checker provenance creates no old native proof work.',
  'The workflow pins its32-member packet, two external intakes, accepted compact packages and actual artifact metadata/digests. Safe regular-file extraction and HTTPS redirect handling preserve those boundaries; all decoded shell/Python blocks parse and JSON records use real newline terminators.',
  'Always-upload covers chain/module receipts and locks, failure and reused evidence, audits, every new source/object pair, prerequisite evidence and original checker provenance. Large old accepted_imports and donor_imports trees are excluded.'
 ],
 'source_repairs_required':[],
 'activation_guard':{'retirement_review_sha256':'5c4f96542c25cd76f9f1ffee2b74dcc3af7fdf73577f4c2f999949b0386da6e7','parent_reported_published_commit':'60314757','parent_reported_result':'All four retired workflows byte-match reviewed revisions; no old push events. This reviewer made no new GitHub request.'},
 'scope_limit':'This is source/control verification. The three new Lean consumers require their actual native compile/replay/imported-audit results; no new mathematical acceptance is claimed.',
 'native_runs':0,'old_proof_replays':0,'artifact_downloads':0,'restoration_runs':0,'ref_mutations':0,
 'review_script_sha256':sha(Path(__file__).read_bytes())}
out=W/'reviews/consumer85_controller_independent_review.json';raw=(json.dumps(report,indent=2)+'\n').encode();out.write_bytes(raw)
print(json.dumps({'status':report['status'],'checks_passed':len(checks),'report':record(out),'script':record(Path(__file__))},indent=2))
