#!/usr/bin/env python3
"""NEW UniformV2 exact2/6 successor. Prefix accepted; companion and Uniform authority unbound. Original missing freeze is not reconstructed."""
import argparse
from io import BytesIO
import zipfile
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import sys
import time
sys.dont_write_bytecode = True
CONTROL_DIR = Path(__file__).resolve().parent
for control_name, control_sha in (
    ("original_gate.py", "74e1e8bd962819ef1c4dc9e556765dba5c01b45d3e6429c2fb03e50870300bee"),
    ("intake.py", "22d0a5d09af330409a0a5c151e2a32f2105a6a2decf98dbb52e4d76f87e075c9"),
    ("g1_intake_adapter.py", "f32584e4fd947115ed6856d34df57e133651de03de8ba9a2ac961e58e657cba3"),
    ("native_authority_adapter.py", "a6ec5f39053caeef661934a74edd7aa4d38ca020b576d1f373fb56c0a06f9e67"),
):
    control_path = CONTROL_DIR / control_name
    if control_path.is_symlink() or hashlib.sha256(control_path.read_bytes()).hexdigest() != control_sha:
        raise ValueError("Original reviewed control changed before import: " + control_name)
sys.path.insert(0, str(CONTROL_DIR))
import original_gate as original
import g1_intake_adapter as g1_admission
import native_authority_adapter as native_authority
io = original.io
need, read, sha, load, save = io.need, io.read, io.sha, io.load, io.save
utc, defer_interrupts = original.utc, original.defer_interrupts
environment, audit = original.environment, original.audit
AS_LIMIT, MODULE_BUDGET = original.AS_LIMIT, original.MODULE_BUDGET
CONTRACT_SHA = '71f8197c61bca01e64355b755b1d194606fb166f0494d9d4644bfbb82d6ddb3f'
BASE_MANIFEST_SHA = 'ca44b250a034351657faaf616799cf8cf159fd628af56f0f0c3bfbbe46f88470'
CLOSURE_SHA = '4414e3a988a4a6cc8b3a52aa6aee47c4cf7e4bbf1d0e5e5a19085a79d976ba1d'
RUNTIME_ROOT = Path('/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime')
ROOT = Path(__file__).resolve().parent.parent
FUTURE_G1_MODULES = ['P196Research57.BWideZeroMiddleAncestry', 'P196Research82.BWideCFourCorrelatedHistory']
PENDING_INPUT_FIELDS = ['future_object', 'acceptance_receipt', 'actual_compile', 'actual_replay', 'actual_imported_audit', 'independent_acceptance_review', 'canonical_key']

def accepted_rows(mapping):
    rows=[]
    for module,pair in sorted(mapping['accepted_pairs'].items()):
        source,obj=pair['source_availability'],pair['object_availability']
        need(pair['pair_available'] is True and source['status']==obj['status']=='AVAILABLE_EXACT_HASHED_BYTES',
             'Unavailable accepted pair: '+module)
        need(source['sha256']==pair['source']['sha256'] and obj['sha256']==pair['object']['sha256'],
             'Availability/acceptance identity mismatch')
        stem='lean/'+module.replace('.','/')
        rows.append({'module':module,'source_path':stem+'.lean','object_path':stem+'.olean',
            'source_bytes':source['bytes'],'source_sha256':source['sha256'],
            'object_bytes':obj['bytes'],'object_sha256':obj['sha256'],
            'donor_source_path':source['path'],'donor_object_path':obj['path'],
            'imports':pair['actual_imports'],'acceptance_kind':pair['kind'],
            'accepted_kernel_key_provenance':pair['accepted_kernel_key'],'provenance':pair['provenance']})
    return rows

def g1_accepted_rows(closure):
    rows=[]
    for module,item in sorted(closure['accepted_inputs'].items()):
        if 'accepted_row' in item:
            rows.append(copy.deepcopy(item['accepted_row']))
            continue
        original_row=item['original_row']
        need(item['kind']=='ORIGINAL_ACCEPTED_ANCESTRY_DELTA'
             and original_row['acceptance_is_original_only'] is True,
             'Unknown accepted input origin')
        row={'module':module,'imports':original_row['imports'],
             'acceptance_kind':original_row['kind'],
             'accepted_kernel_key_provenance':original_row['accepted_kernel_key'],
             'provenance':{'original_accepted_row':copy.deepcopy(original_row),
                 'original_acceptance':copy.deepcopy(closure['original_delta_acceptance'])}}
        for kind,suffix in (('source','.lean'),('object','.olean')):
            record=original_row[kind]
            row[kind+'_path']='lean/'+module.replace('.','/')+suffix
            row[kind+'_bytes']=record['bytes'];row[kind+'_sha256']=record['sha256']
            locator=record['locator']
            row['donor_'+kind+'_path']=locator.get('path') if locator['kind']=='regular_file' else None
        rows.append(row)
    return rows

def resolved_accepted_rows(args,c):
    admitted=g1_admission.validate(args,c,audit,require_bound=True)
    rows=copy.deepcopy(c['accepted_imports'])+admitted['accepted_rows']
    need(len(rows)==97 and len({row['module'] for row in rows})==97,
         'Exactly95 originals plus two distinct accepted G1 modules required')
    paths=[]
    for row in rows:
        stem='lean/'+row['module'].replace('.','/')
        need(row['source_path']==stem+'.lean' and row['object_path']==stem+'.olean',
             'Accepted input destinations must be their exact module paths')
        paths.extend((row['source_path'],row['object_path']))
    need(len(set(paths))==194,'Accepted source/object destinations overlap')
    return rows

def packet(args):
    c=load(args.packet/'input-manifest.json',args.expected_manifest)
    need(c['schema']=='manager85-uniform-v2-new-split-g1-successor-v1'
         and c['is_reconstruction_of_missing_original'] is False,
         'Wrong NEW UniformV2 successor scope')
    rows={r['path']:r for r in c['files']}
    need(len(rows)==len(c['files']) and io.inventory(args.packet)==set(rows)|{'input-manifest.json'},
         'Closed UniformV2 packet inventory mismatch')
    for name,row in rows.items():
        data=read(io.member(args.packet,name))
        need(len(data)==row['bytes'] and sha(data)==row['sha256'],'UniformV2 packet member changed: '+name)
    contract=load(args.packet/'evidence/input-contract.json',CONTRACT_SHA)
    for key in ('targets','accepted_imports','accepted_prefix_input','same_witness_contract','future_G1_contract'):
        need(c[key]==contract[key],'UniformV2 fixed source/input contract changed: '+key)
    pending=c['future_G1_admission'] is None
    need(type(c['activation_enabled']) is bool
         and c['accepted_input_count']==(96 if pending else 97)
         and c['pending_G1_input_count']==(1 if pending else 0)
         and c['original_accepted_input_count']==95 and c['expected_total_input_count']==97
         and c['new_module_count']==2 and c['endpoint_count']==6
         and c['old_dependency_builds']==c['old_dependency_replays']==0
         and c['allowed_axioms']==sorted(io.ALLOWED)==contract['allowed_axioms']
         and c['resource_limits']==contract['resource_limits'],
         'UniformV2 scope, exact input count, caps or axiom policy changed')
    need(c['canonical_gate'] is False and c['canonical_ledger_mutations'] is False
         and c['canonical_activation'] is False and c['p196_decided'] is False
         and c['new_canonical_kernel_key'] is None and c['new_trace_sha256'] is None,
         'Standalone UniformV2 scope cannot acquire canonical state')
    baseline=load(args.packet/'evidence/base-g1-manifest.json',BASE_MANIFEST_SHA)
    need(c['accepted_imports']==baseline['accepted_imports'] and len(c['accepted_imports'])==95,
         'Original95 accepted rows changed')
    closure=load(args.packet/'evidence/input_closure_admitted95.json',CLOSURE_SHA)
    need(c['accepted_imports']==g1_accepted_rows(closure),
         'Original95 closure provenance changed')
    need(c['accepted_input_carrier']==baseline['accepted_input_carrier']
         and c['ancestry_delta_carrier']==baseline['ancestry_delta_carrier']
         and c['accepted_packet_fallbacks']==baseline['accepted_packet_fallbacks'],
         'Original exact carrier/intake binding changed')
    need(len(c['future_G1_inputs'])==len(c['future_G1_contract'])==2
         and [r['module'] for r in c['future_G1_inputs']]==FUTURE_G1_MODULES
         and [r['module'] for r in c['future_G1_contract']]==FUTURE_G1_MODULES,
         'Accepted prefix and pending companion identity/order changed')
    for index,(row,expect) in enumerate(zip(c['future_G1_inputs'],c['future_G1_contract'])):
        need(row['module']==expect['module'],'G1 source contract module mismatch')
        for kind in ('source','audit'):
            record=row['expected_'+kind]
            raw=read(io.member(args.packet,record['packet_path']))
            need(len(raw)==record['bytes']==expect[kind+'_bytes']
                 and sha(raw)==record['sha256']==expect[kind+'_sha256'],
                 'Fixed G1 source/audit bytes changed')
        src=read(io.member(args.packet,row['expected_source']['packet_path'])).decode()
        need(re.findall(r'(?m)^import\s+([^\n]+)$',src)==expect['imports'],
             'G1 source imports changed')
        for endpoint,decl in expect['complete_public_declarations'].items():
            pos=src.index('theorem '+endpoint.rsplit('.',1)[-1]);stop=src.index(':=',pos)
            need(src[pos:stop].rstrip()==decl,'G1 complete public type changed')
        if index==1 and pending:
            need(all(row[key] is None for key in PENDING_INPUT_FIELDS),
                 'Companion acceptance/object/stage must remain null until genuine intake')
    admitted=g1_admission.validate(args,c,audit,require_bound=False)
    need(len(admitted['accepted_rows'])==(1 if pending else 2),
         'Wrong number of separately accepted G1 inputs')
    need(set(c['execution_authority'])==set(contract['execution_authority'])
         and all(value is None for key,value in c['execution_authority'].items()
                 if key not in native_authority.IDENTITY_FIELDS),
         'Uniform authority must use separately validated fresh identity fields')
    native_authority.allocation(args,c,require_bound=False)
    known={r['module'] for r in c['accepted_imports']}|set(FUTURE_G1_MODULES)
    need(len(c['targets'])==2 and sum(len(t['endpoints']) for t in c['targets'])==6,
         'UniformV2 target/endpoint count changed')
    for t in c['targets']:
        need(t['module'] not in known,'Accepted input selected as UniformV2 target')
        src=read(io.member(args.packet,t['packet_source_path']))
        snippet=read(io.member(args.packet,t['audit_path']))
        need(len(src)==t['source_bytes'] and sha(src)==t['source_sha256']
             and len(snippet)==t['audit_bytes'] and sha(snippet)==t['audit_sha256'],
             'UniformV2 source or complete imported audit changed')
        need(re.findall(r'(?m)^import\s+([^\n]+)$',src.decode())==t['imports']
             and set(t['imports'])<=known|{'Std'},'Unknown UniformV2 dependency')
        for endpoint,declaration in t['expected_public_declarations'].items():
            name=endpoint.rsplit('.',1)[-1];pos=src.decode().index('theorem '+name)
            stop=src.decode().index(':=',pos)
            need(src.decode()[pos:stop].rstrip()==declaration,
                 'Complete public UniformV2 declaration changed')
        need(re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',snippet.decode())==t['endpoints'],
             'UniformV2 full axiom selection changed')
        for statement in t['expected_imported_types']:
            need(statement in snippet.decode(),'UniformV2 full imported expected type omitted')
        known.add(t['module'])
    need(c['native_scope_sha256']==scope_digest(c),'UniformV2 source/input scope digest changed')
    return c

io.packet = packet

def scope_digest(c):
    body={k:c[k] for k in ('targets','accepted_imports','future_G1_inputs','same_witness_contract')}
    return sha((json.dumps(body,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode())

def final_grant_binding(c,a):
    return native_authority.final_binding(c,a)

def authorize(args,c):
    return native_authority.authorize(args,c,audit,Path(__file__))

def materialize_accepted(args,c):
    admitted=g1_admission.validate(args,c,audit,require_bound=True)
    expected=resolved_accepted_rows(args,c)
    rows=materialize_original95(args,c)
    original_record=read(args.output/'accepted-input-materialization.json')
    io.copy(original_record,args.output/'original95-materialization.json')
    need(rows==c['accepted_imports'],'Original95 materialization changed identities')
    for row in admitted['accepted_rows']:
        for kind in ('source','object'):
            raw=g1_admission.source_bytes(args,c,row,kind)
            need(len(raw)==row[kind+'_bytes'] and sha(raw)==row[kind+'_sha256'],
                 'Accepted G1 donor bytes changed during copy')
            destination=io.member(args.inputs,row[kind+'_path'])
            need(not destination.exists(),'Accepted G1 input destination already exists')
            io.copy(raw,destination)
        rows.append(copy.deepcopy(row))
    need(rows==expected,'Materialized97 input identities differ from exact admission')
    save(args.output/'accepted-input-materialization.json',{
        'status':'EXACT97_EXISTING_PAIRS_COPIED_WITHOUT_NATIVE_WORK',
        'accepted_input_count':97,'accepted_imports':rows,
        'original95_materialization_sha256':sha(original_record),
        'actual_G1_admission':c['future_G1_admission'],
        'source_bytes':sum(row['source_bytes'] for row in rows),
        'object_bytes':sum(row['object_bytes'] for row in rows),
        'old_compilations':0,'old_replays':0,'canonical_trace_or_key_created':False})
    return rows



def materialize_original95(args,c):
    carrier=load(io.member(args.packet,c['accepted_input_carrier']['manifest_path']),
                 c['accepted_input_carrier']['manifest_sha256'])
    closure=load(args.packet/'evidence/input_closure_admitted95.json',CLOSURE_SHA)
    archives={};rows=[];origins={}
    try:
        for row in c['accepted_imports']:
            module=row['module'];origins[module]={}
            for kind in ('source','object'):
                donor=Path(row['donor_'+kind+'_path']) if row['donor_'+kind+'_path'] else None
                if donor is not None and donor.exists():
                    raw=read(donor);origin='ORIGINAL_HASH_BOUND_PATH'
                elif module in c['accepted_packet_fallbacks']:
                    raw=read(io.member(args.packet,c['accepted_packet_fallbacks'][module][kind]))
                    origin='EXACT_ALREADY_ACCEPTED_PACKET_PAIR'
                else:
                    if module in carrier['modules']:
                        key='original87';descriptor=c['accepted_input_carrier']
                        path=descriptor['archive_path'];size=descriptor['archive_bytes'];digest=descriptor['archive_sha256']
                        member=carrier['modules'][module][kind]['member']
                    else:
                        item=closure['accepted_inputs'][module]
                        need(item['kind']=='ORIGINAL_ACCEPTED_ANCESTRY_DELTA','No authenticated input locator')
                        key='four_delta';descriptor=c['ancestry_delta_carrier']
                        path=descriptor['path'];size=descriptor['bytes'];digest=descriptor['sha256']
                        member=item['availability'][kind]['member']
                    if key not in archives:
                        data=read(Path(path));need(len(data)==size and sha(data)==digest,'Accepted carrier archive changed')
                        archive=zipfile.ZipFile(BytesIO(data))
                        need(len(archive.namelist())==len(set(archive.namelist())),'Duplicate carrier member')
                        if key=='original87':
                            need(archive.read('manifest.json')==read(io.member(args.packet,c['accepted_input_carrier']['manifest_path'])),
                                 'Original carrier internal manifest changed')
                        archives[key]=archive
                    archive=archives[key];info=archive.getinfo(member)
                    need(not info.is_dir() and ((info.external_attr>>16)&0o170000) in (0,0o100000),
                         'Nonregular accepted carrier input')
                    raw=archive.read(member);origin='EXACT_EXISTING_'+key.upper()+'_CARRIER'
                need(len(raw)==row[kind+'_bytes'] and sha(raw)==row[kind+'_sha256'],
                     'Accepted donor bytes changed: '+module+' '+kind)
                io.copy(raw,io.member(args.inputs,row[kind+'_path']))
                origins[module][kind]=origin
            rows.append(copy.deepcopy(row))
    finally:
        for archive in archives.values():archive.close()
    save(args.output/'accepted-input-materialization.json',{
        'status':'EXACT95_EXISTING_PAIRS_COPIED_WITHOUT_NATIVE_WORK','accepted_input_count':len(rows),
        'source_bytes':sum(r['source_bytes'] for r in rows),'object_bytes':sum(r['object_bytes'] for r in rows),
        'input_closure_sha256':CLOSURE_SHA,'accepted_imports':rows,'origins':origins,
        'old_compilations':0,'old_replays':0,'canonical_trace_or_key_created':False})
    return rows

def runtime(args):
    r = load(args.runtime_receipt, args.expected_runtime_receipt)
    need(args.expected_runtime_receipt == "0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f"
         and r["status"] == "PASS_EXACT_1492_REGULAR_FILES_AND_12_SYMLINKS_NO_NATIVE_EXECUTION"
         and r["original_runtime_root"] == str(RUNTIME_ROOT)
         and r["checker_source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f",
         "Pinned runtime provenance mismatch")
    need(args.toolchain == RUNTIME_ROOT / "toolchain"
         and args.checker == RUNTIME_ROOT / "checker/.lake/build/bin/lean4checker", "Unpinned executable paths")
    records = {x["path"]: x for x in r["regular_files"]}
    links = {x["path"]: x["target"] for x in r["symlinks"]}
    actual_files, actual_links = set(), {}
    for p in RUNTIME_ROOT.rglob("*"):
        name = p.relative_to(RUNTIME_ROOT.parent).as_posix()
        if p.is_symlink(): actual_links[name] = os.readlink(p)
        elif p.is_file(): actual_files.add(name)
    need(len(records) == 1492 and len(links) == 12
         and actual_files == set(records) and actual_links == links, "Runtime tree changed")
    for name, row in records.items():
        raw = read(io.member(RUNTIME_ROOT.parent, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Runtime file changed: " + name)
    need(sha(read(args.toolchain / "bin/lean")) == original.LEAN_SHA
         and sha(read(args.checker)) == original.CHECKER_SHA
         and not (args.toolchain / "lib/lean/P196").exists(), "Runtime binary/project-shadow mismatch")
    return {"status": "PASS_EXACT_READ_ONLY_RUNTIME", "regular_file_count": 1492,
            "symlink_count": 12, "receipt_sha256": args.expected_runtime_receipt, "shared_runtime_writes": 0}

def actual_event(event,agent,floor,kinds=('message',)):
    need(type(event['seq']) is int and event['seq']>floor and event['kind'] in kinds
         and event['actor']=='agent:'+str(agent) and event['sender']['kind']=='agent'
         and event['sender']['number']==agent and isinstance(event['payload']['text'],str),
         'Actual later coordination event missing or wrong sender')
    return event['seq']

def context(args, c, generated):
    inputs = load(args.inputs / "input-context.json")
    need(inputs["status"] == "EXACT_ACCEPTED97_INPUTS_READY"
         and inputs["manifest_sha256"] == args.expected_manifest
         and inputs["canonical_gate"] is False and not inputs["native_invocations"], "Unaccepted input context")
    actual_rows = {r["module"]: r for r in inputs["accepted_imports"]}
    need(len(actual_rows) == len(inputs["accepted_imports"]) == 97, "Accepted97 context count/duplicates changed")
    need(set(actual_rows) == {r["module"] for r in resolved_accepted_rows(args,c)}, "Input context scope mismatch")
    expected_objects = set()
    for row in resolved_accepted_rows(args,c):
        actual = actual_rows[row["module"]]
        need(all(actual[k] == v for k, v in row.items()), "Input provenance changed")
        for kind in ("source", "object"):
            raw = read(io.member(args.inputs, row[kind + "_path"]))
            need(sha(raw) == row[kind + "_sha256"] and len(raw) == actual[kind + "_bytes"],
                 "Accepted input bytes changed: " + row["module"])
        expected_objects.add(row["object_path"])
    for target in c["targets"]:
        src = io.member(args.inputs, target["source_path"])
        raw = read(src)
        need(sha(raw) == target["source_sha256"] and len(raw) == target["source_bytes"], "New source changed")
        obj = src.with_suffix(".olean")
        if target["module"] in generated:
            need(sha(read(obj)) == generated[target["module"]]["object_sha256"], "New object changed between stages")
            expected_objects.add(obj.relative_to(args.inputs).as_posix())
        else:
            need(not obj.exists(), "New object preexists its fresh compile")
    actual_objects = set()
    for path in (args.inputs / "lean").rglob("*"):
        need(not path.is_symlink(), "Project symlink")
        if path.is_file() and path.suffix == ".olean":
            actual_objects.add(path.relative_to(args.inputs).as_posix())
        need(path.suffix != ".trace" and path.name != "kernel-replay-ok.json", "Canonical state forbidden in standalone root")
    need(actual_objects == expected_objects, "Undeclared or missing project object")
    return {"status": "EXACT_INPUT_AND_GENERATED_OBJECTS_UNCHANGED", "accepted_input_count": 97,
            "generated_object_count": len(generated), "input_context_sha256": sha(read(args.inputs / "input-context.json")),
            "sole_project_LEAN_PATH": str(args.inputs / "lean"), "generated": generated}

class Gate(original.Gate):
    def __init__(self,args,c):
        self.args,self.c=args,c
        self.cpu=min(os.sched_getaffinity(0))
        self.receipt={'schema':'p196-uniform-v2-two-module-six-endpoint-local-result-v1',
            'status':'RUNNING','started_at_utc':utc(),'local_attempt_id':args.attempt_id,
            'manifest_sha256':args.expected_manifest,'native_scope_sha256':c['native_scope_sha256'],
            'runtime_receipt_sha256':args.expected_runtime_receipt,
            'execution_authority':c['execution_authority'],'source_owners':[82],
            'native_task_id':args.native_authorization['native_task_id'],
            'native_task_fence':args.native_authorization['native_fence'],
            'native_allocation_event':args.native_authorization['native_allocation_event'],
            'final_grant_event':args.native_authorization['final_grant_event'],
            'final_grant_sha256':args.native_authorization['final_grant_sha256'],
            'independent_review_sha256':args.native_authorization['independent_review_sha256'],
            'actual_G1_admission':c['future_G1_admission'],
            'accepted_prefix_handoff_sha256':g1_admission.PREFIX_HANDOFF,
            'accepted_prefix_review_sha256':g1_admission.PREFIX_REVIEW,
            'accepted_input_count':97,'new_module_count':2,'endpoint_count':6,
            'old_dependency_builds':0,'old_dependency_replays':0,
            'canonical_gate':False,'canonical_ledger_mutations':False,
            'new_trace_sha256':None,'new_canonical_kernel_key':None,'p196_decided':False,
            'modules':[],'resource_limits':{'address_space_bytes':AS_LIMIT,'cpu_affinity':[self.cpu],
            'module_proof_budget_seconds':MODULE_BUDGET,'unconditional_cleanup_seconds_max':5,
            'total_per_module_proof_wall_seconds_upper_bound':1195,'LEAN_NUM_THREADS':1}}
        self.persist()


def run(args, c, gate):
    runtime(args)
    env, generated = environment(args), {}
    lean = str(args.toolchain / "bin/lean")
    base = [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true"]
    for target in c["targets"]:
        context(args, c, generated)
        io.packet(args)
        r = {"module": target["module"], "status": "RUNNING", "source_sha256": target["source_sha256"],
             "source_bytes": target["source_bytes"], "endpoints": target["endpoints"], "stages": [],
             "canonical_gate": False, "canonical_kernel_key": None, "trace_sha256": None,
             "input_context_sha256": sha(read(args.inputs / "input-context.json")),
             "previous_new_module_objects": dict(generated)}
        gate.receipt["modules"].append(r)
        gate.persist()
        src = io.member(args.inputs, target["source_path"])
        obj = src.with_suffix(".olean")
        stem = src.relative_to(args.inputs / "lean").with_suffix("").as_posix()
        deadline = time.monotonic() + MODULE_BUDGET
        try:
            gate.stage(r, "compile", base + ["-o", stem + ".olean", "-i", stem + ".ilean",
                "-c", stem + ".c", stem + ".lean"], env, deadline)
            generated[target["module"]] = {"object_sha256": sha(read(obj)), "object_bytes": obj.stat().st_size}
            r.update(generated[target["module"]])
            save(args.output / target["module"] / "after-compile.json", context(args, c, generated))
            gate.stage(r, "official-replay", [str(args.checker), "--verbose", target["module"]], env, deadline)
            text = read(args.output / target["module"] / "official-replay.log").decode()
            need(re.findall(r"(?m)^replaying\s+(\S+)\s*$", text) == [target["module"]],
                 "Official checker must replay exactly this new module")
            save(args.output / target["module"] / "after-replay.json", context(args, c, generated))
            r["same_object_official_replay"] = True
            snippet = read(io.member(args.packet, target["audit_path"]))
            need(sha(snippet) == target["audit_sha256"], "Audit snippet changed")
            audit_file = args.output / target["module"] / "ImportedAudit.lean"
            io.copy(snippet, audit_file)
            gate.stage(r, "imported-audit", base + [str(audit_file)], env, deadline)
            audit_text = read(args.output / target["module"] / "imported-audit.log").decode()
            r["observed_axioms"] = audit(audit_text, target["endpoints"])
            save(args.output / target["module"] / "after-audit.json", context(args, c, generated))
            r.update(status="PASS_SCOPED", imported_complete_type_ascriptions_passed=True,
                     predicate_body_printed=target["predicate_type_and_body_print"],
                     predicate_body_equality_separately_proved=False, audit_sha256=sha(snippet))
        except BaseException as error:
            r.update(status="FAILED_NOT_ACCEPTED", error={"type": type(error).__name__, "message": str(error)})
            raise
        finally:
            with defer_interrupts():
                r["retained_generated_files"] = []
                for suffix in (".olean", ".ilean", ".c"):
                    file = src.with_suffix(suffix)
                    if file.exists():
                        raw = read(file)
                        r["retained_generated_files"].append({"path": file.relative_to(args.inputs).as_posix(),
                            "bytes": len(raw), "sha256": sha(raw), "accepted": r["status"] == "PASS_SCOPED"})
                save(args.output / target["module"] / "receipt.json", r)
                gate.persist()
    gate.receipt.update(status="PASS_SCOPED", accepted_new_module_count=2,
                        audited_endpoint_count=6, project_dependency_input_count=97)
    gate.persist()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for n in ("packet","inputs","toolchain","checker","runtime-receipt","output","authorization"):
        p.add_argument("--"+n,type=Path,required=True)
    for n in ("expected-manifest","expected-runtime-receipt","expected-authorization"):
        p.add_argument("--"+n,required=True)
    args = p.parse_args()
    for k,v in vars(args).items():
        if isinstance(v,Path): setattr(args,k,Path(os.path.abspath(v)))
    c = packet(args)
    a = authorize(args,c)
    args.attempt_id = a["attempt_id"]
    args.native_authorization = a
    attempt = ROOT / "attempts" / args.attempt_id
    need(args.inputs == attempt/"inputs" and args.output == attempt/"evidence"
         and not attempt.exists(), "Fresh isolated attempt required")
    before = runtime(args)
    attempt.mkdir(parents=True)
    args.inputs.mkdir()
    args.output.mkdir()
    io.copy(read(args.authorization),args.output/"activation-authorization.json")
    for role in ("claim","independent_review","fresh_census","serialized_handoff","final_grant"):
        io.copy(read(Path(a[role+"_path"])),args.output/(role+".json"))
    io.copy(read(args.packet/"input-manifest.json"),args.output/"input-manifest.json")
    allocation_path=c['native_allocation_receipt']['path']
    for record in c['files']:
        name=record['path']
        if name.startswith('admitted_G1/') or name in (allocation_path,'evidence/input-contract.json'):
            io.copy(read(io.member(args.packet,name)),io.member(args.output,name))
    save(args.output/"runtime-before.json",before)
    accepted = materialize_accepted(args,c)
    for target in c["targets"]:
        io.copy(read(io.member(args.packet,target["packet_source_path"])),io.member(args.inputs,target["source_path"]))
    save(args.inputs/"input-context.json",{"status":"EXACT_ACCEPTED97_INPUTS_READY",
         "manifest_sha256":args.expected_manifest,"canonical_gate":False,"native_invocations":0,"accepted_imports":accepted})
    gate = Gate(args,c)
    interrupted_once = False
    def interrupted(number,frame):
        nonlocal interrupted_once
        if interrupted_once: return
        interrupted_once = True
        raise InterruptedError("Received signal "+str(number))
    signal.signal(signal.SIGTERM,interrupted)
    signal.signal(signal.SIGINT,interrupted)
    result = 1
    try:
        run(args,c,gate)
        result = 0
    except BaseException as error:
        gate.receipt.update(status="FAILED_NOT_ACCEPTED",error={"type":type(error).__name__,"message":str(error)})
        print(type(error).__name__+": "+str(error),file=sys.stderr,flush=True)
    finally:
        with defer_interrupts():
            try:
                save(args.output/"runtime-after.json",runtime(args))
                packet(args)
            except BaseException as error:
                gate.receipt.update(status="FAILED_NOT_ACCEPTED",postcheck_error={"type":type(error).__name__,"message":str(error)})
                result = 1
            gate.receipt["finished_at_utc"] = utc()
            gate.persist()
    return result

if __name__ == "__main__":
    sys.exit(main())
