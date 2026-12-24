#!/usr/bin/env python3
"""Adapt the accepted original-artifact reader without executing an intake."""
from pathlib import Path
import ast, difflib, hashlib, json
ROOT=Path(__file__).resolve().parent
GATE=ROOT/'native-gate'
OUT=GATE/'intake'
BASE=ROOT.parent/'runs/51672522868/intake_original_artifact.py'
FOUNDATION='P196.Foundations.LychrelDigitSums'

def pin(path):
    raw=path.read_bytes()
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def replace_once(text,old,new):
    assert text.count(old)==1,(old[:120],text.count(old))
    return text.replace(old,new,1)

def save(name,value):
    with (OUT/name).open('x') as stream:stream.write(json.dumps(value,indent=2,sort_keys=True)+'\n')

def main():
    assert not OUT.exists(),'Do not overwrite a prepared reader'
    OUT.mkdir()
    ready=json.loads((GATE/'ready_packet.json').read_bytes())
    inputs=json.loads((GATE/'inputs.json').read_bytes())
    accepted=json.loads((GATE/'accepted_inputs.json').read_bytes())
    foundation,=accepted['modules']
    expected={'expected_inputs_sha256':pin(GATE/'inputs.json')['sha256'],
        'expected_controller_sha256':pin(GATE/'strict_gate.py')['sha256'],
        'expected_runtime_script_sha256':pin(GATE/'runtime_setup.sh')['sha256'],
        'expected_workflow_sha256':pin(GATE/'workflow.yml')['sha256'],
        'expected_imports':{FOUNDATION:{'source_sha256':foundation['source']['sha256'],
            'object_sha256':foundation['object']['sha256'],'trace_sha256':foundation['trace']['sha256'],
            'accepted_key':foundation['accepted_key']}},
        'candidates':ready['candidates'],'expected_control_files':inputs['control_files'],
        'expected_accepted_manifest':{k:pin(GATE/'accepted_inputs.json')[k] for k in ['bytes','sha256']}}
    workflow={'path':'.github/workflows/research-serotine5-rank-certificate.yml',
        'sha256':pin(GATE/'workflow.yml')['sha256'],'git_blob':pin(GATE/'workflow.yml')['git_blob'],
        'bytes':pin(GATE/'workflow.yml')['bytes']}
    pending={'schema':'p196-clock0100111000-original-artifact-binding-v1','status':'PENDING_ACTUAL_RUN',
        'reviewed_mathematical_source_checkpoint':'6e3961ef15f2e9bbc4b9f1f793b062e46cbe37d2',
        'source_commit':None,'workflow_run':None,'workflow_attempt':None,'workflow_job':None,
        'artifact':None,'run_metadata':None,'job_metadata':None,
        'workflow_binding':{**workflow,'source_commit':None},**expected}
    save('binding.pending.json',pending)
    original=BASE.read_text()
    assert pin(BASE)['sha256']=='a60d36150712c382e835c3404b1b99ab40fe519acad2d1c103384f71eb0bf711'
    reader=replace_once(original,'One original prior11 artifact intake; no proof commands or gate imports.',
        'One original clock0100111000 artifact intake; no proof commands or gate imports.')
    reader=replace_once(reader,'import hashlib,json,re,shutil,stat,zipfile','import argparse,hashlib,json,re,shutil,stat,zipfile')
    old_header='''ROOT=Path(__file__).resolve().parent
META=json.loads((ROOT/"intake_metadata.json").read_text())
ZIP=ROOT/"prior11-original-51672522868.zip"
OUT=ROOT/"intake"
assert not OUT.exists(),"Intake already exists; do not repeat"
OUT.mkdir()'''
    new_header='''ROOT=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--metadata",type=Path,required=True)
parser.add_argument("--zip",type=Path,required=True)
parser.add_argument("--output",type=Path,required=True)
args=parser.parse_args()
META_RAW=args.metadata.read_bytes();META=json.loads(META_RAW)
ZIP=args.zip.absolute();OUT=args.output.absolute()
assert not OUT.exists() and not OUT.is_symlink(),"Intake already exists; do not repeat"
assert not any(p.is_symlink() for p in OUT.parents),"Symlink output ancestor"
assert ZIP.is_file() and not ZIP.is_symlink(),"Original ZIP must be a regular file"
OUT.mkdir(parents=True)
(OUT/"binding.original.json").write_bytes(META_RAW)
EXPECTED=json.loads(r\'\'\'__EXPECTED__\'\'\')
EXPECTED_WORKFLOW=json.loads(r\'\'\'__WORKFLOW__\'\'\')
MAX_ZIP=512*1024**2
MAX_EXTRACTED=512*1024**2
MAX_MEMBERS=4096
MAX_MEMBER=128*1024**2
class IncompleteGate(Exception):pass'''.replace('__EXPECTED__',json.dumps(expected,separators=(',',':'))).replace('__WORKFLOW__',json.dumps(workflow,separators=(',',':')))
    reader=replace_once(reader,old_header,new_header)
    reader=replace_once(reader,'"gate_invocations":0,"accepted_targets":{},"native_acceptance":False,"errors":[]}',
        '"gate_invocations":0,"accepted_targets":{},"native_acceptance":False,"errors":[],\n         "reader_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),"binding_sha256":hashlib.sha256(META_RAW).hexdigest()}')
    metadata_checks='''def validate_metadata():
    check(META["schema"]=="p196-clock0100111000-original-artifact-binding-v1" and META["status"]=="ACTUAL_TERMINAL_RUN_BOUND","Actual metadata is pending")
    for key,value in EXPECTED.items():check(META[key]==value,"Frozen scope/control binding: "+key)
    source=META["source_commit"];run_id=META["workflow_run"];attempt=META["workflow_attempt"];job_id=META["workflow_job"]
    check(isinstance(source,str) and re.fullmatch(r"[0-9a-f]{40}",source) is not None,"Actual source commit")
    check(all(type(x) is int and x>0 for x in (run_id,attempt,job_id)) and attempt==1,"Actual run/job/attempt")
    check(META["workflow_binding"]=={**EXPECTED_WORKFLOW,"source_commit":source},"Actual source/workflow byte binding")
    run=META["run_metadata"];job=META["job_metadata"];artifact=META["artifact"]
    check(run["id"]==run_id and run["head_sha"]==source and run["run_attempt"]==attempt and
          run["head_branch"]=="research/serotine5-rank-certificate" and run["path"]==EXPECTED_WORKFLOW["path"],"Provider run identity")
    check(run["status"]==job["status"]=="completed","Provider run/job must be terminal")
    check(job["id"]==job_id and job["run_id"]==run_id and job["run_attempt"]==attempt and job["head_sha"]==source,"Provider job identity")
    check(artifact["workflow_run"]["id"]==run_id and artifact["workflow_run"]["head_sha"]==source,"Provider artifact identity")
    check(artifact["name"]=="serotine5-clock0100111000-"+str(run_id)+"-"+str(attempt),"Exact artifact name/attempt")
    check(type(artifact["id"]) is int and artifact["id"]>0 and type(artifact["size_in_bytes"]) is int and 0<artifact["size_in_bytes"]<=MAX_ZIP,"Provider artifact ID/size")
    check(isinstance(artifact["digest"],str) and re.fullmatch(r"sha256:[0-9a-f]{64}",artifact["digest"]) is not None,"Provider digest")

def require_provider_success():
    if META["run_metadata"]["conclusion"]!="success" or META["job_metadata"]["conclusion"]!="success":
        raise IncompleteGate("Original workflow/job did not complete successfully")
    expected_steps=("Bind the finite source packet","Bind the accepted Foundation import without proof execution",
        "Build and bind the official pinned runtime","Run exactly three new native stages",
        "Preserve actual controls receipts logs and object bytes","Upload original evidence on every outcome")
    steps=META["job_metadata"]["steps"]
    for name in expected_steps:
        found=[step for step in steps if step["name"]==name]
        if not (len(found)==1 and found[0]["status"]=="completed" and found[0]["conclusion"]=="success"):
            raise IncompleteGate("Original stage did not pass: "+name)

try:
    validate_metadata()
    artifact=META["artifact"]'''
    reader=replace_once(reader,'try:\n    artifact=META["artifact"]',metadata_checks)
    reader=replace_once(reader,'    data=ZIP.read_bytes()',
        '    check(ZIP.stat().st_size==artifact["size_in_bytes"],"Bounded original ZIP size")\n    data=ZIP.read_bytes()')
    reader=replace_once(reader,'    receipt.update(archive_sha256=digest(data),archive_bytes=len(data),artifact_id=artifact["id"])',
        '    (OUT/"original.zip").write_bytes(data)\n    receipt.update(archive_sha256=digest(data),archive_bytes=len(data),artifact_id=artifact["id"],\n                   source_commit=META["source_commit"],workflow_run=META["workflow_run"],workflow_job=META["workflow_job"],workflow_attempt=META["workflow_attempt"])')
    reader=replace_once(reader,'        infos=archive.infolist()',
        '        infos=archive.infolist()\n        check(len(infos)<=MAX_MEMBERS and sum(x.file_size for x in infos)<=MAX_EXTRACTED,"Bounded ZIP expansion")')
    reader=replace_once(reader,'            if item.is_dir():continue\n            body=archive.read(item);dest=extracted.joinpath(*p.parts)',
        '            check(0<=item.file_size<=MAX_MEMBER,"Bounded ZIP member")\n            if item.is_dir():continue\n            check(mode!=stat.S_IFDIR,"ZIP member type mismatch")\n            body=archive.read(item);check(len(body)==item.file_size,"ZIP member byte count");dest=extracted.joinpath(*p.parts)')
    reader=replace_once(reader,'    receipt["original_member_count"]=len(members)',
        '''    receipt["original_member_count"]=len(members)
    for name in ("artifact_provenance.json","preflight/result.json","proof/result.json"):
        if name in members:receipt.setdefault("observed_original_documents",{})[name]=js(name)
    if "proof/result.json" in members:
        observed=js("proof/result.json")
        receipt["observed_original_status"]=observed.get("status")
        receipt["observed_original_records"]=observed.get("records",[])
        receipt["observed_reported_accepted_targets"]=observed.get("accepted_targets",{})
        receipt["observed_original_errors"]=observed.get("errors",[])
    require_provider_success()''')
    reader=replace_once(reader,'check(str(provenance["workflow_attempt"])=="1","Original attempt")',
        'check(str(provenance["workflow_attempt"])==str(META["workflow_attempt"]),"Original attempt")')
    reader=replace_once(reader,'    for name,pin in inputs["control_files"].items():',
        '    check(inputs["schema"]=="r93-archival-inputs-v1" and inputs["control_files"]==EXPECTED["expected_control_files"],"Exact control set")\n    for name,pin in inputs["control_files"].items():')
    reader=replace_once(reader,'    check(raw("checkout-controls/inputs.json")==raw("proof/controls/inputs.json"),"Copied input identity")',
        '    check(raw("checkout-controls/inputs.json")==raw("proof/controls/inputs.json")==raw("preflight/controls/inputs.json"),"Copied input identity")\n    check(members["checkout-controls/accepted_inputs.json"]==EXPECTED["expected_accepted_manifest"],"Exact accepted manifest")\n    check(raw("checkout-controls/accepted_inputs.json")==raw("proof/controls/accepted_inputs.json")==raw("preflight/controls/accepted_inputs.json"),"Accepted manifest copies")\n    for phase in ("preflight","proof"):\n        for name in ("strict_gate.py","lean_source.py"):\n            check(raw(phase+"/controls/"+name)==raw("checkout-controls/"+name),"Executed control copy")')
    reader=replace_once(reader,'result["native_proof_invocations"]==6 and len(result["records"])==6','result["native_proof_invocations"]==3 and len(result["records"])==3')
    reader=replace_once(reader,'result["expected_endpoint_count"]==4','result["expected_endpoint_count"]==2')
    reader=replace_once(reader,'original_receipt="d9b015e6b58fcb8f48b3b1677c2a6cbb1d71a4f7"','original_receipt="fe957dc781a172e73ced728f21e2f10a62d5a337"')
    reader=replace_once(reader,'    check(len(original_bound)==1,"Exact original accepted receipt bytes")',
        '''    check(len(original_bound)==1,"Exact original accepted receipt bytes")
    canonical=js(original_bound[0])
    check(digest(raw(original_bound[0]))=="8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d","Original canonical report SHA")
    check(canonical["status"]=="passed" and canonical["errors"]==[] and
          canonical["source_commit"]=="92af573a93dc23479019fd189ca711318fb086a1" and
          canonical["toolchain"]=="leanprover/lean4:v4.19.0","Original Foundation acceptance")
    check(all(canonical["phases"][phase]["status"]=="passed" for phase in ("rules","build","kernel_replay","axioms")) and
          canonical["phases"]["kernel_replay"]["incomplete_count"]==0,"Original complete canonical gate")
    check(canonical["verification_script_sha256"]=="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9" and
          canonical["verification_support_sha256"]["lean_source.py"]=="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","Original verifier binding")
    check(set(canonical["allowed_axioms"])=={"propext","Classical.choice","Quot.sound"},"Original axiom policy")''')
    reader=replace_once(reader,'            else:check(bound["accepted_key"] is None,"Unexpected synthetic accepted key")',
        '''                key=digest(b"leanprover/lean4:v4.19.0"+raw(stem+".olean")+raw(stem+".trace"))
                check(key==expected["accepted_key"]==canonical["phases"]["kernel_replay"]["accepted_module_keys"][module],"Copied original Foundation key")
                check(canonical["source_modules_sha256"][module]==expected["source_sha256"],"Original Foundation source")
            else:check(bound["accepted_key"] is None,"Unexpected synthetic accepted key")''')
    reader=replace_once(reader,'"Exact two-target four-endpoint scope"','"Exact one-target two-endpoint scope"')
    start=reader.index('    receipt.update(status="ORIGINAL_PRIOR11_FOUR_ENDPOINTS_ACCEPTED"')
    end=reader.index('except BaseException as error:',start)
    verdict='''    for phase in ("preflight","proof"):
        expected_traces={phase+"/work/"+n.replace(".","/")+".trace" for n in META["expected_imports"]}
        actual_traces={n for n in members if n.startswith(phase+"/work/") and n.endswith(".trace")}
        check(actual_traces==expected_traces,"Only authentic Foundation traces are permitted")
        expected_sources={phase+"/work/"+n.replace(".","/")+".lean" for n in set(META["expected_imports"])|set(accepted)}
        actual_sources={n for n in members if n.startswith(phase+"/work/") and n.endswith(".lean")}
        check(actual_sources==expected_sources,"Exact bound source set")
    accepted_status="ORIGINAL_CLOCK0100111000_TWO_ENDPOINTS_ACCEPTED"
    save(OUT/"accepted_targets.json",{"schema":1,"status":accepted_status,"source_commit":META["source_commit"],
         "workflow_run":META["workflow_run"],"workflow_attempt":META["workflow_attempt"],"workflow_job":META["workflow_job"],
         "artifact_id":artifact["id"],"original_archive_sha256":digest(data),
         "original_result":members["proof/result.json"],"modules":accepted,"passive_imports":result["imports"]})
    receipt.update(status=accepted_status,native_acceptance=True,
                   source_commit=META["source_commit"],workflow_run=META["workflow_run"],workflow_job=META["workflow_job"],
                   workflow_attempt=META["workflow_attempt"],new_targets=1,new_endpoints=2,original_native_stages=3,
                   old_dependency_builds=0,old_dependency_replays=0,
                   original_result_member="proof/result.json",original_result_sha256=members["proof/result.json"]["sha256"],
                   accepted_targets=accepted,passive_imports=result["imports"],p196_status="UNDECIDED",
                   original_foundation_report_git_blob=original_receipt,passive_import_count=1)
'''
    reader=reader[:start]+verdict+reader[end:]
    reader=replace_once(reader,'except BaseException as error:\n    receipt.update(status="REJECTED",native_acceptance=False,accepted_targets={})',
        'except IncompleteGate as error:\n    receipt.update(status="ORIGINAL_GATE_RETAINED_UNACCEPTED",native_acceptance=False,accepted_targets={})\n    receipt["errors"].append({"type":type(error).__name__,"message":str(error)})\nexcept BaseException as error:\n    receipt.update(status="REJECTED",native_acceptance=False,accepted_targets={})')
    ast.parse(reader)
    with (OUT/'intake_original_artifact.py').open('x') as stream:stream.write(reader)
    patch=''.join(difflib.unified_diff(original.splitlines(keepends=True),reader.splitlines(keepends=True),
        fromfile='accepted-5ff840/intake_original_artifact.py',tofile='clock0100111000/intake_original_artifact.py'))
    with (OUT/'reader_delta.patch').open('x') as stream:stream.write(patch)
    native_start='    runtime=js("runtime/runtime-receipt.json")'
    native_end='    check(set(result["accepted_targets"])==set(accepted) and set(result["axioms"])==set(all_endpoints),'
    assert original[original.index(native_start):original.index(native_end)]==reader[reader.index(native_start):reader.index(native_end)]
    freeze={'schema':1,'status':'SOURCE_ONLY_READER_PREPARED_ACTUAL_RUN_PENDING',
        'baseline_reader':{'path':str(BASE),**pin(BASE)},'reviewed_mathematical_source_checkpoint':'6e3961ef15f2e9bbc4b9f1f793b062e46cbe37d2',
        'reader':pin(OUT/'intake_original_artifact.py'),'pending_binding':pin(OUT/'binding.pending.json'),
        'delta':pin(OUT/'reader_delta.patch'),'preparer':pin(Path(__file__)),
        'frozen_gate_files':{name:pin(GATE/name) for name in ['strict_gate.py','inputs.json','accepted_inputs.json','runtime_setup.sh','workflow.yml','independent_scope_review.json']},
        'scope':{'new_modules':1,'full_literal_endpoints':2,'original_native_stages':3,'passive_imports':1},
        'runtime_and_per_target_stage_audit_logic_byte_identical_to_baseline':True,
        'actual_source_commit':None,'actual_run':None,'actual_job':None,'actual_artifact':None,
        'source_ast_parse_passed':True,'reader_executions':0,'synthetic_fixtures':0,'artifact_downloads':0,
        'old_intake_repeats':0,'native_calls':0,'remote_mutations':0,'failed60f_intake_unchanged':True,
        'expected_outcome':'Every original member is retained; a partial/failed gate or any metadata/evidence mismatch leaves acceptance false.'}
    save('source_freeze.json',freeze)
    print(json.dumps({'status':freeze['status'],'reader':freeze['reader'],'freeze':pin(OUT/'source_freeze.json'),
        'binding':freeze['pending_binding'],'delta':freeze['delta'],'reader_executions':0,'native_calls':0},sort_keys=True))

if __name__=='__main__':
    main()
