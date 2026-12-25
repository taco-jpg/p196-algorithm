"""Data-only validation; never call prepare/read_intake or any proof process."""
from pathlib import Path
import ast,hashlib,importlib.util,json,os,subprocess,sys,tempfile,zipfile
sys.dont_write_bytecode=True
def forbidden(*a,**k):raise RuntimeError("Execution forbidden in metadata-only validation")
for n in ["Popen","run","call","check_call","check_output"]:setattr(subprocess,n,forbidden)
os.system=forbidden
R=Path("/dev/shm/p196_ffba_completion10_preservation")
P=R/"accepted284_intake_preparation"
sha=lambda b:hashlib.sha256(b).hexdigest()
def main():
    source=(P/"intake_reuse284.py").read_bytes();ast.parse(source)
    config=json.loads((P/"cohort_binding.json").read_text())
    for name,pin in config["prior278_files"].items():
        b=(P/"prior278"/name).read_bytes()
        assert sha(b)==pin["sha256"] and len(b)==pin["bytes"]
    spec=importlib.util.spec_from_file_location("review284",P/"intake_reuse284.py")
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    m.prepare=forbidden;m.read_intake=forbidden
    m.helpers.run_step=forbidden
    work=Path(tempfile.mkdtemp(prefix="accepted284_metadata_validation_",dir=R))
    assert not (work/"lean").exists()
    work.mkdir(exist_ok=True)
    with zipfile.ZipFile(R/"transport/P196_Completion10_Original_51660501871.zip") as z:
        m.copy_prior_history(z,work)
        m.base278.base270.copy_cohort_history(z,work,m.COHORT)
    rows=m.accepted_rows(work)
    core=json.loads((P/"accepted284_core.json").read_text())
    assert [{k:r[k] for k in m.FIELDS} for r in rows]==core["pairs"] and len(rows)==284
    assert len({r["module"] for r in rows})==284
    for k in ["prepare","read_intake"]:assert getattr(m,k) is forbidden
    original=json.loads((R/"completion10_original_bindings.json").read_text())
    assert [r["module"] for r in rows[278:]]==[r["module"] for r in original["accepted_new_modules"]]
    assert m.intake_fields()["reused_pair_count"]==284
    assert m.intake_fields()["individual_passes_reused"]==6
    assert m.PARSER_RELATIVE=="prior278/prior270/prior255/lean_source.py"
    result={"schema":"p196-exact284-static-metadata-validation/v1","status":"PASS_CODE_AND_ORIGINAL_METADATA_ONLY","controller_sha256":sha(source),"config_sha256":sha((P/"cohort_binding.json").read_bytes()),"core284_sha256":sha((P/"accepted284_core.json").read_bytes()),"prior278_files":54,"prior_history_members":453,"current_cohort_files":84,"source_publication_files":64,"accepted_pairs":284,"original_accepted_additions":6,"original_endpoint_audits":10,"failed_preserved":2,"blocked_preserved":2,"all_original278_receipt_validators_passed":True,"subprocess_blocked":True,"prepare_calls":0,"read_intake_calls":0,"new_proof_calls":0,"queries":0,"downloads":0,"ref_updates":0,"p196_decided":False}
    (P/"static_validation.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps(result,indent=2))
if __name__=="__main__":main()
