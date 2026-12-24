#!/usr/bin/env python3
"""Bind an already validated original cache carrier into the held gate; zero proof actions."""
from pathlib import Path
import argparse,hashlib,json,re,tarfile
ROOT=Path(__file__).resolve().parent
REPORT_SHA="8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
SOURCE="92af573a93dc23479019fd189ca711318fb086a1"
HOLD_SHA256={
    "inputs.json":"6337e4d78488383b52eb2538b98754595d410784b2face484f5afef61cc5fa41",
    "accepted_inputs.json":"b9923476d1e5aa7f30196942a134fc38189bc432bef05ca60a2af55a76da419c",
    "workflow.yml":"5deb7e54fdf4aa9c4f29c7f289e86a4641e0faad4786b6f8ef6b7a63096a58e4",
    "preparation_plan.json":"029ab43645bb5fb3f0c962fa865c9d93438c55882ac74008e318ad5bcccdd573",
}
def need(ok,message):
    if not ok:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def raw_file(path):
    need(path.is_file() and not path.is_symlink(),"Regular existing metadata required")
    return path.read_bytes()
def raw_json(path):
    raw=raw_file(path);return raw,json.loads(raw)
def encoded(doc):return (json.dumps(doc,indent=2)+"\n").encode()
def replace_file(path,raw):
    temporary=path.with_name(path.name+".binding-pending")
    with temporary.open("xb") as stream:stream.write(raw)
    temporary.replace(path)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--validated-intake",type=Path,required=True)
    parser.add_argument("--expected-intake-sha256",required=True,
                        help="Root-supplied SHA256 of the actual successful intake receipt")
    a=parser.parse_args();folder=a.validated_intake.absolute()
    need(re.fullmatch(r"[0-9a-f]{64}",a.expected_intake_sha256),"Exact expected intake SHA256 required")
    need(not (ROOT/"transport_binding_receipt.json").exists(),"Bindings already finalized; do not repeat")
    held_raw={name:raw_file(ROOT/name) for name in HOLD_SHA256}
    for name,expected_sha in HOLD_SHA256.items():
        need(sha(held_raw[name])==expected_sha,"Frozen HOLD identity changed: "+name)
    inputs=json.loads(held_raw["inputs.json"])
    accepted=json.loads(held_raw["accepted_inputs.json"])
    plan=json.loads(held_raw["preparation_plan.json"])
    receipt_raw=raw_file(folder/"intake_receipt.json")
    need(sha(receipt_raw)==a.expected_intake_sha256,"Actual intake receipt identity mismatch")
    receipt=json.loads(receipt_raw)
    manifest_raw,carrier_manifest=raw_json(folder/"carrier_manifest.json")
    need(receipt["status"]=="ORIGINAL_ACCEPTED_DEPENDENCY_TRANSPORT_VALIDATED" and
         receipt["historical_transport_validated"] is True and receipt["errors"]==[] and
         receipt["compiler_invocations"]==receipt["checker_invocations"]==receipt["gate_invocations"]==0,
         "Actual successful copy-only intake required")
    need(receipt["original_source_commit"]==SOURCE and receipt["original_report_sha256"]==REPORT_SHA and
         receipt["module_count"]==11 and receipt["old_dependency_builds"]==receipt["old_dependency_replays"]==0,
         "Original accepted provenance changed")
    need(carrier_manifest["schema"]=="p196-original-accepted-dependency-carrier-v1" and
         carrier_manifest["status"]=="HISTORICAL_ACCEPTED_BYTES_VALIDATED" and
         carrier_manifest["member_root"]=="payload" and carrier_manifest["original_source_commit"]==SOURCE and
         carrier_manifest["original_report_sha256"]==REPORT_SHA and
         carrier_manifest["modules"]==receipt["accepted_modules"],"Actual carrier manifest changed")
    archive_path=folder/receipt["carrier"]["path"]
    need(archive_path.parent==folder and archive_path.is_file() and not archive_path.is_symlink(),"Invalid carrier path")
    archive=archive_path.read_bytes()
    need(len(archive)==receipt["carrier"]["bytes"] and sha(archive)==receipt["carrier"]["sha256"],"Actual carrier bytes changed")
    with tarfile.open(archive_path,"r:gz") as tar:
        def member(name):
            entry=tar.getmember(name);need(entry.isfile(),"Referenced carrier member must be regular")
            return tar.extractfile(entry).read()
        need(member("carrier_manifest.json")==manifest_raw,"Carrier/external manifest mismatch")
        copy_raw=member(carrier_manifest["original_receipt"]);copy=json.loads(copy_raw)
        ledger_raw=member(carrier_manifest["original_cache_ledger"])
        report_raw=member(carrier_manifest["original_report"])
    need(copy["status"]=="ORIGINAL_ACCEPTED_CLOSURE_COPIED" and copy["accepted_transport"] is True and
         copy["accepted_modules"]==carrier_manifest["modules"] and copy["errors"]==[] and
         sha(report_raw)==REPORT_SHA and re.fullmatch(r"[0-9a-f]{64}",copy["inputs_sha256"]),
         "Original copy receipt is unaccepted or mismatched")
    need(inputs["preparation_status"]==accepted["preparation_status"]==
         "PREPARATION_HOLD_ORIGINAL_PADDED_TRANSPORT_PENDING","Only held inputs may be completed")
    need(inputs["expected_new_modules"]==3 and inputs["expected_new_endpoints"]==5 and
         inputs["expected_new_native_stages"]==9 and inputs["expected_passive_imports"]==12,"Fixed scope changed")
    expected={m:r for m,r in plan["passive_imports"].items() if m in carrier_manifest["modules"]}
    need(len(expected)==11 and set(expected)==set(carrier_manifest["modules"]),"Historical module set changed")
    for module,pin in expected.items():
        old=carrier_manifest["modules"][module];stem=module.replace(".","/")
        need(old["source"]["sha256"]==pin["source_sha256"] and old["source"]["bytes"]==pin["source_bytes"] and
             old["accepted_key"]==pin["accepted_key"] and old["imports"]==pin["imports"],"Original source/key/import binding changed")
        for kind,ext,prefix in (("source",".lean","sources"),("object",".olean","objects"),("trace",".trace","objects")):
            need(old[kind]["path"]==prefix+"/"+stem+ext,"Original module member path changed")
            need(type(old[kind]["bytes"]) is int and old[kind]["bytes"]>0 and
                 re.fullmatch(r"[0-9a-f]{64}",old[kind]["sha256"]),"Missing actual original tuple")
    copy_pin={"carrier":"padded","member":carrier_manifest["original_receipt"],"bytes":len(copy_raw),"sha256":sha(copy_raw)}
    ledger_pin={"carrier":"padded","member":carrier_manifest["original_cache_ledger"],"bytes":len(ledger_raw),"sha256":sha(ledger_raw)}
    for row in accepted["modules"]:
        module=row["module"]
        if module not in expected:continue
        old=carrier_manifest["modules"][module]
        for kind in ("source","object","trace"):
            row[kind]={"carrier":"padded","member":"payload/"+old[kind]["path"],
                       "bytes":old[kind]["bytes"],"sha256":old[kind]["sha256"]}
        row["evidence"][1]["file"]=copy_pin
        row["evidence"][2]["file"]=ledger_pin
        for check in row["evidence"][1]["assertions"]:
            if check["pointer"].endswith("/object/sha256"):check["equals"]=old["object"]["sha256"]
            if check["pointer"].endswith("/trace/sha256"):check["equals"]=old["trace"]["sha256"]
    accepted["preparation_status"]="READY";accepted_new=encoded(accepted)
    inputs["preparation_status"]="READY"
    inputs["carriers"]["padded"]["bytes"]=len(archive);inputs["carriers"]["padded"]["sha256"]=sha(archive)
    inputs["padded_copy_receipt"]=copy_pin;inputs["padded_cache_ledger"]=ledger_pin
    inputs["padded_export_inputs_sha256"]=copy["inputs_sha256"]
    inputs["import_manifests"][0].update(bytes=len(accepted_new),sha256=sha(accepted_new))
    inputs_new=encoded(inputs)
    workflow=held_raw["workflow.yml"].decode()
    workflow_new,count=re.subn(r"      INPUTS_SHA256: [0-9a-f]{64}","      INPUTS_SHA256: "+sha(inputs_new),workflow)
    need(count==1,"Exactly one workflow input pin required")
    relative=Path(inputs["carriers"]["padded"]["path"]).relative_to(plan["repository_packet_path"])
    need(not relative.is_absolute() and ".." not in relative.parts,"Carrier destination must remain inside the packet")
    for name,original_raw in held_raw.items():
        need(raw_file(ROOT/name)==original_raw,"Frozen HOLD changed before binding: "+name)
    destination=ROOT/relative;destination.parent.mkdir(parents=True,exist_ok=True)
    need(not destination.exists(),"Old carrier already copied")
    with destination.open("xb") as stream:stream.write(archive)
    evidence=ROOT/"transport_evidence";evidence.mkdir()
    for name,raw in (("validated_intake_receipt.json",receipt_raw),("carrier_manifest.json",manifest_raw)):
        (evidence/name).write_bytes(raw)
    replace_file(ROOT/"accepted_inputs.json",accepted_new)
    replace_file(ROOT/"inputs.json",inputs_new)
    replace_file(ROOT/"workflow.yml",workflow_new.encode())
    result={"schema":1,"status":"ACTUAL_TRANSPORT_BOUND_PENDING_FINAL_INDEPENDENT_REVIEW",
      "expected_intake_receipt_sha256":a.expected_intake_sha256,
      "validated_intake_receipt_sha256":sha(receipt_raw),"carrier_manifest_sha256":sha(manifest_raw),
      "original_hold_file_sha256":HOLD_SHA256,
      "historical_hold_ready_packet_sha256":"25c9e11511fe91e23712f00e94d2075f9882f32ec723ca87ae91e1d20e027269",
      "carrier":{"bytes":len(archive),"sha256":sha(archive)},"actual_exporter_inputs_sha256":copy["inputs_sha256"],
      "accepted_manifest_sha256":sha(accepted_new),"inputs_sha256":sha(inputs_new),
      "workflow_sha256":sha(workflow_new.encode()),"new_modules":3,"new_endpoints":5,"new_native_stages":9,
      "passive_imports":12,"original_proof_intakes_repeated":0,"gate_invocations":0,
      "compiler_invocations":0,"checker_invocations":0,"lean_source_edits":0,"git_actions":0}
    (ROOT/"transport_binding_receipt.json").write_bytes(encoded(result))
    print(json.dumps(result))
if __name__=="__main__":main()
