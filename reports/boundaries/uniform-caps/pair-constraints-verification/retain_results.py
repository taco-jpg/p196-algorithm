#!/usr/bin/env python3
"""Retain exact selected pairs only after the unchanged canonical gate accepts."""
import hashlib,json,os,pathlib,re,shutil
R=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
G=pathlib.Path(os.environ["RUNNER_TEMP"]).resolve()/"aaec-canonical-pair-evidence"
gate=G/"changed_gate"
def digest(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def write(name,obj):(G/name).write_text(json.dumps(obj,indent=2,sort_keys=True)+"\n")
if not (gate/"receipt.json").exists() or not (gate/"verification_report.json").exists():
    write("ACCEPTED_PAIRS.json",{"status":"NO_GATE_ACCEPTANCE_OBSERVED","accepted_pairs":[]})
    raise SystemExit(0)
receipt=json.loads((gate/"receipt.json").read_bytes())
report=json.loads((gate/"verification_report.json").read_bytes())
accepted=receipt.get("status")=="PASS" and receipt.get("native_returncode")==0
accepted=accepted and report.get("status")=="passed" and report.get("mode")=="changed" and not report.get("errors")
accepted=accepted and all(report.get("phases",{}).get(p,{}).get("status")=="passed" for p in ("rules","build","kernel_replay","axioms"))
accepted=accepted and report.get("phases",{}).get("kernel_replay",{}).get("incomplete_count")==0
assert receipt.get("verification_report_sha256")==digest(gate/"verification_report.json")
if not accepted:
    write("ACCEPTED_PAIRS.json",{"status":"FAILED_OR_INCOMPLETE_GATE","accepted_pairs":[],
      "actual_receipt_sha256":digest(gate/"receipt.json"),"official_report_sha256":digest(gate/"verification_report.json")})
    raise SystemExit(0)
M=json.loads((R/"reports/research/AAECCanonicalPairGate/manifest.json").read_bytes())
assert sorted(report.get("requested_build_modules",[]))==M["expected_build_modules"]
assert report.get("requested_audit_projects")==["UniformCapPairConstraints"]
assert report.get("phases",{}).get("axioms",{}).get("endpoint_entries_checked")==15
rows=[];total=0
for module in report["requested_build_modules"]:
    assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",module),module
    rel=pathlib.Path(*module.split("."))
    source=R/"lean"/rel.with_suffix(".lean")
    obj=R/"lean/.lake/build/lib/lean"/rel.with_suffix(".olean")
    assert source.is_file() and obj.is_file(),module
    assert module in report["phases"]["kernel_replay"]["accepted_module_keys"],module
    records={}
    for kind,p in [("source",source),("object",obj)]:
        size=p.stat().st_size
        assert size<=16*1024**2,(module,kind,"per-file retention bound")
        total+=size
        assert total<=128*1024**2,"selected-pair retention bound"
        target=G/"accepted_pairs"/kind/rel.with_suffix(p.suffix)
        target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,target)
        assert digest(target)==digest(p)
        records[kind]={"path":str(target.relative_to(G)),"sha256":digest(p),"bytes":size}
    rows.append({"module":module,**records})
write("ACCEPTED_PAIRS.json",{"status":"ACTUAL_CANONICAL_CHANGED_GATE_PASS",
 "source_commit":report["source_commit"],"actual_receipt_sha256":digest(gate/"receipt.json"),
 "official_report_sha256":digest(gate/"verification_report.json"),
 "compiler_sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
 "checker_sha256":"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
 "accepted_pairs":rows,"total_retained_bytes":total,
 "qualification":"Only report-selected pairs are retained. The full official report and genuine Lake cache retain context; this is not a fabricated standalone import cache.",
 "whole_repository_build_claimed":False,"P196_decided":False})
print(json.dumps({"status":"ACTUAL_CHANGED_GATE_PASS","accepted_pairs":len(rows),
 "report_sha256":digest(gate/"verification_report.json")}),flush=True)
