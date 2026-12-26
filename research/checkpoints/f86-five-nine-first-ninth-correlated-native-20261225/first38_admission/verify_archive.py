import hashlib, io, json, re, stat, sys, zipfile
from pathlib import Path, PurePosixPath
root=Path(sys.argv[1]); checks=[]
def ck(name,value):
    checks.append({"name":name,"pass":bool(value)})
def sha(b): return hashlib.sha256(b).hexdigest()
def js(name): return json.loads((root/name).read_text())
meta=js("INPUTS.json")
outer=Path(meta["original_zip"]).read_bytes()
ck("exact saved original outer",len(outer)==22269049 and sha(outer)=="69944fd931418d64b60700f4db9cb05a88f3fcd822030e620d09a0e158885c55")
with zipfile.ZipFile(io.BytesIO(outer)) as z:
    ck("outer CRC",z.testzip() is None)
    ns=[x.filename for x in z.infolist() if not x.is_dir()]
    ck("one original inner archive",ns==["r64-five-nine-eighth-first-native-evidence.zip"])
    inner=z.read("r64-five-nine-eighth-first-native-evidence.zip")
ck("exact original inner",len(inner)==22642476 and sha(inner)=="10e233188b84cb0352042c31158844629bf31d6c8b32c13ca48d767ffea0a37f")
with zipfile.ZipFile(io.BytesIO(inner)) as z:
    names=z.namelist()
    ck("1244 unique safe regular members",len(names)==1244 and len(set(names))==1244 and all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and not z.getinfo(n).is_dir() and stat.S_IFMT(z.getinfo(n).external_attr>>16) in (0,stat.S_IFREG) for n in names))
    ck("all inner CRCs",z.testzip() is None)
    manifest=json.loads(z.read("r64-five-nine-eighth-first-native-export-manifest.json"))
    ck("1243 exact payload census",len(manifest["members"])==1243 and set(manifest["members"])==set(names)-{"r64-five-nine-eighth-first-native-export-manifest.json"})
    for name,expected in manifest["members"].items():
        raw=z.read(name)
        ck("payload "+name,len(raw)==expected["bytes"] and sha(raw)==expected["sha256"])
    base="r64-five-nine-eighth-first-native/"
    boot="r64-five-nine-eighth-first-bootstrap/"
    stem="OuterElevenFiveNineEighthFirstSupport"
    module="P196.Actual196NongrowthAdjacency."+stem
    endpoint=module+".actual196_0001000_eleven_five_nine_eighth_first_support"
    source=z.read(base+"lean/P196/Actual196NongrowthAdjacency/"+stem+".lean")
    audit=z.read(base+"lean/Audits/"+stem+".lean")
    obj=z.read(base+"objects/P196/Actual196NongrowthAdjacency/"+stem+".olean")
    run_raw=z.read(base+"evidence/run.json"); run=json.loads(run_raw)
    pins=json.loads(z.read(boot+"gate_pins.json"))
    wf=z.read(boot+"WORKFLOW.yml"); controller=z.read(boot+"run_gate.py")
    ck("exact original source",len(source)==20353 and sha(source)=="c0875e6205c92e08a24e75e7827240308461e07403b71deef7a95d0ef46db30b")
    ck("exact expanded original audit",len(audit)==2197 and sha(audit)=="e928f61062615c34828aefea07c810e5befb946ccde7be47a3e8bb0a1b270dc3")
    ck("exact raw original object",len(obj)==1175304 and sha(obj)=="607446be338b8d0f4928b34b1b86bb91f1e2a38f625de51068424dc7167de6eb")
    ck("complete original source type",meta["full_type"]["source_type"] in source.decode())
    ck("complete literal full19/16 audit",audit.decode()==meta["full_type"]["full_audit"] and meta["full_type"]["original_binders"]==19 and meta["full_type"]["original_premises"]==16)
    ck("original enabled pins and scope",pins["enabled"] is True and pins["new_scope"]=={"accepted_inputs":38,"new_modules":1,"new_endpoints":1,"native_stages":3})
    ck("original resource limits",pins["limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864})
    ck("all1052 original pins",len(pins["files"])==1052 and all(sha(z.read(boot+n))==h for n,h in pins["files"].items()))
    ck("original reviewed workflow and controller",sha(wf)=="58de38a9cbc660efef0c2cf8a09db4ea4cded4a158ff7c20f5a35cbdacc22092" and sha(controller)=="4f61b047a110e23743964d109e18ea16d2807384138637cff46ea0e5a1ccbc78")
    clauses=meta["clauses"]
    ck("complete original workflow matches independent clause record",wf.decode()==clauses["workflow"])
    ck("original fail-closed guard and stage clauses",clauses["controller_postcheck"] in controller.decode() and clauses["controller_stage_and_acceptance"] in controller.decode())
    w=wf.decode()
    ck("archive sealed before optional byte projection",w.index("with zipfile.ZipFile(out,'w'")<w.index("# Read-only byte projection after the original archive has been sealed.") and "# Projection failure never changes the sealed artifact or native acceptance." in w)
    ck("native original success",run["status"]=="passed" and len(run["targets"])==1 and len(run["stages"])==3 and run["native_processes_started"]==3 and run["native_launch_attempts"]==3)
    ck("no old proofs or canonical changes",run["old_source_compilations"]==run["old_replays"]==run["canonical_key_updates"]==0 and run["canonical_activation"] is False)
    ck("original three stages",[(s["stage"],s["returncode"],s["status"]) for s in run["stages"]]==[("compile",0,"passed"),("official_replay",0,"passed"),("imported_audit",0,"passed")])
    for s in run["stages"]:
        raw=z.read(base+"evidence/"+s["log"])
        ck(s["stage"]+" exact original log",sha(raw)==s["log_sha256"])
        post=s["postcheck"]
        ck(s["stage"]+" same raw object",list(post["new_object_hashes"].values())==[sha(obj)] and post["status"]=="passed")
        ck(s["stage"]+" original38/37/36/35 frozen",all(post[k]["status"]=="passed" and post[k]["count"]==n for k,n in [("restored_objects",38),("original37_objects",37),("original36_objects",36),("original35_objects",35)]))
        ck(s["stage"]+" all source link mode guards",post["accepted_import_count"]==38 and post["actual_link_count"]==38 and post["failures"]==[] and post["mode_failures"]==[])
        rt=post["runtime"]
        ck(s["stage"]+"5151 runtime record guards",rt["status"]=="passed" and rt["actual_entries"]==5151 and rt["missing"]==rt["extra"]==rt["changed"]==[] and rt["expected_records_sha256"]==rt["actual_records_sha256"])
    target=run["targets"][0]
    ck("exact original source audit object and nulls",target["module"]==module and target["source_sha256"]==sha(source) and target["audit_sha256"]==sha(audit) and target["object_sha256"]==sha(obj) and target["trace_sha256"] is None and target["canonical_replay_key"] is None)
    ck("only allowed endpoint axioms",target["endpoint_axioms"]=={endpoint:["propext","Classical.choice","Quot.sound"]})
    fresh=meta["fresh_run"]; jobs=meta["fresh_jobs"]["jobs"]; art=meta["fresh_artifacts"]["artifacts"]
    ck("fresh provider exact run binding",fresh["id"]==51887010101 and fresh["head_sha"]=="188a5fc064a456c1c590a251c95052ea7e8745ca" and fresh["run_attempt"]==1 and fresh["event"]=="push" and fresh["head_branch"]=="research/f86-five-nine-eighth-first-simp-repair-native-20261225" and fresh["status"]=="completed" and fresh["conclusion"]=="success")
    ck("fresh provider exact job binding",len(jobs)==1 and jobs[0]["id"]==160419422407 and jobs[0]["run_id"]==fresh["id"] and jobs[0]["status"]=="completed" and jobs[0]["conclusion"]=="success")
    matches=[a for a in art if a["id"]==17887694873]
    ck("fresh provider exact saved archive binding",len(matches)==1 and matches[0]["size_in_bytes"]==len(outer) and matches[0]["workflow_run"]["id"]==fresh["id"] and matches[0]["workflow_run"]["head_sha"]==fresh["head_sha"])
    extracted={"run":run,"original_run_bytes":len(run_raw),"original_run_sha256":sha(run_raw),"source_sha256":sha(source),"audit_sha256":sha(audit),"object_sha256":sha(obj),"endpoint":endpoint}
result={"schema":1,"status":"PASS_ORIGINAL_SEALED_ARCHIVE_PROOF_EVIDENCE" if all(x["pass"] for x in checks) else "BLOCKED","checks":checks,"check_count":len(checks),"failed":[x for x in checks if not x["pass"]],"extracted":extracted,"qualification":{"original_job_console":"UNRECOVERED","original_provider_metadata":"UNRECOVERED","fresh_metadata":"New read-only observations, not lost original metadata.","old_runtime_import_roots":"Original recorded guards and fail-closed code verified; no new physical rehash claimed.","Lean_runs":0,"checker_runs":0,"controller_runs":0,"original_content_reacquisitions":0}}
(root/"ROOT_ARCHIVE_VERIFICATION.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"checks":len(checks),"failed":result["failed"]}))
sys.exit(0 if not result["failed"] else 1)
