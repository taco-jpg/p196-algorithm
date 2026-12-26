#!/usr/bin/env python3
"""Unexecuted preparation: original First38 data custody only; no project code is imported."""
from pathlib import Path, PurePosixPath
import ast, base64, hashlib, io, json, os, re, stat, sys, zipfile, zlib
BASE=Path("/home/agent/cap_first38_success_custody_0001/restored_original")
SAVED=Path("/workspace/scratch/f86b97150128/recovery_v132/first38/P196_First38_Simp_Original_51887010101.zip")
WORK=Path("/home/agent/cap_first38_success_custody_0001")
OUT=WORK/"packet_variant02"
HEAD="188a5fc064a456c1c590a251c95052ea7e8745ca"
BP="r64-five-nine-eighth-first-bootstrap/"
NP="r64-five-nine-eighth-first-native/"
MOD="P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport"
END=MOD+".actual196_0001000_eleven_five_nine_eighth_first_support"
REL=MOD.replace(".","/")
SOURCE="c0875e6205c92e08a24e75e7827240308461e07403b71deef7a95d0ef46db30b"
AUDIT="e928f61062615c34828aefea07c810e5befb946ccde7be47a3e8bb0a1b270dc3"
OBJECT="607446be338b8d0f4928b34b1b86bb91f1e2a38f625de51068424dc7167de6eb"
RUNTIME="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_RECORDS="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
checks=[]
pending=[]
def ck(label,ok,detail=None):
    checks.append({"check":label,"pass":bool(ok),**({"detail":detail} if detail is not None else {})})
    return bool(ok)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def pin(b):return {"bytes":len(b),"sha256":sha(b),"git_blob_sha1":git(b)}
def read(p):
    p=Path(p)
    if p.name=="TRANSFER_PRIVATE.json":raise RuntimeError("Forbidden private transfer metadata")
    return p.read_bytes()
def dump(n,v):
    p=OUT/n;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+"\n")
def fixed(b,n,h):return len(b)==n and sha(b)==h
def safe(n):
    p=PurePosixPath(n)
    return n and not p.is_absolute() and ".." not in p.parts and "\\" not in n and "\0" not in n and p.name!="TRANSFER_PRIVATE.json"
def main():
    OUT.mkdir(parents=True,exist_ok=True)
    auth=json.loads(read(WORK/"AUTHENTICATED_GIT_METADATA.json"))
    outer=read(SAVED)
    inner=read(BASE/"ORIGINAL_INNER.zip")
    log=read(BASE/"ORIGINAL_JOB.log") if (BASE/"ORIGINAL_JOB.log").is_file() else None
    ck("outer exact",fixed(outer,22269049,"69944fd931418d64b60700f4db9cb05a88f3fcd822030e620d09a0e158885c55"))
    ck("inner exact",fixed(inner,22642476,"10e233188b84cb0352042c31158844629bf31d6c8b32c13ca48d767ffea0a37f"))
    if log is not None:
        ck("job exact",fixed(log,2143332,"db93d0c60104588f5b73715828e3588a4bf50b0663adcd7bcdfe515301869b5f"))
    else:
        pending.append({"evidence":"ORIGINAL_JOB.log","bytes":2143332,"sha256":"db93d0c60104588f5b73715828e3588a4bf50b0663adcd7bcdfe515301869b5f","reason":"Not recovered in current attachment; no new provider request."})
    with zipfile.ZipFile(io.BytesIO(outer)) as z:
        ck("outer single member",z.namelist()==["r64-five-nine-eighth-first-native-evidence.zip"])
        ck("outer CRC",z.testzip() is None)
        ck("outer inner exact",z.read("r64-five-nine-eighth-first-native-evidence.zip")==inner)
    arc={};inventory={}
    with zipfile.ZipFile(io.BytesIO(inner)) as z:
        infos=z.infolist()
        ck("1244 unique inner names",len(infos)==len({x.filename for x in infos})==1244)
        ck("inner CRC",z.testzip() is None)
        for info in infos:
            n=info.filename
            if not ck("safe regular member "+n,safe(n) and not info.is_dir()):raise RuntimeError("Unsafe ZIP member")
            b=z.read(info);arc[n]=b
            mode=(info.external_attr>>16)&0o7777
            crc=f"{zlib.crc32(b)&0xffffffff:08x}"
            ck("ZIP CRC/size "+n,len(b)==info.file_size and crc==f"{info.CRC:08x}")
            ck("ZIP regular type "+n,((info.external_attr>>16)&0o170000) in (0,stat.S_IFREG))
            local=BASE/"original"/n
            ck("materialized bytes "+n,local.is_file() and not local.is_symlink() and read(local)==b)
            ck("materialized mode "+n,stat.S_IMODE(local.lstat().st_mode)==mode)
            inventory[n]={**pin(b),"crc32":crc,"original_zip_mode":mode,"local_lstat_mode":stat.S_IMODE(local.lstat().st_mode)}
    actual_local={p.relative_to(BASE/"original").as_posix() for p in (BASE/"original").rglob("*") if p.is_file() or p.is_symlink()}
    ck("materialized exact set",actual_local==set(arc))
    export_name="r64-five-nine-eighth-first-native-export-manifest.json"
    export=json.loads(arc[export_name])
    ck("1243 exported payloads",len(export["members"])==1243 and set(export["members"])==set(arc)-{export_name})
    for n,v in export["members"].items():ck("export member "+n,len(arc[n])==v["bytes"] and sha(arc[n])==v["sha256"])
    ck("export success complete",export["job_status"]=="success" and export["omitted_regular_files"]==[])
    ck("original physical runtime/import/cache omitted",all(export[k] is False for k in ["old_import_roots_exported","provider_cache_exported","runtime_binary_archive_exported"]))
    expected_objects={NP+"objects/"+REL+".olean",*export["preserved_input_objects"]}
    ck("only one new plus two preserved objects",len(export["allowed_new_objects"])==1 and len(export["preserved_input_objects"])==2 and {n for n in arc if n.endswith(".olean")}==expected_objects)
    frames=[];files=[];chunks=[];done=None
    if log is not None:
        frames=[]
        for line in log.decode().splitlines():
            m=re.match(r"^\S+Z P196_EVIDENCE_JSON (\{.*\})$",line)
            if m:frames.append(json.loads(m.group(1)))
        files=[v for v in frames if v["kind"]=="file"]
        chunks=[v for v in frames if v["kind"]=="chunk"]
        completes=[v for v in frames if v["kind"]=="complete"]
        ck("actual console9files69chunks1completion",len(frames)==79 and len(files)==9 and len(chunks)==69 and len(completes)==1 and len({v["path"] for v in files})==9)
        for f in files:
            n=f["path"];parts=sorted((c for c in chunks if c["path"]==n),key=lambda c:c["index"]);b=b""
            ck("chunk count "+n,len(parts)==f["chunks"])
            for i,c in enumerate(parts):
                p=base64.b64decode(c["base64"],validate=True)
                ck("chunk continuity "+n+":"+str(i),c["index"]==i and c["offset"]==len(b))
                ck("chunk exact "+n+":"+str(i),len(p)==c["bytes"] and sha(p)==c["sha256"])
                b+=p
            ck("projection whole bytes "+n,len(b)==f["bytes"] and sha(b)==f["sha256"] and arc[n]==b)
            ck("projection original CRC/mode "+n,f["crc32"]==inventory[n]["crc32"] and f["original_zip_mode"]==inventory[n]["original_zip_mode"])
        done=completes[0]
        ck("projection complete",len(done["files"])==len(done["expected_paths"])==9 and done["files"]==files and done["expected_paths"]==sorted(f["path"] for f in files) and done["missing_files"]==[] and done["transport_complete"] and done["all_expected_members_present"])
        ck("projection sealed original",done["original_inner_archive"]["bytes"]==len(inner) and done["original_inner_archive"]["sha256"]==sha(inner))
        ck("projection performed no native/acquisition",all(done[k]==0 for k in ["native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests"]) and done["native_acceptance_claimed"] is False)
        expected_projection={NP+"objects/"+REL+".olean",NP+"lean/"+REL+".lean",NP+"lean/Audits/OuterElevenFiveNineEighthFirstSupport.lean",NP+"evidence/run.json",export_name,"r64-five-nine-eighth-first-bootstrap.log"}
        expected_projection|={NP+"evidence/OuterElevenFiveNineEighthFirstSupport."+s+".log" for s in ["compile","official_replay","imported_audit"]}
        ck("exact nine projection paths",{f["path"] for f in files}==expected_projection)
    boot={n[len(BP):]:b for n,b in arc.items() if n.startswith(BP)}
    def bj(n):return json.loads(boot[n])
    gt=auth["packet_tree"];grows={r["path"]:r for r in gt["tree"] if r["type"]=="blob"}
    ck("actual head/parent",auth["actual_head"]["sha"]==HEAD and [x["sha"] for x in auth["actual_head"]["parents"]]==["0b4a47e0a74adbb11751cc83badb899c96661ca9"])
    chain=[("actual_head","root_tree",None),("root_tree","research_tree","research"),("research_tree","checkpoints_tree","checkpoints"),("checkpoints_tree","packet_tree","f86-five-nine-eighth-first-simp-repair-native-20261225"),("root_tree","github_tree",".github"),("github_tree","workflows_tree","workflows")]
    for a,b,p in chain:
        expected=auth[a]["commit"]["tree"]["sha"] if p is None else next(x["sha"] for x in auth[a]["tree"] if x["path"]==p)
        ck("authenticated Git hierarchy "+b,expected==auth[b]["sha"] and not auth[b].get("truncated",False))
    ck("1053 exact original bootstrap files",len(boot)==1053 and set(boot)==set(grows))
    bindings=[]
    for n,b in boot.items():
        g=grows[n];i=inventory[BP+n]
        ck("bootstrap Git body "+n,git(b)==g["sha"] and len(b)==g["size"])
        ck("bootstrap Git mode "+n,(int(g["mode"],8)&0o7777)==i["original_zip_mode"])
        bindings.append({"path":n,**pin(b),"git_mode":g["mode"],"original_zip_mode":i["original_zip_mode"]})
    wf=boot["WORKFLOW.yml"]
    wr=next(x for x in auth["workflows_tree"]["tree"] if x["path"]=="research-f86-five-nine-eighth-first-simp-repair-native-20261225.yml")
    ck("actual installed workflow exact",wf==auth["workflow_body"].encode() and git(wf)==wr["sha"] and len(wf)==wr["size"])
    pins=bj("gate_pins.json");review=bj("INDEPENDENT_CONTROL_REVIEW.json");req=bj("CONTROL_REVIEW_REQUIREMENTS.json")
    scope={"accepted_inputs":38,"new_modules":1,"new_endpoints":1,"native_stages":3}
    ck("activated exact scope",pins["enabled"] is True and pins["activation_blockers"]==[] and pins["new_scope"]==scope)
    ck("1052 complete operative pins",len(pins["files"])==1052 and set(pins["files"])==set(boot)-{"gate_pins.json"})
    for n,h in pins["files"].items():ck("operative full hash "+n,sha(boot[n])==h)
    ck("control review complete genuine origin",boot["INDEPENDENT_CONTROL_REVIEW.json"]==auth["control_review_origin"]["text"].encode())
    ck("control descriptor exactly two fields",pins["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":sha(boot["INDEPENDENT_CONTROL_REVIEW.json"])})
    ck("required control status/scope",review["status"]==req["required_status"] and review["approved_scope"]==req["approved_scope"]==scope)
    approved={n:h for n,h in pins["files"].items() if n!="INDEPENDENT_CONTROL_REVIEW.json"}
    ck("exact1051 immutable approvals",len(approved)==1051 and review["approved_immutable_input_sha256"]==approved)
    for key in ["approved_limits","approved_code_sha256","approved_workflow_sha256","approved_input_handoff_sha256","approved_operative_closure"]:ck("genuine review requirement "+key,review[key]==req[key])
    for n,h in review["approved_code_sha256"].items():ck("approved code "+n,sha(boot[n])==h)
    ck("approved active workflow/handoff",sha(wf)==review["approved_workflow_sha256"] and sha(boot["INPUTS38_HANDOFF.json"])==review["approved_input_handoff_sha256"])
    ck("operative closure exact",pins["closure"]==review["approved_operative_closure"] and pins["closure"]["sha256"]==sha(boot["accepted_imports.json"]))
    ck("exact stage resources",pins["limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864})
    claim=bj("ACTUAL_NATIVE_CLAIM.json");claim=claim.get("task",claim)
    ck("issued task/fence4 exact",claim==req["current_task_snapshot"] and claim["fence"]==pins["native_task_fence"]==4 and claim["agentNumber"]==64 and claim["owner"]=="bowen" and claim["taskId"]=="p196-r64-five-nine-eighth-first-native-38-1-1" and claim["resultEventId"] is None)
    sr=bj("source_reviews/SIMP_REPAIR_INDEPENDENT_SOURCE_REVIEW.json")
    ck("source review complete genuine origin",boot["source_reviews/SIMP_REPAIR_INDEPENDENT_SOURCE_REVIEW.json"]==auth["source_review_origin"]["text"].encode())
    ck("genuine source candidate/type",sr["schema"]==1 and sr["status"]=="PASS_UNCOMPILED" and sr["candidate"]["commit"]=="184a4cdbdb96d12c3e1b0526365ffed9d4c74ae3" and sr["original_binders"]==19 and sr["original_premises"]==16)
    source=arc[NP+"lean/"+REL+".lean"];audit=arc[NP+"lean/Audits/OuterElevenFiveNineEighthFirstSupport.lean"]
    ck("actual source exact20353/c087",fixed(source,20353,SOURCE) and source==boot["sources/OuterElevenFiveNineEighthFirstSupport.lean.txt"] and sr["source"]["sha256"]==SOURCE)
    ck("actual audit exact2197/e928",fixed(audit,2197,AUDIT) and audit==boot["audits/OuterElevenFiveNineEighthFirstSupport.lean.txt"] and sr["audit"]["sha256"]==AUDIT)
    ep=bj("ENDPOINTS.json")["endpoints"][0];ss=source.decode();aa=audit.decode()
    rawtype=ss.split("theorem "+END.split(".")[-1],1)[1].split(" := by",1)[0]
    ck("source full telescope",rawtype.strip()==ep["source_type"].strip()==sr["full_type"].strip())
    ck("expanded full audit type",aa.split("example",1)[1].split(" :=",1)[0].strip()==ep["literal_type"].strip()==sr["literal_expanded_audit_type"].strip())
    ck("complete literal audit",aa==ep["full_literal_audit"]==sr["full_audit_text"])
    ck("only accepted source import",re.findall(r"^import\s+(\S+)",ss,re.M)==["P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport"] and re.findall(r"^import\s+(\S+)",aa,re.M)==[MOD])
    ck("no admissions in actual source",re.search(r"\b(sorry|admit|native_decide|axiom)\b",re.sub(r"/-.*?-/", "",ss,flags=re.S)) is None)
    ck("audit full argument application",END+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hFifth hSixth" in aa)
    failure=bj("ORIGINAL_FAILURE_BINDINGS.json");fc=auth["prior_failure_commit"]
    fr={x["filename"].split("/actual_51881502003_1/",1)[1]:x for x in fc["files"]}
    ck("33 authentic failed-original members",fc["sha"]==failure["failure_commit"]=="ddf0c127e6dfd11c359d2cd39da256d3858eaef5" and len(fr)==len(failure["exact_files"])==33)
    for row in failure["exact_files"]:
        n=row["path"];b=boot["actual_51881502003_1/"+n]
        ck("old failure preserved "+n,pin(b)=={k:row[k] for k in ["bytes","sha256","git_blob_sha1"]} and git(b)==fr[n]["sha"] and fr[n]["status"]=="added")

    run=json.loads(arc[NP+"evidence/run.json"]);manifest=bj("accepted_imports.json");imports=manifest["imports"]
    expected_snapshot={v["module"].replace(".","/")+".olean":v["object"]["sha256"] for v in imports}
    ck("38 accepted identities exact",len(imports)==38 and run["accepted_import_snapshot"]==expected_snapshot)
    ck("39-node source closure exact",run["source_graph"]=={**{v["module"]:v["imports"] for v in imports},MOD:["P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport"]} and len(run["source_graph"])==39)
    for n,h in expected_snapshot.items():ck("actual accepted link "+n,run["accepted_import_links"][n]["object_sha256"]==h)
    for count in [35,36,37]:
        snap=run["original"+str(count)+"_import_snapshot"]
        ck("original snapshot "+str(count),len(snap)==count and all(expected_snapshot.get(n)==h for n,h in snap.items()))
    ck("original authority preserved",run["original_acceptance_authority"]==manifest["authority"])
    ck("actual intake bytes",sha(arc[NP+"evidence/imports/intake.json"])==run["intake_sha256"])
    ck("actual runtime manifest preserved",sha(boot["runtime_manifest.json"])==RUNTIME and arc["runtime-evidence/runtime_manifest.json"]==boot["runtime_manifest.json"])
    ck("actual head/pins/scope",run["source_commit"]==HEAD and run["pins_sha256"]==sha(boot["gate_pins.json"]) and run["scope"]==scope)
    ck("runtime settings preserved",run["runtime"]==pins["runtime"])
    ck("historical unknowns remain null",run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)
    def rc(label,r):
        ck(label+" status/counts",r["status"]=="passed" and r["manifest_sha256"]==RUNTIME and r["declared_records"]==5145 and r["actual_entries"]==5151 and r["declared_regular_files"]==4672)
        ck(label+" complete identity",r["expected_records_sha256"]==r["actual_records_sha256"]==RUNTIME_RECORDS and r["missing"]==r["extra"]==r["changed"]==[])
        ck(label+" six parent modes",len(r["hydrator_parent_directories"])==6 and all(v["mode"]==493 and v["type"]=="directory" for v in r["hydrator_parent_directories"].values()))
    def pc(label,p):
        ck(label+" passed complete roots",p["status"]=="passed" and p["accepted_import_count"]==p["actual_link_count"]==38 and p["failures"]==p["mode_failures"]==[])
        for key,count in [("restored_objects",38),("original35_objects",35),("original36_objects",36),("original37_objects",37)]:ck(label+" "+key,p[key]=={"status":"passed","count":count})
        ck(label+" same target object",p["new_object_hashes"]=={REL+".olean":OBJECT})
        rc(label+" runtime",p["runtime"])
    rc("before native",run["runtime_inventory_before_native"])
    ck("exact3 native processes",len(run["stages"])==run["native_processes_started"]==run["native_launch_attempts"]==3)
    ck("one passed target/run",len(run["targets"])==1 and run["status"]=="passed" and run["targets"][0]["status"]=="passed")
    ck("zero old native/key operations",all(run[k]==0 for k in ["old_source_compilations","old_replays","canonical_key_updates","old_seventh_source_compilations","old_seventh_replays","old_middle_source_compilations","old_middle_replays","old_five_nine_source_compilations","old_five_nine_replays","version_probes"]) and run["canonical_activation"] is False)
    obj=arc[NP+"objects/"+REL+".olean"]
    ck("new original object complete",fixed(obj,1175304,OBJECT))
    flags=["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]
    lean="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    for s,name in zip(run["stages"],["compile","official_replay","imported_audit"]):
        ck(name+" exact ordered successful stage",s["stage"]==name and s["module"]==MOD and s["status"]=="passed" and s["returncode"]==0 and not s.get("timeout",False) and 0<=s["seconds"]<1200)
        b=arc[NP+"evidence/"+s["log"]]
        ck(name+" exact log",sha(b)==s["log_sha256"])
        if name=="compile":cmd=[lean,*flags,"-o","/home/runner/work/_temp/r64-five-nine-eighth-first-native/objects/"+REL+".olean",REL+".lean"]
        elif name=="official_replay":cmd=[checker,MOD]
        else:cmd=[lean,*flags,"Audits/OuterElevenFiveNineEighthFirstSupport.lean"]
        ck(name+" command/cwd",s["command"]==cmd and s["cwd"]=="/home/runner/work/_temp/r64-five-nine-eighth-first-native/lean")
        expected=b"" if name=="official_replay" else ("'"+END+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n").encode()
        ck(name+" exact standard-axiom/replay output",b==expected)
        pc(name,s["postcheck"])
    pc("latest",run["latest_postcheck"])
    target=run["targets"][0]
    ck("target exact source/audit/object",target["module"]==MOD and target["source_sha256"]==SOURCE and target["audit_sha256"]==AUDIT and target["object_sha256"]==OBJECT)
    ck("target standard axioms",target["endpoint_axioms"]=={END:["propext","Classical.choice","Quot.sound"]})
    ck("target null trace/key",target["trace_sha256"] is None and target["canonical_replay_key"] is None)
    code=boot["run_gate.py"].decode();helper=boot["runtime_helpers.py"].decode()
    ast.parse(code);ast.parse(helper)
    ck("four-root failures propagate",all('result["'+k+'"]["status"] != "passed"' in code for k in ["restored_objects","original35_objects","original36_objects","original37_objects"]) and 'result["status"] = "failed"' in code and 'need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")' in code)
    ck("same object replay/audit guards",'need(digest(obj) == same_hash, "Same-object replay identity changed")' in code and 'need(digest(obj) == same_hash, "Same-object imported audit identity changed")' in code)
    ck("resource implementation exact",all(x in helper for x in ["os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})","resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES,) * 2)","resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS,) * 2)","resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES,) * 2)"]) and "proc.wait(timeout=WALL_SECONDS)" in code)
    attrs={name:os.getxattr(SAVED,name).decode() for name in os.listxattr(SAVED)}
    ck("current Library version0 xattrs",attrs.get("user.library-file-id")=="libfile_c0a9300addc481919a85c0edfef23388" and attrs.get("user.library-file-version")=="0")
    original_metadata=None
    if (BASE/"ORIGINAL_METADATA.json").is_file():
        original_metadata=json.loads(read(BASE/"ORIGINAL_METADATA.json"))
        meta=original_metadata
        ck("original run identity/success",meta["run"]["id"]==51887010101 and meta["run"]["run_attempt"]==1 and meta["run"]["head_sha"]==HEAD and meta["run"]["status"]=="completed" and meta["run"]["conclusion"]=="success")
        jobs=meta["jobs"]["jobs"]
        ck("original one success job",len(jobs)==1 and jobs[0]["id"]==160419422407 and jobs[0]["conclusion"]=="success" and all(s["conclusion"]=="success" for s in jobs[0]["steps"]))
    else:
        pending.append({"evidence":"ORIGINAL_METADATA.json","reason":"Original provider metadata was not present in this Library ZIP or current materialization; original stage/guard records are checked separately."})
    preparation=json.loads(read(WORK/"PREPARATION_STATUS.json"))
    ck("retained original request counts",preparation["original"]["root_log_requests"]==preparation["original"]["root_artifact_requests"]==1 and preparation["original"]["reviewer_original_requests"]==0)
    dump("RECOVERY_CONTEXT.json",{"schema":1,"saved_original":str(SAVED),"current_xattrs":attrs,"original_request_counts_provenance":"Exact published05310480 preparation; not a new provider or materialization receipt.","original_provider_metadata_present":original_metadata is not None,"raw_console_present":log is not None,"missing_original_evidence":pending,"new_original_provider_requests":0,"new_native_actions":0})
    dump("ARCHIVE_INVENTORY.json",{"schema":1,"outer":pin(outer),"inner":pin(inner),"joblog":pin(log) if log is not None else None,"members":inventory})
    dump("BOOTSTRAP_BINDINGS.json",{"schema":1,"head":HEAD,"packet_tree":gt["sha"],"rows":bindings,"operative_pins":len(pins["files"]),"immutable_approval_rows":len(approved)})
    dump("PROJECTION_BINDINGS.json",{"schema":1,"status":"VERIFIED" if log is not None else "PENDING_MISSING_ORIGINAL_CONSOLE","frames":len(frames) if log is not None else None,"chunks":len(chunks) if log is not None else None,"files":files if log is not None else None,"complete":done})
    dump("FULL_TYPE_BINDING.json",{"schema":1,"module":MOD,"endpoint":END,"source":pin(source),"audit":pin(audit),"original_binders":19,"original_premises":16,"source_type":ep["source_type"],"expanded_type":ep["literal_type"],"full_audit":aa,"actual_axioms":target["endpoint_axioms"]})
    dump("INPUT_PRESERVATION.json",{"schema":1,"imports":imports,"current_snapshot":run["accepted_import_snapshot"],"current_links":run["accepted_import_links"],"old_snapshots":{str(c):run["original"+str(c)+"_import_snapshot"] for c in [35,36,37]},"runtime":run["runtime"],"runtime_before":run["runtime_inventory_before_native"],"stage_postchecks":[{"stage":s["stage"],"postcheck":s["postcheck"]} for s in run["stages"]],"latest_postcheck":run["latest_postcheck"],"limits":pins["limits"],"qualification":"Checks validate original sealed physical guard records and authenticated fail-closed implementation. No current rehash of absent historical runtime or accepted-import roots."})
    result={"schema":1,"status":"FAIL" if not all(c["pass"] for c in checks) else ("PARTIAL_PENDING_ORIGINAL_EVIDENCE" if pending else "PASS"),"pending":pending,"full_custody_acceptance":not pending and all(c["pass"] for c in checks),"check_count":len(checks),"all_pass":all(c["pass"] for c in checks),"checks":checks,"failed":[c for c in checks if not c["pass"]],"proof_model_controller_helper_provider_ref_actions":0}
    dump("REVIEW_CHECK_RESULT.json",result)
    print(json.dumps({k:v for k,v in result.items() if k!="checks"}))
    return 1 if not result["all_pass"] else (3 if pending else 0)
if __name__=="__main__":
    try:sys.exit(main())
    except Exception as e:
        OUT.mkdir(parents=True,exist_ok=True)
        dump("REVIEW_CHECK_EXCEPTION.json",{"schema":1,"exception":type(e).__name__,"message":str(e),"completed_checks":checks,"acceptance":False})
        raise
