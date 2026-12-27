"""Saved Thirteenth49 originals: DATA-only verification of two successful prefix targets and one observed compile failure. No original request or native execution."""
from pathlib import Path, PurePosixPath
import argparse
import base64
import binascii
import hashlib
import io
import json
import re
import stat
import zipfile

def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(data, kind="blob"):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def fingerprint(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob_sha1": git(data)}


def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse_json(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique_pairs)


def json_bytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def safe_name(name):
    p = PurePosixPath(name)
    return (isinstance(name, str) and bool(name) and str(p) == name
            and not p.is_absolute() and all(x not in ("", ".", "..") for x in name.split("/"))
            and "\\" not in name and ":" not in name
            and all(ord(c) >= 32 and ord(c) != 127 for c in name)
            and all(x.upper() != "TRANSFER_PRIVATE.JSON" for x in p.parts))


def tree_identity(rows):
    root = {}
    for row in rows:
        if not safe_name(row["path"]) or row["mode"] not in ("100644", "100755"):
            raise ValueError("Unsafe current Git row")
        node = root
        parts = row["path"].split("/")
        for part in parts[:-1]:
            node = node.setdefault(part, {})
            if not isinstance(node, dict):
                raise ValueError("Git directory/blob collision")
        if parts[-1] in node:
            raise ValueError("Duplicate Git row")
        node[parts[-1]] = (row["mode"], row["git_blob_sha1"])
    def build(node):
        entries = []
        for name, value in node.items():
            directory = isinstance(value, dict)
            mode, digest = ("40000", build(value)) if directory else value
            entries.append(((name + ("/" if directory else "")).encode(), mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(digest)))
        return git(b"".join(body for _, body in sorted(entries)), "tree")
    return build(root)



def main():
    default = Path("/workspace/scratch/f86b97150128/current-recovery")
    parser = argparse.ArgumentParser()
    parser.add_argument("--original",type=Path,default=default/"thirteenth-f1-original")
    parser.add_argument("--active",type=Path,default=default/"root-thirteenth49-active-finalization")
    parser.add_argument("--candidate",type=Path,default=default/"audit-thirteenth-native/packet")
    parser.add_argument("--rows",type=Path,default=default/"audit-thirteenth-native/CURRENT_GIT_ROWS.json")
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    R,A,P,O = args.original,args.active,args.candidate,args.output
    O.mkdir(parents=True,exist_ok=True)
    checks,inputs,inventory,targets = [],[],[],[]
    details,failed_target = {},None
    def ck(name,passed,detail=None):
        row={"name":name,"pass":bool(passed)}
        if detail is not None:
            row["detail"]=detail
        checks.append(row)
        return bool(passed)
    def local_bytes(path,cap=67108864):
        if any(x.upper()=="TRANSFER_PRIVATE.JSON" for x in path.parts):
            raise ValueError("Private transfer file excluded")
        if path.is_symlink() or not path.is_file() or path.stat().st_size>cap:
            raise ValueError("Expected bounded regular input: "+str(path))
        body=path.read_bytes()
        inputs.append({"path":str(path),**fingerprint(body)})
        return body
    def pinned(body,desc):
        return all(fingerprint(body)[k]==v for k,v in desc.items() if k in ("bytes","sha256","git_blob_sha1"))
    X=parse_json(local_bytes(Path(__file__).parent/"ORIGINAL_BOUNDARIES.json"))
    ck("boundaries.exact_frozen_contract",sha(json_bytes(X))=="a38f9bd14da4ec4f8b990fa1e81f9693e94af98d577c7dba27c47777718cc98a")
    W,B,RP=X["native_prefix"],X["bootstrap_prefix"],X["runtime_prefix"]
    HEAD=X["original"]["head"]
    PREFIX="/home/runner/work/_temp/"
    SCOPE,LIMITS=X["scope"],X["limits"]
    def runtime_check(label,rec):
        ck(label+".passed",rec["status"]=="passed")
        ck(label+".exact5151",(rec["manifest_sha256"],rec["declared_records"],rec["actual_entries"],rec["declared_regular_files"])==(X["runtime_manifest_sha256"],5145,5151,4672))
        parents=["runtime/checker","runtime/system-libraries","runtime/system-libraries/usr","runtime/system-libraries/usr/lib","runtime/system-libraries/usr/lib/x86_64-linux-gnu","runtime/toolchain"]
        ck(label+".six_parent_modes",rec["hydrator_parent_directories"]=={p:{"path":p,"type":"directory","mode":493} for p in parents})
        ck(label+".whole_records_unchanged",rec["expected_records_sha256"]==rec["actual_records_sha256"]==X["runtime_records_sha256"] and rec["missing"]==rec["extra"]==rec["changed"]==[])
    try:
        outer=local_bytes(R/"ORIGINAL_ARTIFACT.zip")
        inner=local_bytes(R/"ORIGINAL_INNER.zip")
        ck("outer.provider_bound_bytes",pinned(outer,X["archive"]["outer"]))
        ck("inner.exact_saved_bytes",pinned(inner,X["archive"]["inner"]))
        with zipfile.ZipFile(io.BytesIO(outer)) as oz:
            ck("outer.sole_exact_carrier",oz.namelist()==[W+"-evidence.zip"])
            info=oz.getinfo(W+"-evidence.zip")
            ck("outer.bounded_regular_carrier",info.orig_filename==info.filename and info.external_attr>>16==33188 and not info.flag_bits&1 and info.compress_type in (0,8) and info.file_size==len(inner))
            body=oz.read(info)
            ck("outer.complete_crc_inner_equality",body==inner and (binascii.crc32(body)&0xffffffff)==info.CRC)
        slots=parse_json(local_bytes(R/"CLOSED_ORIGINAL_SLOTS.json"))
        rm=parse_json(local_bytes(R/"ACTUAL_RUN_METADATA.json"))
        jm=parse_json(local_bytes(R/"ACTUAL_JOB_METADATA.json"))
        am=parse_json(local_bytes(R/"ACTUAL_ARTIFACT_METADATA.json"))
        ck("original.closed_artifact_unrequested_log",slots=={"LOG":{"count":0,"status":"NOT_REQUESTED"},"ART":{"count":1,"artifact_id":17944101848,"status":"COMPLETE_CLOSED"}})
        ck("original.failed_provider_run",rm["id"]==52028941647 and rm["run_attempt"]==1 and rm["head_sha"]==HEAD and rm["status"]=="completed" and rm["conclusion"]=="failure" and rm["event"]=="push" and rm["head_branch"]==X["original"]["branch"] and rm["workflow_id"]==469730395)
        ck("original.singular_job",set(jm)=={"jobs"} and len(jm["jobs"])==1)
        job=jm["jobs"][0]
        ck("original.failed_provider_job",job["id"]==160870449541 and job["run_id"]==52028941647 and job["name"]=="verify" and job["status"]=="completed" and job["conclusion"]=="failure" and job["logs_url"] is None)
        ck("original.exact_step_outcomes",[s["number"] for s in job["steps"]]==[1,2,3,4,5,6,7,14,15] and all(s["status"]=="completed" and s["conclusion"]==("failure" if s["number"]==5 else "success") for s in job["steps"]))
        for step in ["Preserve and verify exact forty-nine-input bootstrap","Restore the exact previously exported runtime","Verify repaired Thirteenth through FourteenthJoint: three new modules and three complete endpoints","Preserve every actual input and diagnostic"]:
            ck("original.expected_step."+step,sum(s["name"]==step for s in job["steps"])==1)
        artifact=am["artifacts"][0]
        ck("original.exact_artifact_provider_digest",len(am["artifacts"])==1 and artifact["id"]==17944101848 and artifact["name"]=="f86-eight18-zero-tail-52028941647-1" and artifact["size_in_bytes"]==len(outer) and artifact["digest"]=="sha256:"+sha(outer) and artifact["expired"] is False and artifact["workflow_run"]["id"]==52028941647 and artifact["workflow_run"]["head_sha"]==HEAD)
        with zipfile.ZipFile(io.BytesIO(inner)) as z:
            infos=z.infolist()
            names=[i.filename for i in infos]
            ns=set(names)
            ck("inner.exact3260_unique_members",len(names)==len(ns)==3260)
            if not ck("inner.safe_nonprivate_names",all(safe_name(n) for n in names)):
                raise ValueError("Unsafe archive name")
            expanded=sum(i.file_size for i in infos)
            ck("inner.bounded_exact_expansion",expanded==250666452 and expanded<=268435456 and max(i.file_size for i in infos)==6023432)
            for info in infos:
                if not (info.orig_filename==info.filename and not info.is_dir() and not info.flag_bits&1 and info.compress_type in (0,8) and stat.S_ISREG(info.external_attr>>16) and 0<=info.file_size<=67108864):
                    raise ValueError("Unsafe original ZIP member: "+info.filename)
            def member(name):
                if not safe_name(name):
                    raise ValueError("Unsafe requested member")
                info=z.getinfo(name)
                chunks,total=[],0
                with z.open(info) as stream:
                    while True:
                        block=stream.read(min(1048576,info.file_size-total+1))
                        if not block: break
                        chunks.append(block)
                        total+=len(block)
                        if total>info.file_size: raise ValueError("Member bound exceeded")
                data=b"".join(chunks)
                if total!=info.file_size or (binascii.crc32(data)&0xffffffff)!=info.CRC:
                    raise ValueError("Incomplete original member or CRC mismatch")
                return data
            export_name=W+"-export-manifest.json"
            export_body=member(export_name)
            export=parse_json(export_body)
            ck("export.exact3259_payload_census",len(export["members"])==3259 and ns==set(export["members"])|{export_name})
            ck("export.failed_original_boundaries",export["schema"]=="p196-r64-eight18-thirteenth-reflexivity-evidence-export-v1" and export["job_status"]=="failure" and export["old_import_roots_exported"] is False and export["provider_cache_exported"] is False and export["runtime_binary_archive_exported"] is False)
            indexed,mode_counts={},{}
            for info in infos:
                name=info.filename
                data=member(name)
                mode=info.external_attr>>16
                row={"path":name,**fingerprint(data),"crc32":info.CRC,"full_posix_mode":mode,"permission_mode":stat.S_IMODE(mode)}
                indexed[name]=row
                inventory.append(row)
                mode_counts[str(mode)]=mode_counts.get(str(mode),0)+1
                ck("zip.complete_crc_regular_mode."+name,len(data)==info.file_size and (binascii.crc32(data)&0xffffffff)==info.CRC and stat.S_IMODE(mode) in (0o444,0o600,0o644))
                if name!=export_name:
                    desc=export["members"][name]
                    ck("export.complete_original_body."+name,row["bytes"]==desc["bytes"] and row["sha256"]==desc["sha256"])
            ck("zip.exact_mode_census",mode_counts==X["archive"]["mode_census"])

            pb=member(B+"/gate_pins.json")
            cb=member(B+"/INDEPENDENT_CONTROL_REVIEW.json")
            pins,control=parse_json(pb),parse_json(cb)
            oldpins=parse_json(local_bytes(P/"gate_pins.json"))
            req=parse_json(member(B+"/CONTROL_REVIEW_REQUIREMENTS.json"))
            finalization=parse_json(local_bytes(A/"ROOT_ACTIVE_FINALIZATION.json"))
            ck("active.exact_pins",pb==local_bytes(A/"gate_pins.json") and pinned(pb,X["active"]["pins"]))
            ck("active.genuine_control",cb==local_bytes(A/"INDEPENDENT_CONTROL_REVIEW.json") and pinned(cb,X["active"]["control"]))
            ck("active.exact_finalization",finalization["commit"]==HEAD and finalization["tree"]==X["active"]["tree"] and finalization["packet"]==X["active"]["packet_tree"] and finalization["old_packet"]==X["candidate"]["packet_tree"] and finalization["packet_changes"]==["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"])
            ck("active.only_reviewed_finalization_fields",{k:v for k,v in pins.items() if k not in ("enabled","activation_blockers","control_review","files")}=={k:v for k,v in oldpins.items() if k not in ("enabled","activation_blockers","control_review","files")} and {k:v for k,v in pins["files"].items() if k!="INDEPENDENT_CONTROL_REVIEW.json"}=={k:v for k,v in oldpins["files"].items() if k!="INDEPENDENT_CONTROL_REVIEW.json"})
            ck("active.exact_scope_limits_fence",pins["enabled"] is True and pins["native_task_fence"]==1 and pins["activation_blockers"]==[] and pins["new_scope"]==SCOPE and pins["limits"]==LIMITS and pins["toolchain"]=="leanprover/lean4:v4.19.0")
            ck("active.exact_descriptor",pins["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":sha(cb)} and pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]==sha(cb))
            ck("review.actual_candidate_status",control["schema"]==1 and control["status"]==req["required_approval_status"]=="PASS_EIGHT18_THIRTEENTH_REFLEXIVITY49_SOURCE_CONTROL_REVIEW_INACTIVE" and control["candidate"]["commit"]==X["candidate"]["commit"] and control["candidate"]["packet_tree"]==X["candidate"]["packet_tree"])
            ck("review.exact3150_immutable_18_code",control["approved_scope"]==SCOPE and control["approved_limits"]==LIMITS and control["approved_code_sha256"]==req["approved_code_sha256"] and len(control["approved_code_sha256"])==18 and control["approved_immutable_input_sha256"]=={k:v for k,v in pins["files"].items() if k!="INDEPENDENT_CONTROL_REVIEW.json"} and len(control["approved_immutable_input_sha256"])==3150)
            ck("review.workflow_and_handoff",sha(member(B+"/WORKFLOW.yml"))==control["approved_workflow_sha256"]==X["active"]["workflow_sha256"] and sha(member(B+"/ACCEPTED49_HANDOFF.json"))==control["approved_input_handoff_sha256"]==X["active"]["handoff_sha256"])
            for name,wanted in control["approved_code_sha256"].items():
                ck("review.current_code."+name,indexed[B+"/"+name]["sha256"]==wanted)
            controller=member(B+"/run_gate.py").decode()
            start=controller.index("        def stage(")
            end=controller.index('        need(len(record["targets"])',start)
            native=controller[start:end].encode()
            ck("native.exact3921_unit",pinned(native,X["native_body"]))
            claim=parse_json(member(B+"/ACTUAL_NATIVE_CLAIM.json"))["task"]
            ck("native.frozen_genuine_issuance",claim==control["approved_frozen_task"]==X["claim"])
            launch=parse_json(local_bytes(A/"LAUNCH_RESERVATION.json"))
            lc=launch["claim"]
            ck("native.actual_launch_same_owner_fence",launch["head"]==HEAD and launch["branch"]==pins["proposed_branch"] and all(lc[k]==claim[k] for k in ("taskId","agentNumber","owner","fence")) and lc["status"]=="active" and lc["updatedAt"]<=launch["reservation_event"]["event"]["createdAt"]<lc["expiresAt"] and launch["branch_creations_reserved"]==1 and launch["original_requests"]==0)
            gitrows_body=local_bytes(args.rows)
            gitrows=parse_json(gitrows_body)
            ck("git.exact3152_frozen_rows",len(gitrows)==3152 and pinned(gitrows_body,X["candidate"]["row_file"]) and tree_identity(gitrows)==X["candidate"]["packet_tree"])
            active_rows=[{**row,**fingerprint(pb if row["path"]=="gate_pins.json" else cb)} if row["path"] in ("gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json") else dict(row) for row in gitrows]
            ck("git.exact_active_packet",tree_identity(active_rows)==X["active"]["packet_tree"])
            rowmap={r["path"]:r for r in active_rows}
            omitted_paths={n for n in pins["files"] if n.endswith(".olean")}
            omissions=export["omitted_regular_files"]
            ck("bootstrap.seven_exact_historical_omissions",len(omitted_paths)==len(omissions)==7 and {r["path"] for r in omissions}=={B+"/"+n for n in omitted_paths} and all(r["reason"]=="not_the_new_object" for r in omissions))
            ck("bootstrap.exact3151_pin_map",len(pins["files"])==3151 and set(pins["files"])==set(rowmap)-{"gate_pins.json"})
            for name,wanted in pins["files"].items():
                ck("pins.current_row_binding."+name,rowmap[name]["sha256"]==wanted)
                path=B+"/"+name
                if name in omitted_paths:
                    ck("pins.explicit_historical_omission."+name,path not in ns and rowmap[name]["mode"]=="100644")
                else:
                    ck("pins.complete_original_body."+name,path in indexed and all(indexed[path][k]==rowmap[name][k] for k in ("bytes","sha256","git_blob_sha1")) and indexed[path]["permission_mode"]==int(rowmap[name]["mode"][-3:],8))
            bootstrap_names={n for n in names if n.startswith(B+"/")}
            ck("bootstrap.exact3145_exported_set",bootstrap_names=={B+"/"+n for n in rowmap if n not in omitted_paths} and len(bootstrap_names)==3145)
            baseline=parse_json(member(B+"/ACTUAL_ALIAS48_BASELINE_PRESERVATION.json"))
            ck("baseline.exact3013_actual_alias48",baseline["baseline_commit"]=="2ba372005161b11fd639de27e7e833b940f2a10a" and baseline["baseline_packet_tree"]=="1453e5a78aca5fce28650c8980709f407e6ecac0" and len(baseline["files"])==3013)
            for row in baseline["files"]:
                current=rowmap[row["current_path"]]
                ck("baseline.preserved_original_row."+row["original_path"],all(current[k]==row[k] for k in ("mode","bytes","sha256","git_blob_sha1")))
            manifest_body=member(B+"/accepted_imports.json")
            manifest=parse_json(manifest_body)
            old_manifest_body=member(B+"/prior/alias48_actual/accepted_imports.json")
            old_manifest=parse_json(old_manifest_body)
            run_body=member(W+"/evidence/run.json")
            run=parse_json(run_body)
            ck("run.exact_current_nonhistorical_record",pinned(run_body,X["run_receipt"]) and run_body==local_bytes(R/"ORIGINAL_RUN_RECORD.json") and run["schema"]=="p196-r64-eight18-thirteenth-reflexivity-native-v1-receipt" and run["source_commit"]==HEAD and run["status"]=="failed" and run["pins_sha256"]==sha(pb))
            ck("run.two_passed_targets_seven_attempts",run["scope"]==SCOPE and len(run["targets"])==2 and len(run["stages"])==run["native_processes_started"]==run["native_launch_attempts"]==7 and run["failure"]=="Actual stage failure: OuterElevenTenEightEighteenFourteenthSupport.compile")
            ck("run.no_old_or_canonical_execution",all(run[k]==0 for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes")) and run["canonical_activation"] is False)

            ck("accepted49.complete_manifest",manifest_body==local_bytes(P/"accepted_imports.json") and sha(manifest_body)==pins["closure"]["sha256"]=="a74c386108b31309e1810ef48f9f256bee6415668728dd048507fbb0084547a8" and pins["closure"]==control["approved_operative_closure"]=={"file":"accepted_imports.json","sha256":sha(manifest_body),"expected_import_count":49})
            ck("accepted49.original48_unchanged",sha(old_manifest_body)=="34668d330181b72355d593ab1dced022ca374dd9bcbe4812613f199114e65dea" and len(old_manifest["imports"])==48 and manifest["imports"][:48]==old_manifest["imports"] and len(manifest["imports"])==49)
            twelfth=manifest["imports"][-1]
            admitted=member(B+"/accepted_twelfth/ROOT_NATIVE_ACCEPTANCE.json")
            ck("accepted49.only_admitted_twelfth_added",twelfth["module"]=="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTwelfthZero" and twelfth["original_acceptance"]["commit"]==pins["current_dependency_admission"]["commit"]=="2ce58e951367a85a4e502c1ff9096873ae1da20c" and sha(admitted)==pins["current_dependency_admission"]["sha256"]=="d352817a8d206e389167a5fa3df0d587625970b2239956d3ec7feceeaf2fd20e" and twelfth["original_acceptance"]["restore_only"] is True)
            snapshot={r["module"].replace(".","/")+".olean":r["object"]["sha256"] for r in manifest["imports"]}
            ck("accepted49.initial_object_snapshot",len(snapshot)==run["accepted_import_count"]==49 and run["accepted_import_snapshot"]==snapshot)
            ck("accepted49.original_links",len(run["accepted_import_links"])==49 and {k:v["object_sha256"] for k,v in run["accepted_import_links"].items()}==snapshot and all(v["target"]==PREFIX+W+"-imports/"+k for k,v in run["accepted_import_links"].items()))
            ck("accepted49.original_authority_exact",run["original_acceptance_authority"]==manifest["authority"])
            cohorts={"original35_count":35,"accepted91_count":3,"accepted_prior_ten_count":2,"accepted_boundary_count":1,"accepted_eight_count":1,"accepted_eight49_count":1,"accepted_eight18_count":1,"accepted_tenth_count":1,"accepted_qfive_count":1,"accepted_zero_tail_count":1,"accepted_seven_count":1,"accepted_twelfth_zero_count":1}
            ck("accepted49.all_original_cohort_counts",sum(cohorts.values())==49 and all(run[k]==v for k,v in cohorts.items()))
            omission_joins=[]
            for path in sorted(omitted_paths):
                row=rowmap[path]
                matched=[r for r in manifest["imports"] if r["object"]["bytes"]==row["bytes"] and r["object"]["sha256"]==row["sha256"]]
                ck("omission.accepted_provider_join."+path,len(matched)==1 and B+"/"+path not in ns)
                omission_joins.append({"historical_path":path,"immutable_row":row,"matching_accepted_records":matched,"archived_body_absent":B+"/"+path not in ns})
            graph=parse_json(member(B+"/EXACT_SOURCE_CLOSURE.json"))
            expected_graph={r["module"]:r["imports"] for r in manifest["imports"]}
            expected_graph.update({r["module"]:r["source_imports"] for r in pins["targets"]})
            ck("closure.exact52_88_5",graph["graph"]==run["source_graph"]==expected_graph and len(expected_graph)==graph["total_nodes"]==52 and graph["project_edges"]==88 and graph["standard_edges"]==5 and graph["accepted_inputs"]==49 and graph["new_modules"]==3)
            ck("closure.exact_project_standard_edges",sum(d in expected_graph for ds in expected_graph.values() for d in ds)==88 and sum(d not in expected_graph for ds in expected_graph.values() for d in ds)==5)
            intake_body=member(W+"/evidence/imports/intake.json")
            intake=parse_json(intake_body)
            ck("intake.complete_original_scope",sha(intake_body)==run["intake_sha256"] and intake["status"]=="passed" and intake["manifest_sha256"]==sha(manifest_body) and len(intake["modules"])==49 and intake["records"]==intake["context_conflicts"]==[] and intake["native_commands_run"]==0 and intake["object_snapshot"]==snapshot)
            ck("intake.saved_receipt_transport_counts",len(intake["receipts"])==45 and len(intake["downloads"])==29)
            for row,observed in zip(manifest["imports"],intake["modules"]):
                mod=row["module"]
                path=mod.replace(".","/")
                src_member=W+"/evidence/imports/"+path+".lean"
                ck("intake.complete_original_source."+mod,observed["module"]==mod and observed["imports"]==row["imports"] and observed["source_path"]==PREFIX+src_member and observed["source_bytes"]==indexed[src_member]["bytes"]==row["source"]["bytes"] and observed["source_sha256"]==indexed[src_member]["sha256"]==row["source"]["sha256"])
                ck("intake.original_providers_acceptance."+mod,observed["object_path"]==PREFIX+W+"-imports/"+path+".olean" and observed["object_bytes"]==row["object"]["bytes"] and observed["object_sha256"]==row["object"]["sha256"] and observed["source_provider"]==row["source"] and observed["object_provider"]==row["object"] and observed["original_acceptance"]==row["original_acceptance"])
            for i,receipt in enumerate(intake["receipts"]):
                provider=manifest
                for key in receipt["manifest_pointer"].strip("/").split("/"):
                    key=key.replace("~1","/").replace("~0","~")
                    provider=provider[int(key)] if isinstance(provider,list) else provider[key]
                path=receipt["path"].removeprefix(PREFIX)
                ck("intake.complete_saved_original_receipt."+str(i),provider==receipt["provider"] and indexed[path]["bytes"]==receipt["bytes"]==provider["bytes"] and indexed[path]["sha256"]==receipt["sha256"]==provider["sha256"])
            for i,download in enumerate(intake["downloads"]):
                ck("intake.original_transport_record."+str(i),download["bytes"]==download["provider"]["bytes"] and download["sha256"]==download["provider"]["sha256"])

            RUNTIME_HASH = X["runtime_manifest_sha256"]
            ck("runtime.exact_frozen_runtime_provider", run["runtime"] == pins["runtime"] and run["runtime"]["compiler_sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023" and run["runtime"]["checker_binary_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9" and indexed[B + "/runtime_manifest.json"]["sha256"] == RUNTIME_HASH)
            ck("runtime.full_export_manifest_equality", member(B + "/runtime_manifest.json") == member("runtime-evidence/runtime_manifest.json"))
            ck("runtime.historical_unknowns_unchanged", run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)
            ck("runtime.only_current_project_lean_root", run["lean_path"] == PREFIX + W + "/objects" and run["project_lean_roots"] == [run["lean_path"]])
            runtime_check("runtime.before_native", run["runtime_inventory_before_native"])
            runtime_prefix = RP
            hydration = parse_json(member(runtime_prefix + "-hydration.log"))
            hydration_json = parse_json(member(runtime_prefix + "-hydration.json"))
            ck("runtime.complete_hydration_receipts_equal", hydration == hydration_json)
            ck("runtime.original_restore_no_native", hydration["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH" and hydration["records_verified"] == 5145 and hydration["regular_files_verified"] == 4672 and hydration["manifest_sha256"] == RUNTIME_HASH and all(hydration[k] == 0 for k in ("native_processes_launched", "p196_compilations", "p196_replays", "proof_acceptance_credit", "runtime_builds")))
            outcomes = parse_json(member("runtime-evidence/job_outcomes.json"))
            ck("runtime.historical_catalogue_failure_preserved", outcomes == hydration["source_workflow_outcomes"] and outcomes["outcomes"]["CATALOG_OUTCOME"] == "failure" and hydration["source_workflow_catalogue_failure_preserved"] is True)
            receipt_raw = member("runtime-evidence/export_receipt.json")
            receipt = parse_json(receipt_raw)
            ck("runtime.original_export_identity", sha(receipt_raw) == hydration["export_receipt_sha256"] and receipt["status"] == "PASS_TOOL_EXPORT" and receipt["manifest_sha256"] == RUNTIME_HASH and receipt["file_records"] == 5145 and receipt["regular_files"] == 4672 and receipt["lean_sha256"] == run["runtime"]["compiler_sha256"] and receipt["checker_sha256"] == run["runtime"]["checker_binary_sha256"] and receipt["bundle_sha256"] == hydration["bundle_sha256"] and receipt["p196_compilations"] == receipt["p196_replays"] == receipt["proof_acceptance_credit"] == 0)
            status = parse_json(member(runtime_prefix + "-bootstrap-status.json"))
            ck("runtime.original_bootstrap_success", status["status"] == "passed" and status["parent_exit"] == status["download_exit"] == status["hydration_exit"] == status["native_processes_started"] == 0)
            for name, desc in status["files"].items():
                if name.endswith("-original.zip"):
                    ck("runtime.archive_provider_identity", name == runtime_prefix + "-original.zip" and desc == {"bytes":563141676, "sha256":run["runtime"]["provider"]["archive_sha256"]} and name not in ns)
                else:
                    ck("runtime.original_bootstrap_log." + name, indexed[name]["bytes"] == desc["bytes"] and indexed[name]["sha256"] == desc["sha256"])

            bootstrap_log=member(B+".log")
            bootstrap_records=[parse_json(line.encode()) for line in bootstrap_log.decode().splitlines() if line.strip()]
            ck("bootstrap.exact_eight_preflight_cache_records",len(bootstrap_records)==8 and bootstrap_records[0]=={"status":"preflight_passed","scope":SCOPE,"native_processes_started":0})
            expected_schemas=["p196-exact-accepted-source-cache-preseed-v1","p196-exact-accepted-object-cache-preseed-v1","p196-exact-root-accepted-tenth-cache-preseed-v1","p196-exact-root-accepted-qfive-cache-preseed-v1","p196-exact-root-accepted-zero-tail-cache-preseed-v1","p196-exact-root-accepted-seven-cache-preseed-v1","p196-exact-root-accepted-twelfth-cache-preseed-v1"]
            ck("bootstrap.exact_cache_receipt_order",[r["schema"] for r in bootstrap_records[1:]]==expected_schemas)
            cache_pointers=[]
            for ri,rec in enumerate(bootstrap_records[1:]):
                ck("cache.zero_execution_network."+str(ri),rec["status"]=="passed" and rec["native_processes_started"]==rec["new_provider_requests"]==0 and (ri==0 or rec["new_object_admission"] is False))
                for row in rec.get("rows",[rec]):
                    ptr=row["manifest_pointer"]
                    provider=manifest
                    for key in ptr.strip("/").split("/"):
                        provider=provider[int(key)] if isinstance(provider,list) else provider[key]
                    declared=row["provider"] if "provider" in row else row["original_provider"]
                    ck("cache.exact_current_provider."+ptr,declared==provider and row["bytes"]==provider["bytes"] and row["sha256"]==provider["sha256"] and row["git_blob"]==provider.get("git_blob",provider.get("git_blob_sha1")) and row.get("cache_mode",row.get("current_cache_mode"))==292)
                    index=int(ptr.split("/")[2])
                    ck("cache.same_module."+ptr,rec["module"]==manifest["imports"][index]["module"])
                    if "packet_source" in row:
                        alias=row["packet_source"]
                        ck("cache.packet_identity."+ptr,alias in rowmap and all(rowmap[alias][k]==row[v] for k,v in (("bytes","bytes"),("sha256","sha256"),("git_blob_sha1","git_blob"))))
                        if alias in omitted_paths:
                            ck("cache.declared_binary_omission."+ptr,B+"/"+alias not in ns)
                        else:
                            ck("cache.whole_packet_body."+ptr,pinned(member(B+"/"+alias),rowmap[alias]))
                    cache_pointers.append(ptr)
            ck("cache.exact_twelve_roles",cache_pointers==["/imports/42/source","/imports/42/object"]+[f"/imports/{i}/{role}" for i in range(44,49) for role in ("source","object")])
            source_cache,object_cache=bootstrap_records[1:3]
            ck("cache.unknown_source_mode_preserved",source_cache["original_source_mode"] is None and object_cache["original_source_mode"] is None and object_cache["original_object_mode"]==420 and object_cache["source_cache_unchanged"] is True)
            carrier_root=B+"/"+object_cache["packet_carrier"]
            carrier_manifest=member(carrier_root+"/MANIFEST.json")
            ck("cache.carrier_manifest_identity",pinned(carrier_manifest,object_cache["carrier_manifest"]) and object_cache["carrier_parts"]==22 and object_cache["carrier_origin"]=={"commit":"1ae9e87507af9c2180e21e3d8c84ce2ede5d1077","root":"research/checkpoints/f86-eight49-original-object-base64-carrier-20261225"})
            pieces=[]
            for i in range(22):
                part=member(carrier_root+f"/parts/object.part{i:03d}.base64")
                ck("cache.canonical_part."+str(i),part.endswith(b"\n") and b"\n" not in part[:-1] and len(part[:-1])<=262144)
                pieces.append(part[:-1])
            encoded=b"".join(pieces)
            decoded=base64.b64decode(encoded,validate=True)
            ck("cache.whole_canonical_carrier",base64.b64encode(decoded)==encoded and pinned(encoded+b"\n",object_cache["canonical_carrier"]))
            ck("cache.accepted_object_exact_bytes",len(decoded)==object_cache["bytes"] and sha(decoded)==object_cache["sha256"] and git(decoded)==object_cache["git_blob"])
            details["original_cache_receipts"]={"records":bootstrap_records,"whole_log":fingerprint(bootstrap_log),"decoded_original_eight49_object":fingerprint(decoded),"helper_execution":0}

            controller_log=member(W+"-controller.log").decode()
            stage_lines=[s for s in controller_log.splitlines() if s.startswith('{"module":')]
            ck("controller.seven_actual_stage_records",len(stage_lines)==7 and [parse_json(s.encode()) for s in stage_lines]==run["stages"])
            ck("controller.failed_traceback_preserved","Traceback (most recent call last):" in controller_log and controller_log.endswith("RuntimeError: Actual stage failure: OuterElevenTenEightEighteenFourteenthSupport.compile\n"))
            endpoints=parse_json(member(B+"/ENDPOINTS.json"))["endpoints"]
            modules=[x["target"]["module"] for x in X["targets"]]
            ck("targets.three_exact_ordered_intentions",len(endpoints)==len(pins["targets"])==3 and [t["module"] for t in pins["targets"]]==[e["module"] for e in endpoints]==modules)
            ck("targets.only_two_success_records",[t["module"] for t in run["targets"]]==modules[:2])
            cumulative={}
            selected_expected={W+"/evidence/run.json"}
            arguments=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]
            axioms=["propext","Classical.choice","Quot.sound"]
            compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
            checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
            flags=["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]
            for ti,wanted in enumerate(X["targets"]):
                target=pins["targets"][ti]
                endpoint=endpoints[ti]
                module=modules[ti]
                theorem=target["endpoints"][0]
                stem=module.split(".")[-1]
                module_path=module.replace(".","/")
                source_name=W+"/lean/"+module_path+".lean"
                audit_name=W+"/lean/Audits/"+stem+".lean"
                object_name=W+"/objects/"+module_path+".olean"
                src,aud=member(source_name),member(audit_name)
                selected_expected.update([source_name,audit_name])
                ck(stem+".exact_intended_target",target==wanted["target"] and target["module"]==endpoint["module"]==module and target["endpoints"]==[endpoint["endpoint"]])
                ck(stem+".complete_source_identity",src==member(B+"/"+target["source_file"]) and len(src)==target["source_bytes"] and sha(src)==target["source_sha256"])
                ck(stem+".complete_audit_identity",aud==member(B+"/"+target["audit_file"]) and len(aud)==target["audit_bytes"] and sha(aud)==target["audit_sha256"])
                source_type,audit_type=endpoint["literal_type"],endpoint["audit_literal_type"]
                source_text,audit_text=src.decode(),aud.decode()
                declaration="theorem "+theorem.split(".")[-1]
                ck(stem+".complete_source_literal_types",source_text.count(declaration+source_type+" :=")==1 and audit_text.count("example"+audit_type+" :=")==1 and sha(source_type.encode())==endpoint["literal_type_sha256"] and sha(audit_type.encode())==endpoint["audit_literal_type_sha256"] and source_type.startswith(endpoint["public_telescope"]) and source_type.startswith("\n") and audit_type.startswith("\n"))
                groups=re.findall(r"\(([A-Za-z][A-Za-z0-9_]*(?:\s+[A-Za-z][A-Za-z0-9_]*)*)\s*:",endpoint["public_telescope"])
                ck(stem+".full17_14_five_original_telescope",[n for g in groups for n in g.split()]==arguments and [endpoint["original_binders"],endpoint["original_premises"],endpoint["conclusion_implications"]]==[17,14,5])
                authority=pins["source_authorities"][module]
                sr_body=member(B+"/"+authority["file"])
                sr=parse_json(sr_body)
                ck(stem+".genuine_source_authority",authority==wanted["source_authority"] and len(sr_body)==authority["bytes"] and sha(sr_body)==authority["sha256"] and authority["review_commit"]==X["source_review_commit"])
                ck(stem+".actual_source_review_schema",sr["schema"]==1 and sr["status"]=="PASS_UNCOMPILED" and sr["candidate"]["commit"]==authority["candidate_commit"]==X["source_candidate"] and sr["module"]==module and sr["endpoint"]==theorem and sr["exact_source_scope"]=={"new_modules":1,"endpoints":1})
                ck(stem+".review_full_type_equality",sr["complete_source_type"]==sr["full_type"]==source_type and sr["complete_literal_audit_type"]==sr["full_literal_type"]==audit_type and sr["public_telescope"]==endpoint["public_telescope"] and [sr["original_binders"],sr["original_premises"],sr["conclusion_implications"]]==[17,14,5] and sr["new_universal_premises"]==0)
                ck(stem+".review_complete_body_identity",all(sr["source"][k]==fingerprint(src)[k] for k in ("bytes","sha256","git_blob_sha1")) and all(sr["audit"][k]==fingerprint(aud)[k] for k in ("bytes","sha256","git_blob_sha1")))
                ck(stem+".original_source_audit_modes",indexed[source_name]["full_posix_mode"]==indexed[audit_name]["full_posix_mode"]==33188)
                stage_count=3 if ti<2 else 1
                stages=run["stages"][ti*3:ti*3+stage_count]
                commands=[[compiler,*flags,"-o",run["lean_path"]+"/"+module_path+".olean",module_path+".lean"],[checker,module],[compiler,*flags,"Audits/"+stem+".lean"]]
                common={"module":module,"endpoint":theorem,"source":{"member":source_name,**fingerprint(src)},"audit":{"member":audit_name,**fingerprint(aud)},"original_binders":17,"original_premises":14,"conclusion_implications":5,"additional_public_premises":0,"complete_source_type":source_type,"complete_literal_audit_type":audit_type,"public_telescope":endpoint["public_telescope"],"genuine_source_review":authority,"actual_stage_records":stages,"trace_sha256":None,"canonical_replay_key":None}
                if ti<2:
                    obj=member(object_name)
                    actual=run["targets"][ti]
                    ck(stem+".complete_original_object",pinned(obj,wanted["object"]) and sha(obj)==actual["object_sha256"] and indexed[object_name]["full_posix_mode"]==33188)
                    ck(stem+".exact_success_target_record",actual=={"module":module,"status":"passed","source_sha256":sha(src),"audit_sha256":sha(aud),"object_sha256":sha(obj),"trace_sha256":None,"canonical_replay_key":None,"endpoint_axioms":{theorem:axioms}})
                    cumulative[module_path+".olean"]=sha(obj)
                    selected_expected.add(object_name)
                    targets.append({**common,"status":"ORIGINAL_COMPILE_REPLAY_FULL_AUDIT_VERIFIED_PENDING_ROOT_ADMISSION","object":{"member":object_name,**fingerprint(obj),"crc32":indexed[object_name]["crc32"],"original_full_posix_mode":33188,"original_permission_mode":420},"endpoint_axioms":actual["endpoint_axioms"]})
                else:
                    ck("failed_third.no_object_replay_or_audit",object_name not in ns and W+"/evidence/"+stem+".official_replay.log" not in ns and W+"/evidence/"+stem+".imported_audit.log" not in ns and all(t["module"]!=module for t in run["targets"]))
                    log_name=W+"/evidence/"+stem+".compile.log"
                    failed_target={**common,"status":"OBSERVED_COMPILE_FAILURE_NO_NATIVE_ADMISSION","object":None,"replay_attempted":False,"imported_audit_attempted":False,"compile_log":{"member":log_name,**fingerprint(member(log_name))}}
                for si,stage in enumerate(stages):
                    stage_name=["compile","official_replay","imported_audit"][si]
                    key=stem+"."+stage_name
                    log_name=W+"/evidence/"+stem+"."+stage_name+".log"
                    log=member(log_name)
                    selected_expected.add(log_name)
                    ck(key+".exact_observed_stage_record",{k:v for k,v in stage.items() if k!="postcheck"}==wanted["stages"][si])
                    ck(key+".independent_command_outcome_bound",stage["module"]==module and stage["stage"]==stage_name and stage["status"]==("passed" if ti<2 else "failed") and stage["returncode"]==(0 if ti<2 else 1) and stage["command"]==commands[si] and stage["cwd"]==PREFIX+W+"/lean" and stage["log"]==stem+"."+stage_name+".log" and 0<stage["seconds"]<LIMITS["wall_seconds"])
                    ck(key+".complete_log_identity_mode",sha(log)==stage["log_sha256"] and indexed[log_name]["full_posix_mode"]==33188)
                    if ti<2:
                        if si==1 or (ti==0 and si==0):
                            ck(key+".exact_empty_original_output",log==b"")
                        else:
                            expected=("'"+theorem+"' depends on axioms: ["+", ".join(axioms)+"]").encode()
                            ck(key+".full_standard_axiom_output",len(log)==197 and b" ".join(log.split())==expected and b"sorryAx" not in log and b"error:" not in log)
                    else:
                        ck(key+".observed_failure_diagnostic_preserved",len(log)==12145 and sha(log)=="2f54f269f1111034ce22a37831bcf984c8740dc2b8bef88e50aeea5b08b2d3bf" and log.startswith(b"P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenFourteenthSupport.lean:529:30: error: application type mismatch\n") and b"error:" in log)
                    post=stage["postcheck"]
                    ck(key+".all49_unchanged_modes_links",post["status"]=="passed" and post["accepted_import_count"]==post["actual_link_count"]==49 and post["restored_objects"]=={"status":"passed","count":49} and post["failures"]==post["mode_failures"]==[])
                    ck(key+".same_cumulative_objects",post["new_object_hashes"]==cumulative)
                    runtime_check(key+".runtime",post["runtime"])

            selected_expected.update({B+".log",B+"/gate_pins.json",W+"-controller.log",W+"-export-manifest.json",W+"/evidence/imports/accepted_imports.json",W+"/evidence/imports/intake.json",RP+"-bootstrap-status.json",RP+"-download.log",RP+"-hydration.json",RP+"-hydration.log",RP+"-parent.log"})
            selected_rows=parse_json(local_bytes(R/"SELECTED_ORIGINAL_ROWS.json"))
            selected_actual={str(p.relative_to(R/"selected_originals")) for p in (R/"selected_originals").rglob("*") if p.is_file()}
            ck("selected.exact27_current_members",selected_actual==selected_expected=={r["original_path"] for r in selected_rows} and len(selected_expected)==len(selected_rows)==27)
            selected_map={r["original_path"]:r for r in selected_rows}
            for name in sorted(selected_expected):
                body=local_bytes(R/"selected_originals"/name)
                ck("selected.complete_original_equality."+name,body==member(name) and pinned(body,selected_map[name]))
            ck("failure.latest_postcheck_after_third",run["latest_postcheck"]==run["stages"][-1]["postcheck"])
            ck("failure.two_prior_objects_retained",run["failure_postcheck"]=={"status":"passed","accepted_import_count":49,"actual_link_count":49,"new_object_hashes":cumulative,"failures":[]} and run["failure_import_modes"]=={"status":"passed"})
            runtime_check("failure.final_runtime",run["failure_runtime_postcheck"])
            actual_objects=sorted(W+"/objects/"+modules[i].replace(".","/")+".olean" for i in range(2))
            intended_objects=sorted(W+"/objects/"+m.replace(".","/")+".olean" for m in modules)
            ck("export.only_two_actual_objects_three_allowed",sorted(n for n in names if n.endswith(".olean"))==actual_objects and export["allowed_new_objects"]==intended_objects)
            ck("run.strict_first_failure_stop",[(s["module"],s["stage"]) for s in run["stages"]]==[(m,s) for m in modules[:2] for s in ("compile","official_replay","imported_audit")]+[(modules[2],"compile")])
            details.update({"complete_member_count":len(names),"expanded_member_bytes":expanded,"export_payload_count":len(export["members"]),"mode_counts":mode_counts,"bootstrap_original_file_count":len(rowmap),"bootstrap_exported_file_count":len(bootstrap_names),"historical_old_binary_omissions":omissions,"omitted_historical_provider_joins":omission_joins,"original48_bootstrap_rows":len(baseline["files"]),"accepted_source_bodies_checked":len(intake["modules"]),"saved_receipt_bodies_checked":len(intake["receipts"]),"download_metadata_records":len(intake["downloads"]),"export_manifest":{"member":export_name,**fingerprint(export_body)},"run_receipt":{"member":W+"/evidence/run.json",**fingerprint(run_body)},"intake_receipt":fingerprint(intake_body),"active_pins":fingerprint(pb),"genuine_control_review":fingerprint(cb),"genuine_control_commit":X["active"]["control"]["commit"],"genuine_source_review_commit":X["source_review_commit"],"native_unit":fingerprint(native),"resource_limits":LIMITS,"frozen_issuance_snapshot":claim,"actual_launch_renewal":launch["claim"],"frozen_candidate_packet_tree":tree_identity(gitrows),"actual_active_packet_tree":tree_identity(active_rows),"original_controller_log":fingerprint(member(W+"-controller.log"))})
    except Exception as exc:
        ck("verifier.completed_all_required_sections",False,{"exception_type":type(exc).__name__,"message":str(exc),"classification":"DATA verifier/input inspection exception; no new native failure inferred"})
    ck("verification.two_successful_prefix_targets_one_observed_failure",len(targets)==2 and failed_target is not None)
    bad=[r for r in checks if not r["pass"]]
    report={
      "schema":1,
      "status":"PASS_HELD_ORIGINAL_THIRTEENTH49_PREFIX_DATA_VERIFICATION" if not bad else "FAIL_HELD_ORIGINAL_THIRTEENTH49_PREFIX_DATA_VERIFICATION",
      "P196":"UNDECIDED","original":{**X["original"],"outer":X["archive"]["outer"],"inner":X["archive"]["inner"]},
      "scope":SCOPE,"checks":checks,"check_count":len(checks),"failed_checks":bad,
      "successful_targets":targets,"failed_target":failed_target,"details":details,
      "original_acquisition_counters":{"LOG":0,"ART":1,"ART_closed":True,"collector":"Root64","new_original_calls_by_verifier":0},
      "role_disclosure":{"data_verifier":"cap_continuation","current_gate_author":False,"current_gate_independent_reviewer":True,"current_gate_author_identity":"audit_existing","related_source_roles":"Prior related tail-source review and alias repair authoring are disclosed. Current Thirteenth reflexivity repair and its genuine 2292 source review are separate authorities.","original_collector":"root","new_native_admission_by_verifier":False},
      "qualifications":{"complete_saved_outer_inner_archives_read":len(inventory)==3260,"exact_current_nonhistorical_run_path":True,"failed_aggregate_preserved":True,"two_successful_prefixes_require_separate_root_admission":True,"third_compile_failed_no_object_replay_audit":True,"old_import_object_roots_not_exported":True,"all_old_object_roots_not_claimed_as_fresh_body_reads":True,"accepted49_evidence":"Complete archived sources, identical provider and acceptance descriptors, initial object/link snapshots, seven stage guards and final failure guards. Seven deliberately omitted historical binaries retain exact immutable Git/provider identity; any complete saved receipt payloads are independently hashed.","runtime_evidence":"Whole immutable runtime manifest, saved hydration/export records, initial and seven stage runtime guards plus final failure guard. No runtime binary or archived script is executed.","historical_trace_keys_modes_unknowns_preserved":True,"no_raw_job_log_request":True,"no_theorem_admission_by_verifier":True},
      "execution":{"project_code_loaded":0,"controller":0,"project_helper":0,"AST":0,"Lean":0,"compiler":0,"official_replay":0,"native":0,"model":0,"provider":0,"original_endpoint":0,"ref_mutation":0}}
    report_body=json_bytes(report)
    report_name="THIRTEENTH49_ORIGINAL_DATA_CHECKS.json"
    (O/report_name).write_bytes(report_body)
    bindings={"schema":1,"original_local_inputs":inputs,"complete_original_zip_member_identities":inventory,"private_transfer_files_read":0}
    bindings_body=json_bytes(bindings)
    (O/"ORIGINAL_DATA_BINDINGS.json").write_bytes(bindings_body)
    reproduction={"schema":1,"kind":"standalone_saved_original_DATA_only","script":{"file":"VERIFY_ORIGINAL_NATIVE.py",**fingerprint(Path(__file__).read_bytes())},"boundaries":{"file":"ORIGINAL_BOUNDARIES.json",**fingerprint((Path(__file__).parent/"ORIGINAL_BOUNDARIES.json").read_bytes())},"input_directories":{"original":str(R),"active":str(A),"candidate":str(P)},"actual_current_git_rows":str(args.rows),"command":["python3",str(Path(__file__).resolve()),"--original",str(R),"--active",str(A),"--candidate",str(P),"--rows",str(args.rows),"--output",str(O)],"report":{"file":report_name,**fingerprint(report_body)},"bindings":{"file":"ORIGINAL_DATA_BINDINGS.json",**fingerprint(bindings_body)},"no_project_or_native_execution":True,"root_retains_custody_and_admission":True}
    (O/"REPRODUCTION.json").write_bytes(json_bytes(reproduction))
    print(json.dumps({"status":report["status"],"checks":len(checks),"failed":bad,"report":fingerprint(report_body),"bindings":fingerprint(bindings_body),"successful_prefix_objects":[t["object"] for t in targets],"failed_target_preserved":failed_target is not None}))
    return bool(bad)

if __name__=="__main__":
    raise SystemExit(main())

