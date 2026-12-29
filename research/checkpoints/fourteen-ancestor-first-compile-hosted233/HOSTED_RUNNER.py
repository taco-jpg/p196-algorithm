#!/usr/bin/env python3
"""One Root832-authorized strict compile. No replay, audit, proof-provider build, or branch write."""
from pathlib import Path
import datetime, json, os, re, shutil, subprocess, sys, time, traceback
from RESTORE_EXACT import ROOT, PACKET, REPO, BRANCH, Network, checked, exact_write, fingerprint, identity, require, restore, same, save, safe_relative, unique_json
B=ROOT/"evidence"/"target"
AUTHORITY_FILES=("ROOT_GRANT.json","RECOVERY_ENVELOPE.json","GLOBAL_ACT.json","GLOBAL_ACT.PUBLICATION.json","STAGE01_AUTHORITY.json","STAGE01_AUTHORITY.PUBLICATION.json","STAGE_INDEX.json","STAGE_INDEX.PUBLICATION.json","CONTROL_REVIEW.json")
TASK_ID="p196-manager803-fourteenancestor739e-full3-38-first-verification"
def task_ok(task,live=True):
    require(task["taskId"]==TASK_ID and task["agentNumber"]==832 and task["owner"]=="bowen" and task["fence"]==3,"Wrong operative principal/task/fence")
    require(task["status"]=="active" and task["resultEventId"] is None,"Inactive task")
    require(isinstance(task["updatedAt"],int) and isinstance(task["expiresAt"],int) and task["updatedAt"]<task["expiresAt"] and (not live or time.time()*1000<task["expiresAt"]),"Expired task")
def publication_ok(raw,pin):
    pub=unique_json(raw)
    require(pub["literal_readback"] is True and pub["git_blob"]==pin["git_blob"],"Missing genuine literal publication receipt")
def load_authorities(network,trigger,commit,control):
    require(set(trigger["authority_files"])==set(AUTHORITY_FILES),"Authority file set differs")
    bodies={}
    for filename in AUTHORITY_FILES:
        pin=trigger["authority_files"][filename]
        raw=network.packet_file(commit,PACKET+"/authority/"+filename,pin)
        require(raw==network.blob(pin),"Authority not exactly recoverable from original Git object")
        exact_write(control/filename,raw);bodies[filename]=raw
    return bodies
def validate_authorities(trigger,manifest,bodies,I,P):
    G=unique_json(bodies["ROOT_GRANT.json"]);E=unique_json(bodies["RECOVERY_ENVELOPE.json"])
    ACT=unique_json(bodies["GLOBAL_ACT.json"]);A=unique_json(bodies["STAGE01_AUTHORITY.json"])
    index=unique_json(bodies["STAGE_INDEX.json"]);review=unique_json(bodies["CONTROL_REVIEW.json"])
    pins={k:identity(v) for k,v in bodies.items()}
    require(G["authorized"] is True and G["execution_mode"]=="HOSTED_STRICT_COMPILE_ONLY","Root grant absent")
    task_ok(G["task"],False);task_ok(ACT["task"],False);task_ok(A["task"])
    for key in ("taskId","agentNumber","owner","fence"):
        require(G["task"][key]==ACT["task"][key]==A["task"][key]==P["task"][key],"Task-chain mismatch")
    require(G["authorized_native_stages"]==["01"] and G["maximum_native_invocations"]==1,"Grant expands stage scope")
    require(G["provider_builds_allowed"] is False and G["new_PREPARE_allowed"] is False,"Unapproved provider/PREPARE scope")
    require(same(G["input"],identity((ROOT/"evidence"/"packet"/"INPUT.json").read_bytes())),"Grant INPUT mismatch")
    require(same(G["plan"],identity((ROOT/"evidence"/"packet"/"NATIVE_PLAN.json").read_bytes())),"Grant PLAN mismatch")
    require(G["bounds"]==P["bounds"] and G["charged_before_active"]==I["charged_active_before"]==0 and G["charged_before_cleanup"]==I["charged_cleanup_before"]==0,"Allocation/history mismatch")
    require(G["foreign_history"]=="UNKNOWN" and G["parent_costs_reset"] is False,"History qualification lost")
    require(same(G["preparation_manifest"],trigger["preparation_manifest"]),"Grant manifest mismatch")
    require(G["approved_preparation_commit"]==trigger["approved_preparation_commit"],"Preparation commit mismatch")
    require(E["authorized"] is True and same(E["root_grant"],pins["ROOT_GRANT.json"]),"Envelope lacks Root grant")
    require(E["current_binding"]["durable_root"]==str(ROOT) and E["current_binding"]["filesystem_device"] is None,"Hosted physical binding must be observed")
    require(E["current_binding"]["hosted_backend"]=="GITHUB_HOSTED_EPHEMERAL_EXACT_BYTES_V1","Hosted backend mismatch")
    require(E["current_binding"]["old_executor_disposition"]=="CONFIRMED_ISOLATED_NEW_CARRIER","Incorrect historical executor claim")
    require(E["current_binding"]["stable_execution_carrier"]==dict(repository=REPO,branch=BRANCH,packet=PACKET,approved_preparation_commit=trigger["approved_preparation_commit"]),"Hosted carrier mismatch")
    require(E["current_binding"]["remote_checkpoint_index"] is not None,"Missing original checkpoint")
    require(E["accounting"]["conservative_charged_active_before"]==0 and E["accounting"]["conservative_charged_cleanup_before"]==0 and E["accounting"]["foreign_history"]=="UNKNOWN","Envelope debit mismatch")
    require(ACT["authorized"] is True and ACT["execution_protocol"]=="DURABLE_ACKNOWLEDGED_STAGE_V1","Global ACT missing")
    require(same(ACT["root_grant"],pins["ROOT_GRANT.json"]) and same(ACT["recovery_envelope"],pins["RECOVERY_ENVELOPE.json"]),"G/E/ACT chain mismatch")
    require(ACT["authorized_stage_ids"]==["01"] and ACT["replay_or_audit_authorized"] is False,"Global ACT expands scope")
    require(ACT["plan_git_blob"]==G["plan"]["git_blob"] and ACT["runner_git_blob"]==P["runner"]["git_blob"],"Global ACT selected bytes mismatch")
    require(same(ACT["stage_capture_script"],fingerprint(ROOT/"evidence"/"packet"/"CAPTURE_STAGE.py")),"Capture mismatch")
    publication_ok(bodies["GLOBAL_ACT.PUBLICATION.json"],pins["GLOBAL_ACT.json"])
    require(A["authorized"] is True and A["execution_protocol"]=="DURABLE_ACKNOWLEDGED_STAGE_V1","A01 missing")
    require(same(A["global_ACT"],pins["GLOBAL_ACT.json"]) and same(A["recovery_envelope"],pins["RECOVERY_ENVELOPE.json"]),"ACT/A01 chain mismatch")
    require(A["plan_git_blob"]==G["plan"]["git_blob"] and A["runner_git_blob"]==P["runner"]["git_blob"],"A01 selected bytes mismatch")
    require(A["stage_id"]=="01" and A["ordinal"]==0 and A["job"]==P["jobs"][0] and A["previous_ack"] is None,"A01 is not the single first compile")
    require(A["charged_before_active"]==0 and A["charged_before_cleanup"]==0 and A["per_target_bounds"]==P["bounds"],"A01 debit mismatch")
    publication_ok(bodies["STAGE01_AUTHORITY.PUBLICATION.json"],pins["STAGE01_AUTHORITY.json"])
    require(index["schema"]=="p196-root803-fourteenancestor-stage-index-v1" and index["module"]==I["module"],"Original Ancestor index identity changed")
    require(same(index["global_ACT"],pins["GLOBAL_ACT.json"]) and index["acknowledged_stages"]==[],"Unexpected acknowledged history")
    require(index.get("prior_attempts",[])==[] and index.get("preflight_recoveries",[])==[],"Unexpected unbound selected attempts")
    require(len(index["unresolved_dispatches"])==1 and index["unresolved_dispatches"][0]["stage_id"]=="01" and same(index["unresolved_dispatches"][0]["authority"],pins["STAGE01_AUTHORITY.json"]),"No unique original dispatch intent")
    require([e["kind"] for e in index["entries"]]==["INITIAL_BINDING","STAGE_DISPATCH_INTENT"],"Initial index event order differs")
    require(index["entries"][-1]["stage_id"]=="01" and same(index["entries"][-1]["authority"],pins["STAGE01_AUTHORITY.json"]),"Dispatch event authority mismatch")
    publication_ok(bodies["STAGE_INDEX.PUBLICATION.json"],pins["STAGE_INDEX.json"])
    require(review["approved"] is True and same(review["preparation_manifest"],trigger["preparation_manifest"]),"Current independent packet review missing")
    require(same(G["control_review"],pins["CONTROL_REVIEW.json"]),"Grant review identity mismatch")
    return pins,A
def main():
    require(len(sys.argv)==1,"No alternative target or command")
    env=os.environ
    require(env.get("GITHUB_REPOSITORY")==REPO and env.get("GITHUB_REF_NAME")==BRANCH and env.get("GITHUB_EVENT_NAME")=="push","Wrong repository/ref/event")
    require(env.get("RUNNER_ENVIRONMENT")=="github-hosted" and env.get("RUNNER_OS")=="Linux" and env.get("RUNNER_ARCH")=="X64","Not the isolated hosted backend")
    require(env.get("GITHUB_RUN_ATTEMPT")=="1" and re.fullmatch("[0-9]+",env.get("GITHUB_RUN_ID","")) is not None,"Rerun or unknown run")
    require(Path(env["RUNNER_TEMP"])==ROOT.parent,"Unexpected hosted temp root")
    commit=env["GITHUB_SHA"];require(re.fullmatch("[0-9a-f]{40}",commit) is not None,"Malformed commit")
    control=ROOT/"evidence"/"control";trigger=unique_json((control/"ACTIVATION.json").read_bytes())
    require(trigger["schema"]=="p196-manager832-ancestor-hosted-compile-activation-v1" and trigger["authorized"] is True,"Preparation is disabled")
    require(trigger["repository"]==REPO and trigger["branch"]==BRANCH and trigger["packet"]==PACKET,"Trigger target mismatch")
    require(trigger["authorized_stage_ids"]==["01"] and trigger["replay_or_audit_authorized"] is False,"Only compile01 may activate")
    require(trigger["run_attempt"]==1 and trigger["maximum_native_invocations"]==1,"Activation invocation bound")
    require(same(fingerprint(__file__),trigger["hosted_runner"]) and same(fingerprint(control/"RESTORE_EXACT.py"),trigger["restorer"]),"Selected hosted code mismatch")
    network=Network(control/"network",300)
    before=time.monotonic();dispatched=False;outer=None;result=None;failure=None;captured=False
    try:
        commit_record=unique_json(network.get("https://api.github.com/repos/"+REPO+"/git/commits/"+commit,2*1024*1024))
        exact_write(control/"ACTIVATION_COMMIT.json",(json.dumps(commit_record,indent=2)+"\n").encode())
        require(commit_record["sha"]==commit and len(commit_record["parents"])==1 and commit_record["parents"][0]["sha"]==trigger["approved_preparation_commit"],"Activation must be the direct successor of the reviewed disabled preparation")
        manifest_raw=network.packet_file(commit,PACKET+"/PREPARATION_MANIFEST.json",trigger["preparation_manifest"])
        exact_write(control/"PREPARATION_MANIFEST.json",manifest_raw);manifest=unique_json(manifest_raw)
        require(manifest["schema"]=="p196-ancestor832-disabled-hosted-packet-manifest-v1" and manifest["activation_file_present"] is False,"Wrong disabled manifest")
        require(manifest["repository"]==REPO and manifest["branch"]==BRANCH and manifest["packet"]==PACKET,"Manifest target differs")
        packet=ROOT/"evidence"/"packet";packet.mkdir(exist_ok=False);seen=set()
        for rec in manifest["files"]:
            name=rec["name"];safe_relative(name)
            require(name not in seen and name!="ACTIVATION.json" and not name.startswith("authority/"),"Duplicate or operative file in disabled preparation")
            seen.add(name);raw=network.packet_file(commit,PACKET+"/"+name,rec["identity"]);exact_write(packet/name,raw)
        for filename in ("HOSTED_RUNNER.py","RESTORE_EXACT.py","BUILD_CHECKER.py"):
            require((packet/filename).read_bytes()==(control/filename).read_bytes(),"Bootstrap code differs from selected packet")
        require(same(fingerprint(control/"WORKFLOW.yml"),manifest["workflow"]["identity"]),"Workflow differs from packet")
        I=unique_json((packet/"INPUT.json").read_bytes());P=unique_json((packet/"NATIVE_PLAN.json").read_bytes())
        require(I["mode"]=="hosted_compile_only" and len(P["jobs"])==1 and P["jobs"][0]["id"]=="01" and P["jobs"][0]["kind"]=="compile","Not a single compile plan")
        require(P["bounds"]==dict(module_active_seconds=450,module_cleanup_seconds=5,replay_seconds=180,sampled_group_rss_bytes=3*1024**3,address_space_bytes=8*1024**3),"Target limits changed")
        bodies=load_authorities(network,trigger,commit,control);pins,A=validate_authorities(trigger,manifest,bodies,I,P)
        receipt=restore(ROOT,packet,network)
        for filename,destination in [
            ("GLOBAL_ACT.json",B/"ACTIVATION.json"),("GLOBAL_ACT.PUBLICATION.json",B/"ACTIVATION_PUBLICATION.json"),
            ("RECOVERY_ENVELOPE.json",B/"RECOVERY_ENVELOPE.json"),("STAGE01_AUTHORITY.json",B/"stage_authorizations"/"01.json"),
            ("STAGE01_AUTHORITY.PUBLICATION.json",B/"stage_authorizations"/"01.publication.json")]:
            exact_write(destination,bodies[filename])
        task_ok(A["task"]);free=shutil.disk_usage(B).free
        require(free>=134217728,"Current target free space below original floor")
        require(not (B/"attempts").exists() and all(not Path(x).exists() for x in P["jobs"][0]["outputs"]),"Target is not fresh")
        H=dict(schema="p196-ancestor832-hosted-native-ready-v1",repository=REPO,branch=BRANCH,
            runner_environment=env["RUNNER_ENVIRONMENT"],run_attempt=env["GITHUB_RUN_ATTEMPT"],run_id=env["GITHUB_RUN_ID"],activation_commit=commit,
            target=str(B),filesystem_device=B.stat().st_dev,attempts_absent=True,absent_outputs=P["jobs"][0]["outputs"],
            plan=fingerprint(B/"NATIVE_PLAN.json"),input=fingerprint(B/"INPUT.json"),global_ACT=pins["GLOBAL_ACT.json"],
            stage_authorization=pins["STAGE01_AUTHORITY.json"],remote_dispatch_index=pins["STAGE_INDEX.json"],
            remote_dispatch_index_verified=True,remote_authority_bodies_verified=True,native_calls_before=0,replay_or_audit_authorized=False,
            metadata_receipt=fingerprint(B/"HOSTED_METADATA_READY.json"),current_free_bytes=free,minimum_free_bytes=134217728,
            current_task=A["task"],observed_unix_ns=time.time_ns(),bootstrap_restoration_seconds=time.monotonic()-before)
        save(B/"HOSTED_NATIVE_READY.json",H)
        argv=[sys.executable,"-u",str(B/"RUN_NATIVE.py"),"run_stage","01"]
        save(control/"CONTROLLER_DISPATCH.json",dict(argv=argv,cwd=str(B),wall_unix_ns=time.time_ns(),native_outcome="UNESTABLISHED",stage_id="01",authority=pins["STAGE01_AUTHORITY.json"],index=pins["STAGE_INDEX.json"],maximum_invocations=1))
        dispatched=True;started=time.monotonic()
        with (control/"controller.stdout").open("xb") as out,(control/"controller.stderr").open("xb") as err:
            process=subprocess.run(argv,cwd=B,env=env.copy(),stdout=out,stderr=err,check=False)
            out.flush();err.flush();os.fsync(out.fileno());os.fsync(err.fileno())
        outer=dict(argv=argv,cwd=str(B),exit_code=process.returncode,elapsed_seconds=time.monotonic()-started,
            stdout=fingerprint(control/"controller.stdout"),stderr=fingerprint(control/"controller.stderr"),controller_invocations=1)
        save(control/"CONTROLLER_EXECUTION.json",outer)
        result_path=B/"attempts"/"01"/"RESULT.json"
        if result_path.exists():
            result=unique_json(result_path.read_bytes())
            require(result["id"]=="01" and result["kind"]=="compile" and result["argv"]==P["jobs"][0]["argv"],"Original result binding mismatch")
            require(result["group_vacancy_checked"] is True and not result["remaining_live_group_members"],"Original result has no vacant process group")
            capture_argv=[sys.executable,"-u",str(B/"CAPTURE_STAGE.py"),str(B),"01"]
            with (control/"capture.stdout").open("xb") as out,(control/"capture.stderr").open("xb") as err:
                capture=subprocess.run(capture_argv,cwd=B,stdout=out,stderr=err,check=False)
                out.flush();err.flush();os.fsync(out.fileno());os.fsync(err.fileno())
            save(control/"CAPTURE_EXECUTION.json",dict(argv=capture_argv,exit_code=capture.returncode,stdout=fingerprint(control/"capture.stdout"),stderr=fingerprint(control/"capture.stderr"),candidate_native_calls=0))
            require(capture.returncode==0,"Original stage capsule not completed; retain originals")
            captured=True
        require(process.returncode==0 and result is not None,"Controller failure or missing original result; no retry")
        return 0 if result["status"]=="PASS" else 1
    except BaseException:
        failure=traceback.format_exc();return 1
    finally:
        summary=dict(schema="p196-ancestor832-hosted-first-compile-observation-v1",activation_commit=commit,
            run_id=env["GITHUB_RUN_ID"],run_attempt=env["GITHUB_RUN_ATTEMPT"],stage_controller_dispatched=dispatched,
            original_controller_outcome=outer,original_stage_result=identity((B/"attempts"/"01"/"RESULT.json").read_bytes()) if (B/"attempts"/"01"/"RESULT.json").exists() else None,
            stage_status=result.get("status") if result else "UNKNOWN" if dispatched else "NOT_DISPATCHED",
            active_seconds=result.get("active_seconds") if result else None,cleanup_seconds=result.get("cleanup_seconds") if result else None,
            cumulative_scope_active_seconds=result.get("cumulative_active_seconds") if result else None,
            cumulative_scope_cleanup_seconds=result.get("cumulative_cleanup_seconds") if result else None,
            original_history_preserved=True,exception=failure,elapsed_tooling_and_native_seconds=time.monotonic()-before,
            replay_calls=0,audit_calls=0,provider_proof_calls=0,new_PREPARE_calls=0,original_artifact_required=True,original_custody_complete=captured,
            durable_remote_ACK="PENDING_ROOT_ARTIFACT_RECOVERY",
            product_status="UNACCEPTED_PENDING_SAME_OBJECT_DEFAULT_REPLAY_FULL_AUDIT_AND_ROOT_ADMISSION",
            admission=False,original29="UNBOUND",P196="UNDECIDED")
        save(ROOT/"evidence"/"HOSTED_OBSERVATION.json",summary);print(json.dumps(summary),flush=True)
if __name__=="__main__":
    try: exit_code=main()
    except BaseException:
        save(ROOT/"evidence"/"HOSTED_PREENTRY_FAILURE.json",dict(traceback=traceback.format_exc(),status="EARLY_HOSTED_VALIDATION_FAILURE",target_launch_not_authorized_by_this_failure=True))
        raise
    sys.exit(exit_code)
