def activation_guard():
    require(PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE","Disabled preparation cannot enter")
    require(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository identity")
    require(os.environ.get("GITHUB_EVENT_NAME")=="push" and
            os.environ.get("GITHUB_REF")=="refs/heads/main","Activation push on main")
    require(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","No workflow retry")
    head=os.environ["GITHUB_SHA"]
    raw=(Path(os.environ["RUNNER_TEMP"])/"original-guard18-ACTIVATE.json").read_bytes()
    activation=json.loads(raw)
    self_raw=Path(__file__).read_bytes()
    self_pin={"git_blob":blobsha(self_raw),"bytes":len(self_raw),"sha256":sha(self_raw)}
    authority_raw=get_blob(AUTHORITY_PIN);a=json.loads(authority_raw)
    require(a["schema"]=="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1" and
            a["status"]=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE" and
            a["execution_authorized"] is True,"Explicit Root authority")
    expected={"schema":"P196_ORIGINAL_GUARD_ACTIVATION_V1","status":"ROOT_ACTIVATED","task":TASK,
        "controller":self_pin,"authority":AUTHORITY_PIN,"manifest":MANIFEST_PIN,
        "selection":a["selection"],"workflow":activation.get("workflow"),
        "stage_commit":activation.get("stage_commit"),"automatic_retry_allowed":False}
    require(activation==expected,"Exact Root activation fields")
    stage=activation["stage_commit"]
    require(isinstance(stage,str) and re.fullmatch(r"[0-9a-f]{40}",stage) is not None,
            "Prepared stage identity")
    commit=api_json("/repos/"+REPO+"/commits/"+head)
    require(commit.get("sha")==head and [p["sha"] for p in commit["parents"]]==[stage],
            "Exact sole activation parent")
    files=commit.get("files")
    require(isinstance(files,list) and len(files)==1 and files[0]["filename"]==ACTIVATION_PATH and
            files[0]["status"]=="added" and files[0]["sha"]==blobsha(raw),"Activation-only child")
    run=api_json("/repos/"+REPO+"/actions/runs/"+os.environ["GITHUB_RUN_ID"])
    require(run["head_sha"]==head and run["event"]=="push" and run["head_branch"]=="main" and
            run["run_attempt"]==a["run_attempt"]==1 and run["run_number"]==a["workflow_run_number"]==1 and
            run["repository"]["full_name"]==REPO and run["path"]==WORKFLOW_PATH,
            "Exact separate original workflow")
    stage_files=[(CHECKPOINT_ROOT+"/CONTROLLER.py",self_pin),
        (CHECKPOINT_ROOT+"/AUTHORITY.json",AUTHORITY_PIN),
        (CHECKPOINT_ROOT+"/MANIFEST.json",MANIFEST_PIN),
        (CHECKPOINT_ROOT+"/SELECTION.json",a["selection"]),(WORKFLOW_PATH,activation["workflow"])]
    for path,pin in stage_files: check(content_at(path,stage),pin,"Prepared stage "+path)
    save(OUT/"ACTIVATION_CUSTODY.json",{"activation_commit":head,"stage_commit":stage,
        "run_id":int(os.environ["GITHUB_RUN_ID"]),"run_attempt":1,"controller":self_pin,
        "authority":AUTHORITY_PIN,"workflow":activation["workflow"],
        "stage_files":[{"path":p,"pin":q} for p,q in stage_files],
        "whole_activation":activation,"whole_run_metadata":run,"whole_activation_commit":commit,
        "compiler_invocations":0})
    (OUT/"AUTHORITY.json").write_bytes(authority_raw);(OUT/"ACTIVATE.json").write_bytes(raw)
    return a
