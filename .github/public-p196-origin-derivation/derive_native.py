#!/usr/bin/env python3
"""Strict measured origin derivation with separate, reversible candidate output."""
import argparse,base64,copy,hashlib,importlib.util,json,os,re,resource,selectors,signal,socket,stat,subprocess,sys,time
from pathlib import Path
sys.dont_write_bytecode=True

class Refusal(RuntimeError):
    pass

def require(value, message):
    if not value:
        raise Refusal(message)

def pin_bytes(raw):
    return {"bytes":len(raw),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest()}

def strict_json(raw):
    def unique(pairs):
        result={}
        for key,value in pairs:
            require(key not in result,"Duplicate JSON object key")
            result[key]=value
        return result
    def constant(value):
        raise Refusal("Nonfinite JSON number")
    return json.loads(raw.decode("utf-8"),object_pairs_hook=unique,parse_constant=constant)

def json_bytes(value):
    return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode()

def safe_name(name):
    require(type(name) is str and name and not name.startswith("/") and "\\" not in name,"Unsafe relative input path")
    require(all(part and part not in (".","..",".git") for part in name.split("/")),"Unsafe relative component")
    require(not any(ord(c)<32 or ord(c)==127 for c in name),"Control character in path")
    return name

def regular_path(root,name):
    current=Path(root).resolve()
    for part in safe_name(name).split("/"):
        current=current/part
        require(not current.is_symlink(),"Symlink in selected path")
    require(current.is_file() and stat.S_ISREG(current.lstat().st_mode),"Ordinary selected file required")
    return current

def measure_file(path,limit):
    path=Path(path);require(not path.is_symlink(),"No symlink input")
    before=path.stat()
    require(stat.S_ISREG(before.st_mode) and before.st_size<=limit,"Input size or kind")
    a=hashlib.sha1(b"blob "+str(before.st_size).encode()+b"\0");b=hashlib.sha256();amount=0
    with path.open("rb") as stream:
        for block in iter(lambda:stream.read(1048576),b""):
            amount+=len(block);require(amount<=limit,"Input exceeded bound")
            a.update(block);b.update(block)
    after=path.stat()
    require(not path.is_symlink(),"Input became a symlink while measured")
    require(all(getattr(before,f)==getattr(after,f) for f in ("st_dev","st_ino","st_size","st_mtime_ns","st_ctime_ns","st_mode")),"Input changed while measured")
    require(amount==before.st_size,"Complete file measurement")
    return {"bytes":amount,"git_blob":a.hexdigest(),"sha256":b.hexdigest()}

def selected_input(root,row):
    path=regular_path(root,row["path"])
    mode="100755" if path.stat().st_mode&0o111 else "100644"
    actual=measure_file(path,row["bytes"])
    require(mode==row["mode"] and all(actual[k]==row[k] for k in actual),"Pinned input mismatch: "+row["path"])
    return path

def atomic_output(out,name,raw):
    out=Path(out);require(out.is_dir() and not out.is_symlink(),"External output directory required")
    target=out/safe_name(name)
    require(target.parent==out and not target.exists(),"Output exists or is nested")
    temporary=out/(name+".writing")
    with temporary.open("xb") as stream:
        stream.write(raw);stream.flush();os.fsync(stream.fileno())
    os.replace(temporary,target)
    return pin_bytes(raw)

def no_git_environment():
    env={k:v for k,v in os.environ.items() if not k.startswith("GIT_") and k not in ("P196_ORIGIN_GIT_READ_TOKEN","GITHUB_TOKEN","GH_TOKEN")}
    env.update(GIT_NO_REPLACE_OBJECTS="1",GIT_NO_LAZY_FETCH="1",GIT_OPTIONAL_LOCKS="0",GIT_TERMINAL_PROMPT="0",GIT_ALLOW_PROTOCOL="",GIT_PROTOCOL_FROM_USER="0",GIT_CONFIG_NOSYSTEM="1",GIT_CONFIG_GLOBAL=os.devnull,GIT_CONFIG_SYSTEM=os.devnull)
    return env
def run_owned(command,*,cwd,env,timeout,limit,stdin=None):
    process=None;chunks=[bytearray(),bytearray()]
    mask=signal.pthread_sigmask(signal.SIG_BLOCK,{signal.SIGTERM,signal.SIGINT,signal.SIGALRM})
    try:
        try:
            process=subprocess.Popen(command,cwd=cwd,env=env,stdin=subprocess.PIPE if stdin is not None else subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True,preexec_fn=lambda:signal.pthread_sigmask(signal.SIG_SETMASK,mask))
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK,mask)
        deadline=time.monotonic()+timeout
        with selectors.DefaultSelector() as selected:
            sent=0
            if stdin is not None:
                require(type(stdin) is bytes,"Exact command stdin bytes required")
                os.set_blocking(process.stdin.fileno(),False)
                if stdin:selected.register(process.stdin,selectors.EVENT_WRITE,2)
                else:process.stdin.close()
            for index,stream in enumerate((process.stdout,process.stderr)):
                os.set_blocking(stream.fileno(),False);selected.register(stream,selectors.EVENT_READ,index)
            while selected.get_map():
                remaining=deadline-time.monotonic()
                require(remaining>0,"Owned command timeout")
                for key,_ in selected.select(min(remaining,0.2)):
                    if key.data==2:
                        sent+=os.write(key.fileobj.fileno(),stdin[sent:sent+65536])
                        if sent==len(stdin):selected.unregister(key.fileobj);key.fileobj.close()
                        continue
                    block=os.read(key.fileobj.fileno(),65536)
                    if not block:
                        selected.unregister(key.fileobj);key.fileobj.close();continue
                    chunks[key.data].extend(block)
                    require(len(chunks[key.data])<=limit,"Owned output bound")
        code=process.wait(timeout=max(0.01,deadline-time.monotonic()))
        survived=False
        try:
            os.killpg(process.pid,0);survived=True
        except ProcessLookupError:
            pass
        require(not survived,"Owned process group survived completion")
        return code,bytes(chunks[0]),bytes(chunks[1])
    finally:
        if process is not None:
            try:os.killpg(process.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            try:process.wait(timeout=30)
            except subprocess.TimeoutExpired as error:raise Refusal("Owned process did not terminate") from error
            for stream in (process.stdin,process.stdout,process.stderr):
                if stream is not None and not stream.closed:stream.close()

def local_git(root,arguments,*,stdin=None,timeout=120,limit=67108864):
    code,out,err=run_owned(["git","--no-replace-objects","--no-lazy-fetch","--no-optional-locks",*arguments],cwd=root,env=no_git_environment(),timeout=timeout,limit=limit,stdin=stdin)
    require(code==0,"Local Git failed: "+" ".join(arguments[:2])+": "+err.decode("utf-8","replace")[:500])
    return out

def git_state(root,expected=None):
    root=Path(root).resolve()
    require((root/".git").is_dir() and not (root/".git").is_symlink(),"Standalone exact checkout required")
    require(not (root/".git/commondir").exists() and not (root/".git/objects/info/alternates").exists(),"No external Git object redirection")
    top=local_git(root,["rev-parse","--show-toplevel"]).decode().strip()
    require(Path(top).resolve()==root,"Exact checkout root")
    head=local_git(root,["rev-parse","--verify","HEAD"]).decode().strip()
    tree=local_git(root,["rev-parse","--verify","HEAD^{tree}"]).decode().strip()
    status=local_git(root,["status","--porcelain=v1","-z","--untracked-files=all"])
    require(status==b"","Source checkout is not clean")
    refs=local_git(root,["for-each-ref","--format=%(refname) %(objectname)"])
    require(not local_git(root,["for-each-ref","--format=%(refname)","refs/replace"]),"Unexpected replacement refs")
    result={"commit":head,"tree":tree,"status":pin_bytes(status),"refs":pin_bytes(refs)}
    if expected is not None:
        require(head==expected["commit"] and tree==expected["tree"],"Selected source HEAD/tree")
        entries=local_git(root,["ls-tree","-r","-z","--full-tree","HEAD"])
        records=entries.split(b"\0");require(records[-1]==b"","Complete tracked source records")
        for row in records[:-1]:
            header,name=row.split(b"\t",1);mode,kind,sha=header.split()
            require(mode in (b"100644",b"100755") and kind==b"blob" and re.fullmatch(b"[0-9a-f]{40}",sha),"Ordinary tracked source")
            safe_name(name.decode())
        require(len(records)-1==expected["files"],"Complete source file count")
        result["files"]=len(records)-1;result["tracked_tree_records"]=pin_bytes(entries)
    return result
def exact_pin(value):
    require(type(value) is dict and set(value)=={"bytes","git_blob","sha256"},"Exact whole pin fields")
    require(type(value["bytes"]) is int and value["bytes"]>=0 and type(value["git_blob"]) is str and re.fullmatch("[0-9a-f]{40}",value["git_blob"]) and type(value["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",value["sha256"]),"Exact whole pin values")
    return value

def input_snapshot(source,contract):
    rows=[contract["manifest_before"],contract["request"],*contract["maintained_sources"].values()]
    result={}
    for row in rows:
        path=selected_input(source,row)
        actual=measure_file(path,row["bytes"])
        require(all(actual[key]==row[key] for key in actual),"Repeated selected-input identity")
        result[row["path"]]={"mode":row["mode"],**actual}
    return result

def load_context(args):
    source=Path(args.source).resolve();ci=Path(args.ci).resolve();out=Path(args.out).resolve()
    require(source!=ci and not source.is_relative_to(ci) and not ci.is_relative_to(source),"Separate source and control checkouts")
    require(not out.is_relative_to(source) and not out.is_relative_to(ci),"Outputs must remain outside both checkouts")
    contract_path=Path(args.contract).resolve();binding_path=Path(args.binding).resolve()
    require(contract_path.is_relative_to(ci) and binding_path.is_relative_to(ci),"Selected control files must belong to the CI checkout")
    contract_raw=contract_path.read_bytes();binding_raw=binding_path.read_bytes()
    require(len(contract_raw)<=65536 and len(binding_raw)<=32768,"Control input bounds")
    require(type(args.binding_sha256) is str and re.fullmatch("[0-9a-f]{64}",args.binding_sha256) and hashlib.sha256(binding_raw).hexdigest()==args.binding_sha256,"Genuine supplied Root binding digest")
    contract=strict_json(contract_raw);binding=strict_json(binding_raw)
    require(contract["schema"]=="p196.native-historical-origin-derivation-contract.v1" and contract["root_selection"] is None,"Exact inert contract schema")
    require(set(binding)=={"schema","contract","driver","tests","canonical_source","expected_ci_parents","expected_branch","expected_run_number","expected_attempt","root_review","allow_finite_commit_acquisition","allow_offline_derivation","source_mutations","manifest_adoption"},"Exact Root binding fields")
    require(binding["schema"]=="p196.native-historical-origin-derivation-root.v1","Root binding schema")
    require(exact_pin(binding["contract"])==pin_bytes(contract_raw) and exact_pin(binding["driver"])==measure_file(Path(__file__),262144),"Current driver and contract Root binding")
    require(exact_pin(binding["tests"])==measure_file(Path(__file__).with_name("test_derive_native.py"),131072),"Current complete fixture source Root binding")
    exact_pin(binding["root_review"])
    require(binding["canonical_source"]==contract["canonical_source"] and binding["allow_finite_commit_acquisition"] is True and binding["allow_offline_derivation"] is True and binding["source_mutations"] is False and binding["manifest_adoption"] is False,"Root bounded acquisition/derivation selection")
    require(binding["expected_branch"]=="organization/synthetic-migration-fixtures-01","Existing selected CI branch only")
    require(type(binding["expected_run_number"]) is int and binding["expected_run_number"]>=1 and type(binding["expected_attempt"]) is int and binding["expected_attempt"]==1,"Exact selected run attempt")
    require(os.environ.get("GITHUB_REPOSITORY")==contract["repository"] and os.environ.get("GITHUB_REF")=="refs/heads/"+binding["expected_branch"] and os.environ.get("GITHUB_EVENT_NAME")=="push","Actual workflow event/repository")
    require(os.environ.get("GITHUB_RUN_NUMBER")==str(binding["expected_run_number"]) and os.environ.get("GITHUB_RUN_ATTEMPT")==str(binding["expected_attempt"]),"Actual run selection")
    ci_state=git_state(ci)
    require(ci_state["commit"]==os.environ.get("GITHUB_SHA"),"Actual CI checkout/event commit")
    commit=local_git(ci,["cat-file","-p","HEAD"]).split(b"\n\n",1)[0].splitlines()
    parents=[x[7:].decode("ascii") for x in commit if x.startswith(b"parent ")]
    require(type(binding["expected_ci_parents"]) is list and 1<=len(parents)<=2 and parents==binding["expected_ci_parents"] and all(re.fullmatch("[a-f0-9]{40}",x) for x in parents),"Actual exact selected CI parents")
    source_state=git_state(source,contract["canonical_source"])
    measured=input_snapshot(source,contract)
    helper_path=source/"tools/historical_origins.py"
    spec=importlib.util.spec_from_file_location("_p196_measured_origin_reader",helper_path)
    require(spec is not None and spec.loader is not None,"Exact adopted helper loader")
    helper_raw=helper_path.read_bytes()
    require(pin_bytes(helper_raw)=={key:contract["maintained_sources"]["tools/historical_origins.py"][key] for key in ("bytes","git_blob","sha256")},"Exactly authenticated adopted helper bytes")
    helper=importlib.util.module_from_spec(spec);exec(compile(helper_raw,str(helper_path),"exec"),helper.__dict__)
    manifest_raw=(source/contract["manifest_before"]["path"]).read_bytes()
    request_raw=(source/contract["request"]["path"]).read_bytes()
    require(pin_bytes(manifest_raw)=={key:contract["manifest_before"][key] for key in ("bytes","git_blob","sha256")} and pin_bytes(request_raw)=={key:contract["request"][key] for key in ("bytes","git_blob","sha256")},"Every parsed map/request byte is authenticated")
    manifest=strict_json(manifest_raw);request=strict_json(request_raw)
    require(type(manifest) is dict and "historical_origins" not in manifest,"Literal original map must precede any many-origin insertion")
    require(request["schema"]=="p196.historical-origin-requests.v1" and request["operative_historical_origins"] is None,"Exact still-unmeasured requests")
    return {"source":source,"ci":ci,"out":out,"contract":contract,"binding":binding,"contract_pin":pin_bytes(contract_raw),"binding_pin":pin_bytes(binding_raw),"source_state":source_state,"ci_state":ci_state,"inputs":measured,"helper":helper,"manifest":manifest,"manifest_raw":manifest_raw,"request":request}

def build_domain(helper,manifest,request,limits,expected=None):
    require(type(manifest) is dict and "historical_origins" not in manifest,"Original map already has a many-origin field")
    require(type(request) is dict and request.get("schema")=="p196.historical-origin-requests.v1","Request schema")
    raw_rows=request.get("historical_origin_requests")
    require(type(raw_rows) is list,"Complete request rows")
    prior=helper.HistoricalOrigins(manifest).rows()
    canonical={};qualified={};requested=set();request_commits=set();legacy_commits=set()
    def add(row,is_request):
        path=row["path"];value=(row["blob"],row["mode"],row["bytes"])
        require(path not in canonical or canonical[path]==value,"Conflicting canonical tuple")
        canonical[path]=value
        for origin in row["origins"]:
            key=(origin["source_commit"],origin["source_path"]);target=(path,*value)
            require(key not in qualified or qualified[key]==target,"Conflicting qualified original destination")
            qualified[key]=target
            (request_commits if is_request else legacy_commits).add(origin["source_commit"])
    for row in prior:add(row,False)
    request_origins=0;request_bytes=0
    for raw in raw_rows:
        row=helper._row(raw,request=True)
        require(row["path"] not in requested,"Duplicate request path")
        requested.add(row["path"]);request_origins+=len(row["origins"]);request_bytes+=row["bytes"]
        add(row,True)
    if expected is not None:
        require(len(raw_rows)==expected["canonical_payloads"] and request_origins==expected["qualified_origins"] and request_bytes==expected["canonical_bytes"] and len(request_commits)==expected["source_commits"],"Exact selected request population")
        require(request["counts"]["source_occurrences"]==expected["source_occurrences"] and request["counts"]["duplicate_qualified_occurrences"]==expected["duplicate_qualified_occurrences"],"Exact preserved occurrence population")
    commits=sorted(request_commits|legacy_commits)
    require(len(commits)<=limits["maximum_original_commits"],"Finite original commit bound")
    total=sum(t[2] for t in canonical.values())
    require(total<=limits["maximum_selected_payload_bytes"] and all(t[2]<=limits["maximum_single_payload_bytes"] for t in canonical.values()),"Finite selected byte bounds")
    rows=[{"path":name,"git_blob":t[0],"mode":t[1],"bytes":t[2]} for name,t in sorted(canonical.items())]
    qualification=[{"source_commit":k[0],"source_path":k[1],"canonical_path":v[0],"git_blob":v[1],"mode":v[2],"bytes":v[3]} for k,v in sorted(qualified.items())]
    return {"commits":commits,"request_commits":sorted(request_commits),"legacy_commits":sorted(legacy_commits),"canonical_expected_tuples":rows,"qualified_tuple_index":pin_bytes(json_bytes(qualification)),"counts":{"request_paths":len(requested),"request_origins":request_origins,"request_bytes":request_bytes,"legacy_paths":len(prior),"legacy_origins":sum(len(r["origins"]) for r in prior),"selected_paths":len(canonical),"selected_origins":len(qualified),"selected_bytes":total,"original_commits":len(commits)}}
def base_plan(ctx):
    c=ctx["contract"]
    domain=build_domain(ctx["helper"],ctx["manifest"],ctx["request"],c["limits"],c["request_domain"])
    require(domain["counts"]["selected_paths"]<=c["canonical_source"]["files"],"Selected payload path count")
    return {"schema":"p196.native-historical-origin-derivation-plan.v1","contract":ctx["contract_pin"],"root_binding":ctx["binding_pin"],"source":ctx["source_state"],"ci":ctx["ci_state"],"inputs":ctx["inputs"],"domain":domain,"original_Actions_requests":0,"source_mutations":False,"payload_digests_measured":False}

def prepare(ctx):
    out=ctx["out"];require(not out.exists(),"Fresh output directory required")
    out.mkdir(mode=0o700,parents=True)
    plan=base_plan(ctx)
    plan["acquisition_environment"]={"network_namespace":os.readlink("/proc/self/ns/net"),"uid":os.getuid(),"gid":os.getgid(),"source_owner":ctx["source"].stat().st_uid}
    require(plan["acquisition_environment"]["uid"]==plan["acquisition_environment"]["source_owner"] and os.getuid()!=0,"Unprivileged checkout owner required")
    require(git_state(ctx["source"],ctx["contract"]["canonical_source"])==ctx["source_state"] and input_snapshot(ctx["source"],ctx["contract"])==ctx["inputs"],"Unchanged complete prepare inputs")
    identity=atomic_output(out,"plan.json",json_bytes(plan))
    return {"phase":"prepare","status":"FINITE_DOMAIN_RECORDED","plan":identity,"counts":plan["domain"]["counts"]}

def checked_plan(ctx):
    raw=(ctx["out"]/"plan.json").read_bytes();require(len(raw)<=67108864,"Prepared plan bound")
    plan=strict_json(raw);environment=plan.get("acquisition_environment")
    require(type(environment) is dict and set(environment)=={"network_namespace","uid","gid","source_owner"},"Exact acquisition environment record")
    reduced=dict(plan);del reduced["acquisition_environment"]
    require(reduced==base_plan(ctx),"Recomputed exact finite plan")
    require(type(environment["uid"]) is int and environment["uid"]>0 and environment["uid"]==environment["source_owner"]==ctx["source"].stat().st_uid,"Exact selected source owner")
    return plan,pin_bytes(raw)

def inspect_local_commits(source,commits):
    observations=[]
    for start in range(0,len(commits),128):
        batch=commits[start:start+128];data=("".join(x+"\n" for x in batch)).encode("ascii")
        raw=local_git(source,["cat-file","--batch-check=%(objectname) %(objecttype)"],stdin=data)
        require(raw=="".join(x+" commit\n" for x in batch).encode("ascii"),"Every selected original commit is local and exact")
        observations.append(pin_bytes(raw))
    return observations
def fetch_environment(token):
    require(type(token) is str and token and not any(c in token for c in "\r\n\0"),"Ephemeral read token required")
    env=no_git_environment()
    authorization="AUTHORIZATION: basic "+base64.b64encode(("x-access-token:"+token).encode()).decode("ascii")
    env.update(GIT_ALLOW_PROTOCOL="https",GIT_CONFIG_COUNT="3",
               GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",GIT_CONFIG_VALUE_0=authorization,
               GIT_CONFIG_KEY_1="gc.auto",GIT_CONFIG_VALUE_1="0",
               GIT_CONFIG_KEY_2="maintenance.auto",GIT_CONFIG_VALUE_2="false")
    return env,authorization

def fetch_command(commits):
    require(type(commits) is list and commits and len(commits)<=16 and len(set(commits))==len(commits) and all(type(c) is str and re.fullmatch("[0-9a-f]{40}",c) for c in commits),"Exact finite fetch batch")
    return ["git","--no-replace-objects","--no-lazy-fetch","--no-optional-locks",
            "fetch","--quiet","--no-tags","--no-write-fetch-head","--recurse-submodules=no",
            "--depth=1","--filter=blob:none","--","origin",*commits]

def config_names(source):
    raw=local_git(source,["config","--local","--name-only","--list"])
    names=raw.decode().splitlines()
    for name in names:
        lower=name.lower()
        require("extraheader" not in lower and not lower.startswith(("credential.","url.","include.","includeif.")) and not lower.endswith(".proxy") and lower not in ("core.sshcommand","core.fsmonitor","core.hookspath"),"No persistent acquisition or command redirection")
    return names

def optional_file_pin(path):
    path=Path(path)
    if not path.exists():return None
    return measure_file(path,67108864)

def journal_event(stream,value):
    stream.write((json.dumps(value,ensure_ascii=False,separators=(",",":"))+"\n").encode())
    stream.flush();os.fsync(stream.fileno())

def acquire(ctx):
    plan,plan_pin=checked_plan(ctx);c=ctx["contract"];out=ctx["out"];source=ctx["source"]
    require(os.readlink("/proc/self/ns/net")==plan["acquisition_environment"]["network_namespace"],"Fetch phase namespace correspondence")
    require(os.getuid()==plan["acquisition_environment"]["uid"],"Fetch checkout owner")
    origin=local_git(source,["config","--get","remote.origin.url"]).decode().strip()
    require(origin in c["acquisition"]["origin_urls"],"Exact own-repository origin")
    names_before=config_names(source)
    fetch_head_before=optional_file_pin(source/".git/FETCH_HEAD")
    require(not (out/"fetch_journal.json").exists() and not (out/"fetch_events.jsonl").exists(),"No automatic acquisition restart")
    records=[];amount=0;token=None;environment=None
    try:
        token=os.environ.pop(c["acquisition"]["credential_environment"],None)
        environment,authorization=fetch_environment(token)
        with (out/"fetch_events.jsonl").open("xb") as events:
            for start in range(0,len(plan["domain"]["commits"]),16):
                batch=plan["domain"]["commits"][start:start+16];ordinal=len(records)
                journal_event(events,{"ordinal":ordinal,"state":"INTENT","commits":batch})
                command=fetch_command(batch)
                code,stdout,stderr=run_owned(command,cwd=source,env=environment,timeout=c["limits"]["command_wall_seconds"],limit=c["limits"]["fetch_output_bytes"])
                forbidden=[token.encode(),authorization.encode(),authorization.split(" ",2)[2].encode()]
                require(not any(secret and secret in stream for secret in forbidden for stream in (stdout,stderr)),"Credential appeared in acquisition output; raw output not retained")
                amount+=len(stdout)+len(stderr)
                require(amount<=67108864,"Total fetch diagnostic bound")
                stdout_pin=atomic_output(out,"fetch-%03d.stdout.log"%ordinal,stdout)
                stderr_pin=atomic_output(out,"fetch-%03d.stderr.log"%ordinal,stderr)
                row={"ordinal":ordinal,"commits":batch,"command":command,"returncode":code,"stdout":stdout_pin,"stderr":stderr_pin}
                records.append(row);journal_event(events,{"ordinal":ordinal,"state":"RETURNED","record":row})
                require(code==0,"Finite original commit acquisition failed")
    finally:
        if environment is not None:
            for key in tuple(environment):
                if key.startswith("GIT_CONFIG_"):environment.pop(key,None)
        token=None
        os.environ.pop(c["acquisition"]["credential_environment"],None)
    local_commits=inspect_local_commits(source,plan["domain"]["commits"])
    names_after=config_names(source)
    allowed={"remote.origin.promisor","remote.origin.partialclonefilter","extensions.partialclone"}
    require(set(names_before)<=set(names_after) and set(names_after)-set(names_before)<=allowed,"Only filtered-object configuration additions")
    require(local_git(source,["config","--get","remote.origin.url"]).decode().strip()==origin,"Original origin unchanged")
    fetch_head_after=optional_file_pin(source/".git/FETCH_HEAD")
    require(fetch_head_after==fetch_head_before,"FETCH_HEAD remains unchanged")
    source_after=git_state(source,c["canonical_source"]);ci_after=git_state(ctx["ci"])
    inputs_after=input_snapshot(source,c)
    require(source_after==ctx["source_state"] and ci_after==ctx["ci_state"] and inputs_after==ctx["inputs"],"Source, CI, refs and selected bytes unchanged after acquisition")
    journal={"schema":"p196.native-historical-origin-fetch-journal.v1","plan":plan_pin,"complete":True,"records":records,"commits":plan["domain"]["commits"],"local_commit_observations":local_commits,"configuration_names_before":names_before,"configuration_names_after":names_after,"fetch_head_before":fetch_head_before,"fetch_head_after":fetch_head_after,"source_before":ctx["source_state"],"source_after":source_after,"ci_before":ctx["ci_state"],"ci_after":ci_after,"inputs_before":ctx["inputs"],"inputs_after":inputs_after,"diagnostic_bytes":amount,"events":measure_file(out/"fetch_events.jsonl",67108864),"original_Actions_requests":0,"credential_persistence":False,"refs_changed":False}
    identity=atomic_output(out,"fetch_journal.json",json_bytes(journal))
    return {"phase":"acquire","status":"EXACT_FINITE_COMMITS_LOCAL","journal":identity,"commits":len(journal["commits"]),"batches":len(records)}

def validate_fetch_journal(out,plan,plan_pin):
    out=Path(out);raw=(out/"fetch_journal.json").read_bytes()
    require(len(raw)<=67108864,"Fetch journal bound")
    journal=strict_json(raw)
    require(journal["schema"]=="p196.native-historical-origin-fetch-journal.v1" and journal["plan"]==plan_pin and journal["complete"] is True,"Complete exact acquisition journal")
    commits=plan["domain"]["commits"]
    require(journal["commits"]==commits and [c for row in journal["records"] for c in row["commits"]]==commits,"Only exact finite acquisition domain")
    require(len(journal["records"])==(len(commits)+15)//16,"Exact acquisition batch domain")
    expected_events=[]
    for i,row in enumerate(journal["records"]):
        batch=commits[i*16:(i+1)*16]
        require(row["ordinal"]==i and row["commits"]==batch and row["command"]==fetch_command(batch) and type(row["returncode"]) is int and row["returncode"]==0,"Complete successful exact fetch batch")
        for label in ("stdout","stderr"):
            require(measure_file(out/("fetch-%03d.%s.log"%(i,label)),8388608)==row[label],"Complete fetch diagnostic body")
        expected_events.extend([{"ordinal":i,"state":"INTENT","commits":batch},{"ordinal":i,"state":"RETURNED","record":row}])
    events=(out/"fetch_events.jsonl").read_bytes()
    require(pin_bytes(events)==journal["events"] and [strict_json(line) for line in events.splitlines()]==expected_events,"Complete durable intent/result journal")
    require(journal["source_before"]==journal["source_after"]==plan["source"] and journal["ci_before"]==journal["ci_after"]==plan["ci"] and journal["inputs_before"]==journal["inputs_after"]==plan["inputs"],"Acquisition source and CI invariance")
    require(journal["fetch_head_before"]==journal["fetch_head_after"] and journal["refs_changed"] is False and journal["credential_persistence"] is False and journal["original_Actions_requests"]==0,"Exact acquisition limits")
    return journal,pin_bytes(raw)

def candidate_insertion(before,rows):
    document=strict_json(before)
    require(type(document) is dict and document and "historical_origins" not in document,"Nonempty original map without new field required")
    table=json_bytes(rows)
    end=len(before.rstrip())
    require(end>0 and before[end-1:end]==b"}","Exact top-level object ending")
    offset=end-1
    while offset and before[offset-1:offset] in (b" ",b"\t",b"\r",b"\n"):offset-=1
    inserted=b',\n  "historical_origins": '+table.rstrip(b"\n")
    candidate=before[:offset]+inserted+before[offset:]
    decoded=strict_json(candidate)
    require(decoded.pop("historical_origins")==rows and decoded==document,"Exactly one added semantic field")
    inverse=candidate[:offset]+candidate[offset+len(inserted):]
    require(inverse==before,"Complete byte-identical manifest inverse")
    return table,inserted,candidate,{"schema":"p196.historical-origin-one-insertion-inverse.v1","offset":offset,"inserted":pin_bytes(inserted),"before":pin_bytes(before),"after":pin_bytes(candidate),"removed_before_bytes":0,"other_before_bytes_changed":0,"inverse":"Require the complete afterimage and exact inserted bytes at offset, remove that one span, require the complete original before pin."}

def restore_candidate(candidate,inserted,inverse):
    require(inverse["schema"]=="p196.historical-origin-one-insertion-inverse.v1" and type(inverse["offset"]) is int and 0<=inverse["offset"]<=len(candidate),"Exact insertion offset and inverse schema")
    require(inverse["removed_before_bytes"]==0 and inverse["other_before_bytes_changed"]==0,"Pure insertion inverse required")
    require(pin_bytes(candidate)==exact_pin(inverse["after"]) and pin_bytes(inserted)==exact_pin(inverse["inserted"]),"Whole candidate and inserted bytes")
    offset=inverse["offset"];require(candidate[offset:offset+len(inserted)]==inserted,"Exact candidate insertion span")
    before=candidate[:offset]+candidate[offset+len(inserted):]
    require(pin_bytes(before)==exact_pin(inverse["before"]),"Whole original manifest inverse")
    return before
def offline_environment(plan):
    previous=plan["acquisition_environment"]
    actual={"network_namespace":os.readlink("/proc/self/ns/net"),"interfaces":sorted(name for _,name in socket.if_nameindex()),"uid":os.getuid(),"gid":os.getgid()}
    require(actual["network_namespace"]!=previous["network_namespace"] and actual["interfaces"]==["lo"],"A separate loopback-only network namespace is required")
    require(actual["uid"]==previous["uid"] and actual["gid"]==previous["gid"] and actual["uid"]>0,"Offline measurement must use the exact unprivileged checkout owner")
    require(not any(key in os.environ for key in ("P196_ORIGIN_GIT_READ_TOKEN","GITHUB_TOKEN","GH_TOKEN")),"No credential environment during offline measurement")
    return actual

def measured_projection(helper,manifest,rows,domain):
    require(type(rows) is list and helper.HistoricalOrigins({"historical_origins":rows}).rows()==rows,"Complete normalized operative rows")
    canonical=[];qualified=[];by_path={row["path"]:row for row in rows}
    for row in rows:
        canonical.append({"path":row["path"],"git_blob":row["blob"],"mode":row["mode"],"bytes":row["bytes"]})
        for origin in row["origins"]:
            require(origin["sha256"]==row["sha256"],"Every origin retains its actually measured canonical digest")
            qualified.append({"source_commit":origin["source_commit"],"source_path":origin["source_path"],"canonical_path":row["path"],"git_blob":origin["source_blob"],"mode":origin["source_mode"],"bytes":origin["bytes"]})
    qualified.sort(key=lambda row:(row["source_commit"],row["source_path"]))
    require(canonical==domain["canonical_expected_tuples"] and pin_bytes(json_bytes(qualified))==domain["qualified_tuple_index"],"No omitted or added canonical path or qualified origin")
    require(len(rows)==domain["counts"]["selected_paths"] and len(qualified)==domain["counts"]["selected_origins"],"Measured complete selected domain")
    for old in helper.HistoricalOrigins(manifest).rows():
        current=by_path[old["path"]]
        require(all(current[k]==old[k] for k in old if k!="origins") and all(origin in current["origins"] for origin in old["origins"]),"Every frozen singular origin is retained literally after normalization")
    return {"canonical_paths":len(rows),"qualified_origins":len(qualified),"canonical_bytes":sum(row["bytes"] for row in rows),"qualified_tuple_index":domain["qualified_tuple_index"],"every_sha256_measured":True,"legacy_singular_fields_rewritten":False}

def derive(ctx):
    started=time.monotonic();plan,plan_pin=checked_plan(ctx);c=ctx["contract"];out=ctx["out"]
    namespace=offline_environment(plan)
    journal,journal_pin=validate_fetch_journal(out,plan,plan_pin)
    observations=inspect_local_commits(ctx["source"],plan["domain"]["commits"])
    require(observations==journal["local_commit_observations"],"Every finite commit remains locally available before measurement")
    rows=ctx["helper"].derive_historical_origins(ctx["source"],ctx["request"],migration=ctx["manifest"])
    projection=measured_projection(ctx["helper"],ctx["manifest"],rows,plan["domain"])
    table,inserted,candidate,inverse=candidate_insertion(ctx["manifest_raw"],rows)
    require(restore_candidate(candidate,inserted,inverse)==ctx["manifest_raw"],"Measured whole-manifest inverse replay")
    require(len(table)<=c["limits"]["maximum_table_bytes"] and len(candidate)<=c["limits"]["maximum_candidate_bytes"],"Measured output execution bounds")
    source_after=git_state(ctx["source"],c["canonical_source"]);ci_after=git_state(ctx["ci"]);inputs_after=input_snapshot(ctx["source"],c)
    require(source_after==ctx["source_state"] and ci_after==ctx["ci_state"] and inputs_after==ctx["inputs"],"All source, control, ref and map beforeimages remain unchanged")
    require(inverse["before"]=={k:c["manifest_before"][k] for k in ("bytes","git_blob","sha256")},"Candidate inverse retains the literal selected context.map_before")
    require(offline_environment(plan)==namespace,"Offline namespace and owner remain exact")
    outputs={}
    for name,raw in (("historical_origins.json",table),("historical_origins.insertion.bin",inserted),("physical_migration.candidate.json",candidate),("manifest_inverse.json",json_bytes(inverse))):
        outputs[name]=atomic_output(out,name,raw)
    receipt={"schema":"p196.native-historical-origin-derivation-receipt.v1","status":"MEASURED_TABLE_AND_SEPARATE_CANDIDATE","contract":ctx["contract_pin"],"root_binding":ctx["binding_pin"],"plan":plan_pin,"fetch_journal":journal_pin,"source_before":ctx["source_state"],"source_after":source_after,"ci_before":ctx["ci_state"],"ci_after":ci_after,"inputs_before":ctx["inputs"],"inputs_after":inputs_after,"offline":namespace,"projection":projection,"outputs":outputs,"original_commits":len(plan["domain"]["commits"]),"local_commit_observations":observations,"invocation":sys.argv,"python":{"executable":sys.executable,"resolved_executable":str(Path(sys.executable).resolve()),"version":sys.version,"whole_binary":measure_file(Path(sys.executable).resolve(),134217728)},"resources":{"elapsed_seconds":time.monotonic()-started,"peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,"affinity":sorted(os.sched_getaffinity(0)),"address_space_limit":list(resource.getrlimit(resource.RLIMIT_AS)),"stack_limit":list(resource.getrlimit(resource.RLIMIT_STACK))},"source_mutations":False,"manifest_adoption":False,"final39_acceptance":False,"native_Lean_acceptance":False,"semantic_origin_acceptance":False,"original_Actions_requests":0}
    identity=atomic_output(out,"derivation_receipt.json",json_bytes(receipt))
    return {"phase":"derive","status":receipt["status"],"receipt":identity,"projection":projection,"outputs":outputs}

def drop_derivation_privileges(args):
    raw=(Path(args.out).resolve()/"plan.json").read_bytes()
    require(len(raw)<=67108864,"Prepared privilege plan bound")
    environment=strict_json(raw)["acquisition_environment"]
    uid=environment["uid"];gid=environment["gid"];owner=Path(args.source).resolve().stat()
    require(type(uid) is int and uid>0 and type(gid) is int and gid>=0 and owner.st_uid==uid and owner.st_gid==gid,"Exact unprivileged source ownership")
    if os.geteuid()==0:
        os.setgroups([]);os.setgid(gid);os.setuid(uid)
    require(os.getuid()==os.geteuid()==uid and os.getgid()==os.getegid()==gid,"Privilege drop must be complete")

def install_limits(phase):
    duration={"prepare":600,"acquire":1800,"derive":1800}[phase]
    def interrupted(number,frame):
        raise Refusal("Owned phase interrupted by signal %d"%number)
    for number in (signal.SIGTERM,signal.SIGINT,signal.SIGALRM):signal.signal(number,interrupted)
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
    resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))
    resource.setrlimit(resource.RLIMIT_CPU,(duration,duration+30))
    affinity=os.sched_getaffinity(0);require(affinity,"Available CPU required")
    os.sched_setaffinity(0,{min(affinity)})
    signal.setitimer(signal.ITIMER_REAL,duration)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase",choices=("prepare","acquire","derive"))
    for name in ("source","ci","out","contract","binding","binding-sha256"):parser.add_argument("--"+name,required=True)
    args=parser.parse_args()
    try:
        if args.phase=="derive":drop_derivation_privileges(args)
        install_limits(args.phase)
        if args.phase!="acquire":
            require(not any(name in os.environ for name in ("P196_ORIGIN_GIT_READ_TOKEN","GITHUB_TOKEN","GH_TOKEN")),"Credentials are permitted only in the acquisition phase")
        ctx=load_context(args)
        value={"prepare":prepare,"acquire":acquire,"derive":derive}[args.phase](ctx)
        print(json.dumps(value,ensure_ascii=False,sort_keys=True))
        return 0
    except (Refusal,ValueError,OSError,subprocess.SubprocessError,KeyError,TypeError) as error:
        # These messages name bounded invariants, never a child credential environment.
        print(json.dumps({"schema":"p196.native-historical-origin-phase-failure.v1","phase":args.phase,"kind":type(error).__name__,"message":str(error),"source_mutations":False,"manifest_adoption":False,"original_Actions_requests":0},ensure_ascii=False),file=sys.stderr)
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        for name in ("P196_ORIGIN_GIT_READ_TOKEN","GITHUB_TOKEN","GH_TOKEN"):os.environ.pop(name,None)

if __name__=="__main__":
    raise SystemExit(main())
