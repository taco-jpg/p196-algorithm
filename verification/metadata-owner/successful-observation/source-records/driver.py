#!/usr/bin/env python3
"""Run the exact read-only metadata owner inspector against genuine retained Git objects."""
from pathlib import Path
import base64, hashlib, json, os, resource, signal, subprocess, sys, types, urllib.request

REPO = "taco-jpg/p196-algorithm"
SOURCE_PIN = {"bytes":959481,"sha256":"125bb94b9c324437a73f3ab99caa80e4ee4f3194def1f9ee12cad7823c4595b6","git_blob":"e20eae74014ee1811ed0cb78f1b7be46daba98b6"}
ROOTS = [
 {"commit":"7a208b8ad678e3fbf18ae79252181d55fa09e709","tree":"b8a56b06121254487dd7cbb5d19d60ab7602ea36"},
 {"commit":"09c8a77d746ae3e26f4dce9f037e76930324c4af","tree":"64de60d1218e6994aba295a499e03fdf796904b0"},
 {"commit":"517b895d18591aaa1fb7730d1e016de89cc23153","tree":"b193c5ab4e7b8ac1a74d177cb43a082746c9b80c"}]
LEDGER = {"bytes":83442843,"sha256":"b96787c1f3977f193afb3ea77900497e58a519b445aee24bb09a58762427fd36","git_blob":"0cfd54f7fedabf4a2523cf001217f17bcd602a20"}
ROLES = ["predecessor.SOURCE.json","predecessor-driver.py","before-inspect_metadata_owner.py","before-test_inspect_metadata_owner.py","inspect_metadata_owner.py","test_inspect_metadata_owner.py","owned-path-fixtures.json","contract.json","predecessor-failure.json","correspondence.json","function-slices.js","git-tree.js","hash.js","source-check.js","append_accepted_ledger.py","integrate_post14d.py","repair_physical_ledger.py","physical_migration.py","Root-DATA.json","language-before.json","driver-example.json","prior-package-replay.json","source-result.json","reproduce.js"]
COUNTS = {"get":0,"post":0,"response_bytes":0,"request_bytes":0,"git_fetch":0,"original_LOG":0,"original_artifact":0}
STATE = {"stage":"start","owner_admission":None,"native_acceptance":None,"refs_changed":False,"remote_tree_commit_ref_writes":0}
ROOT = Path(os.environ["RUNNER_TEMP"])/("p196-metadata-owner-"+os.environ["GITHUB_RUN_ID"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"])
EVIDENCE = ROOT/"evidence"

def need(value,label):
    if not value: raise RuntimeError(label)

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def encode(value):
    return (json.dumps(value,ensure_ascii=True,indent=2,allow_nan=False)+"\n").encode("ascii")

def pairs(rows):
    result={}
    for key,value in rows:
        need(key not in result,"DUPLICATE_JSON_KEY"); result[key]=value
    return result

def parsed(raw):
    return json.loads(raw.decode("utf-8",errors="strict"),object_pairs_hook=pairs)

def write(path,raw):
    need(len(raw)<=100663296,"LOCAL_FILE_BOUND")
    with path.open("xb") as f: f.write(raw); f.flush(); os.fsync(f.fileno())

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kwargs):
        raise RuntimeError("REDIRECT_REFUSED")

OPENER=urllib.request.build_opener(NoRedirect)

def request(method,path,raw=None,raw_reply=False):
    pieces=path.split("/")
    exact_get=(method=="GET" and len(pieces)==4 and pieces[:2]==["","git"]
               and pieces[2] in {"blobs","commits","trees"} and len(pieces[3])==40
               and all(c in "0123456789abcdef" for c in pieces[3]))
    need(exact_get or (method=="POST" and path=="/git/blobs"),"EXACT_GIT_ENDPOINT")
    COUNTS[method.lower()]+=1
    # 1 SOURCE + 2 commits + 3 current trees + at most 64 baseline trees
    # + at most 1 baseline body + 3 publication readbacks = 74 GETs.
    need(COUNTS["get"]<=74 and COUNTS["post"]<=3,"FINITE_API_REQUESTS")
    if raw is not None:
        COUNTS["request_bytes"]+=len(raw)
        need(len(raw)<=25165824 and COUNTS["request_bytes"]<=67108864,"FINITE_API_REQUEST_BYTES")
    req=urllib.request.Request("https://api.github.com/repos/"+REPO+path,data=raw,method=method,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","Content-Type":"application/json"})
    with OPENER.open(req,timeout=60) as r:
        need(r.status==(200 if method=="GET" else 201),"EXACT_HTTP_STATUS")
        reply=r.read(25165825)
    need(len(reply)<=25165824,"FINITE_API_RESPONSE")
    COUNTS["response_bytes"]+=len(reply)
    need(COUNTS["response_bytes"]<=67108864,"FINITE_AGGREGATE_RESPONSE")
    return reply if raw_reply else parsed(reply)

def blob(expected):
    value=request("GET","/git/blobs/"+expected["git_blob"])
    need(value["sha"]==expected["git_blob"] and value["size"]==expected["bytes"] and value["encoding"]=="base64","EXACT_BLOB_PROVIDER")
    raw=base64.b64decode("".join(value["content"].split()),validate=True)
    need(pin(raw)==expected,"WHOLE_BLOB_IDENTITY")
    return raw

def publish(path):
    raw=path.read_bytes(); need(len(raw)<=16777216,"EVIDENCE_PUBLICATION_BOUND")
    expected=pin(raw)
    result=request("POST","/git/blobs",json.dumps({"encoding":"utf-8","content":raw.decode("utf-8",errors="strict")},ensure_ascii=True).encode("ascii"))
    need(result["sha"]==expected["git_blob"],"EVIDENCE_PUBLICATION_ACK")
    need(blob(expected)==raw,"EVIDENCE_COMPLETE_READBACK")
    return expected

def child_env():
    env={"PATH":os.environ["PATH"],"LANG":"C.UTF-8","LC_ALL":"C.UTF-8","GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null","GIT_TERMINAL_PROMPT":"0","GIT_TRACE":"0","GIT_TRACE_CURL":"0","GIT_TRACE_PACKET":"0","GIT_CONFIG_COUNT":"4","GIT_CONFIG_KEY_0":"http.https://github.com/.extraheader","GIT_CONFIG_VALUE_0":"AUTHORIZATION: basic "+base64.b64encode(("x-access-token:"+os.environ["GH_TOKEN"]).encode()).decode(),"GIT_CONFIG_KEY_1":"fetch.fsckObjects","GIT_CONFIG_VALUE_1":"true","GIT_CONFIG_KEY_2":"transfer.fsckObjects","GIT_CONFIG_VALUE_2":"true","GIT_CONFIG_KEY_3":"credential.helper","GIT_CONFIG_VALUE_3":""}
    if "HOME" in os.environ: env["HOME"]=os.environ["HOME"]
    return env

def command(argv,label,timeout,cwd=None,output=None):
    need(all(isinstance(s,str) and "\0" not in s for s in argv),"EXACT_ARGV")
    stdout=output if output is not None else EVIDENCE/(label+".stdout")
    stderr=EVIDENCE/(label+".stderr")
    with stdout.open("xb") as out,stderr.open("xb") as err:
        p=subprocess.run(argv,cwd=cwd,env=child_env(),stdin=subprocess.DEVNULL,stdout=out,stderr=err,timeout=timeout,check=False)
    need(stderr.stat().st_size<=1048576,"BOUNDED_CHILD_STDERR")
    if output is None: need(stdout.stat().st_size<=1048576,"BOUNDED_CHILD_STDOUT")
    write(EVIDENCE/(label+".result.json"),encode({"argv":argv,"returncode":p.returncode,"stdout":pin(stdout.read_bytes()),"stderr":pin(stderr.read_bytes())}))
    need(p.returncode==0,"CHILD_FAILED:"+label)
    return stdout.read_bytes()

PATH_PROVIDERS = {}

def path_provider(kind,sha):
    need(kind in {"commits","trees"},"EXACT_PATH_PROVIDER_KIND")
    key=(kind,sha)
    if key in PATH_PROVIDERS:
        return PATH_PROVIDERS[key]
    raw=request("GET","/git/"+kind+"/"+sha,raw_reply=True)
    need(len(raw)<=1048576,"PATH_PROVIDER_BYTE_BOUND")
    raw.decode("utf-8",errors="strict")
    write(EVIDENCE/("path-provider-"+str(len(PATH_PROVIDERS))+"-"+kind+"-"+sha+".json"),raw)
    PATH_PROVIDERS[key]=raw
    return raw

def collect_path(M,binding,path,current=False):
    parts=M.path_parts(path)
    if current:
        need(path==M.SUBJECT and len(parts)==3,"EXACT_CURRENT_PATH_DEPTH")
    commit_raw=path_provider("commits",binding["commit"]).decode("utf-8",errors="strict")
    commit=M.path_json(commit_raw,M.PATH_PROVIDER_CAP,"DRIVER_COMMIT")
    need(commit.get("sha")==binding["commit"] and commit.get("tree",{}).get("sha")==binding["tree"],
         "EXACT_DRIVER_COMMIT_ROOT")
    directories=[]
    tree,prefix=binding["tree"],""
    for depth,component in enumerate(parts):
        raw=path_provider("trees",tree).decode("utf-8",errors="strict")
        entries,_=M.immediate_tree(raw,tree)
        directories.append({"path":prefix,"provider_utf8":raw})
        row=entries.get(component)
        if row is None or depth==len(parts)-1 or row["type"]!="tree":
            break
        tree=row["sha"]
        prefix="/".join(parts[:depth+1])
    witness={"binding":binding,"path":path,"commit_provider_utf8":commit_raw,"directories":directories}
    expected={"mode":"100644","git_blob":M.BEFORE_PIN["git_blob"],"bytes":M.BEFORE_PIN["bytes"]} if current else None
    M.path_membership(witness,binding,path,expected)
    return witness

def selected_body(leaf):
    need(leaf["mode"]=="100644" and type(leaf["bytes"]) is int
         and 0<=leaf["bytes"]<=16777216,"SELECTED_BASELINE_BODY_BOUND")
    value=request("GET","/git/blobs/"+leaf["git_blob"])
    need(value["sha"]==leaf["git_blob"] and value["size"]==leaf["bytes"]
         and value["encoding"]=="base64","EXACT_SELECTED_BLOB_PROVIDER")
    raw=base64.b64decode("".join(value["content"].split()),validate=True)
    actual=pin(raw)
    need(actual["git_blob"]==leaf["git_blob"] and actual["bytes"]==leaf["bytes"],
         "WHOLE_SELECTED_BASELINE_BODY")
    return raw

def hydrate_selected(repo,label,raw,expected):
    need(pin(raw)==expected,"EXACT_SELECTED_HYDRATION_INPUT")
    path=ROOT/("selected-"+label+".blob")
    write(path,raw)
    got=command(["git","--git-dir="+str(repo),"hash-object","-w","--",str(path)],
                "hydrate-"+label,60).strip().decode("ascii")
    need(got==expected["git_blob"],"EXACT_ISOLATED_OBJECT_WRITE")
    back=ROOT/("selected-"+label+"-readback.blob")
    complete=command(["git","--git-dir="+str(repo),"cat-file","blob",got],
                     "hydrate-"+label+"-readback",60,output=back)
    need(pin(complete)==expected and complete==raw,"COMPLETE_SELECTED_OBJECT_READBACK")
    return {"label":label,"identity":expected,"complete_object_readback":True,
            "scope":"isolated driver object store only"}

def prepare_witnesses(inputs,repo,original):
    raw=(inputs/"inspect_metadata_owner.py").read_bytes()
    module=types.ModuleType("_p196_root_path_witness_inspector")
    module.__file__=str(inputs/"inspect_metadata_owner.py")
    sys.modules[module.__name__]=module
    exec(compile(raw,module.__file__,"exec"),module.__dict__)
    M=module
    need(M.SOURCE==ROOTS[1] and M.BASELINE==ROOTS[2] and M.LEDGER_PIN==LEDGER,
         "EXACT_PATH_QUERY_BINDINGS")
    A=M.load_append(inputs)
    I,E,L=A.load_libraries(inputs)
    A.authenticate((inputs/"Root-DATA.json").read_bytes(),M.DATA_PIN,"genuine DATA before path resolution")
    A.authenticate(original,LEDGER,"complete ledger before path resolution")
    paths=M.requested_paths(E,L,repo,original)
    packet={"schema":M.PATH_SCHEMA,"subject":M.SUBJECT,"ledger":LEDGER,
            "Root_DATA_adoption":M.DATA_PIN,
            "current":collect_path(M,ROOTS[1],paths["current"],current=True),
            "baseline":collect_path(M,ROOTS[2],paths["baseline"])}
    proof_raw=encode(packet)
    need(len(proof_raw)<=M.PATH_PACKET_CAP,"EXACT_TWO_PATH_PACKET_BOUND")
    proof=EVIDENCE/"path-witnesses.json"
    write(proof,proof_raw)
    baseline,current,evidence=M.membership_maps(A,E,L,repo,original,proof_raw)
    current_raw=(inputs/"language-before.json").read_bytes()
    A.authenticate(current_raw,M.BEFORE_PIN,"whole current object before hydration")
    hydration=[hydrate_selected(repo,"current",current_raw,M.BEFORE_PIN)]
    for original_path,leaf in baseline.items():
        if leaf["git_blob"]==M.BEFORE_PIN["git_blob"]:
            need(leaf["bytes"]==len(current_raw),"EXACT_SHARED_BASELINE_SIZE")
            hydration.append({"label":"baseline","path":original_path,"identity":M.BEFORE_PIN,
                              "complete_object_readback":True,"reuse":"same exact current object"})
        else:
            whole=selected_body(leaf)
            hydration.append({"path":original_path,**hydrate_selected(repo,"baseline",whole,pin(whole))})
    return proof,{"packet":pin(proof_raw),"complete_packet_utf8":proof_raw.decode("ascii"),
                  "membership_evidence":evidence,"selected_whole_objects":hydration,
                  "whole_tree_hydration_replaced_only_for_this_query":True}

def run():
    need(os.environ["GITHUB_REPOSITORY"]==REPO,"EXACT_REPOSITORY")
    ROOT.mkdir(mode=0o700,exist_ok=False); EVIDENCE.mkdir(mode=0o700)
    inputs=ROOT/"inputs"; inputs.mkdir(mode=0o700)
    STATE["stage"]="authenticate-exact-source"
    raw=blob(SOURCE_PIN); write(EVIDENCE/"SOURCE.json",raw); source=parsed(raw)
    need(source["schema"]=="p196.metadata-owner-path-witness.SOURCE.v1" and source["status"]=="INERT_EXACT_READ_ONLY_SUCCESSOR_SOURCE" and source["subject"]=="docs/audit/documentation_language_exceptions.json","EXACT_SOURCE")
    need([r["role"] for r in source["records"]]==ROLES,"EXACT_RECORD_DOMAIN")
    for record in source["records"]:
        body=record["complete_utf8"].encode("utf-8")
        need(pin(body)==record["identity"],"EXACT_RECORD:"+record["role"])
        write(inputs/record["role"],body)
    STATE["stage"]="twenty-owned-offline-cases"
    command(["python3","-I","-B",str(inputs/"test_inspect_metadata_owner.py")],"owned-tests",120,cwd=str(inputs))
    STATE["stage"]="ordinary-fixed-git-transport"
    repo=ROOT/"objects.git"
    command(["git","init","--bare",str(repo)],"git-init",30)
    command(["git","--git-dir="+str(repo),"remote","add","origin","https://github.com/"+REPO+".git"],"git-remote",30)
    for i,target in enumerate(ROOTS[:1]):
        COUNTS["git_fetch"]+=1
        command(["git","--git-dir="+str(repo),"fetch","--no-tags","--no-recurse-submodules","--depth=1","origin",target["commit"]],"git-fetch-"+str(i),600)
        actual=command(["git","--git-dir="+str(repo),"rev-parse","--verify",target["commit"]+"^{tree}"],"git-tree-"+str(i),30).strip().decode("ascii")
        need(actual==target["tree"],"EXACT_FETCHED_ROOT:"+str(i))
    STATE["stage"]="whole-retained-ledger"
    ledger=ROOT/"integrated.manifest.json"
    got=command(["git","--git-dir="+str(repo),"cat-file","blob",LEDGER["git_blob"]],"raw-ledger",120,output=ledger)
    need(pin(got)==LEDGER,"EXACT_WHOLE_LEDGER")
    STATE["stage"]="exact-path-providers-and-selected-objects"
    proof,path_evidence=prepare_witnesses(inputs,repo,got)
    del got
    need(sum(p.stat().st_size for p in repo.rglob("*") if p.is_file())<=2147483648,"FINITE_GIT_CUSTODY")
    STATE["stage"]="actual-read-only-owner-query"
    out=ROOT/"query"
    command(["python3","-I","-B",str(inputs/"inspect_metadata_owner.py"),"--inputs",str(inputs),"--repo",str(repo),"--input-adoption",str(inputs/"Root-DATA.json"),"--ledger",str(ledger),"--path-witnesses",str(proof),"--out",str(out)],"owner-inspection",950,cwd=str(inputs))
    report=parsed((out/"owner-report.json").read_bytes()); terminal=parsed((out/"terminal.json").read_bytes())
    need(terminal["status"]=="SUCCESS" and terminal["report"]==pin((out/"owner-report.json").read_bytes()),"EXACT_QUERY_TERMINAL")
    need(report["input_ledger"]==LEDGER and report["owner_admission"] is None and report["metadata_composition"] is None and report["native_acceptance"] is None,"NO_INVENTED_ADMISSION")
    STATE["stage"]="publish-complete-observation-blobs"
    outputs={name:publish(out/name) for name in ["owner-report.json","terminal.json"]}
    receipt={"schema":"p196.metadata-owner-inspection.driver-receipt.v1","status":"SUCCESS","source":SOURCE_PIN,"roots":ROOTS,"ledger":LEDGER,"outputs":outputs,"owned_Python_case_count":20,"current_helper":pin((inputs/"inspect_metadata_owner.py").read_bytes()),"path_witnesses":path_evidence,"git_hydrated_roots":ROOTS[:1],"path_only_roots":ROOTS[1:],"owner_category":report["owner_category"],"owner_established":report["owner_established"],"source_helper_exit":0,"counts_before_receipt":dict(COUNTS),"owner_admission":None,"native_acceptance":None,"remote_tree_commit_ref_writes":0,"run_id":int(os.environ["GITHUB_RUN_ID"]),"run_attempt":int(os.environ["GITHUB_RUN_ATTEMPT"]),"head":os.environ["GITHUB_SHA"]}
    write(EVIDENCE/"receipt.json",encode(receipt)); receipt_pin=publish(EVIDENCE/"receipt.json")
    print("P196_METADATA_OWNER_RECEIPT "+json.dumps({"receipt":receipt_pin,"outputs":outputs,"counts":COUNTS},sort_keys=True),flush=True)

def main():
    for kind,value in [(resource.RLIMIT_AS,6442450944),(resource.RLIMIT_CPU,1800),(resource.RLIMIT_FSIZE,1073741824),(resource.RLIMIT_NOFILE,256)]:
        resource.setrlimit(kind,(value,value))
    def expired(*_): raise TimeoutError("DRIVER_WALL_BOUND")
    signal.signal(signal.SIGALRM,expired); signal.alarm(2400)
    try: run()
    except BaseException as exc:
        failure={"schema":"p196.metadata-owner-inspection.driver-failure.v1","status":"FAILURE","stage":STATE["stage"],"type":type(exc).__name__,"message":str(exc)[:1024] if isinstance(exc,RuntimeError) else "DETAILS_RETAINED_IN_CHILD_EVIDENCE","counts":COUNTS,"owner_admission":None,"native_acceptance":None,"remote_tree_commit_ref_writes":0}
        if EVIDENCE.is_dir() and not (EVIDENCE/"failure.json").exists(): write(EVIDENCE/"failure.json",encode(failure))
        print("P196_METADATA_OWNER_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
        raise SystemExit(1)

if __name__=="__main__": main()
