#!/usr/bin/env python3
"""Pinned hosted preparation, proof gates, and exact Git publication."""
from pathlib import Path, PurePosixPath
import argparse,base64,concurrent.futures,hashlib,json,os,re,shutil,signal,subprocess,sys,threading,time,urllib.request,zlib
TOKEN=os.environ.pop("GH_TOKEN","")
REPO="taco-jpg/p196-algorithm"
API="https://api.github.com/repos/"+REPO
MAX_BLOB=67108864
def digest(b): return hashlib.sha256(b).hexdigest()
def file_hash(p):
    h=hashlib.sha256()
    with Path(p).open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""): h.update(b)
    return h.hexdigest()
def git_hash(kind,b): return hashlib.sha1(kind.encode()+b" "+str(len(b)).encode()+b"\0"+b).hexdigest()
def pin(b): return {"git_blob":git_hash("blob",b),"bytes":len(b),"sha256":digest(b)}
def save(p,d):
    p.parent.mkdir(parents=True,exist_ok=True)
    t=p.with_suffix(p.suffix+".tmp");t.write_text(json.dumps(d,indent=2,sort_keys=True)+"\n");t.replace(p)
IMMUTABLE_METADATA={}
VERIFIED_PUTS={}
PRIMARY_QUOTA_MAX_WAIT=3600
PRIMARY_QUOTA_MAX_RETRIES=2
PRIMARY_QUOTA_SLEEP_CHUNK=60
PRIMARY_QUOTA_ERROR_CAP=4096
PRIMARY_QUOTA_RECORD_LOCK=threading.Lock()
def quota_record(event):
    raw=(json.dumps({"schema":"p196.root190.primary-quota-wait.v1",**event},sort_keys=True,separators=(",",":"))+"\n").encode()
    with PRIMARY_QUOTA_RECORD_LOCK:
        with (ROOT/"API_QUOTA_WAIT.jsonl").open("ab") as out:
            out.write(raw);out.flush();os.fsync(out.fileno())
def api(path,data=None,method=None):
    assert path.startswith("/") and not path.startswith("//") and "\n" not in path
    assert method in (None,"PATCH")
    request_method=method or ("GET" if data is None else "POST")
    if method=="PATCH": assert data is not None and re.fullmatch(r"/issues/comments/[1-9][0-9]*",path)
    cacheable=request_method=="GET" and re.fullmatch(r"/git/(?:trees|commits)/[0-9a-f]{40}",path)
    if cacheable and path in IMMUTABLE_METADATA:
        return json.loads(IMMUTABLE_METADATA[path])
    headers={"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-root190-pinned-native"}
    if TOKEN: headers["Authorization"]="Bearer "+TOKEN
    body=None if data is None else json.dumps(data,separators=(",",":")).encode()
    if body is not None: headers["Content-Type"]="application/json"
    retries=0;waited=0.0
    request_identity={"method":request_method,"path_sha256":digest(path.encode()),"pid":os.getpid(),"thread":threading.get_ident(),"request_started_monotonic":time.monotonic()}
    while True:
        req=urllib.request.Request(API+path,data=body,headers=headers,method=request_method)
        try:
            with urllib.request.urlopen(req,timeout=120) as response: raw=response.read(2*MAX_BLOB+1)
        except urllib.error.HTTPError as exc:
            response_headers=exc.headers or {}
            def numeric_header(name):
                value=response_headers.get(name)
                return value.strip() if isinstance(value,str) and re.fullmatch(r"[0-9]{1,12}",value.strip()) else None
            remaining=numeric_header("X-RateLimit-Remaining")
            reset=numeric_header("X-RateLimit-Reset")
            retry_after=numeric_header("Retry-After")
            detail={"http_status":exc.code,"rate_limit_remaining":remaining,"rate_limit_reset":reset,"retry_after":retry_after}
            primary=False
            try:
                if exc.code==403 and remaining=="0" and reset is not None:
                    error_raw=exc.read(PRIMARY_QUOTA_ERROR_CAP+1)
                    if len(error_raw)<=PRIMARY_QUOTA_ERROR_CAP:
                        error_json=json.loads(error_raw)
                        message=error_json.get("message") if isinstance(error_json,dict) else None
                        primary=isinstance(message,str) and (message=="API rate limit exceeded" or message.startswith("API rate limit exceeded for "))
            except Exception:
                primary=False
            finally:
                exc.close()
            if not primary:
                raise RuntimeError("GitHub request failed: "+json.dumps(detail,sort_keys=True)) from None
            now=time.time();reset_epoch=int(reset)
            reset_delay=reset_epoch+1-now;delay=reset_delay
            malformed_retry_after=response_headers.get("Retry-After") is not None and retry_after is None
            if retry_after is not None: delay=max(delay,int(retry_after))
            event={**request_identity,"http_status":403,"rate_limit_remaining":0,"reset_epoch":reset_epoch,
                "retry_after_seconds":None if retry_after is None else int(retry_after),"retry_number":retries+1,
                "observed_epoch":now,"maximum_total_wait_seconds":PRIMARY_QUOTA_MAX_WAIT,
                "maximum_retry_count":PRIMARY_QUOTA_MAX_RETRIES,"prior_requested_wait_seconds":waited}
            reason=None
            if malformed_retry_after: reason="MALFORMED_RETRY_AFTER"
            elif retries>=PRIMARY_QUOTA_MAX_RETRIES: reason="RETRY_COUNT_BOUND"
            elif not (0<reset_delay and 0<delay<=PRIMARY_QUOTA_MAX_WAIT-waited): reason="RESET_OR_TOTAL_WAIT_BOUND"
            if reason is not None:
                quota_record({**event,"state":"DECLINED","reason":reason})
                detail["quota_retry_status"]=reason
                raise RuntimeError("GitHub request failed: "+json.dumps(detail,sort_keys=True)) from None
            event["requested_wait_seconds"]=delay
            quota_record({**event,"state":"WAIT_PLANNED"})
            left=delay;chunk=0
            while left>0:
                seconds=min(PRIMARY_QUOTA_SLEEP_CHUNK,left);chunk+=1
                before=time.monotonic()
                quota_record({**event,"state":"SLEEP_REQUESTED","chunk":chunk,"seconds":seconds,"started_monotonic":before})
                time.sleep(seconds)
                quota_record({**event,"state":"SLEEP_COMPLETED","chunk":chunk,"seconds":seconds,"started_monotonic":before,"finished_monotonic":time.monotonic()})
                left-=seconds
            waited+=delay;retries+=1
            quota_record({**event,"state":"RETRYING","requested_total_wait_seconds":waited,"resumed_epoch":time.time()})
            continue
        break
    if len(raw)>2*MAX_BLOB: raise ValueError("API response exceeded fixed cap")
    result=json.loads(raw)
    if cacheable: IMMUTABLE_METADATA[path]=json.dumps(result,separators=(",",":"))
    return result
RESTORE_PHYSICAL_BLOB_CACHE = {}
RESTORE_REQUIRED_CACHE_PINS = {}
RESTORE_CACHE_BLOCK_BYTES = 8388608
RESTORE_CACHE_CARRIER_BYTES = 3500000

def restore_physical_pins(rows):
    ordered = []
    seen = {}
    def visit(p, depth=0):
        assert depth <= 4
        sha = p.get("git_blob", p.get("git_blob_sha"))
        assert isinstance(sha, str) and re.fullmatch("[0-9a-f]{40}", sha)
        assert type(p["bytes"]) is int and 0 <= p["bytes"] <= MAX_BLOB
        assert isinstance(p["sha256"], str) and re.fullmatch("[0-9a-f]{64}", p["sha256"])
        if "raw_parts" in p:
            assert "packed_transport" not in p
            parts = p["raw_parts"]
            assert isinstance(parts, list) and 1 <= len(parts) <= 256
            offset = 0
            for part in parts:
                assert set(part) == {"offset", "git_blob", "bytes", "sha256"}
                assert type(part["offset"]) is int and part["offset"] == offset
                assert type(part["bytes"]) is int and 0 < part["bytes"] <= p["bytes"] - offset
                visit(part, depth + 1)
                offset += part["bytes"]
            assert offset == p["bytes"]
        elif "packed_transport" in p:
            transport = p["packed_transport"]
            assert "packed_transport" not in transport
            visit(transport, depth + 1)
        else:
            item = {"git_blob": sha, "bytes": p["bytes"], "sha256": p["sha256"]}
            if sha in seen:
                assert seen[sha] == item
            else:
                seen[sha] = item
                ordered.append(item)
    for row in rows:
        visit(row)
    return ordered

def prepare_restore_cache(restore_raw, rows):
    global RESTORE_PHYSICAL_BLOB_CACHE, RESTORE_REQUIRED_CACHE_PINS
    if "restore_cache" not in PLAN:
        return
    assert not RESTORE_PHYSICAL_BLOB_CACHE and not RESTORE_REQUIRED_CACHE_PINS
    descriptor = PLAN["restore_cache"]
    assert set(descriptor) in ({"git_blob", "bytes", "sha256"}, {"git_blob_sha", "bytes", "sha256"})
    cache_raw = blob(descriptor)
    cache = json.loads(cache_raw)
    assert cache["schema"] == "p196.accepted-physical-blob-cache.v2"
    assert cache["restore_plan"] == pin(restore_raw)
    expected = restore_physical_pins(rows)
    assert cache["physical_blobs"] == expected
    expected_map = {p["git_blob"]: p for p in expected}
    covered = cache["cached_physical_blobs"]
    assert isinstance(covered, list) and 1 <= len(covered) <= len(expected)
    covered_ids = set()
    for p in covered:
        assert set(p) == {"git_blob", "bytes", "sha256"}
        assert isinstance(p["git_blob"], str) and p["git_blob"] in expected_map
        assert type(p["bytes"]) is int and p == expected_map[p["git_blob"]]
        assert p["git_blob"] not in covered_ids
        covered_ids.add(p["git_blob"])
    assert covered == [p for p in expected if p["git_blob"] in covered_ids]
    uncovered = [p for p in expected if p["git_blob"] not in covered_ids]
    assert cache["uncached_physical_blobs"] == uncovered
    total = sum(p["bytes"] for p in expected)
    covered_bytes = sum(p["bytes"] for p in covered)
    expected_counts = {
        "physical_blob_count": len(expected), "total_physical_bytes": total,
        "cached_blob_count": len(covered), "cached_bytes": covered_bytes,
        "uncached_blob_count": len(uncovered), "uncached_bytes": total-covered_bytes,
    }
    for field, value in expected_counts.items():
        assert type(cache[field]) is int and cache[field] == value
    bundles = cache["bundles"]
    assert isinstance(bundles, list) and 1 <= len(bundles) <= 4096
    assert cache["bundle_count"] == len(bundles)
    offset = 0
    for bundle in bundles:
        assert set(bundle) == {"offset", "original", "packed_transport"}
        assert type(bundle["offset"]) is int and bundle["offset"] == offset
        original = bundle["original"]
        transport = bundle["packed_transport"]
        assert set(original) == {"git_blob", "bytes", "sha256"}
        assert set(transport) == {"git_blob", "bytes", "sha256"}
        assert type(original["bytes"]) is int and 0 < original["bytes"] <= RESTORE_CACHE_BLOCK_BYTES
        assert type(transport["bytes"]) is int and 0 < transport["bytes"] <= RESTORE_CACHE_CARRIER_BYTES
        assert re.fullmatch("[0-9a-f]{40}", original["git_blob"])
        assert re.fullmatch("[0-9a-f]{64}", original["sha256"])
        assert re.fullmatch("[0-9a-f]{40}", transport["git_blob"])
        assert re.fullmatch("[0-9a-f]{64}", transport["sha256"])
        offset += original["bytes"]
    assert offset == covered_bytes
    (ROOT / "RESTORE_CACHE_INDEX.json").write_bytes(cache_raw)
    directory = ROOT / "accepted_blob_cache"
    directory.mkdir(exist_ok=False)
    receipt = {
        "schema": "p196.accepted-physical-blob-cache-receipt.v1",
        "status": "RESTORING_PINNED_CACHE_BUNDLES_NO_PROOF_ACCEPTANCE",
        "cache_index": pin(cache_raw), "restore_plan": pin(restore_raw),
        **expected_counts,
        "uncached_policy": "UNCHANGED_ORIGINAL_BLOB_API_AND_HASH_VALIDATION",
        "bundles": [], "old_compile": 0, "old_replay": 0,
        "original_artifact_requests": 0,
        "per_file_validation": "UNCHANGED_BLOB_GIT_SIZE_SHA256_ASSERT_REMAINS_REQUIRED",
    }
    save(ROOT / "RESTORE_CACHE_RECEIPT.json", receipt)
    physical = []
    for ordinal, bundle in enumerate(bundles):
        original = bundle["original"]
        data = blob({**original, "packed_transport": bundle["packed_transport"]})
        target = directory / (str(ordinal).zfill(4) + "-" + original["git_blob"] + ".bin")
        with target.open("xb") as output:
            output.write(data)
        physical.append((bundle["offset"], bundle["offset"] + len(data), target))
        receipt["bundles"].append({
            "ordinal": ordinal, "offset": bundle["offset"],
            "original": original, "packed_transport": bundle["packed_transport"],
            "local": str(target), "bytes_verified": True,
        })
        save(ROOT / "RESTORE_CACHE_RECEIPT.json", receipt)
    entries = {}
    offset = 0
    for p in covered:
        end = offset + p["bytes"]
        pieces = []
        for left, right, target in physical:
            start = max(offset, left)
            stop = min(end, right)
            if start < stop:
                pieces.append({"path": str(target), "offset": start-left, "bytes": stop-start})
        assert sum(part["bytes"] for part in pieces) == p["bytes"]
        entries[p["git_blob"]] = {"pin": p, "pieces": pieces}
        offset = end
    assert offset == covered_bytes and len(entries) == len(covered)
    RESTORE_REQUIRED_CACHE_PINS = {p["git_blob"]: p for p in covered}
    RESTORE_PHYSICAL_BLOB_CACHE = entries
    receipt["status"] = "CACHE_BUNDLES_READY_ORIGINAL_FILE_VALIDATION_PENDING"
    save(ROOT / "RESTORE_CACHE_RECEIPT.json", receipt)


def blob(p):
    sha=p.get("git_blob",p.get("git_blob_sha"));assert re.fullmatch("[0-9a-f]{40}",sha)
    assert 0<=p["bytes"]<=MAX_BLOB
    if "raw_parts" in p:
        assert "packed_transport" not in p
        parts=p["raw_parts"]
        assert isinstance(parts,list) and 1<=len(parts)<=256
        chunks=[];offset=0
        for part in parts:
            assert set(part)=={"offset","git_blob","bytes","sha256"}
            assert part["offset"]==offset and 0<part["bytes"]<=p["bytes"]-offset
            piece=blob(part)
            chunks.append(piece);offset+=len(piece)
        assert offset==p["bytes"]
        b=b"".join(chunks)
    elif "packed_transport" in p:
        transport=p["packed_transport"]
        assert "packed_transport" not in transport
        d=json.loads(blob(transport))
        assert d["schema"]=="p196.original-object-transport.v1" and d["encoding"]=="zlib-base64"
        assert d["original"]=={"git_blob":sha,"bytes":p["bytes"],"sha256":p["sha256"]}
        compressed=base64.b64decode(d["data"],validate=True)
        assert len(compressed)==d["compressed_bytes"] and digest(compressed)==d["compressed_sha256"]
        dec=zlib.decompressobj()
        b=dec.decompress(compressed,p["bytes"]+1)
        assert dec.eof and not dec.unconsumed_tail and not dec.unused_data
    else:
        cached=RESTORE_PHYSICAL_BLOB_CACHE.get(sha)
        if cached is not None:
            assert cached["pin"]=={"git_blob":sha,"bytes":p["bytes"],"sha256":p["sha256"]}
            chunks=[]
            for part in cached["pieces"]:
                path=Path(part["path"]);assert path.is_file() and not path.is_symlink()
                assert 0<=part["offset"] and 0<=part["bytes"] and part["offset"]+part["bytes"]<=path.stat().st_size
                with path.open("rb") as source:
                    source.seek(part["offset"]);piece=source.read(part["bytes"])
                assert len(piece)==part["bytes"];chunks.append(piece)
            b=b"".join(chunks)
        else:
            assert sha not in RESTORE_REQUIRED_CACHE_PINS,"Required immutable cache member is unavailable"
            d=api("/git/blobs/"+sha);assert d["sha"]==sha and d["encoding"]=="base64"
            b=base64.b64decode(d["content"],validate=False)
    assert len(b)<=MAX_BLOB and len(b)==p["bytes"] and digest(b)==p["sha256"] and git_hash("blob",b)==sha
    return b
def put_blob(b):
    p=pin(b);assert len(b)<=MAX_BLOB
    key=(p["git_blob"],p["bytes"],p["sha256"])
    if key in VERIFIED_PUTS: return dict(VERIFIED_PUTS[key])
    result=api("/git/blobs",{"content":base64.b64encode(b).decode(),"encoding":"base64"})
    assert result["sha"]==p["git_blob"] and blob(p)==b
    VERIFIED_PUTS[key]=dict(p)
    return p
def safe_local(root,relative):
    p=PurePosixPath(relative);assert not p.is_absolute() and all(x not in ("",".","..") for x in p.parts)
    q=root.joinpath(*p.parts);assert q.resolve().is_relative_to(root.resolve())
    return q
def command(argv,cwd,log,env=None,timeout=1200):
    with log.open("ab") as out:
        out.write((json.dumps({"argv":argv,"cwd":str(cwd)})+"\n").encode());out.flush()
        p=subprocess.run(argv,cwd=cwd,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=timeout)
    if p.returncode: raise RuntimeError("Infrastructure command failed: "+argv[0]+" exit "+str(p.returncode))
def tree_hash(entries):
    body=b""
    for e in sorted(entries,key=lambda e:e["path"].encode()+(b"/" if e["type"]=="tree" else b"")):
        mode="40000" if e["mode"]=="040000" else e["mode"]
        body+=(mode+" "+e["path"]).encode()+b"\0"+bytes.fromhex(e["sha"])
    return git_hash("tree",body)
def predicted_additive(base,entries):
    trie={}
    for e in entries:
        n=trie;pieces=e["path"].split("/")
        for c in pieces[:-1]: n=n.setdefault(c,{})
        assert pieces[-1] not in n;n[pieces[-1]]=e
    def walk(old,node):
        prior=api("/git/trees/"+old) if old else {"tree":[]};assert not prior.get("truncated",False)
        oldrows=[{k:x[k] for k in ("path","mode","type","sha")} for x in prior["tree"]]
        if old: assert tree_hash(oldrows)==old
        current={e["path"]:e for e in oldrows}
        for name,value in node.items():
            if "sha" in value:
                assert name not in current,"Publication path already exists"
                current[name]={**value,"path":name}
            else:
                before=current.get(name);assert before is None or before["type"]=="tree"
                current[name]={"path":name,"mode":"040000","type":"tree","sha":walk(before["sha"] if before else None,value)}
        rows=list(current.values());result=tree_hash(rows)
        IMMUTABLE_METADATA["/git/trees/"+result]=json.dumps({"sha":result,"tree":rows,"truncated":False},separators=(",",":"))
        return result
    return walk(base,trie)
parser=argparse.ArgumentParser()
parser.add_argument("mode",choices=["prepare","run","failure"])
parser.add_argument("--root",required=True);parser.add_argument("--plan",required=True);parser.add_argument("--group",required=True)
args=parser.parse_args()
ROOT=Path(args.root).resolve();PLAN_RAW=Path(args.plan).read_bytes();PLAN=json.loads(PLAN_RAW)
assert digest(PLAN_RAW)==os.environ["P196_PLAN_SHA256"]
assert PLAN["status"]=="FROZEN_PENDING_NATIVE"
assert PLAN["repository"]==REPO==os.environ["GITHUB_REPOSITORY"]
assert os.environ["GITHUB_REF"]=="refs/heads/"+PLAN["branch"]
assert os.environ["GITHUB_RUN_ATTEMPT"]=="1" and os.environ["GITHUB_RUN_ID"].isdigit()
GROUP=args.group;ROWS=PLAN["groups"][GROUP]
assert ROWS and len({r["module"] for r in ROWS})==len(ROWS)
ROOT.mkdir(parents=True,exist_ok=True)
save(ROOT/"JOB.json",{k:os.environ[k] for k in ("GITHUB_REPOSITORY","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_SHA","GITHUB_REF")})
save(ROOT/"SCOPE.json",{"group":GROUP,"old_compile":0,"old_replay":0,"original_artifact_requests":0,"P196_verdict":"UNDECIDED"})

def publish(label,paths,summary):
    state_path=ROOT/"PUBLICATION_STATE.json"
    if state_path.exists(): state=json.loads(state_path.read_text())
    else:
        base=api("/git/commits/"+os.environ["GITHUB_SHA"]);assert base["sha"]==os.environ["GITHUB_SHA"]
        state={"parent":base["sha"],"tree":base["tree"]["sha"],"sequence":0,"comment_id":None,"snapshots":[]}
    seq=state["sequence"]+1
    prefix="research/checkpoints/e8-prefix-certificate-recovery/continuation190/hosted_native_01/"+os.environ["GITHUB_RUN_ID"]+"/"+GROUP+"/"+str(seq).zfill(3)+"-"+label
    entries=[];files=[]
    for p in sorted(set(paths),key=lambda p:str(p)):
        if not p.exists(): continue
        assert p.is_file() and not p.is_symlink()
        rel=p.relative_to(ROOT).as_posix();b=p.read_bytes();pp=put_blob(b)
        entries.append({"path":prefix+"/"+rel,"mode":"100644","type":"blob","sha":pp["git_blob"]});files.append({"relative":rel,**pp})
    manifest={"schema":"p196.root190.hosted-publication.v1","group":GROUP,"label":label,"sequence":seq,"plan":pin(PLAN_RAW),"summary":summary,"files":files,"parent":state["parent"],"old_compile":0,"old_replay":0,"original_artifact_requests":0}
    raw=(json.dumps(manifest,indent=2,sort_keys=True)+"\n").encode();mp=put_blob(raw)
    entries.append({"path":prefix+"/MANIFEST.json","mode":"100644","type":"blob","sha":mp["git_blob"]})
    expected=predicted_additive(state["tree"],entries)
    save(ROOT/"PUBLICATION_INTENT.json",{"prefix":prefix,"expected_tree":expected,"entries":entries,"parent":state["parent"]})
    tree=api("/git/trees",{"base_tree":state["tree"],"tree":entries});assert tree["sha"]==expected
    commit=api("/git/commits",{"message":"research: Root190 hosted "+GROUP+" "+label,"tree":expected,"parents":[state["parent"]]})
    check=api("/git/commits/"+commit["sha"])
    assert check["tree"]["sha"]==expected and [x["sha"] for x in check["parents"]]==[state["parent"]]
    state.update(parent=commit["sha"],tree=expected,sequence=seq)
    state["snapshots"].append({"label":label,"commit":commit["sha"],"tree":expected,"prefix":prefix,"manifest":mp});save(state_path,state)
    print(json.dumps({"publication_commit":commit["sha"],"group":GROUP,"label":label,"manifest":mp}),flush=True)
    passed=[x for x in summary.get("results",[]) if x.get("status")=="PASS_STRICT_REPLAY_IMPORTED_AXIOMS"]
    failed=[x for x in summary.get("results",[]) if x.get("status")!="PASS_STRICT_REPLAY_IMPORTED_AXIOMS"]
    body="## Root190 hosted "+GROUP+" native evidence\n\nExact checkpoint: https://github.com/"+REPO+"/tree/"+commit["sha"]+"/"+prefix+"\n\n"
    body+="New accepted modules: "+str(len(passed))+". Accepted endpoints: "+str(sum(len(x.get("endpoints",[])) for x in passed))+". Other recorded outcomes: "+str(len(failed))+".\n\n"
    for row in summary.get("results",[]):
        body+="- "+row["module"]+": **"+row["status"]+"**; source "+row["source_pin"]["git_blob"]+"."
        if row.get("object"): body+=" Object SHA256 "+row["object"]["sha256"]+"."
        if row.get("endpoints"): body+=" Endpoints: "+", ".join(row["endpoints"])+"."
        body+="\n"
    body+="\nPASS requires strict Lean4.19.0 compilation, official same-object kernel replay 和 imported endpoint/axiom audit. Only propext/Classical.choice/Quot.sound. Each statement retains the exact hypotheses in its frozen source 和 imported full type; neither actual196 entry nor a P196 verdict is inferred. Exact accepted dependencies were restored byte-for-byte, without accepted proof compilation/replay or original-artifact requests. This is a detached evidence commit; no ref/catalog change."
    if state["comment_id"] is None:
        if state.get("comment_create_requested"): return state
        state["comment_create_requested"]=True;save(state_path,state)
        comment=api("/issues/505/comments",{"body":body});state["comment_id"]=comment["id"];save(state_path,state)
    else:
        api("/issues/comments/"+str(state["comment_id"]),{"body":body},method="PATCH")
    return state
def common_paths():
    names=["JOB.json","SCOPE.json","RUNTIME.json","RESTORE_RECEIPT.json","NATIVE_PLAN.json","SUMMARY.json","PREPARE_FAILURE.json","tool-bootstrap.log","controls/plan.json","controls/controller.py","controls/gate.py","BOOTSTRAP.json","PUBLICATION_STATE.json","PUBLICATION_PENDING.json","API_QUOTA_WAIT.jsonl","RESTORE_CACHE_INDEX.json","RESTORE_CACHE_RECEIPT.json"]
    return [ROOT/n for n in names if (ROOT/n).exists()]

def prepare():
    log=ROOT/"tool-bootstrap.log";rt=PLAN["runtime"]
    toolchain=ROOT/"toolchain";toolchain.mkdir();archive=ROOT/"lean.tar.zst"
    command(["curl","--proto","=https","--tlsv1.2","--fail","--location","--retry","2",rt["lean_archive_url"],"--output",str(archive)],ROOT,log,timeout=1200)
    assert archive.stat().st_size==rt["lean_archive_bytes"];archive_sha=file_hash(archive)
    listing=subprocess.run(["tar","--zstd","-tf",str(archive)],capture_output=True,text=True,check=True,timeout=180).stdout.splitlines()
    assert listing and all(x=="lean-4.19.0-linux" or (x.startswith("lean-4.19.0-linux/") and ".." not in PurePosixPath(x).parts) for x in listing)
    command(["tar","--zstd","-xf",str(archive),"--strip-components=1","-C",str(toolchain)],ROOT,log,timeout=300)
    lean=toolchain/"bin/lean";assert file_hash(lean)==rt["lean_sha256"]
    env=os.environ.copy();env["PATH"]=str(toolchain/"bin")+os.pathsep+env.get("PATH","");env["LEAN_NUM_THREADS"]="1"
    checker_src=ROOT/"checker-source";checker_src.mkdir()
    command(["git","init",str(checker_src)],ROOT,log,timeout=30)
    command(["git","remote","add","origin",rt["checker_repository"]],checker_src,log,timeout=30)
    command(["git","fetch","--depth=1","origin",rt["checker_source_commit"]],checker_src,log,timeout=300)
    command(["git","checkout","--detach","FETCH_HEAD"],checker_src,log,timeout=60)
    actual_commit=subprocess.check_output(["git","rev-parse","HEAD"],cwd=checker_src,text=True).strip()
    actual_tree=subprocess.check_output(["git","rev-parse","HEAD^{tree}"],cwd=checker_src,text=True).strip()
    assert actual_commit==rt["checker_source_commit"] and actual_tree==rt["checker_source_tree"]
    assert (checker_src/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.19.0"
    assert json.loads((checker_src/"lake-manifest.json").read_text())["packages"]==[]
    command([str(toolchain/"bin/lake"),"build","lean4checker"],checker_src,log,env=env,timeout=1200)
    command(["git","diff","--exit-code"],checker_src,log,timeout=30)
    checker=checker_src/".lake/build/bin/lean4checker"
    runtime={"lean":str(lean),"lean_sha256":file_hash(lean),"checker":str(checker),"checker_sha256":file_hash(checker)}
    save(ROOT/"RUNTIME.json",{**runtime,"compiler_archive_sha256":archive_sha,"compiler_archive_bytes":archive.stat().st_size,"checker_source_commit":actual_commit,"checker_source_tree":actual_tree,"checker_matches_historical_binary":runtime["checker_sha256"]==rt["historical_checker_sha256"],"checker_policy":rt["checker_build_policy"],"P196_proof_compile":0,"P196_proof_replay":0})
    restore_raw=blob(PLAN["restore_plan"]);restore=json.loads(restore_raw);(ROOT/"RESTORE_PLAN.json").write_bytes(restore_raw)
    rows=restore["files"];assert len(rows)==PLAN["restored_files"]==2*PLAN["restored_modules"]
    pairs={}
    for f in rows:
        assert f["kind"] in ("source","object") and (f["module"],f["kind"]) not in pairs
        pairs[(f["module"],f["kind"])]=f
    assert all((m,k) in pairs for m,_ in pairs for k in ("source","object"))
    receipt={"schema":"p196.root190.hosted-restoration.v1","status":"RESTORING","plan":PLAN["restore_plan"],"files":[],"old_compile":0,"old_replay":0,"original_artifact_requests":0};save(ROOT/"RESTORE_RECEIPT.json",receipt)
    prepare_restore_cache(restore_raw, rows)
    def restore_one(f):
        b=blob(f);p=safe_local(ROOT,f["relative"]);p.parent.mkdir(parents=True,exist_ok=True)
        assert not p.exists();p.write_bytes(b)
        return {**f,"local":str(p),"origin":"PUBLISHED_GIT_BLOB"}
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        futures=[pool.submit(restore_one,f) for f in rows]
        for future in concurrent.futures.as_completed(futures):
            receipt["files"].append(future.result());save(ROOT/"RESTORE_RECEIPT.json",receipt)
    assert sum(f["bytes"] for f in rows)==PLAN["restored_bytes"]
    receipt.update(status="EXACT_ACCEPTED_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT",module_count=PLAN["restored_modules"],file_count=len(rows),total_bytes=PLAN["restored_bytes"]);save(ROOT/"RESTORE_RECEIPT.json",receipt)
    accepted={m for m,k in pairs}
    for row in ROWS:
        assert row["module"] not in accepted
        b=blob(row["source_pin"]);p=safe_local(ROOT,"sources/"+row["relative"]);p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_bytes(b)
        q=safe_local(ROOT,"input_sources/"+row["relative"]);q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
    native={"schema":"p196.root190.hosted-native-invocation.v1","runtime":runtime,"accepted_module_count":PLAN["restored_modules"],"modules":ROWS,"frozen_plan":pin(PLAN_RAW),"old_compile":0,"old_replay":0};save(ROOT/"NATIVE_PLAN.json",native)


def pid_start_ticks(pid):
    try: return int(Path("/proc/"+str(pid)+"/stat").read_text().rsplit(")",1)[1].split()[19])
    except (FileNotFoundError,ProcessLookupError): return None
def cleanup_module(row,driver=None):
    events=[];folder=ROOT/"evidence"/row["short"]/"hosted01"
    for name in ("strict-build","official-same-object-replay","imported-endpoint-audit"):
        p=folder/(name+".json")
        if not p.exists(): continue
        try: record=json.loads(p.read_text())
        except (ValueError,OSError): continue
        pid=record.get("pid");ticks=record.get("proc_start_ticks")
        if not isinstance(pid,int) or pid<=1 or ticks is None or pid_start_ticks(pid)!=ticks: continue
        try:
            if os.getpgid(pid)==pid:
                os.killpg(pid,signal.SIGKILL);events.append({"pid":pid,"start_ticks":ticks,"signal":"SIGKILL","stage":name})
        except ProcessLookupError: pass
    if driver is not None and driver.poll() is None:
        try: os.killpg(driver.pid,signal.SIGKILL)
        except ProcessLookupError: pass
        driver.wait(timeout=10);events.append({"driver_pid":driver.pid,"signal":"SIGKILL"})
    if events: save(ROOT/"evidence"/row["short"]/"cleanup.json",{"status":"PROCESS_CLEANUP_NO_MATHEMATICAL_INFERENCE","events":events})
    return events
def preserve_unaccepted_object(row,record,result):
    obj=ROOT/"objects"/(row["module"].replace(".","/")+".olean")
    if not obj.is_file(): return None
    dst=ROOT/"diagnostic_objects"/(row["module"].replace(".","/")+".olean")
    dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(obj,dst)
    assert file_hash(dst)==file_hash(obj)
    metadata={**pin(dst.read_bytes()),"relative":dst.relative_to(ROOT).as_posix(),"status":"UNACCEPTED_OBSERVED_OBJECT_DIAGNOSTIC","provider_admitted":False}
    original=(record or {}).get("object")
    metadata["matches_strict_object_hash"]=None if original is None else original.get("sha256")==metadata["sha256"]
    result["diagnostic_object"]=metadata;save(ROOT/"evidence"/row["short"]/"UNACCEPTED_OBJECT.json",metadata)
    return dst
def all_diagnostics():
    paths=common_paths()
    for name in ("input_sources","evidence","new_objects","diagnostic_objects"):
        folder=ROOT/name
        if folder.exists(): paths.extend(p for p in folder.rglob("*") if p.is_file())
    return paths
def publish_or_retain(label,paths,summary,pending):
    pending.update(paths)
    try:
        publish(label,list(pending),summary);pending.clear()
        save(ROOT/"PUBLICATION_PENDING.json",{"status":"ALL_COMPLETED_DIAGNOSTICS_PUBLISHED","paths":[]})
        return True
    except Exception as e:
        failure=ROOT/"evidence"/("publication-"+label+".json")
        save(failure,{"status":"PUBLICATION_FAILED_EVIDENCE_RETAINED_LOCALLY","error_type":type(e).__name__,"error":str(e),"mathematical_reclassification":False})
        pending.add(failure)
        save(ROOT/"PUBLICATION_PENDING.json",{"status":"PENDING_PUBLICATION","paths":sorted(p.relative_to(ROOT).as_posix() for p in pending if p.exists())})
        print(json.dumps({"publication":"FAILED_RETAINED_LOCALLY","label":label,"error_type":type(e).__name__}),flush=True)
        return False

def run():
    restore=json.loads((ROOT/"RESTORE_RECEIPT.json").read_text());accepted={f["module"] for f in restore["files"]}
    summary={"group":GROUP,"results":[],"P196_verdict":"UNDECIDED"};pending=set()
    for index,row in enumerate(ROWS):
        src=ROOT/"sources"/row["relative"];imports=[]
        for line in src.read_text().splitlines():
            if line.startswith("import "): imports.extend(line.split()[1:])
        missing=[x for x in imports if x.startswith("P196.") and x not in accepted]
        result={"module":row["module"],"source_pin":row["source_pin"],"endpoints":row["endpoints"],"imports":imports,"status":"NATIVE_EXCEPTION_NO_ACCEPTANCE"}
        if missing:
            result.update(status="BLOCKED_BY_UNACCEPTED_IMPORT",missing=missing);summary["results"].append(result);save(ROOT/"SUMMARY.json",summary);continue
        driver=None;record=None
        try:
            env=os.environ.copy();env["P196_ROOT"]=str(ROOT)
            for key in ("GH_TOKEN","GITHUB_TOKEN","ACTIONS_RUNTIME_TOKEN","ACTIONS_ID_TOKEN_REQUEST_TOKEN"): env.pop(key,None)
            driver_log=ROOT/"evidence"/row["short"]/"driver.log";driver_log.parent.mkdir(parents=True,exist_ok=True)
            argv=[sys.executable,str(ROOT/"controls/gate.py"),"--plan",str(ROOT/"NATIVE_PLAN.json"),"--start",str(index),"--count","1","--attempt","hosted01","--cpu-index","0"]
            with driver_log.open("xb") as out:
                driver=subprocess.Popen(argv,cwd=ROOT,env=env,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
                result["driver_exit"]=driver.wait(timeout=3900)
            rp=ROOT/"evidence"/row["short"]/"hosted01/RESULT.json"
            record=json.loads(rp.read_text()) if rp.exists() else None
            if record is not None:
                assert record["module"]==row["module"] and record["source"]==row["source_pin"]
                assert record["plan_sha256"]==file_hash(ROOT/"NATIVE_PLAN.json")
                result["status"]=record["status"]
            if record and record.get("status")=="PASS_STRICT_REPLAY_IMPORTED_AXIOMS":
                assert driver.returncode==0 and len(record["stages"])==3
                assert [s["stage"] for s in record["stages"]]==["strict-build","official-same-object-replay","imported-endpoint-audit"]
                assert all(s["status"]=="PASS" and s["exit_code"]==0 and not s["wall_timeout"] for s in record["stages"])
                assert record["object_unchanged_after_replay_and_import"]
                assert all(e in record["endpoint_axioms"] and set(record["endpoint_axioms"][e])<=set(PLAN["allowed_axioms"]) for e in row["endpoints"])
                obj=Path(record["object"]["path"]);assert file_hash(obj)==record["object"]["sha256"]
                outobj=ROOT/"new_objects"/(row["module"].replace(".","/")+".olean")
                outobj.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(obj,outobj);assert file_hash(outobj)==record["object"]["sha256"]
                result["object"]={**pin(outobj.read_bytes()),"relative":outobj.relative_to(ROOT).as_posix()}
                result["endpoint_axioms"]=record["endpoint_axioms"]
        except Exception as e:
            result.update(status="NATIVE_EXCEPTION_NO_ACCEPTANCE",error_type=type(e).__name__,error=str(e))
            result.pop("object",None);result.pop("endpoint_axioms",None)
            save(ROOT/"evidence"/row["short"]/"DRIVER_EXCEPTION.json",result)
        finally:
            try: cleanup_module(row,driver)
            except Exception as e:
                result.update(status="NATIVE_EXCEPTION_NO_ACCEPTANCE",cleanup_error={"type":type(e).__name__,"error":str(e)})
                result.pop("object",None);result.pop("endpoint_axioms",None)
            if driver is not None: result["driver_exit"]=driver.returncode
        if result["status"]=="PASS_STRICT_REPLAY_IMPORTED_AXIOMS":
            accepted.add(row["module"])
        else:
            try: preserve_unaccepted_object(row,record,result)
            except Exception as e:
                result["diagnostic_preservation_error"]={"type":type(e).__name__,"error":str(e)}
                save(ROOT/"evidence"/row["short"]/"DIAGNOSTIC_PRESERVATION_ERROR.json",result["diagnostic_preservation_error"])
        summary["results"].append(result);save(ROOT/"SUMMARY.json",summary)
        paths=common_paths()+[ROOT/"input_sources"/row["relative"]]+list((ROOT/"evidence"/row["short"]).rglob("*"))
        for k in ("object","diagnostic_object"):
            if result.get(k): paths.append(ROOT/result[k]["relative"])
        publish_or_retain(row["short"],[p for p in paths if p.is_file()],summary,pending)
    summary["complete"]=True;save(ROOT/"SUMMARY.json",summary)
    published=publish_or_retain("complete",all_diagnostics(),summary,pending)
    if not published or any(x["status"]!="PASS_STRICT_REPLAY_IMPORTED_AXIOMS" for x in summary["results"]): raise SystemExit(1)

if args.mode=="prepare":
    try: prepare()
    except BaseException as e:
        save(ROOT/"PREPARE_FAILURE.json",{"status":"PREPARE_FAILED_NO_PROOF_ACCEPTANCE","error_type":type(e).__name__,"error":str(e),"P196_proof_acceptance":False});raise
elif args.mode=="run": run()
else:
    summary=json.loads((ROOT/"SUMMARY.json").read_text()) if (ROOT/"SUMMARY.json").exists() else {"group":GROUP,"results":[],"status":"NO_NATIVE_ACCEPTANCE"}
    recorded={r["module"] for r in summary.get("results",[])}
    for row in ROWS:
        cleanup_module(row)
        evidence=ROOT/"evidence"/row["short"]
        if row["module"] not in recorded and evidence.exists():
            r={"module":row["module"],"source_pin":row["source_pin"],"endpoints":row["endpoints"],"status":"INTERRUPTED_NO_ACCEPTANCE"}
            rp=evidence/"hosted01/RESULT.json"
            try: record=json.loads(rp.read_text()) if rp.exists() else None
            except (ValueError,OSError): record=None
            try: preserve_unaccepted_object(row,record,r)
            except Exception as e: r["diagnostic_preservation_error"]={"type":type(e).__name__,"error":str(e)}
            summary.setdefault("results",[]).append(r)
    save(ROOT/"SUMMARY.json",summary)
    if not publish_or_retain("terminal-preservation",all_diagnostics(),summary,set()): raise SystemExit(1)

