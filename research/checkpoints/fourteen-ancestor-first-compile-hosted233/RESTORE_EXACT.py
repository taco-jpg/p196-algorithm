#!/usr/bin/env python3
"""Exact-byte hosted restoration only. Never runs Lean or a checker."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, shutil, signal, stat, subprocess, tarfile, threading, time, traceback, urllib.error, urllib.parse, urllib.request, zlib
REPO="taco-jpg/p196-algorithm"
BRANCH="p196-custody/f86-v163-recovery"
ROOT=Path("/home/runner/work/_temp/p196-fourteenancestor832-compile233")
PACKET="research/checkpoints/fourteen-ancestor-first-compile-hosted233"
KEYS=("bytes","sha256","git_blob")
def require(ok,message):
    if not ok: raise RuntimeError(message)
def identity(raw):
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest())
def fingerprint(p):
    p=Path(p);before=p.stat();size=before.st_size
    sh=hashlib.sha256();gh=hashlib.sha1(b"blob "+str(size).encode()+b"\0");count=0
    with p.open("rb") as f:
        while True:
            b=f.read(1024*1024)
            if not b: break
            count+=len(b);sh.update(b);gh.update(b)
    after=p.stat()
    require((before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns)==(after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns),"File changed during hash: "+str(p))
    require(count==size,"Short read")
    return dict(bytes=count,sha256=sh.hexdigest(),git_blob=gh.hexdigest())
def same(got,want):
    return all(got[k]==want[k] for k in KEYS)
def checked(raw,want):
    require(same(identity(raw),want),"Exact byte identity mismatch")
    return raw
def unique_json(raw):
    def pairs(items):
        out={}
        for k,v in items:
            require(k not in out,"Duplicate JSON field: "+k);out[k]=v
        return out
    return json.loads(raw,object_pairs_hook=pairs)
def safe_relative(text):
    require(isinstance(text,str) and text and "\\" not in text and "\0" not in text,"Unsafe path")
    p=PurePosixPath(text)
    require(not p.is_absolute() and ".." not in p.parts and "." not in p.parts,"Unsafe relative path")
    return p
def exact_write(path,raw,mode=0o644):
    p=Path(path);p.parent.mkdir(parents=True,exist_ok=True)
    require(not p.exists() and not p.is_symlink(),"Refuse overwrite: "+str(p))
    with p.open("xb") as f: f.write(raw);f.flush();os.fsync(f.fileno())
    os.chmod(p,mode)
    fd=os.open(p.parent,os.O_RDONLY|os.O_DIRECTORY)
    try: os.fsync(fd)
    finally: os.close(fd)
    require(same(fingerprint(p),identity(raw)),"Physical readback mismatch")
    return fingerprint(p)
def save(path,obj):
    return exact_write(path,(json.dumps(obj,indent=2)+"\n").encode())
class Network:
    def __init__(self,evidence,seconds=300):
        self.evidence=Path(evidence);self.evidence.mkdir(parents=True,exist_ok=True)
        self.deadline=time.monotonic()+seconds;self.number=0;self.cache={}
    def remaining(self):
        n=self.deadline-time.monotonic();require(n>0,"Cumulative restoration network/tooling deadline");return n
    def get(self,url,limit,expected=None):
        parsed=urllib.parse.urlparse(url)
        require(parsed.scheme=="https" and parsed.hostname in ("api.github.com","raw.githubusercontent.com","github.com","codeload.github.com"),"Unapproved URL")
        self.number+=1;number=self.number;beg=time.monotonic()
        record=dict(url=url,limit=limit,started_unix_ns=time.time_ns(),attempts=[]);body=None
        try:
            for attempt in range(1,5):
                try:
                    req=urllib.request.Request(url,headers={"User-Agent":"P196-exact-restoration832","Accept":"application/vnd.github+json" if parsed.hostname=="api.github.com" else "*/*"})
                    with urllib.request.urlopen(req,timeout=min(45,self.remaining())) as response:
                        host=urllib.parse.urlparse(response.geturl()).hostname
                        require(host in ("api.github.com","raw.githubusercontent.com","github.com","codeload.github.com","release-assets.githubusercontent.com","objects.githubusercontent.com"),"Unapproved redirect")
                        body=response.read(limit+1)
                        record["final_url"]=response.geturl();record["http_status"]=response.status
                    self.remaining();require(len(body)<=limit,"Remote body exceeded bound")
                    if expected is not None: checked(body,expected)
                    record["identity"]=identity(body);record["status"]="EXACT_BODY_RECEIVED"
                    return body
                except urllib.error.HTTPError as err:
                    failure=err.read(1024*1024+1);require(len(failure)<=1024*1024,"HTTP error body exceeded bound")
                    exact_write(self.evidence/("http-%03d-%d.body"%(number,attempt)),failure)
                    record["attempts"].append(dict(attempt=attempt,status=err.code,body_identity=identity(failure)))
                    if err.code not in (429,502,503,504) or attempt==4: raise
                    delay=min(8,2**attempt);header=err.headers.get("Retry-After")
                    if header is not None:
                        require(re.fullmatch(r"[0-9]+",header.strip()) is not None,"Non-numeric retry delay: fail closed")
                        delay=max(delay,int(header.strip()))
                    require(delay<self.remaining(),"Retry exceeds restoration deadline")
                    err.close();time.sleep(delay)
        finally:
            record["elapsed_seconds"]=time.monotonic()-beg
            if body is None: record["status"]="NO_BODY_OBSERVED"
            save(self.evidence/("request-%03d.json"%number),record)
    def blob(self,pin):
        key=pin["git_blob"];require(re.fullmatch("[0-9a-f]{40}",key) is not None,"Malformed blob pin")
        if key in self.cache: return checked(self.cache[key],pin)
        envelope=self.get("https://api.github.com/repos/"+REPO+"/git/blobs/"+key,2*pin["bytes"]+65536)
        obj=unique_json(envelope)
        require(obj.get("sha")==key and obj.get("encoding")=="base64" and obj.get("size")==pin["bytes"],"Git blob envelope mismatch")
        raw=base64.b64decode("".join(obj["content"].split()),validate=True);checked(raw,pin)
        exact_write(self.evidence/(key+".raw"),raw);self.cache[key]=raw;return raw
    def packet_file(self,commit,relative,pin):
        require(re.fullmatch("[0-9a-f]{40}",commit) is not None,"Malformed activation commit")
        safe_relative(relative)
        return self.get("https://raw.githubusercontent.com/"+REPO+"/"+commit+"/"+relative,pin["bytes"],pin)
def decode_exact_zlib(text,pin):
    comp=base64.b64decode(text,validate=True);d=zlib.decompressobj();raw=d.decompress(comp,pin["bytes"]+1)
    require(d.eof and not d.unused_data and not d.unconsumed_tail,"Compressed record incomplete or trailing")
    return checked(raw,pin)
def restore_payload(network,route,pin):
    kind=route["kind"]
    if kind=="git_blob": return checked(network.blob(route["blob"]),pin)
    if kind=="zlib_record_segments":
        chunks=[]
        for segment in route["segments"]:
            raw=network.blob(segment["blob"]);lo=segment["start"];hi=segment["end_exclusive"]
            require(isinstance(lo,int) and isinstance(hi,int) and 0<=lo<hi<=len(raw),"Invalid record segment")
            chunks.append(raw[lo:hi])
        rec=unique_json(checked(b"".join(chunks),route["record"]))
        require(rec["encoding"]==route["encoding"],"Record encoding mismatch")
        require(rec["bytes"]==pin["bytes"] and rec["sha256"]==pin["sha256"] and rec["git_blob_sha1_computed"]==pin["git_blob"],"Raw record pin mismatch")
        return decode_exact_zlib(rec[route["data_field"]],pin)
    if kind=="zlib_json_member":
        rec=unique_json(network.blob(route["carrier"]))
        for component in route["pointer"]: rec=rec[component]
        require(rec["encoding"]==route["encoding"] and same(rec["identity"],pin),"Original encoded member mismatch")
        return decode_exact_zlib(rec[route["data_field"]],pin)
    raise RuntimeError("No unpinned payload fallback")
def extract_official_archive(archive,destination,top,evidence,network):
    destination=Path(destination);destination.mkdir(parents=True,exist_ok=False)
    zstd=shutil.which("zstd");require(zstd is not None,"Observed archive utility unavailable; no substitute")
    argv=[zstd,"--decompress","--stdout",str(archive)]
    errpath=Path(evidence)/"zstd.stderr";before=time.monotonic();expired=threading.Event()
    proc=None;timer=None;names=set();deferred=[];total=0;count=0;outcome={}
    def timeout():
        expired.set()
        if proc is not None:
            try: os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError: pass
    try:
        with errpath.open("xb") as err:
            proc=subprocess.Popen(argv,stdout=subprocess.PIPE,stderr=err,start_new_session=True)
            timer=threading.Timer(min(150,network.remaining()),timeout);timer.daemon=True;timer.start()
            with tarfile.open(fileobj=proc.stdout,mode="r|") as tf:
                for member in tf:
                    network.remaining();count+=1;require(count<=40000,"Archive member bound")
                    rel=safe_relative(member.name.rstrip("/"))
                    require(rel.parts[0]==top,"Unexpected official archive root")
                    if len(rel.parts)==1:
                        require(member.isdir(),"Archive root is not directory");continue
                    inner=PurePosixPath(*rel.parts[1:]);name=str(inner)
                    require(name not in names,"Duplicate archive member");names.add(name)
                    p=destination/Path(name)
                    require(p.resolve(strict=False).is_relative_to(destination.resolve()),"Archive member escapes root")
                    if member.isdir():
                        p.mkdir(parents=True,exist_ok=True);os.chmod(p,member.mode&0o777)
                    elif member.isfile():
                        total+=member.size
                        require(0<=member.size<=1024**3 and total<=6*1024**3,"Archive expansion bound")
                        p.parent.mkdir(parents=True,exist_ok=True)
                        require(not p.exists() and not p.is_symlink(),"Archive overwrite")
                        src=tf.extractfile(member);require(src is not None,"Archive file missing stream");size=0
                        with p.open("xb") as out:
                            while True:
                                block=src.read(min(1024*1024,member.size-size+1))
                                if not block: break
                                size+=len(block);require(size<=member.size,"Archive member overrun");out.write(block)
                        require(size==member.size,"Archive member short read");os.chmod(p,member.mode&0o777)
                    elif member.issym() or member.islnk():
                        require(not PurePosixPath(member.linkname).is_absolute() and "\\" not in member.linkname,"Absolute archive link")
                        deferred.append((p,member.linkname,member.issym()))
                    else: raise RuntimeError("Unsupported archive special file")
            proc.stdout.close();code=proc.wait(timeout=5)
            require(code==0 and not expired.is_set(),"Archive decompressor failed or timed out")
        for p,target,is_symlink in deferred:
            p.parent.mkdir(parents=True,exist_ok=True)
            require(not p.exists() and not p.is_symlink(),"Deferred archive path already exists")
            if is_symlink:
                resolved=(p.parent/target).resolve(strict=False)
                require(resolved.is_relative_to(destination.resolve()),"Archive symlink escapes root")
                os.symlink(target,p)
            else:
                rel=safe_relative(target)
                require(rel.parts[0]==top and len(rel.parts)>1,"Unsafe archive hardlink")
                source=destination/Path(*rel.parts[1:])
                require(source.is_file() and not source.is_symlink(),"Archive hardlink source is not regular")
                os.link(source,p)
        for p in destination.rglob("*"):
            if p.is_symlink(): require(p.resolve(strict=False).is_relative_to(destination.resolve()),"Post-extraction link escape")
        outcome["status"]="OFFICIAL_ARCHIVE_EXTRACTED_NO_PROOF_CALL"
    finally:
        if timer is not None: timer.cancel()
        if proc is not None and proc.poll() is None:
            try: os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            proc.wait(timeout=5)
        outcome.update(argv=argv,utility_identity=fingerprint(zstd) if zstd else None,exit_code=proc.returncode if proc else None,elapsed_seconds=time.monotonic()-before,timed_out=expired.is_set(),member_count=count,ordinary_bytes=total,native_compiler_calls=0,checker_calls=0)
        save(Path(evidence)/"ARCHIVE_TOOLING.json",outcome)
def restore(root,packet,network):
    require(Path(root)==ROOT,"Unexpected hosted root")
    packet=Path(packet);evidence=ROOT/"evidence"/"restoration";evidence.mkdir(parents=True,exist_ok=False)
    manifest=unique_json((packet/"RESTORATION_MANIFEST.json").read_bytes())
    R=unique_json((packet/"RUNTIME_PINS.json").read_bytes())
    I=unique_json((packet/"INPUT.json").read_bytes());P=unique_json((packet/"NATIVE_PLAN.json").read_bytes())
    require(R["checker_required_before_compile"] is True and R["checker_build"]["authorized_setup_only"] is True,"Exact bounded official checker build not authorized")
    require(len(R["records"])==R["record_count"]==1476,"Runtime inventory mismatch")
    require(same(fingerprint(packet/"RUNTIME_PINS.json"),manifest["runtime_manifest"]),"Runtime manifest identity")
    require(len(manifest["providers"])==manifest["provider_count"]==5 and manifest["provider_bytes"]==16280555,"Provider selection mismatch")
    runtime=ROOT/"runtime36";runtime.mkdir(exist_ok=False)
    downloaded=ROOT/"downloads";downloaded.mkdir(exist_ok=False)
    arc=R["official_archive"]
    require(arc["url"]=="https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst" and arc["asset_id"]==250981932 and arc["bytes"]==343842845 and arc["official_api_digest"] is None,"Official runtime route mismatch")
    archive_raw=network.get(arc["url"],arc["bytes"]);require(len(archive_raw)==arc["bytes"],"Official archive size mismatch")
    require(identity(archive_raw)["sha256"]==arc["observed_original_sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe","Official archive differs from original accepted-run bytes")
    archive=downloaded/"lean-4.19.0-linux.tar.zst";archive_id=exact_write(archive,archive_raw);del archive_raw
    extract_official_archive(archive,runtime/"lean4",arc["required_top_directory"],evidence,network)
    checker=next(r for r in R["records"] if r["kind"]=="checker")
    require(checker["git_blob"]=="a7fa18115acdb60eb49cd24ca18c66b7f6222b4d","Accepted checker pin changed")
    before_build=[]
    for rec in R["records"]:
        if rec["kind"]=="checker": continue
        p=Path(rec["path"]);require(p.is_file() and not p.is_symlink(),"Runtime setup path mismatch")
        require(same(fingerprint(p),rec) and stat.S_IMODE(p.stat().st_mode)==rec["permissions"],"Runtime changed before official checker build")
        before_build.append(dict(path=str(p),**fingerprint(p)))
    save(evidence/"RUNTIME_BEFORE_CHECKER_BUILD.json",dict(records=before_build,official_archive=archive_id))
    from BUILD_CHECKER import build_checker
    build_checker(network,R,evidence)
    runtime_readbacks=[]
    for rec in R["records"]:
        p=runtime/Path(safe_relative(rec["relative_path"]))
        require(str(p)==rec["path"] and p.is_file() and not p.is_symlink(),"Selected runtime path mismatch")
        got=fingerprint(p);require(same(got,rec) and stat.S_IMODE(p.stat().st_mode)==rec["permissions"],"Selected runtime byte or mode mismatch: "+str(p))
        runtime_readbacks.append(dict(path=str(p),**got,permissions=stat.S_IMODE(p.stat().st_mode)))
    save(evidence/"RUNTIME_RESTORED.json",dict(records=runtime_readbacks,archive_observed=archive_id,archive_official_digest=None,archive_route=arc,original_runtime_manifest=R["original"],tooling_only=True,native_calls=0))
    B=ROOT/"evidence"/"target";B.mkdir(exist_ok=False)
    for filename in ("INPUT.json","NATIVE_PLAN.json","RUN_NATIVE.py","CAPTURE_STAGE.py"):
        exact_write(B/filename,(packet/filename).read_bytes())
    exact_write(P["source"]["path"],checked((packet/"SOURCE.lean").read_bytes(),P["source"]))
    exact_write(P["audit"]["path"],checked((packet/"AUDIT.lean").read_bytes(),P["audit"]))
    provider_readbacks=[]
    for rec in manifest["providers"]:
        origin=Path(rec["origin_path"]);destination=Path(rec["destination"])
        require(origin.is_relative_to(ROOT/"provider_store") and destination.is_relative_to(B/"objects"),"Provider route outside selected roots")
        raw=restore_payload(network,rec["route"],rec["identity"]);got=exact_write(origin,raw)
        destination.parent.mkdir(parents=True,exist_ok=True)
        require(not destination.exists() and not destination.is_symlink(),"Provider target already exists")
        os.link(origin,destination);after=fingerprint(destination);require(same(after,rec["identity"]),"Provider hardlink readback")
        provider_readbacks.append(dict(module=rec["module"],extension=rec["extension"],origin=dict(path=str(origin),**got),destination=dict(path=str(destination),**after),historical_origin=rec["historical_origin"]))
    require(len(provider_readbacks)==5,"Provider closure incomplete")
    source_paths={I["module"]:Path(P["source"]["path"])}
    source_paths.update({r["module"]:Path(r["destination"]["path"]) for r in provider_readbacks if r["extension"]=="lean"})
    graph={m:re.findall(r"^import\s+(P196\.[A-Za-z0-9_.]+)\s*$",p.read_text(),re.M) for m,p in source_paths.items()}
    require(graph==P["dependency_graph"] and len(graph)==3 and sum(map(len,graph.values()))==2,"Exact source graph mismatch")
    parents=sorted({str(Path(x).parent) for x in P["jobs"][0]["outputs"]}|{str(B/"objects"/"ImportedAudits")})
    for p in parents: Path(p).mkdir(parents=True,exist_ok=True)
    absent=[B/"ACTIVATION.json",B/"ACTIVATION_PUBLICATION.json",B/"RECOVERY_ENVELOPE.json",B/"stage_authorizations",B/"attempts",B/"NATIVE_RESULT.json",B/"stage_custody",*[Path(x) for x in P["jobs"][0]["outputs"]]]
    require(len(absent)==9 and all(not p.exists() and not p.is_symlink() for p in absent),"Fresh target absence failed")
    receipt=dict(schema="p196-ancestor832-hosted-metadata-restoration-v1",input=fingerprint(B/"INPUT.json"),plan=fingerprint(B/"NATIVE_PLAN.json"),source=fingerprint(P["source"]["path"]),audit=fingerprint(P["audit"]["path"]),providers=provider_readbacks,runtime_manifest=fingerprint(packet/"RUNTIME_PINS.json"),runtime_restoration=fingerprint(evidence/"RUNTIME_RESTORED.json"),parents=parents,absent_paths=list(map(str,absent)),filesystem_device=B.stat().st_dev,new_PREPARE_calls=0,provider_proof_calls=0,native_calls=0,source_audit_edits=0,prior_history=I["prior_native_history"])
    save(B/"HOSTED_METADATA_READY.json",receipt)
    network.remaining()
    return receipt
