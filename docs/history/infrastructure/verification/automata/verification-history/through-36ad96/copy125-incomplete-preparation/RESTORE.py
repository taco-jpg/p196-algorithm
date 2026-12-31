"""Exact copy-only125 transport. No compiler, checker, proof replay or native target call."""
import importlib.util
import io
import re
import shutil
import tarfile
import types
import urllib.error
import urllib.parse
import zipfile

def core_pin(p):
    return {k:p[k] for k in ("git_blob","bytes","sha256")}

def exact_path(path,pin,mode=None):
    path=Path(path);need(path.is_file() and not path.is_symlink(),"Missing regular restored input")
    size=path.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(size).encode()+b"\0");n=0
    with path.open("rb") as f:
        while True:
            b=f.read(1048576)
            if not b: break
            n+=len(b);h.update(b);g.update(b)
    got={"git_blob":g.hexdigest(),"bytes":n,"sha256":h.hexdigest()}
    need(got==core_pin(pin),"Exact copied file identity differs")
    if mode is not None:need(stat.S_IMODE(path.stat().st_mode)==mode,"Exact copied file mode differs")
    return {"path":str(path),"pin":got,"permissions":stat.S_IMODE(path.stat().st_mode)}

def restore_destination(path):
    path=Path(path)
    need(path.is_absolute() and FRESH_RESTORE in path.parents and path.resolve()==path,
         "Restoration path is outside the isolated fresh cache")
    cur=FRESH_RESTORE
    for part in path.relative_to(FRESH_RESTORE).parts:
        need(part not in ("",".",".."),"Invalid restored component")
        cur=cur/part;need(not cur.is_symlink(),"Symlink restoration component")
    return path

def copy_raw(path,raw,pin,mode):
    path=restore_destination(path);checked(raw,core_pin(pin))
    need(not path.exists(),"Restored input already exists")
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
    path.chmod(mode)
    return exact_path(path,pin,mode)

def download_exact(url,destination,pin,auth=False,label="fixed archive"):
    need(url.startswith("https://"),"HTTPS archive required")
    headers={"User-Agent":"p196-root972-copy125-data-only"}
    if auth:
        need(urllib.parse.urlsplit(url).hostname=="api.github.com","Token origin differs")
        headers["Authorization"]="Bearer "+os.environ["GITHUB_TOKEN"]
        headers["Accept"]="application/vnd.github+json"
    destination=Path(destination);need(not destination.exists(),"Archive already exists")
    destination.parent.mkdir(parents=True,exist_ok=True)
    row={"kind":"EXACT_COPY_ONLY_DOWNLOAD","label":label,"bytes":0,"status":"INCOMPLETE",
         "requests":1,"retries":0,"redirect_urls_recorded":False,"authorization_forwarded":False}
    TRANSPORT.append(row)
    try:
        request=urllib.request.Request(url,headers=headers)
        with OPENER.open(request,timeout=60) as response,destination.open("xb") as f:
            h=hashlib.sha256();count=0
            while True:
                b=response.read(1048576)
                if not b:break
                count+=len(b);need(count<=pin["bytes"],"Exact archive size exceeded")
                h.update(b);f.write(b)
            f.flush();os.fsync(f.fileno())
        need(count==pin["bytes"] and h.hexdigest()==pin["sha256"],"Exact archive identity differs")
        row.update({"bytes":count,"sha256":h.hexdigest(),"status":"COPIED_EXACT_BYTES"})
        return destination
    except urllib.error.HTTPError as e:
        row.update({"status":"FAILED","http_status":int(e.code)})
        raise RuntimeError("Exact copy-only download failed with HTTP "+str(e.code)) from None
    except urllib.error.URLError:
        row["status"]="FAILED_TRANSPORT"
        raise RuntimeError("Exact copy-only archive transport failed") from None

def original_artifact(spec,folder,label):
    ident=spec.get("artifact_id",spec.get("id"))
    metadata=api("actions/artifacts/"+str(ident),262144)
    need(metadata["id"]==ident and metadata["size_in_bytes"]==spec["bytes"] and
         metadata["digest"]=="sha256:"+spec["sha256"] and metadata["expired"] is False and
         metadata["workflow_run"]["id"]==spec["run_id"] and
         metadata["workflow_run"]["head_sha"]==spec["head"],"Original artifact metadata differs")
    if spec.get("name") is not None:need(metadata["name"]==spec["name"],"Original artifact name differs")
    saved(OUT/(label+"_ARTIFACT_METADATA.json"),metadata)
    return download_exact("https://api.github.com/repos/"+REPOSITORY+"/actions/artifacts/"+str(ident)+"/zip",
                          folder/(label+".zip"),spec,auth=True,label=label)

def stream_zip_member(archive,name,destination,pin,mode):
    need(not name.startswith("/") and "\\" not in name and
         all(x not in ("",".","..") for x in name.split("/")),"Unsafe selected ZIP path")
    destination=restore_destination(destination);need(not destination.exists(),"Selected restored member exists")
    with zipfile.ZipFile(archive) as z:
        entries=[x for x in z.infolist() if x.filename==name]
        need(len(entries)==1,"Missing or repeated exact original member")
        info=entries[0]
        need(not info.is_dir() and not info.flag_bits&1 and
             not stat.S_ISLNK(info.external_attr>>16) and info.file_size==pin["bytes"],
             "Unsafe or wrong-size selected original member")
        destination.parent.mkdir(parents=True,exist_ok=True)
        with z.open(info) as src,destination.open("xb") as dst:
            count=0
            while True:
                b=src.read(1048576)
                if not b:break
                count+=len(b);need(count<=pin["bytes"],"Oversize selected original member")
                dst.write(b)
            dst.flush();os.fsync(dst.fileno())
        need(count==pin["bytes"],"Truncated selected original member")
    destination.chmod(mode)
    return exact_path(destination,pin,mode)

def restore_copy125(plan):
    need(not FRESH_RESTORE.exists() and not CONSUMPTION.exists(),"Unexpected real cache or source consumption")
    FRESH_RESTORE.mkdir()
    archive_root=OUT.parent/("root972-copy125-archives-"+os.environ["GITHUB_RUN_ID"])
    archive_root.mkdir(exist_ok=False)
    raw=blob(plan["transport"]);closure=json.loads(raw)
    need(closure["provider_count"]==len(closure["rows"])==124 and
         closure["raw_totals"]["provider_sources"]==1481532 and
         closure["raw_totals"]["provider_objects"]==97609120,"Wrong exact original124 transport")
    donor=BASE/"local_firstentry_646137_v2/original/a0/HOSTED_RUNNER.py"
    checked(donor.read_bytes(),plan["donor_restorer"])
    sys.dont_write_bytecode=True
    ds=importlib.util.spec_from_file_location("original124_copy_code",donor)
    O=importlib.util.module_from_spec(ds);ds.loader.exec_module(O)
    oldplan=json.loads((donor.parent/"SELECTED124_DEPENDENCY_PLAN.json").read_bytes())
    providers=O.validate_closed_manifest(closure,oldplan)
    need(len(providers)==124,"Original closed-provider validator changed")
    class CarrierAdapter:
        def __init__(self):
            self.closure=closure;self.carrier_cache={};self.archive_path=None
            self.decode_historical=types.MethodType(O.Run.decode_historical,self)
            self.zip_member=types.MethodType(O.Run.zip_member,self)
            self.accepted_zip=types.MethodType(O.Run.accepted_zip,self)
            self.restore_one=types.MethodType(O.Run.restore_one,self)
        def physical_carrier(self,pin):
            exact={p["pin"]["git_blob"]:p["pin"] for p in closure["physical_git_inputs"]}
            need(pin["git_blob"] in exact and core_pin(exact[pin["git_blob"]])==core_pin(pin),
                 "Unselected physical original carrier")
            if pin["git_blob"] not in self.carrier_cache:self.carrier_cache[pin["git_blob"]]=blob(core_pin(pin))
            return checked(self.carrier_cache[pin["git_blob"]],core_pin(pin))
        def original_actions_archive(self):
            if self.archive_path is None:
                self.archive_path=original_artifact(plan["original334_archive"],archive_root,"ORIGINAL334")
            return self.archive_path
        def fetch_source(self,*args):
            raise RuntimeError("No ordinary-file route is selected in the exact original124 plan")
    adapter=CarrierAdapter();files=[];provider_rows=[]
    need(set(closure["topological_order"])==set(providers) and
         len(closure["topological_order"])==124,"Exact original124 dependency order")
    for module in closure["topological_order"]:
        row=providers[module]
        restored={}
        for kind,folder,suffix in (("source","sources",".lean"),("object","lib",".olean")):
            payload=adapter.restore_one(row,kind)
            destination=Path(plan["roots"]["providers"])/folder/(module.replace(".","/")+suffix)
            got=copy_raw(destination,payload,row["raw_"+kind],0o444);files.append(got);restored[kind]=got
        provider_rows.append({"module":module,"files":restored,
            "original_authority":row["original_authority"],"native_actions":0,"provider_builds":0,"provider_replays":0})
    need(sum(r["files"]["source"]["pin"]["bytes"] for r in provider_rows)==1481532 and
         sum(r["files"]["object"]["pin"]["bytes"] for r in provider_rows)==97609120,"Exact original124 copied totals")
    carrier_raw=blob(plan["local_f894_carrier"]);carrier=json.loads(carrier_raw)
    need(carrier["schema"]=="p196.lossless-original-olean-carrier.v1" and carrier["codec"]=="zlib-base64" and
         carrier["source"]=="f894740007f227d4f45507d8b9ca9620a8dc8d90" and
         carrier["raw"]==plan["local_f894_object"],"Wrong original F894 carrier")
    compressed=base64.b64decode(carrier["data"],validate=True)
    need(len(compressed)==carrier["compressed"]["bytes"] and hashlib.sha256(compressed).hexdigest()==carrier["compressed"]["sha256"],
         "Original F894 compressed identity differs")
    decoder=zlib.decompressobj();payload=decoder.decompress(compressed,carrier["raw"]["bytes"]+1)
    need(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,"Incomplete F894 compressed stream")
    checked(payload,carrier["raw"])
    module=carrier["module"];localroot=Path(plan["roots"]["local_provider"])
    source=BASE/"f894_consumers_intake/input/f894_original/source/P196/Direct196Overflow/BFiveNineTenFifteenFourSixth.lean.txt"
    source_raw=source.read_bytes();need(identity(source_raw)["git_blob"]==carrier["source"],"Original F894 source identity")
    localfiles={}
    for kind,folder,suffix,data,pin in (("source","sources",".lean",source_raw,identity(source_raw)),
                                       ("object","lib",".olean",payload,carrier["raw"])):
        got=copy_raw(localroot/folder/(module.replace(".","/")+suffix),data,pin,0o444)
        files.append(got);localfiles[kind]=got
    provider_rows.append({"module":module,"files":localfiles,"original_carrier":plan["local_f894_carrier"],
                         "native_actions":0,"provider_builds":0,"provider_replays":0})
    saved(OUT/"ACTUAL_PROVIDER_COPY125.json",{"schema":"P196_ROOT972_COPY_ONLY125_ACTUAL_RESTORATION_V1",
        "status":"EXACT_SOURCE_OBJECT_BYTES_COPIED","rows":provider_rows,"provider_count":125,
        "original124_transport":plan["transport"],"source_compiler_calls":0,"provider_compiler_calls":0,
        "checker_calls":0,"canonical_pool_admission":False})
    runtime_raw=blob(plan["runtime_readiness"]);R=json.loads(runtime_raw)
    need(R["status"]=="PASS_EXACT_RUNTIME_CUSTODY_NO_NATIVE" and not R["failures"] and
         R["toolchain"]==plan["roots"]["toolchain"] and R["checker_root"]==plan["roots"]["checker"] and
         len(R["records"])==1476 and len(R["official_checker_source_records"])==21,
         "Exact inherited runtime input manifest differs")
    toolchain=Path(plan["roots"]["toolchain"]);checkerroot=Path(plan["roots"]["checker"])
    selected={}
    checker_row=None
    for row in R["records"]:
        need(row["pass"] is True,"Prior runtime record was not qualified")
        p=Path(row["actual"]["path"])
        if toolchain in p.parents:
            relative=str(p.relative_to(toolchain));need(relative not in selected,"Duplicate selected SDK path")
            selected[relative]=row["actual"]
        else:
            need(p==checkerroot/".lake/build/bin/lean4checker" and checker_row is None,
                 "Unexpected runtime path")
            checker_row=row["actual"]
    need(len(selected)==1475 and checker_row is not None and core_pin(checker_row)==plan["checker_archive"]["object"],
         "Exact standard/runtime/checker partition")
    sdk=plan["official_sdk"];sdk_path=archive_root/"lean-4.19.0-linux.tar.zst"
    download_exact(sdk["url"],sdk_path,sdk,label="OFFICIAL_LEAN419_DATA")
    need(shutil.which("zstd") and sys.version_info>=(3,12),"Exact SDK data decompressor unavailable")
    utility_env={k:v for k,v in os.environ.items() if not any(x in k.upper() for x in ("TOKEN","SECRET","PASSWORD","CREDENTIAL"))}
    process=subprocess.Popen(["zstd","-d","-q","-c",str(sdk_path)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                             env=utility_env,start_new_session=True)
    copied=set()
    try:
        with tarfile.open(fileobj=process.stdout,mode="r|") as tf:
            for item in tf:
                parts=PurePosixPath(item.name).parts
                need(parts and parts[0]=="lean-4.19.0-linux" and ".." not in parts and not item.name.startswith("/"),
                     "SDK archive root differs")
                relative="/".join(parts[1:])
                if relative not in selected:continue
                expected=selected[relative]
                need(relative not in copied and item.isfile() and item.size==expected["bytes"],
                     "Wrong or repeated selected SDK member")
                src=tf.extractfile(item);need(src is not None,"Selected SDK member is unreadable")
                data=src.read(expected["bytes"]+1)
                got=copy_raw(expected["path"],data,expected,expected["permissions"])
                files.append(got);copied.add(relative)
        process.stdout.close()
        utility_error=process.stderr.read(65537)
        need(len(utility_error)<=65536 and process.wait(timeout=60)==0,"SDK data decompression failed")
    except BaseException:
        if process.poll() is None:os.killpg(process.pid,signal.SIGKILL);process.wait()
        raise
    finally:
        if process.stdout is not None:process.stdout.close()
        if process.stderr is not None:process.stderr.close()
    need(copied==set(selected),"Incomplete exact SDK selection")
    saved(OUT/"SDK_DECOMPRESSION_PROCESS.json",{"utility":"zstd","utility_processes":1,"source_compiler_calls":0,
        "checker_calls":0,"selected_files":len(copied),"exact_archive":sdk,"stderr":identity(utility_error)})
    checker_archive=original_artifact(plan["checker_archive"],archive_root,"ORIGINAL_CHECKER")
    source_index=json.loads(blob(plan["checker_source_index"]))
    runtime_record=json.loads(blob(plan["checker_runtime_record"]))
    member=next((x for x in source_index["members"] if x["path"]==plan["checker_archive"]["member"]),None)
    need(member is not None and member["identity"]==plan["checker_archive"]["object"] and
         member["archive_locator"]["artifact_id"]==plan["checker_archive"]["id"] and
         runtime_record["checker_output"]["identity"]==plan["checker_archive"]["object"],
         "Original checker member provenance differs")
    files.append(stream_zip_member(checker_archive,plan["checker_archive"]["member"],checker_row["path"],
                                   checker_row,checker_row["permissions"]))
    archive_member=next((x for x in source_index["members"] if x["path"]=="official-checker.tar.gz"),None)
    need(archive_member is not None and archive_member["identity"]==runtime_record["checker_source_archive"]["identity"],
         "Original official checker source archive differs")
    with zipfile.ZipFile(checker_archive) as z:
        info=z.getinfo("official-checker.tar.gz")
        need(info.file_size==archive_member["identity"]["bytes"],"Checker source archive size differs")
        checker_sources=checked(z.read(info),archive_member["identity"])
    expected_sources={x["path"]:x["actual"] for x in R["official_checker_source_records"]}
    found=set()
    prefix="lean4checker-e11f65c651edd58d68ba260015d2bfde5102cd7f/"
    with tarfile.open(fileobj=io.BytesIO(checker_sources),mode="r:gz") as tf:
        for item in tf:
            if not item.name.startswith(prefix):continue
            relative=item.name[len(prefix):]
            if relative not in expected_sources:continue
            expected=expected_sources[relative]
            need(relative not in found and item.isfile() and item.size==expected["bytes"],
                 "Wrong official checker source member")
            src=tf.extractfile(item);need(src is not None,"Unreadable checker source member")
            data=src.read(expected["bytes"]+1)
            files.append(copy_raw(expected["path"],data,expected,expected["permissions"]));found.add(relative)
    need(found==set(expected_sources),"Incomplete original checker source custody")
    need(len(files)==250+1476+21 and len({x["path"] for x in files})==len(files),
         "Wrong complete copied-file scope")
    actual={"schema":"P196_ROOT972_COPY125_AND_RUNTIME_ACTUAL_V1","status":"EXACT_COPY125_AND_RUNTIME_RESTORED",
        "provider_modules":[x["module"] for x in provider_rows],"provider_rows":provider_rows,"files":files,
        "historical_runtime_readiness":plan["runtime_readiness"],"new_actual_copy_readback":True,
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"lean_version_probes":0,
        "target_entries":[],"utility_decompression_processes":1,"canonical_pool_admission":False}
    saved(OUT/"ACTUAL_RESTORATION.json",actual)
    return actual
