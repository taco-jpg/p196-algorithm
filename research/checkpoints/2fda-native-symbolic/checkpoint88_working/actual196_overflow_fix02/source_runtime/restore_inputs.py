#!/usr/bin/env python3
"""Restore two accepted dependencies with bounded classified HTTP retries."""
from pathlib import Path, PurePosixPath
import base64, email.utils, hashlib, json, os, re, stat, sys, time, urllib.error, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
MANIFEST_SHA="1adcb15efc168e328ec2143b8c283711572e6294d1b85f308b78163ad6fa1dd1"
REGISTRY_SHA="fa110d6020858bd627e74d6a004e3e42bbc0d4cf0559aff6e491a2cd9a43ce56"
MANIFEST_BYTES=26758
REGISTRY_BYTES=1719
RAW_MEMBER_BYTES=14141783
OBJECT_TRACE_BYTES=32673714
ORIGINAL_PACKET_BYTES=14777717
PACKET_BYTES=6208734
SELECTED_RAW_BYTES=14024496
FOUNDATION_OBJECT_TRACE_BYTES=13947182
MAX_FETCH_BYTES=2*1024**2
MAX_TOTAL_FETCH_BYTES=32*1024**2
MAX_RECORD_BYTES=64*1024**2
MAX_DECODED_BYTES=128*1024**2
TOOLCHAIN="leanprover/lean4:v4.19.0"
FOUNDATION="P196.Foundations.LychrelDigitSums"
IMAGE="P196.Actual196OverflowImage"
TOTAL_RAW_MEMBER_BYTES=15291919

def digest(body):
    return hashlib.sha256(body).hexdigest()

def git_blob(body):
    return hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()

def safe(name):
    p=PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts and "\\" not in name
    assert p.as_posix()==name
    return p

def identity(st):
    return (st.st_dev,st.st_ino,st.st_size,stat.S_IMODE(st.st_mode),
            st.st_nlink,st.st_mtime_ns,st.st_ctime_ns)

def git_identity(pin):
    values=[pin[k] for k in ("blob","git_blob_sha1_computed","computed_git_blob") if k in pin]
    assert values and len(set(values))==1
    assert re.fullmatch(r"[0-9a-f]{40}",values[0])
    return values[0]

def check_pin(body,pin):
    assert type(pin["bytes"]) is int and pin["bytes"]>=0
    assert re.fullmatch(r"[0-9a-f]{64}",pin["sha256"])
    assert len(body)==pin["bytes"] and digest(body)==pin["sha256"]
    assert git_blob(body)==git_identity(pin)
    return body

def read_regular(path,maximum):
    path=Path(path).absolute()
    assert path==path.resolve(strict=True) and not path.is_symlink()
    initial=path.lstat()
    assert stat.S_ISREG(initial.st_mode) and initial.st_size<=maximum
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW)
    with os.fdopen(fd,"rb") as stream:
        before=os.fstat(stream.fileno())
        assert identity(before)==identity(initial)
        body=stream.read(maximum+1)
        after=os.fstat(stream.fileno())
    assert len(body)==initial.st_size and len(body)<=maximum
    assert identity(after)==identity(initial)==identity(path.lstat())
    return body,identity(initial)

def read_control(path,wanted,maximum):
    body,stamp=read_regular(path,maximum)
    assert digest(body)==wanted
    return body,stamp

class SameEndpointOnly(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def diagnostic_text(value, token, limit):
    text=str(value)
    if token:
        text=text.replace(token,"[redacted]")
    text=re.sub(r"(?i)\bauthorization\b[^\r\n]*","[redacted]",text)
    text=re.sub(r"(?i)\bbearer\s+\S+","[redacted]",text)
    text=re.sub(r"\b(?:gh[pousr]_[A-Za-z0-9_]+|github_pat_[A-Za-z0-9_]+)\b","[redacted]",text)
    text="".join(c if c.isprintable() else " " for c in text)
    return text[:limit]

def retry_after_seconds(value, wall_now):
    if value is None:
        return None
    value=value.strip()
    if not value or len(value)>128:
        raise ValueError("invalid Retry-After")
    if re.fullmatch(r"[0-9]{1,12}",value):
        return float(value)
    parsed=email.utils.parsedate_to_datetime(value)
    if parsed is None or parsed.tzinfo is None:
        raise ValueError("invalid Retry-After date")
    return max(0.0,parsed.timestamp()-wall_now)

def rate_limit_policy(status, headers, message, retries, wall_now):
    lower=message.lower()
    denial=("resource not accessible","bad credentials","requires authentication",
            "must authenticate","not authorized","not permitted","permission",
            "access denied","access blocked","forbidden","saml","ip allow list")
    if any(marker in lower for marker in denial):
        return {"retry":False,"classification":"authorization_or_permission_denial"}
    if status not in (403,429):
        return {"retry":False,"classification":"non_rate_limit_http_status"}
    primary=(headers.get("X-RateLimit-Remaining","").strip()=="0")
    secondary=("secondary rate limit" in lower)
    if not (primary or secondary or status==429):
        return {"retry":False,"classification":"unidentified_403_no_retry"}
    try:
        after=retry_after_seconds(headers.get("Retry-After"),wall_now)
        reset=None
        if primary:
            raw_reset=headers.get("X-RateLimit-Reset","").strip()
            if not re.fullmatch(r"[0-9]{1,15}",raw_reset):
                raise ValueError("missing or invalid reset")
            reset=max(0.0,float(raw_reset)-wall_now)+1.0
    except (ValueError,TypeError,OverflowError):
        return {"retry":False,"classification":"identified_rate_limit_invalid_server_delay"}
    kind="primary_rate_limit" if primary else "secondary_rate_limit" if secondary else "http429_rate_limit"
    delay=max(1.0,after if after is not None else 0.0,reset if reset is not None else 0.0)
    if not primary:
        delay=max(delay,60.0*(2**retries))
    return {"retry":True,"classification":kind,"delay_seconds":delay}

def transport_failure(transport, reason):
    data={"reason":reason,"retry_count":transport["retry_count"],
          "diagnostics":transport["diagnostics"]}
    raise RuntimeError("actual196 foundation transport stopped: "+json.dumps(data,sort_keys=True)) from None

def fetch_blob(pin, transport):
    blob=git_identity(pin)
    assert type(pin["bytes"]) is int and 0<pin["bytes"]<=MAX_FETCH_BYTES
    url="https://api.github.com/repos/"+REPOSITORY+"/git/blobs/"+blob
    headers={"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
             "User-Agent":"p196-actual196-foundation1-data-hydration"}
    token=os.environ.get("GH_TOKEN")
    if token:
        headers["Authorization"]="Bearer "+token
    request=urllib.request.Request(url,headers=headers)
    limit=2*pin["bytes"]+65536
    opener=urllib.request.build_opener(SameEndpointOnly())
    retrying=False
    while True:
        timeout=60.0
        if retrying:
            remaining=transport["retry_deadline"]-time.monotonic()
            if remaining<=0:
                transport_failure(transport,"rate_limit_elapsed_budget_exhausted")
            timeout=min(timeout,remaining)
        if (request.full_url!=url or request.get_method()!="GET" or
                request.get_header("Authorization")!=("Bearer "+token if token else None)):
            transport_failure(transport,"request_identity_changed")
        try:
            with opener.open(request,timeout=timeout) as response:
                if response.geturl()!=url:
                    transport_failure(transport,"endpoint_identity_changed")
                assert response.status==200
                wire=response.read(limit+1)
            if retrying and time.monotonic()>transport["retry_deadline"]:
                transport_failure(transport,"rate_limit_elapsed_budget_exhausted_after_response")
            break
        except urllib.error.HTTPError as error:
            observed=time.monotonic()
            raw_headers=error.headers
            message=""
            body_read_failed=False
            try:
                error_body=error.read(4096)
                parsed=json.loads(error_body)
                if isinstance(parsed,dict) and isinstance(parsed.get("message"),str):
                    message=parsed["message"]
            except Exception:
                body_read_failed=True
            finally:
                error.close()
            selected={name:raw_headers.get(name) for name in (
                "Retry-After","X-RateLimit-Remaining","X-RateLimit-Reset",
                "X-RateLimit-Resource","X-GitHub-Request-Id","X-Request-Id")
                if raw_headers is not None and raw_headers.get(name) is not None}
            ambiguous=any(len(raw_headers.get_all(name,[]))>1 for name in (
                "Retry-After","X-RateLimit-Remaining","X-RateLimit-Reset")) if raw_headers is not None else False
            policy=({"retry":False,"classification":"ambiguous_rate_limit_headers"} if ambiguous else
                    rate_limit_policy(error.code,selected,message,transport["retry_count"],time.time()))
            diagnostic={"blob":blob,"part_index":pin.get("index"),"http_status":error.code,
                "ambiguous_rate_limit_headers":ambiguous,
                "headers":{k:diagnostic_text(v,token,160) for k,v in selected.items()},
                "message":diagnostic_text(message,token,384) if message else "[message unavailable]",
                "error_body_read_or_parse_failed":body_read_failed,
                "classification":policy["classification"],"retry_eligible":policy["retry"],
                "retries_already_started":transport["retry_count"]}
            transport["diagnostics"].append(diagnostic)
            if not policy["retry"]:
                diagnostic["decision"]="stop_nonretryable"
                transport_failure(transport,"response_not_an_identified_retryable_rate_limit")
            if transport["retry_deadline"] is None:
                transport["retry_deadline"]=observed+300.0
            delay=policy["delay_seconds"]
            diagnostic["required_delay_seconds"]=delay
            if transport["retry_count"]>=3:
                diagnostic["decision"]="stop_retry_count_budget"
                transport_failure(transport,"rate_limit_retry_count_exhausted")
            remaining=transport["retry_deadline"]-time.monotonic()
            if delay>=remaining:
                diagnostic["decision"]="stop_server_delay_exceeds_elapsed_budget"
                transport_failure(transport,"server_delay_exceeds_rate_limit_elapsed_budget")
            diagnostic["decision"]="wait_then_same_request"
            print("ACTUAL196_FOUNDATION_HTTP_DIAGNOSTIC "+json.dumps(diagnostic,sort_keys=True),
                  file=sys.stderr,flush=True)
            wake=time.monotonic()+delay
            while True:
                remaining_delay=wake-time.monotonic()
                if remaining_delay<=0:
                    break
                time.sleep(min(remaining_delay,1.0))
            if time.monotonic()>=transport["retry_deadline"]:
                transport_failure(transport,"rate_limit_elapsed_budget_exhausted_before_retry")
            transport["retry_count"]+=1
            retrying=True
    assert len(wire)<=limit
    value=json.loads(wire)
    assert value["sha"]==blob and value["size"]==pin["bytes"]
    assert value["encoding"]=="base64"
    body=base64.b64decode("".join(value["content"].split()),validate=True)
    return check_pin(body,pin)

def bounded_decode(record,encoding):
    assert record["encoding"]==encoding
    assert type(record["bytes"]) is int and 0<=record["bytes"]<=MAX_RECORD_BYTES
    assert len(record["data"])<=2*PACKET_BYTES
    encoded=base64.b64decode(record["data"],validate=True)
    stream=zlib.decompressobj()
    body=stream.decompress(encoded,record["bytes"]+1)
    assert stream.eof and not stream.unconsumed_tail and not stream.unused_data
    assert len(body)==record["bytes"] and digest(body)==record["sha256"]
    if any(k in record for k in ("blob","git_blob_sha1_computed","computed_git_blob")):
        check_pin(body,record)
    return body

def registry_members(registry,count):
    assert registry["count"]==len(registry["pairs"])==count
    modules={};expected={}
    for binding in registry["pairs"]:
        name=binding["module"]
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name) and name not in modules
        modules[name]=binding
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+extension
            wanted=binding[kind+"_sha256"]
            assert re.fullmatch(r"[0-9a-f]{64}",wanted) and rel not in expected
            safe(rel)
            expected[rel]=(name,kind,wanted)
    return modules,expected

def fresh_path(path):
    path=Path(path).absolute()
    assert path.parent.is_dir() and path.parent==path.parent.resolve(strict=True)
    assert not path.exists() and not path.is_symlink()
    return path

def exclusive_write(path,body):
    assert not path.exists() and not path.is_symlink()
    assert path.parent==path.parent.resolve(strict=True)
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as stream:
        first=os.fstat(stream.fileno())
        assert stat.S_ISREG(first.st_mode) and first.st_nlink==1
        assert stream.write(body)==len(body)
        stream.flush()
        os.fsync(stream.fileno())
        os.fchmod(stream.fileno(),0o444)
    readback,stamp=read_regular(path,len(body))
    assert readback==body and stamp[3]==0o444 and stamp[4]==1
    return stamp

def input_inventory(root,expected,pins):
    assert root.is_dir() and root==root.resolve(strict=True) and not root.is_symlink()
    observed=set()
    for path in root.rglob("*"):
        st=path.lstat()
        assert not stat.S_ISLNK(st.st_mode)
        if stat.S_ISDIR(st.st_mode):
            continue
        assert stat.S_ISREG(st.st_mode)
        observed.add(path.relative_to(root).as_posix())
    assert observed==set(expected)==set(pins)
    bindings=[];identities={};inode_keys=set();total=0
    for rel,(module,kind,wanted) in sorted(expected.items()):
        body,stamp=read_regular(root/safe(rel),pins[rel]["bytes"])
        check_pin(body,pins[rel])
        assert digest(body)==wanted and stamp[3]==0o444 and stamp[4]==1
        assert stamp[:2] not in inode_keys
        inode_keys.add(stamp[:2]);identities[rel]=stamp;total+=len(body)
        bindings.append({"path":rel,"module":module,"kind":kind,"sha256":wanted,
                         "bytes":len(body),"mode":0o444,"computed_git_blob":git_blob(body)})
    assert len(bindings)==4 and total==TOTAL_RAW_MEMBER_BYTES
    return bindings,identities,total

def json_bytes(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode("utf-8")

def collect_original_foundation(manifest,get):
    authority=manifest["original39"]
    original_map=json.loads(get(authority["restoration_map"]))
    root=json.loads(get(authority["root_terminal_binding"]))
    inventory_raw=get(authority["export_inventory"])
    inventory=json.loads(inventory_raw)
    assert original_map["schema"]=="p196.causal-residual39.original-verified-restoration.v1"
    assert original_map["status"]=="RAW_ORIGINAL_FINGERPRINTS_VALIDATED_REUSABLE_DEPENDENCIES_NO_NEW_ENDPOINT_ADMISSION"
    assert original_map["accepted_registry_count_unchanged"]==322
    assert original_map["automatic_admission"] is False
    assert original_map["raw_standalone_git_objects_claimed"] is False
    assert original_map["module_count"]==len(original_map["modules"])==39
    assert original_map["object_trace_bytes"]==OBJECT_TRACE_BYTES
    assert original_map["packet"]==authority["packet"]
    assert original_map["parts"]==authority["parts"]
    assert root["status"]=="PASS_ORIGINAL_DATA_RESTORATION_NOT_NEW_MATHEMATICAL_ADMISSION"
    assert root["run_and_job_conclusions"]=="success"
    assert root["raw_dependency_restoration_count"]==39 and root["acceptance_delta"]==0
    assert root["accepted_registry_unchanged"]["pairs"]==322
    assert root["new_mathematical_conclusions"]==0
    assert root["restart_permitted"] is False
    assert root["result"]==original_map["result"] and root["transport"]==original_map["transport"]
    for key in ("source_commit","run_id","job_id","report_commit"):
        assert root[key]==authority[key]
    assert root["attempt"]==authority["run_attempt"]==1
    assert original_map["transport_source_commit"]==authority["source_commit"]
    assert original_map["transport_run"]==authority["run_id"]
    assert original_map["transport_job"]==authority["job_id"]
    assert original_map["report_commit"]==authority["report_commit"]
    assert original_map["original_full92_run"]==51571338698
    assert original_map["original_full92_job"]==159390537147
    assert original_map["original_authority"]["sha256"]=="8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
    assert authority["module_count"]==39 and authority["packet_record_count"]==101
    assert authority["raw_object_and_trace_record_count"]==78
    assert authority["object_trace_raw_bytes"]==OBJECT_TRACE_BYTES

    result=json.loads(get(original_map["result"]))
    transport=json.loads(get(original_map["transport"]))
    assert result["schema"]=="p196.causal-residual39.exact-cache.observation.v1"
    assert result["status"]=="EXACT39_DEPENDENCY_DATA_EXPORTED_NOT_ADMITTED"
    assert result["errors"]==[] and result["acceptance_delta"]==0
    for key in ("proof_tools_invoked","project_code_imported",
                "new_mathematical_verification","existing_cache_files_modified",
                "standalone_object_git_publication_claimed"):
        assert result[key] is False
    assert result["run"]["source_commit"]==authority["source_commit"]
    assert result["run"]["run_id"]==str(authority["run_id"])
    assert result["run"]["run_attempt"]==1 and result["run"]["repository"]==REPOSITORY
    assert result["original_verification"]["report"]==dict(
        original_map["original_authority"],path="docs/audit/active_full_92af_verification.json")
    assert result["original_verification"]["run_id"]==51571338698
    assert result["original_verification"]["job_id"]==159390537147
    assert result["original_verification"]["verify_job_conclusion"]=="success"
    assert result["raw_object_trace_bytes"]==OBJECT_TRACE_BYTES
    for key in ("input_recheck","post_export_input_recheck"):
        assert result[key]["all_hashes_identities_modes_unchanged"] is True
        assert result[key]["file_count"]==157
    assert transport["schema"]=="p196.lossless-utf8-json-parts.v1"
    assert transport["acceptance_delta"]==0 and transport["encoding"]=="concatenated-utf8-json"
    assert transport["standalone_object_git_publication_claimed"] is False
    assert transport["packet"]==authority["packet"] and transport["parts"]==authority["parts"]
    assert len(authority["parts"])==10
    assert [x["path"] for x in authority["parts"]]==[
        "packet.part-"+str(i).zfill(4)+".jsonpart" for i in range(10)]
    assert sum(x["bytes"] for x in authority["parts"])==ORIGINAL_PACKET_BYTES
    portable=manifest["portable_subset"]
    subset_transport=json.loads(get(portable["transport"]))
    assert subset_transport["schema"]=="p196.actual196-foundation1.exact-subset-transport.v1"
    assert subset_transport["status"]=="DATA_ONLY_EXACT_ORIGINAL_COMPRESSED_RECORD_STREAMS"
    assert subset_transport["encoding"]=="concatenated-utf8-json"
    assert subset_transport["standalone_packet_git_publication_claimed"] is False
    assert subset_transport["packet"]==portable["packet"]
    assert subset_transport["parts"]==portable["parts"]
    assert subset_transport["original_full_packet"]==authority["packet"]
    assert dict(subset_transport["original_full_raw_validation_authority"],mode=0o444)==authority["root_terminal_binding"]
    assert subset_transport["record_count"]==portable["record_count"]==6
    assert subset_transport["selected_raw_bytes"]==portable["selected_raw_bytes"]==SELECTED_RAW_BYTES
    assert subset_transport["materialized_member_count"]==2
    assert subset_transport["materialized_member_bytes"]==RAW_MEMBER_BYTES
    assert subset_transport["object_or_trace_decoded_during_preparation"] is False
    assert subset_transport["proof_invocations"]==subset_transport["accepted_proof_rebuilds"]==0
    assert subset_transport["acceptance_delta"]==0
    assert portable["context_record_count"]==4 and portable["object_trace_record_count"]==2
    assert portable["object_trace_raw_bytes"]==FOUNDATION_OBJECT_TRACE_BYTES
    assert len(portable["parts"])==4
    assert [p["index"] for p in portable["parts"]]==list(range(4))
    assert [p["path"] for p in portable["parts"]]==[
        "actual196-foundation1.part-"+str(i).zfill(4)+".jsonpart" for i in range(4)]
    offset=0
    for part in portable["parts"]:
        assert part["offset"]==offset and part["mode"]==0o444
        offset+=part["bytes"]
    assert offset==PACKET_BYTES
    raw=b"".join(get(part) for part in portable["parts"])
    check_pin(raw,portable["packet"])
    packet=json.loads(raw)
    assert packet["schema"]=="p196.actual196-foundation1.original-compressed-subset.v1"
    assert packet["status"]=="DATA_ONLY_EXACT_ORIGINAL_COMPRESSED_RECORDS_NO_NEW_VERIFICATION"
    assert packet["repository"]==REPOSITORY and packet["module"]==FOUNDATION
    assert packet["source"]==manifest["modules"][0]["source"]
    assert packet["original_packet"]==authority["packet"]
    assert packet["original_transport"]==original_map["transport"]
    assert dict(packet["original_restoration_map"],mode=0o444)==authority["restoration_map"]
    assert dict(packet["original_root_terminal_binding"],mode=0o444)==authority["root_terminal_binding"]
    assert packet["original_result"]==original_map["result"]
    assert packet["original_full92"]==original_map["original_authority"]
    assert packet["selected_record_count"]==6
    assert packet["selected_raw_bytes"]==SELECTED_RAW_BYTES
    assert packet["source_object_member_bytes"]==RAW_MEMBER_BYTES
    assert packet["selected_records"]==manifest["selected_records"]
    preparation=packet["preparation_scope"]
    assert preparation["original_compressed_record_streams_unchanged"] is True
    assert preparation["source_body_fresh_hash_bound"] is True
    assert preparation["context_text_records_decoded"]==4
    for key in ("object_or_trace_decoded_during_preparation",
                "original_full_packet_reassembled_during_preparation",
                "raw_standalone_object_git_publication_claimed"):
        assert preparation[key] is False
    assert dict(preparation["original_full_raw_validation_reused"],mode=0o444)==authority["root_terminal_binding"]
    assert preparation["proof_invocations"]==preparation["accepted_proof_rebuilds"]==0
    assert preparation["admission_delta"]==0
    names={
        "context/lean-toolchain","context/restored-kernel-replay-ok.json",
        "context/pins.json","context/preflight.json",
        "objects/P196/Foundations/LychrelDigitSums.olean",
        "objects/P196/Foundations/LychrelDigitSums.trace"}
    files=packet["files"]
    assert len(files)==6 and set(files)==names
    selected={row["path"]:row for row in manifest["selected_records"]}
    assert len(selected)==len(manifest["selected_records"])==6 and set(selected)==names
    decoded={};total=0
    for name,record in files.items():
        safe(name)
        assert name.startswith("context/") or name.startswith("objects/")
        for key in ("bytes","sha256","git_blob_sha1_computed","encoding"):
            assert record[key]==selected[name][key]
        assert len(record["data"])==selected[name]["compressed_base64_characters"]
        body=bounded_decode(record,"zlib+base64")
        total+=len(body)
        assert total<=MAX_DECODED_BYTES
        decoded[name]=body
    assert total==SELECTED_RAW_BYTES
    assert sum(name.startswith("context/") for name in decoded)==4
    assert sum(name.startswith("objects/") for name in decoded)==2
    assert decoded["context/lean-toolchain"].decode("utf-8").strip()==TOOLCHAIN
    check_pin(decoded["context/pins.json"],result["pins"])
    preflight=json.loads(decoded["context/preflight.json"])
    assert preflight["status"]=="PREFLIGHT_PASSED_DATA_ONLY" and preflight["run"]==result["run"]
    assert preflight["pins"]==result["pins"]
    ledger=json.loads(decoded["context/restored-kernel-replay-ok.json"])
    assert isinstance(ledger,dict)
    modules=original_map["modules"]
    order=[row["module"] for row in modules]
    assert len(set(order))==39 and inventory["topological_order"]==order
    assert [row["module"] for row in inventory["modules"]]==order
    assert result["exported_modules"]==order
    assert [row["module"] for row in result["module_observations"]]==order
    exports={row["path"]:row for row in result["exports"]}
    assert len(exports)==len(result["exports"])==78
    object_names={name for name in decoded if name.startswith("objects/")}
    assert object_names<=set(exports)
    for name in object_names:
        pin=exports[name]
        assert pin["mode"]==0o444
        check_pin(decoded[name],pin)
    assert sum(len(decoded[name]) for name in object_names)==FOUNDATION_OBJECT_TRACE_BYTES
    return original_map,inventory,result,decoded,ledger

def collect_foundation_members(manifest,registry,get):
    original_map,inventory,result,decoded,ledger=collect_original_foundation(manifest,get)
    module_bindings,expected=registry_members(registry,1)
    rows=manifest["modules"]
    assert len(rows)==1 and [row["module"] for row in rows]==[FOUNDATION]==list(module_bindings)
    by_name={row["module"]:row for row in rows}
    assert len(by_name)==1 and set(by_name)==set(module_bindings)
    original={row["module"]:row for row in original_map["modules"]}
    inv={row["module"]:row for row in inventory["modules"]}
    observations={row["module"]:row for row in result["module_observations"]}
    assert FOUNDATION in original and FOUNDATION in inv and FOUNDATION in observations
    assert inventory["schema"]=="p196.causal-residual39.dependency-inventory.v1"
    assert inventory["additional_module_count"]==39
    assert inventory["original_full92"]==original_map["original_authority"]
    prior=json.loads(get(manifest["prior_causal_registry"]))
    assert prior["schema"]=="p196.causal-leaves03.verified-input-registry.v1"
    assert prior["count"]==len(prior["pairs"])==44
    assert [p for p in prior["pairs"] if p["module"]==FOUNDATION]==registry["pairs"]
    assert registry["prior_causal_registry"]==manifest["prior_causal_registry"]
    assert registry["original_verification"]==original_map["original_authority"]
    assert dict(registry["original_restoration_map"],mode=0o444)==manifest["original39"]["restoration_map"]
    assert registry["standard_external_import"]=="Std" and registry["accepted_proof_rebuilds"]==0
    bodies={};pins={};fingerprints=[]
    def retain(row,kind,body,pin):
        rel=row[kind+"_destination"]
        suffix=".lean" if kind=="source" else ".olean"
        prefix="sources/" if kind=="source" else "lib/"
        assert rel==prefix+row["module"].replace(".","/")+suffix
        assert expected[rel]==(row["module"],kind,pin["sha256"])
        assert rel not in bodies and rel not in pins
        check_pin(body,pin)
        bodies[rel]=body;pins[rel]=pin
    for name in by_name:
        row=by_name[name];old=original[name];api=inv[name];observed=observations[name]
        for key in ("source","object","trace","imports"):
            assert row[key]==old[key]
        assert row["full92_replay_key"]==old["replay_key"]==api["replay_key"]
        assert row["authority"]=="ORIGINAL_VERIFIED_DEPENDENCY_RESTORATION_NOT_NEW_ENDPOINT_ADMISSION"
        assert row["source"]=={key:api[key] for key in ("blob","bytes","path","sha256")}
        assert row["imports"]==api["imports"]==["Std"]
        source=get(row["source"])
        actual_imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",source.decode("utf-8"),re.MULTILINE)
        assert actual_imports==row["imports"]
        assert all(dep=="Std" or dep in by_name for dep in actual_imports)
        obj_name="objects/"+name.replace(".","/")+".olean"
        trace_name="objects/"+name.replace(".","/")+".trace"
        obj=check_pin(decoded[obj_name],row["object"])
        assert row["trace"] is not None
        trace=check_pin(decoded[trace_name],row["trace"])
        replay=hashlib.sha256(TOOLCHAIN.encode("utf-8")+obj+trace).hexdigest()
        assert replay==row["full92_replay_key"]
        assert observed["module"]==name and observed["source_pin"]==row["source"]
        assert observed["status"]=="ORIGINAL_FINGERPRINT_VALIDATED_BYTES_EXPORTED_NOT_ADMITTED"
        assert observed["expected_replay_key"]==observed["observed_replay_key"]==replay
        assert observed["fingerprint_validated"] is True
        assert observed["observed_fingerprint_matches_original"] is True
        assert observed["fingerprint_authority"]=="ORIGINAL_SUCCESSFUL_FULL92_REPORT"
        assert observed["trace"]["present"] is True
        check_pin(obj,observed["object"]);check_pin(trace,observed["trace"])
        present=name in ledger
        assert observed["ledger_entry_present"] is present
        if present:
            assert ledger[name]==replay and observed["ledger_replay_key"]==replay
            assert observed["ledger_diagnostic"]=="PRESENT_MATCHING_ORIGINAL_KEY"
        else:
            assert observed["ledger_diagnostic"]=="ABSENT_WITH_EXACT_ORIGINAL_FINGERPRINT"
        retain(row,"source",source,row["source"])
        retain(row,"object",obj,row["object"])
        fingerprints.append({"module":name,"original_full92_replay_key":replay,
                             "observed_original_fingerprint_matches":True,
                             "trace_sha256":row["trace"]["sha256"],
                             "trace_bytes":len(trace),"source_sha256":row["source"]["sha256"],
                             "source_blob":row["source"]["blob"],"object_sha256":row["object"]["sha256"],
                             "cached_ledger_entry_present_in_original_export":present,
                             "new_replay_or_verification_invoked":False})
    assert len(fingerprints)==1
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==2
    assert sum(map(len,bodies.values()))==RAW_MEMBER_BYTES
    return bodies,pins,expected,fingerprints

def collect_members(manifest,registry,get):
    # The original foundation manifest, registry and complete collector stay
    # unchanged; the admitted Image pair has its own strict-proof authority.
    foundation_manifest=json.loads(get(manifest["foundation_manifest"]))
    foundation_registry=json.loads(get(manifest["foundation_registry"]))
    assert foundation_manifest["schema"]=="p196.actual196-foundation1.restoration-manifest.v1"
    assert foundation_registry["schema"]=="p196.actual196-foundation1.original-dependency-registry.v1"
    assert foundation_manifest["registry"]==manifest["foundation_registry"]
    assert foundation_manifest["input_pairs"]==1 and foundation_manifest["input_members"]==2
    assert foundation_manifest["input_raw_bytes"]==RAW_MEMBER_BYTES
    assert foundation_manifest["hydration_invoked"] is False
    assert all(value is True for value in foundation_manifest["requirements"].values())
    for key in ("original39","portable_subset","prior_causal_registry","selected_records"):
        assert manifest[key]==foundation_manifest[key]
    assert manifest["modules"][0]==foundation_manifest["modules"][0]
    assert registry["foundation_registry"]==manifest["foundation_registry"]
    assert registry["foundation_record_unchanged"] is True
    assert registry["pairs"][:1]==foundation_registry["pairs"]
    bodies,pins,foundation_expected,fingerprints=collect_foundation_members(
        foundation_manifest,foundation_registry,get)
    module_bindings,expected=registry_members(registry,2)
    assert list(module_bindings)==[FOUNDATION,IMAGE]
    assert len(bodies)==len(pins)==len(foundation_expected)==2
    assert sum(map(len,bodies.values()))==RAW_MEMBER_BYTES
    assert all(expected[name]==binding for name,binding in foundation_expected.items())

    metadata=json.loads(get(manifest["authoritative_module_metadata"]))
    assert metadata["schema"]=="p196.actual196-foundation-plus-image2.accepted-module-metadata.v1"
    assert metadata["status"]=="EXACT_ORIGINAL_VERIFIED_SOURCE_OBJECT_PAIRS"
    assert metadata["registry"]==manifest["registry"]
    assert metadata["count"]==2 and metadata["members"]==4
    assert metadata["raw_member_bytes"]==TOTAL_RAW_MEMBER_BYTES
    assert list(metadata["modules"])==[FOUNDATION,IMAGE]
    assert metadata["original_foundation_record_unchanged"] is True
    assert metadata["cap_and_causal_registries_unchanged"] is True
    rows=manifest["modules"]
    assert len(rows)==2 and [row["module"] for row in rows]==[FOUNDATION,IMAGE]
    for row in rows:
        accepted=metadata["modules"][row["module"]]
        assert row["imports"]==accepted["imports"]
        assert accepted["new_compilation"] is False
        for kind in ("source","object"):
            rel=row[kind+"_destination"]
            assert rel==accepted[kind]
            assert row[kind]["sha256"]==accepted[kind+"_sha256"]
            assert row[kind]["bytes"]==accepted[kind+"_bytes"]
            assert expected[rel]==(row["module"],kind,row[kind]["sha256"])

    authority=manifest["image_original"]
    admission=json.loads(get(authority["root_admission"]))
    assert admission["schema"]=="p196.actual196-image.original-root-admission.v1"
    assert admission["status"]=="ROOT_ACCEPTED_ORIGINAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT_PAIR"
    assert admission["all_passed"] is True and admission["checks"]==176
    assert admission["module"]==IMAGE and admission["new_actual196_module_admissions"]==1
    assert admission["new_endpoint_admissions"]==6
    assert admission["original_runs_reinvoked"] is False
    assert admission["original_foundation_binary_not_decoded_or_rebuilt"] is True
    for key in ("source_commit","run","attempt","workflow","job","report_commit",
                "report_root","report_group_tree","report_path"):
        assert admission[key]==authority[key]
    assert authority["attempt"]==1
    assert registry["root_image_admission"]==metadata["root_image_admission"]==authority["root_admission"]
    assert registry["original_run"]==authority["run"]
    assert registry["original_attempt"]==authority["attempt"]
    assert registry["original_report_commit"]==authority["report_commit"]
    assert admission["original_complete_prefix"]==authority["original_complete_prefix"]
    assert admission["original_master"]==authority["original_master"]
    assert admission["original_collector"]==authority["original_collector"]
    assert admission["receipt"]==authority["original_target"]
    assert admission["source_object_raw_bytes"]==authority["selected_raw_bytes"]==1150136
    assert admission["original_records_decoded"]==19
    assert admission["original_raw_bytes_decoded"]==1279337
    assert admission["excluded"]["failed"]=="P196.Actual196OverflowEarlier121"
    assert admission["excluded"]["unattempted"]=="P196.Actual196OverflowBlocks"
    assert admission["excluded"]["failed_log"]==authority["original_failed_log"]
    assert admission["excluded"]["failed_build"]==authority["original_failed_stage"]
    assert admission["endpoints"]==authority["endpoints"]
    assert len(admission["endpoints"])==len(set(admission["endpoints"]))==6
    allowed={"propext","Classical.choice","Quot.sound"}
    assert set(admission["axioms"])==set(admission["endpoints"])
    assert all(set(value)<=allowed for value in admission["axioms"].values())
    assert [stage["role"] for stage in admission["stage_results"]]==[
        "build","replay","endpoint_audit"]
    assert all(stage["exit_code"]==0 and stage["wall_timeout"] is False
               for stage in admission["stage_results"])
    original_master=json.loads(get(authority["original_master"]))
    assert original_master["status"]=="failed"
    assert original_master["completed_targets"]==[IMAGE]
    assert original_master["blocked_targets"]==["P196.Actual196OverflowBlocks"]
    assert original_master["targets"]["P196.Actual196OverflowEarlier121"]["status"]=="failed"
    assert original_master["targets"]["P196.Actual196OverflowEarlier121"]["source_sha256"]==authority["original_failed_source"]["sha256"]

    row=rows[1]
    assert row["authority"]==admission["status"]
    assert row["root_admission"]==authority["root_admission"]
    for kind in ("source","object"):
        assert row[kind]==admission[kind]
        record=metadata["modules"][IMAGE][kind+"_record"]
        assert record["path"]==row[kind+"_record_path"]
        assert {key:record[key] for key in ("blob","sha256","bytes")}==row[kind]
    packet=json.loads(get(authority["subset_packet"]))
    assert packet["schema"]=="p196.actual196-image2.original-compressed-subset.v1"
    assert packet["status"]=="DATA_ONLY_EXACT_ORIGINAL_COMPRESSED_RECORDS_NO_NEW_VERIFICATION"
    assert packet["repository"]==REPOSITORY and packet["module"]==IMAGE
    assert packet["root_admission"]==authority["root_admission"]
    assert packet["original_complete_prefix"]==authority["original_complete_prefix"]
    assert packet["selected_record_count"]==authority["selected_record_count"]==2
    assert packet["source_object_raw_bytes"]==1150136
    assert packet["selected_records"]==authority["selected_records"]
    capture=packet["original_capture_metadata"]
    assert capture["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert capture["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert capture["source_commit"]==authority["source_commit"]
    assert capture["run_id"]==str(authority["run"]) and capture["run_attempt"]=="1"
    assert capture["original_master_status"]=="failed" and capture["original_process_returncode"]==1
    assert capture["original_completed_targets"]==capture["captured_complete_targets"]==[IMAGE]
    assert capture["original_blocked_targets"]==["P196.Actual196OverflowBlocks"]
    assert capture["captured_endpoint_count"]==6 and capture["accepted_input_count"]==1
    assert capture["acceptance_claimed"] is False
    assert capture["original_master_was_not_rewritten"] is True
    assert capture["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert len(capture["captured_complete_pairs"])==1
    original_pair=capture["captured_complete_pairs"][0]
    assert original_pair["module"]==IMAGE and original_pair["index"]==0
    assert original_pair["source_sha256"]==row["source"]["sha256"]
    assert original_pair["object_sha256"]==row["object"]["sha256"]
    assert original_pair["receipt_sha256"]==authority["original_target"]["sha256"]
    assert original_pair["endpoints"]==admission["endpoints"]
    preparation=packet["preparation_scope"]
    assert preparation["original_compressed_record_streams_unchanged"] is True
    assert preparation["object_or_source_redecoded"] is False
    assert preparation["original_full_raw_validation_reused"]==authority["root_admission"]
    assert preparation["proof_invocations"]==preparation["accepted_proof_rebuilds"]==preparation["new_admissions"]==0
    records=authority["selected_records"]
    assert len(records)==2 and [record["kind"] for record in records]==["source","object"]
    assert set(packet["files"])=={record["path"] for record in records}
    image_total=0
    for selected in records:
        kind=selected["kind"];path=selected["path"];rel=selected["destination"]
        safe(path);safe(rel)
        assert path==row[kind+"_record_path"] and rel==row[kind+"_destination"]
        assert selected["module"]==IMAGE and selected["raw"]==row[kind]
        record=packet["files"][path]
        assert record["encoding"]==selected["encoding"]=="zlib+base64"
        assert record["bytes"]==row[kind]["bytes"] and record["sha256"]==row[kind]["sha256"]
        assert len(record["data"])==selected["compressed_base64_characters"]
        check_pin(record["data"].encode("ascii"),selected["compressed_base64_text_identity"])
        body=bounded_decode(record,"zlib+base64")
        check_pin(body,row[kind])
        assert rel not in bodies and rel not in pins
        assert expected[rel]==(IMAGE,kind,digest(body))
        bodies[rel]=body;pins[rel]=row[kind];image_total+=len(body)
    assert image_total==1150136
    imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",
                       bodies[row["source_destination"]].decode("utf-8"),re.MULTILINE)
    assert imports==row["imports"]==[FOUNDATION]
    assert all(dep=="Std" or dep in module_bindings for dep in imports)
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==4
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES
    evidence={"module":IMAGE,"root_admission":authority["root_admission"],
              "original_source_commit":authority["source_commit"],
              "original_run":authority["run"],"original_attempt":authority["attempt"],
              "original_report_commit":authority["report_commit"],
              "source":row["source"],"object":row["object"],
              "raw_source_object_bytes":image_total,
              "original_compact":authority["original_complete_prefix"],
              "subset_packet":authority["subset_packet"],
              "original_failed_earlier121_and_blocked_blocks_preserved":True,
              "same_original_source_object_bytes_validated":True,
              "new_compile_replay_or_axiom_audit":False,
              "new_endpoint_admission":False}
    return bodies,pins,expected,fingerprints,evidence

def hydrate(manifest_path,registry_path,destination,receipt_path):
    """Validate original data, restore four fresh files, and issue a data-only receipt."""
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    destination=fresh_path(destination)
    receipt_path=fresh_path(receipt_path)
    assert destination!=receipt_path and destination not in receipt_path.parents
    assert receipt_path not in destination.parents
    manifest_path=Path(manifest_path).absolute()
    registry_path=Path(registry_path).absolute()
    for control in (manifest_path,registry_path):
        assert control!=destination and destination not in control.parents
        assert control!=receipt_path
    mb,manifest_identity=read_control(manifest_path,MANIFEST_SHA,MANIFEST_BYTES)
    rb,registry_identity=read_control(registry_path,REGISTRY_SHA,REGISTRY_BYTES)
    assert len(mb)==MANIFEST_BYTES and len(rb)==REGISTRY_BYTES
    assert git_blob(mb)=="90d4a8e80954301ee2e4ad357b6f3c71d7d8ceb0"
    assert git_blob(rb)=="d15de141f9c0c59115b65b2d7de5a2c0cd31c9f6"
    manifest=json.loads(mb);registry=json.loads(rb)
    assert manifest["schema"]=="p196.actual196-foundation-image2.restoration-manifest.v1"
    assert manifest["status"]=="DATA_ONLY_ORIGINAL_PROOF_DEPENDENCIES_NO_ACCEPTED_REBUILD"
    assert manifest["repository"]==REPOSITORY and manifest["toolchain"]==TOOLCHAIN
    assert manifest["input_pairs"]==2 and manifest["input_members"]==4
    assert manifest["input_raw_bytes"]==TOTAL_RAW_MEMBER_BYTES
    assert manifest["hydration_invoked"] is False
    assert all(value is True for value in manifest["requirements"].values())
    check_pin(rb,manifest["registry"])
    assert registry["schema"]=="p196.actual196-foundation-plus-image2.accepted-registry.v1"
    cache={};fetched=[];fetched_bytes=0
    transport={"retry_deadline":None,"retry_count":0,"diagnostics":[]}
    def get(pin):
        nonlocal fetched_bytes
        key=git_identity(pin)
        if key not in cache:
            assert fetched_bytes+pin["bytes"]<=MAX_TOTAL_FETCH_BYTES
            cache[key]=fetch_blob(pin,transport)
            fetched_bytes+=len(cache[key])
            fetched.append({"blob":key,"sha256":pin["sha256"],"bytes":len(cache[key])})
        return check_pin(cache[key],pin)
    bodies,pins,expected,fingerprints,image_evidence=collect_members(manifest,registry,get)
    assert read_control(manifest_path,MANIFEST_SHA,MANIFEST_BYTES)==(mb,manifest_identity)
    assert read_control(registry_path,REGISTRY_SHA,REGISTRY_BYTES)==(rb,registry_identity)
    assert fresh_path(destination)==destination and fresh_path(receipt_path)==receipt_path

    # No destination exists until every remote byte and every original
    # object+trace fingerprint has passed the checks above.
    destination.mkdir(mode=0o700)
    root_identity=destination.lstat()
    assert stat.S_ISDIR(root_identity.st_mode) and not destination.is_symlink()
    written={}
    for rel in sorted(expected):
        path=destination/safe(rel)
        path.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        assert destination in path.parents
        written[rel]=exclusive_write(path,bodies[rel])
    bindings,observed,total=input_inventory(destination,expected,pins)
    assert observed==written
    current_root=destination.lstat()
    assert (current_root.st_dev,current_root.st_ino)==(root_identity.st_dev,root_identity.st_ino)
    assert stat.S_ISDIR(current_root.st_mode) and not destination.is_symlink()
    assert read_control(manifest_path,MANIFEST_SHA,MANIFEST_BYTES)==(mb,manifest_identity)
    assert read_control(registry_path,REGISTRY_SHA,REGISTRY_BYTES)==(rb,registry_identity)
    result={
        "schema":"p196.actual196-foundation-image2.data-hydration-result.v1",
        "status":"EXACT_ORIGINAL_DEPENDENCY_DATA_RESTORED_NO_ENDPOINT_ADMISSION",
        "manifest_sha256":MANIFEST_SHA,"registry_sha256":REGISTRY_SHA,
        "dependency_pairs":2,"members":bindings,"member_count":4,
        "raw_member_bytes":total,
        "proof_invocations":0,"accepted_proof_rebuilds":0,"acceptance_delta":0,
        "new_mathematical_verification":False,"project_code_invoked":False,
        "original_verification_scope":"ORIGINAL_FOUNDATION_AND_ROOT_ADMITTED_IMAGE_NO_NEW_ENDPOINT_ADMISSION",
        "original39_authority":manifest["original39"]["restoration_map"],
        "original39_root_terminal_binding":manifest["original39"]["root_terminal_binding"],
        "original39_packet_reference_only":manifest["original39"]["packet"],
        "original_full_packet_redecoded":False,
        "selected_subset_transport":manifest["portable_subset"]["transport"],
        "selected_subset_packet":manifest["portable_subset"]["packet"],
        "selected_packet_records_validated":8,
        "selected_foundation_packet_records_validated":6,
        "selected_image_packet_records_validated":2,
        "selected_object_trace_records_validated":2,
        "original_image_verification":image_evidence,
        "image_subset_packet":manifest["image_original"]["subset_packet"],
        "original_fingerprint_checks":fingerprints,
        "fetched_blobs":fetched,"fetched_raw_bytes":fetched_bytes,
        "input_controls_unchanged_before_after":True,
        "final_exact_inventory_and_readonly_modes_checked":True,
        "materialization":"four_fresh_distinct_readonly_files_from_immutable_original_bytes",
        "original_files_modified":False,"hardlinks_or_original_inodes_claimed":False,
        "traces_validated_in_memory_not_added_to_input_inventory":True,
        "standalone_raw_object_git_publication_claimed":False,
        "prior_failed_exports_or_mathematical_statuses_changed":False,
        "transport_policy":"SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_ONLY",
        "transport_retry_elapsed_budget_seconds":300,
        "transport_maximum_retries":3,
        "transport_retries_started":transport["retry_count"],
        "transport_diagnostics":transport["diagnostics"]}
    receipt=json_bytes(result)
    exclusive_write(receipt_path,receipt)
    final_bindings,final_identities,final_total=input_inventory(destination,expected,pins)
    assert final_bindings==bindings and final_identities==written and final_total==total
    assert read_control(manifest_path,MANIFEST_SHA,MANIFEST_BYTES)==(mb,manifest_identity)
    assert read_control(registry_path,REGISTRY_SHA,REGISTRY_BYTES)==(rb,registry_identity)
    return result
