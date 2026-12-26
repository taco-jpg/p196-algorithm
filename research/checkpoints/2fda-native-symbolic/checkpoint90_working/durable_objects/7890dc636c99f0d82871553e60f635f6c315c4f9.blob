#!/usr/bin/env python3
"""Restore the exact historical136 A0 dependencies without proof execution."""
from pathlib import Path, PurePosixPath
import base64, email.utils, hashlib, json, os, re, stat, sys, time, urllib.error, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
MANIFEST_SHA="b70b89448612bb53c34253bac03dab3cc876b4c05f219c848930d7fb2931ed88"
REGISTRY_SHA="090f3461028644d01fc67167f79a858b0123ac27852af19007e7850782571a1d"
MANIFEST_BLOB="91679aa32ba82fe97d0cb4791c8b44f21829e1e5"
REGISTRY_BLOB="c2974e4db06ea5771c82a2324e3e0c351cbc6a51"
MANIFEST_BYTES=97447
REGISTRY_BYTES=48409
INPUT_PAIRS=136
INPUT_MEMBERS=272
TOTAL_RAW_MEMBER_BYTES=66087263
PACKET_BYTES=14777717
MAX_FETCH_BYTES=2*1024**2
MAX_TOTAL_FETCH_BYTES=34728737
MAX_RECORD_BYTES=64*1024**2
MAX_DECODED_BYTES=128*1024**2
MAX_ARCHIVE_SLICE_BYTES=786432
TOOLCHAIN="leanprover/lean4:v4.19.0"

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
    assert len(bindings)==INPUT_MEMBERS and total==TOTAL_RAW_MEMBER_BYTES
    return bindings,identities,total

def json_bytes(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode("utf-8")

def validate_historical_scope(manifest,registry,get):
    metadata=json.loads(get(manifest["module_map"]))
    graph=json.loads(get(manifest["historical_graph"]))
    closure=json.loads(get(manifest["historical_A0_closure_delta"]))
    supplement=json.loads(get(manifest["ALate_authority_supplement"]))
    assert metadata["schema"]=="p196.actual196-a0-historical136.module-map.v1"
    assert metadata["registry"]=={k:manifest["registry"][k] for k in ("blob","sha256","bytes")}
    names=manifest["topological_order"]
    assert len(names)==len(set(names))==INPUT_PAIRS
    assert metadata["topological_order"]==closure["accepted_topological_order"]==names
    assert closure["counts"]["accepted_modules"]==INPUT_PAIRS
    assert closure["counts"]["project_edges"]==226
    assert closure["counts"]["source_bytes"]==1192295
    old={row["module"]:row for row in graph["accepted_modules"]}
    assert len(old)==136
    added="P196.Direct196Overflow.ALatePrefixExclusion"
    omitted="P196.Direct196Overflow.AFirstHitReducedCoverage"
    assert supplement["module"]==added and added not in old and omitted in old
    assert set(names)==(set(old)-{omitted})|{added}
    old[added]={"module":added,"source_pin":supplement["source"],
        "expected_object":{"sha256":supplement["object"]["sha256"],
                           "bytes":supplement["object"]["bytes"]},
        "expected_trace":None,"accepted_authority":supplement["original_authority"],
        "imports":supplement["imports"]}
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert [row["module"] for row in registry["pairs"]]==names
    rows=metadata["modules"]
    assert [row["module"] for row in rows]==names
    modules={row["module"]:row for row in rows}
    assert len(modules)==INPUT_PAIRS and set(modules)==set(module_bindings)
    position={name:index for index,name in enumerate(names)}
    edges=[]
    for row in rows:
        name=row["module"];historical=old[name];binding=module_bindings[name]
        assert row["accepted_authority"]==historical["accepted_authority"]
        assert row["imports"]==historical["imports"]
        assert row["historical_expected_object"]==historical["expected_object"]
        assert row["historical_expected_trace"]==historical["expected_trace"]
        for key in ("blob","sha256","bytes"):
            assert row["source"][key]==historical["source_pin"][key]
        assert row["source"]["sha256"]==binding["source_sha256"]
        assert row["object"]["sha256"]==binding["object_sha256"]==historical["expected_object"]["sha256"]
        assert row["accepted_authority"]["source_sha256"]==row["source"]["sha256"]
        assert row["accepted_authority"]["object_sha256"]==row["object"]["sha256"]
        historical_size=historical["expected_object"]["bytes"]
        assert historical_size is None or historical_size==row["object"]["bytes"]
        assert row["object_standalone_git_publication_claimed"] is False
        assert row["original_historical_metadata_retained"] is True
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind+"_destination"]==rel
            assert expected[rel]==(name,kind,row[kind]["sha256"])
            assert type(row[kind]["bytes"]) is int and 0<row[kind]["bytes"]<=MAX_RECORD_BYTES
            git_identity(row[kind])
        for dependency in row["imports"]:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"module":name,"dependency":dependency})
    assert sorted((x["module"],x["dependency"]) for x in edges)==sorted(
        (x["module"],x["dependency"]) for x in metadata["accepted_project_edges"])
    assert len(edges)==manifest["accepted_project_edges"]==226
    assert sum(row["source"]["bytes"] for row in rows)==manifest["input_source_bytes"]==1192295
    assert sum(row["object"]["bytes"] for row in rows)==manifest["input_object_bytes"]==64894968
    assert sum(row[k]["bytes"] for row in rows for k in ("source","object"))==TOTAL_RAW_MEMBER_BYTES
    assert metadata["counts"]["pairs"]==INPUT_PAIRS and metadata["counts"]["members"]==INPUT_MEMBERS
    assert metadata["counts"]["raw_member_bytes"]==TOTAL_RAW_MEMBER_BYTES
    assert metadata["raw_bytes_freshly_decoded_in_preparation"] is False
    return modules,expected

def decode_original_record(selected,parts,get):
    chunks=[];previous=None
    for segment in selected["segments"]:
        index=segment["part_index"]
        assert type(index) is int and 0<=index<len(parts)
        original=parts[index];pin=segment["part"]
        assert git_identity(pin)==git_identity(original)
        assert pin["sha256"]==original["sha256"] and pin["bytes"]==original["bytes"]
        assert pin["path"]==original["path"]
        raw=get(pin);start=segment["part_start"];end=segment["part_end_exclusive"]
        assert type(start) is int and type(end) is int and 0<=start<end<=len(raw)
        assert segment["packet_start"]==index*1572864+start
        assert segment["packet_end_exclusive"]==index*1572864+end
        if previous is not None:
            assert segment["packet_start"]==previous
        previous=segment["packet_end_exclusive"]
        chunks.append(raw[start:end])
    record_text=b"".join(chunks)
    check_pin(record_text,selected["record_text"])
    record=json.loads(record_text)
    assert record["encoding"]==selected["encoding"]=="zlib+base64"
    assert record["bytes"]==selected["raw"]["bytes"] and record["sha256"]==selected["raw"]["sha256"]
    assert len(record["data"])==selected["compressed_base64_characters"]
    body=bounded_decode(record,"zlib+base64")
    return check_pin(body,selected["raw"])

def collect_exporter04(manifest,modules,get):
    selected=manifest["exporter04"];authority=selected["original_authority"]
    mapping=json.loads(get(authority["restoration_map"]))
    root=json.loads(get(authority["root_terminal_binding"]))
    inventory=json.loads(get(authority["export_inventory"]))
    assert mapping["schema"]=="p196.causal-residual39.original-verified-restoration.v1"
    assert mapping["status"]=="RAW_ORIGINAL_FINGERPRINTS_VALIDATED_REUSABLE_DEPENDENCIES_NO_NEW_ENDPOINT_ADMISSION"
    assert mapping["automatic_admission"] is False and mapping["raw_standalone_git_objects_claimed"] is False
    assert mapping["module_count"]==len(mapping["modules"])==39
    assert mapping["packet"]==authority["packet"] and mapping["parts"]==authority["parts"]
    assert mapping["object_trace_bytes"]==32673714
    assert authority["packet"]["bytes"]==PACKET_BYTES
    assert root["status"]=="PASS_ORIGINAL_DATA_RESTORATION_NOT_NEW_MATHEMATICAL_ADMISSION"
    assert root["raw_dependency_restoration_count"]==39 and root["acceptance_delta"]==0
    assert root["run_and_job_conclusions"]=="success" and root["restart_permitted"] is False
    assert root["result"]==mapping["result"] and root["transport"]==mapping["transport"]
    for key in ("source_commit","run_id","job_id","report_commit"):
        assert root[key]==authority[key]
    assert root["attempt"]==authority["run_attempt"]==1
    assert root["packet"]["sha256"]==authority["packet"]["sha256"]
    assert root["packet"]["git_blob_sha1_computed"]==authority["packet"]["git_blob_sha1_computed"]
    assert root["root_checks"]["all39_object_trace_original_fingerprints_recomputed"] is True
    originals={row["module"]:row for row in mapping["modules"]}
    original_sources={row["module"]:row for row in inventory["modules"]}
    names=selected["selected_modules"]
    assert len(names)==len(set(names))==6
    assert set(names)=={name for name,row in modules.items() if row["transport_route"]=="existing_exporter04"}
    records=selected["selected_records"]
    expected_paths={"context/lean-toolchain"}|{
        "objects/"+name.replace(".","/")+suffix for name in names for suffix in (".olean",".trace")}
    assert len(records)==selected["selected_record_count"]==13
    assert {row["path"] for row in records}==expected_paths
    decoded={}
    for record in records:
        assert record["path"] not in decoded
        decoded[record["path"]]=decode_original_record(record,authority["parts"],get)
    assert decoded["context/lean-toolchain"]==(TOOLCHAIN+"\n").encode("utf-8")
    bodies={};pins={};fingerprints=[]
    for name in names:
        row=modules[name];old=originals[name];api=original_sources[name]
        assert row["imports"]==old["imports"]==api["imports"]
        assert row["source"]=={k:old["source"][k] for k in ("blob","sha256","bytes")}
        assert row["source"]=={k:api[k] for k in ("blob","sha256","bytes")}
        assert row["object"]==old["object"]
        assert row["historical_expected_trace"]==old["trace"]
        assert row["accepted_authority"]["kernel_key"]==old["replay_key"]==api["replay_key"]
        source=check_pin(get(old["source"]),row["source"])
        obj=check_pin(decoded["objects/"+name.replace(".","/")+".olean"],row["object"])
        trace=check_pin(decoded["objects/"+name.replace(".","/")+".trace"],old["trace"])
        key=hashlib.sha256(TOOLCHAIN.encode("utf-8")+obj+trace).hexdigest()
        assert key==old["replay_key"]
        for kind,body in (("source",source),("object",obj)):
            rel=row[kind+"_destination"]
            assert rel not in bodies
            bodies[rel]=body;pins[rel]=row[kind]
        fingerprints.append({"module":name,"original_key":key,
            "object_raw_hash":digest(obj),"trace_raw_hash":digest(trace),
            "toolchain":TOOLCHAIN,"same_original_fingerprint":True,
            "new_kernel_replay_invoked":False})
    return bodies,pins,fingerprints

def validate_archive_metadata(authority,modules,get):
    receipt_raw=get(authority["receipt"]);receipt=json.loads(receipt_raw)
    index_raw=get(authority["index"]);index=json.loads(index_raw)
    bundle=json.loads(get(authority["descriptor_bundle"]))
    review=json.loads(get(authority["metadata_review"]))
    assert receipt["schema"]==authority["receipt_schema"]
    assert receipt["status"]==index["status"]==authority["status"]
    assert index["schema"]==authority["index_schema"]
    assert receipt["source_commit"]==authority["source_commit"]
    assert receipt["recovery_run_context"]=={"run_id":authority["run_id"],"attempt":authority["attempt"]}
    assert receipt["recovered_source_object_pairs"]==authority["original_recovered_pairs"]
    assert receipt["required_member_errors"]==authority["required_member_errors"]
    assert receipt["exported_records"]==index["record_count"]==len(index["records"])==authority["original_index_records"]
    assert receipt["archive_errors"]==[]
    assert all(receipt[k]==0 for k in ("Lean_invocations","accepted_rebuilds","admission_delta","proof_invocations","replays"))
    assert receipt["pending_new_mathematical_modules_executed"] is False
    check_pin(index_raw,receipt["member_index"])
    archives={row["archive"]:row for row in receipt["archive_results"]}
    successful=archives["A6"]
    assert successful["recovered_pairs"]==authority["original_recovered_pairs"]
    assert successful["required_errors"]==[] and successful["records"]==index["records"]
    assert successful["artifact_id"]==17788453198
    assert successful["zip_sha256"]=="a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1"
    assert successful["zip_hash_checked_before_ZipFile"] is True
    assert bundle["schema"]==authority["bundle_schema"]
    fields=authority["bundle_context_fields"]
    assert bundle[fields["source"]]==authority["source_commit"]
    assert bundle[fields["report"]]==authority["report_commit"]
    assert bundle[fields["path"]]==authority["report_path"]
    assert len(bundle["records"])==authority["bundle_record_count"]
    assert review["findings"]==[]
    if authority["name"]=="recovery01":
        assert set(archives)=={"A6","Gate12"} and archives["Gate12"]["recovered_pairs"]==0
        assert review["status"]=="PASS_METADATA_ONLY_RAW_RESTORE_STILL_REQUIRED"
        assert review["evidence"]["original_report"]==authority["report_commit"]
        assert review["descriptor_bundle"]==authority["descriptor_bundle"]
        assert review["limits"]["preparation_review_promoted_to_result_authority"] is False
    else:
        assert authority["name"]=="recovery02" and set(archives)=={"A6"}
        assert review["status"]=="COMPLETE_SUCCESSFUL_ORIGINAL69_RECOVERY_RESULT_BOUND_NO_NEW_PROOF"
        assert review["report_commit"]==authority["report_commit"]
        assert review["descriptors"]==authority["descriptor_bundle"]
    by_path={row["path"]:row for row in index["records"]}
    assert len(by_path)==len(index["records"])
    descriptors={}
    for entry in bundle["records"]:
        path=entry["path"];safe(path)
        record=by_path[path];text=entry["raw_text"].encode("utf-8")
        check_pin(text,entry["pin"]);check_pin(text,record)
        descriptor=json.loads(text)
        assert descriptor["module"]==record["module"] and descriptor["kind"]==record["kind"]
        assert descriptor["record_id"]==record["record_id"]
        assert descriptor["observed_raw"]==record["observed_raw"]
        key=(record["module"],record["kind"])
        assert key not in descriptors
        descriptors[key]=(descriptor,record)
    selected=authority["selected_modules"]
    assert len(selected)==len(set(selected))==authority["selected_pairs"]
    assert set(selected)=={name for name,row in modules.items() if row["transport_route"]==authority["route"]}
    pairs={row["module"]:row for row in successful["pairs"]}
    assert len(pairs)==authority["original_recovered_pairs"]
    for name in selected:
        row=modules[name];pair=pairs[name]
        assert pair["source_object_recovered"] is True and pair["new_proof_or_admission"] is False
        assert pair["historical_replay_key"]==row["accepted_authority"]["kernel_key"]
        for kind in ("source","object"):
            descriptor,record=descriptors[(name,kind)]
            assert pair[kind]==record
            assert descriptor["schema"]=="p196.original-archive-recovered-member.v1"
            assert descriptor["all_available_historical_identities_match"] is True
            assert descriptor["original_bytes_preserved"] is True
            assert descriptor["prior_individual_hash_was_bound"] is True
            assert descriptor["new_proof_or_admission"] is False
            assert descriptor["raw_source_or_object_executed"] is False
            assert descriptor["origin"]["archive"]=="A6"
            assert descriptor["origin"]["artifact_id"]==17788453198
            assert descriptor["origin"]["zip_sha256"]==successful["zip_sha256"]
            assert descriptor["origin"]["member"]==record["original_member"]
            original=descriptor["historical_expected"];observed=descriptor["observed_raw"]
            assert original["sha256"]==observed["sha256"]==row[kind]["sha256"]
            assert observed["bytes"]==row[kind]["bytes"]
            assert observed["git_blob_sha1_computed"]==git_identity(row[kind])
            if kind=="source":
                assert original["bytes"]==row["source"]["bytes"]
                assert original["git_blob_sha1"]==row["source"]["blob"]
            else:
                assert original["bytes"]==row["historical_expected_object"]["bytes"]
                assert original["bytes"] is None or original["bytes"]==observed["bytes"]
            canonical="lean/"+name.replace(".","/")+(".lean" if kind=="source" else ".olean")
            assert original["logical_suffix"]==name.replace(".","/")+(".lean" if kind=="source" else ".olean")
            if original["canonical_path"] is not None:
                assert original["canonical_path"]==canonical
            assert record["path"]=="members/"+descriptor["record_id"]+"/descriptor.json"
        historical_trace=row["historical_expected_trace"]
        if historical_trace is not None:
            assert pair["trace"] is not None
            observed_trace=pair["trace"]["observed_raw"]
            assert observed_trace["sha256"]==historical_trace["sha256"]
            assert historical_trace["bytes"] is None or observed_trace["bytes"]==historical_trace["bytes"]
    return descriptors

def decode_archive_member(descriptor,index_record,pin,get):
    transport=descriptor["compressed_transport"]
    assert transport["algorithm"]=="zlib"
    parts=transport["parts"]
    assert 0<len(parts)==index_record["part_count"]<=128
    assert type(transport["bytes"]) is int and 0<transport["bytes"]<=MAX_RECORD_BYTES
    compressed=bytearray();offset=0
    for number,part in enumerate(parts):
        assert part["path"]=="members/"+descriptor["record_id"]+"/part-"+str(number).zfill(4)+".json"
        assert part["mode"]==0o444 and part["compressed_offset"]==offset
        slice_record=json.loads(get(part))
        assert slice_record["schema"]=="p196.original-member-zlib-slice.v1"
        assert slice_record["record_id"]==descriptor["record_id"]
        assert slice_record["slice_index"]==number and slice_record["slice_count"]==len(parts)
        assert slice_record["encoding"]=="base64-of-zlib-stream-slice"
        assert slice_record["compressed_offset"]==offset
        count=part["compressed_slice_bytes"]
        assert type(count) is int and 0<count<=MAX_ARCHIVE_SLICE_BYTES
        assert slice_record["compressed_slice_bytes"]==count
        assert slice_record["compressed_slice_sha256"]==part["compressed_slice_sha256"]
        assert slice_record["compressed_stream_sha256"]==transport["sha256"]
        assert slice_record["raw_member_sha256"]==pin["sha256"]
        data=slice_record["data"]
        assert isinstance(data,str) and len(data)==4*((count+2)//3)
        decoded=base64.b64decode(data,validate=True)
        assert len(decoded)==count and digest(decoded)==part["compressed_slice_sha256"]
        compressed.extend(decoded);offset+=count
        assert len(compressed)==offset<=transport["bytes"]
    assert offset==transport["bytes"] and digest(compressed)==transport["sha256"]
    assert type(pin["bytes"]) is int and 0<pin["bytes"]<=MAX_RECORD_BYTES
    stream=zlib.decompressobj()
    body=stream.decompress(bytes(compressed),pin["bytes"]+1)
    assert stream.eof and not stream.unconsumed_tail and not stream.unused_data
    return check_pin(body,pin)

def collect_historical_members(manifest,registry,get):
    modules,expected=validate_historical_scope(manifest,registry,get)
    bodies,pins,fingerprints=collect_exporter04(manifest,modules,get)
    archive_evidence=[];part_count=0
    assert len(manifest["archive_transports"])==2
    assert [a["name"] for a in manifest["archive_transports"]]==["recovery01","recovery02"]
    for authority in manifest["archive_transports"]:
        descriptors=validate_archive_metadata(authority,modules,get)
        for name in authority["selected_modules"]:
            row=modules[name]
            for kind in ("source","object"):
                descriptor,index_record=descriptors[(name,kind)]
                rel=row[kind+"_destination"]
                assert rel not in bodies and rel not in pins
                body=decode_archive_member(descriptor,index_record,row[kind],get)
                assert expected[rel]==(name,kind,digest(body))
                bodies[rel]=body;pins[rel]=row[kind]
                part_count+=len(descriptor["compressed_transport"]["parts"])
        archive_evidence.append({"name":authority["name"],
            "original_source_commit":authority["source_commit"],
            "original_run":authority["run_id"],"original_attempt":authority["attempt"],
            "original_report_commit":authority["report_commit"],
            "original_receipt":authority["receipt"],"descriptor_bundle":authority["descriptor_bundle"],
            "selected_pairs":authority["selected_pairs"],
            "source_object_raw_hashes_freshly_verified":True,
            "historical_null_sizes_and_trace_qualifications_preserved":True,
            "new_proof_or_kernel_replay":False})
    assert part_count==manifest["limits"]["maximum_archive_source_object_parts"]==261
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    for name in manifest["topological_order"]:
        row=modules[name]
        source=bodies[row["source_destination"]].decode("utf-8")
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",source,re.MULTILINE)
        assert imports==row["imports"]
        assert all(dependency=="Std" or dependency in modules for dependency in imports)
    return bodies,pins,expected,fingerprints,archive_evidence

def hydrate(manifest_path,registry_path,destination,receipt_path):
    """Validate fixed historical data before creating272 fresh readonly files."""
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
    assert git_blob(mb)==MANIFEST_BLOB and git_blob(rb)==REGISTRY_BLOB
    assert manifest_identity[3]==registry_identity[3]==0o444
    manifest=json.loads(mb);registry=json.loads(rb)
    assert manifest["schema"]=="p196.actual196-a0-historical136.restoration-manifest.v1"
    assert manifest["status"]=="DATA_ONLY_EXACT_HISTORICAL_DEPENDENCIES_NO_ACCEPTED_REBUILD"
    assert registry["schema"]=="p196.actual196-a0-historical136.accepted-registry.v1"
    assert manifest["repository"]==REPOSITORY and manifest["toolchain"]==TOOLCHAIN
    assert manifest["input_pairs"]==INPUT_PAIRS and manifest["input_members"]==INPUT_MEMBERS
    assert manifest["input_raw_bytes"]==TOTAL_RAW_MEMBER_BYTES
    assert manifest["hydration_invoked"] is False
    assert all(value is True for value in manifest["requirements"].values())
    assert manifest["data_scope"]["historical_keys_replayed"] is False
    assert all(value is True for key,value in manifest["data_scope"].items()
               if key!="historical_keys_replayed")
    assert manifest["transport_partition"]=={"existing_exporter04":6,"original_recovery01":61,"original_recovery02":69}
    assert manifest["registry"]["mode"]==0o444
    check_pin(rb,manifest["registry"])
    catalog=manifest["fetch_catalog"]
    allowed={git_identity(pin):pin for pin in catalog}
    assert len(allowed)==len(catalog)==manifest["limits"]["exact_unique_fetch_blobs"]==290
    assert sum(pin["bytes"] for pin in catalog)==MAX_TOTAL_FETCH_BYTES==manifest["limits"]["total_exact_fetch_bytes"]
    assert all(0<pin["bytes"]<=MAX_FETCH_BYTES for pin in catalog)
    cache={};fetched=[];fetched_bytes=0
    transport={"retry_deadline":None,"retry_count":0,"diagnostics":[]}
    def get(pin):
        nonlocal fetched_bytes
        key=git_identity(pin)
        assert key in allowed
        assert pin["bytes"]==allowed[key]["bytes"] and pin["sha256"]==allowed[key]["sha256"]
        if key not in cache:
            assert fetched_bytes+pin["bytes"]<=MAX_TOTAL_FETCH_BYTES
            cache[key]=fetch_blob(pin,transport)
            fetched_bytes+=len(cache[key])
            fetched.append({"blob":key,"sha256":pin["sha256"],"bytes":len(cache[key])})
        return check_pin(cache[key],pin)
    bodies,pins,expected,fingerprints,archive_evidence=collect_historical_members(manifest,registry,get)
    assert set(cache)==set(allowed) and fetched_bytes==MAX_TOTAL_FETCH_BYTES
    assert read_control(manifest_path,MANIFEST_SHA,MANIFEST_BYTES)==(mb,manifest_identity)
    assert read_control(registry_path,REGISTRY_SHA,REGISTRY_BYTES)==(rb,registry_identity)
    assert fresh_path(destination)==destination and fresh_path(receipt_path)==receipt_path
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
    result={"schema":"p196.actual196-a0-historical136.data-hydration-result.v1",
        "status":"EXACT_HISTORICAL_DEPENDENCIES_RESTORED_NO_NEW_ADMISSION",
        "manifest_sha256":MANIFEST_SHA,"registry_sha256":REGISTRY_SHA,
        "dependency_pairs":INPUT_PAIRS,"members":bindings,"member_count":INPUT_MEMBERS,
        "raw_member_bytes":total,"proof_invocations":0,"accepted_proof_rebuilds":0,
        "acceptance_delta":0,"new_mathematical_verification":False,"project_code_invoked":False,
        "historical_project_edges":226,"restoration_partition":manifest["transport_partition"],
        "historical_source_null_size_and_trace_metadata_unchanged":True,
        "exporter04_original_fingerprint_checks":fingerprints,
        "archive_original_verification":archive_evidence,
        "archive_source_object_parts_validated":261,"archive_source_object_members_validated":260,
        "trace_validation_scope":"Six exporter04 traces validated in memory; archive traces remain original receipt metadata and are not restored.",
        "original39_authority":manifest["exporter04"]["original_authority"]["restoration_map"],
        "original39_root_terminal_binding":manifest["exporter04"]["original_authority"]["root_terminal_binding"],
        "fetched_blobs":fetched,"fetched_raw_bytes":fetched_bytes,
        "input_controls_unchanged_before_after":True,
        "final_exact_inventory_and_readonly_modes_checked":True,
        "materialization":"272_fresh_distinct_readonly_files_from_immutable_original_bytes",
        "original_files_modified":False,"hardlinks_or_original_inodes_claimed":False,
        "standalone_raw_object_git_publication_claimed":False,
        "prior_failed_exports_or_mathematical_statuses_changed":False,
        "global_cap_or_causal_registry_admission_claimed":False,
        "transport_policy":"SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_ONLY",
        "transport_retry_elapsed_budget_seconds":300,"transport_maximum_retries":3,
        "transport_retries_started":transport["retry_count"],
        "transport_diagnostics":transport["diagnostics"]}
    assert 0<=transport["retry_count"]<=3 and len(transport["diagnostics"])<=4
    receipt=json_bytes(result)
    exclusive_write(receipt_path,receipt)
    final_bindings,final_identities,final_total=input_inventory(destination,expected,pins)
    assert final_bindings==bindings and final_identities==written and final_total==total
    assert read_control(manifest_path,MANIFEST_SHA,MANIFEST_BYTES)==(mb,manifest_identity)
    assert read_control(registry_path,REGISTRY_SHA,REGISTRY_BYTES)==(rb,registry_identity)
    return result
