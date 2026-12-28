#!/usr/bin/env python3
"""Restore historical136 plus seventy-two admitted actual196 pairs without proof execution."""
from pathlib import Path, PurePosixPath
import base64, email.utils, hashlib, json, os, re, stat, sys, time, urllib.error, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
MANIFEST_SHA="723e65621ad05a1520b27bb8e2a3b4757cf13010b30f3f5ab537212da883fe03"
REGISTRY_SHA="9ec5e570ae4de5e5d54c5e86499c9bb1b0e8a94c477e4e7c2ccb73fb156b6ce7"
MANIFEST_BLOB="aad6619e0f22bcab203110fd141fcd3db50f33ad"
REGISTRY_BLOB="fc8a54ec6ae609974629f82c3e557339769b8abc"
MANIFEST_BYTES=2395451
REGISTRY_BYTES=81091
INPUT_PAIRS=208
INPUT_MEMBERS=416
TOTAL_RAW_MEMBER_BYTES=170583894
BASE_INPUT_PAIRS=136
BASE_INPUT_MEMBERS=272
BASE_TOTAL_RAW_MEMBER_BYTES=66087263
PACKET_BYTES=14777717
MAX_FETCH_BYTES=2*1024**2
MAX_TOTAL_FETCH_BYTES=144225803
MAX_RECORD_BYTES=64*1024**2
MAX_DECODED_BYTES=170583894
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
    assert len(names)==len(set(names))==BASE_INPUT_PAIRS
    assert metadata["topological_order"]==closure["accepted_topological_order"]==names
    assert closure["counts"]["accepted_modules"]==BASE_INPUT_PAIRS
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
    module_bindings,expected=registry_members(registry,BASE_INPUT_PAIRS)
    assert [row["module"] for row in registry["pairs"]]==names
    rows=metadata["modules"]
    assert [row["module"] for row in rows]==names
    modules={row["module"]:row for row in rows}
    assert len(modules)==BASE_INPUT_PAIRS and set(modules)==set(module_bindings)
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
    assert sum(row[k]["bytes"] for row in rows for k in ("source","object"))==BASE_TOTAL_RAW_MEMBER_BYTES
    assert metadata["counts"]["pairs"]==BASE_INPUT_PAIRS and metadata["counts"]["members"]==BASE_INPUT_MEMBERS
    assert metadata["counts"]["raw_member_bytes"]==BASE_TOTAL_RAW_MEMBER_BYTES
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

def collect_base_members(manifest,registry,get):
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
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==BASE_INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==BASE_TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    for name in manifest["topological_order"]:
        row=modules[name]
        source=bodies[row["source_destination"]].decode("utf-8")
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",source,re.MULTILINE)
        assert imports==row["imports"]
        assert all(dependency=="Std" or dependency in modules for dependency in imports)
    return bodies,pins,expected,fingerprints,archive_evidence

def validate_added_root_authority(binding,root):
    label=binding["label"];name=binding["module"]
    context=binding["original_context"];pair=binding["original_complete_pair"]
    assert root["schema"]==binding["root_admission_schema"]
    assert root["status"]==binding["root_admission_status"]
    stage_names=["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0"]
    assert [x["name"] for x in pair["stages"]]==stage_names
    assert all(x["exit_code"]==0 for x in pair["stages"])
    if label=="Image":
        assert root["schema"]=="p196.actual196-image.original-root-admission.v1"
        assert root["status"]=="ROOT_ACCEPTED_ORIGINAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT_PAIR"
        assert root["checks"]==176 and root["all_passed"] is True
        assert root["original_runs_reinvoked"] is False
        assert root["module"]==name
        assert root["source_commit"]==context["source_commit"]
        assert str(root["run"])==context["run_id"] and str(root["attempt"])==context["run_attempt"]=="1"
        assert root["report_commit"]==binding["original_report_commit"]
        assert root["original_complete_prefix"]=={k:binding["original_complete_prefix"][k] for k in ("blob","sha256","bytes")}
        assert root["receipt"]["sha256"]==pair["receipt_sha256"]
        assert root["source_object_raw_bytes"]==binding["raw_source_object_bytes"]
        assert [x["role"] for x in root["stage_results"]]==["build","replay","endpoint_audit"]
        for observed,wanted in zip(root["stage_results"],pair["stages"]):
            assert observed["exit_code"]==0 and observed["wall_timeout"] is False
            assert observed["log_sha256"]==wanted["log_sha256"]
        authority=root
    elif label=="Blocks":
        assert root["schema"]=="p196.actual196-fix03.root-original-blocks-admission.v1"
        assert root["status"]=="ROOT_ADMITTED_ORIGINAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT_PAIR"
        assert root["root_checks"]==62 and root["execution_here"]["original_rerun"]==0
        assert root["module"]==name
        original=root["original"]
        assert original["status"]=="completed" and original["conclusion"]=="success"
        assert original["source_commit"]==context["source_commit"]
        assert str(original["run_id"])==context["run_id"] and str(original["run_attempt"])==context["run_attempt"]=="1"
        assert original["report_commit"]==binding["original_report_commit"]
        assert root["original_compact"]=={k:binding["original_complete_prefix"][k] for k in ("blob","sha256","bytes")}
        assert root["original_target"]["sha256"]==pair["receipt_sha256"]
        for observed,wanted in zip(root["original_stage_triple"],pair["stages"]):
            assert observed["name"]==wanted["name"]
            assert observed["receipt"]["sha256"]==wanted["receipt_sha256"]
            assert observed["log"]["sha256"]==wanted["log_sha256"]
        assert len(root["original_stage_triple"])==3
        authority=root
    elif label=="NineRun":
        assert root["schema"]=="p196.actual196-a0-fix01.root-original-two-pair-admission.v1"
        assert root["status"]=="ADMITTED_ORIGINAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AXIOMS"
        assert root["checks"]==61 and root["all_checks_pass"] is True and root["no_original_rerun"] is True
        assert root["source_commit"]==context["source_commit"]
        assert str(root["original_run"])==context["run_id"] and str(root["original_attempt"])==context["run_attempt"]=="1"
        assert root["terminal_report"]==binding["original_report_commit"]
        authority=root["groups"]["a0_nine_run"];evidence=root["original_evidence"]["a0_nine_run"]
        assert authority["module"]==name and authority["imports"]==binding["imports"]
        assert evidence["prefix"]=={k:binding["original_complete_prefix"][k] for k in ("blob","sha256","bytes")}
        assert evidence["report_commit"]==binding["original_report_commit"]
        assert evidence["target_receipt"]["sha256"]==pair["receipt_sha256"]
        for observed,wanted in zip(evidence["stages"],pair["stages"]):
            assert observed["name"]==wanted["name"] and observed["exit_code"]==0
            assert observed["receipt"]["sha256"]==wanted["receipt_sha256"]
            assert observed["log"]["sha256"]==wanted["log_sha256"]
        assert len(evidence["stages"])==3
    elif label=="Predecessor":
        assert root["schema"]=="p196-history03-root-original-predecessor-admission-v1"
        assert root["status"]=="ADMITTED_ORIGINAL_STRICT_SAME_OBJECT_REPLAY_FOUR_PRINTS"
        assert root["module"]==name
        assert root["root_checks"]=={"data":50,"manual":4,"total":54,
            "raw_records":19,"raw_bytes":2021537}
        assert root["execution"]=={"new_proof_invocations":0,"new_replays":0,
            "old_object_decodes":0,"new_object_raw_verifications":1,"original_reruns":0}
        original=root["original"];evidence=root["evidence"]
        assert original["source_commit"]==context["source_commit"]
        assert str(original["run_id"])==context["run_id"]=="51943899069"
        assert str(original["attempt"])==context["run_attempt"]=="1"
        assert original["final_report"]==binding["original_report_commit"]
        assert original["whole_outcome"]=={"completed_pairs":1,"printed_endpoints":4,
            "failed_targets":["P196.Actual196AZeroInterior","P196.Actual196AZeroEarlierClock"],
            "blocked_targets":6,"conclusion":"failure"}
        assert evidence["compact"]=={k:binding["original_complete_prefix"][k] for k in ("blob","sha256","bytes")}
        assert evidence["raw_verification"]=={k:binding["original_record_text_authority"][k] for k in ("blob","sha256","bytes")}
        assert root["standard_axioms_only"]==["propext","Classical.choice","Quot.sound"]
        authority={**root,"axioms":{symbol:root["standard_axioms_only"] for symbol in root["endpoints"]}}
    else:
        assert label=="Interior"
        assert root["schema"]=="p196-history04-root-original-interior-admission-v1"
        assert root["status"]=="ADMITTED_ORIGINAL_STRICT_SAME_OBJECT_REPLAY_ONE_PRINT"
        assert root["module"]==name=="P196.Actual196AZeroInterior"
        assert root["root_checks"]=={"data":60,"manual":4,"total":64,
            "raw_records":19,"raw_bytes":3518022}
        assert root["execution"]=={"new_proof_invocations":0,"new_replays":0,
            "accepted_object_decodes":0,"new_object_raw_verifications":1,"original_reruns":0}
        original=root["original"];evidence=root["evidence"]
        assert original["source_commit"]==context["source_commit"]=="6c42b6163d302568337690a9561e3039c2762c28"
        assert str(original["run_id"])==context["run_id"]=="51953122505"
        assert str(original["attempt"])==context["run_attempt"]=="1"
        assert original["final_report"]==binding["original_report_commit"]=="18213047dfecce3a233f93c52a8df711b8e3f965"
        assert original["whole_outcome"]=={"completed_pairs":1,"printed_endpoints":1,
            "failed_targets":["P196.Actual196OverflowSkewNine","P196.Actual196AZeroEarlierClock",
                "P196.Actual196AZeroTagTwoFourteenInterface","P196.Actual196FourteenBackwardSelector"],
            "blocked_targets":8,"conclusion":"failure"}
        assert evidence["compact"]=={k:binding["original_complete_prefix"][k] for k in ("blob","sha256","bytes")}
        assert evidence["raw_verification"]=={k:binding["original_record_text_authority"][k] for k in ("blob","sha256","bytes")}
        assert root["future_input_union"]=={"unchanged_previous_pairs":140,"added_original_pairs":1,
            "total_pairs":141,"total_members":282,"raw_bytes":76662134}
        assert root["standard_axioms_only"]==["propext","Classical.choice","Quot.sound"]
        authority={**root,"axioms":{symbol:root["standard_axioms_only"] for symbol in root["endpoints"]}}
    assert authority["endpoints"]==pair["endpoints"] and authority["axioms"]==pair["axioms"]
    assert len(pair["endpoints"])==len(set(pair["endpoints"]))=={"Image":6,"Blocks":3,"NineRun":4,"Predecessor":4,"Interior":1}[label]
    assert set(pair["axioms"])==set(pair["endpoints"])
    assert all(set(values)<=set(("propext","Classical.choice","Quot.sound")) for values in pair["axioms"].values())
    for kind in ("source","object"):
        assert {k:authority[kind][k] for k in ("blob","sha256","bytes")}==binding["record_bindings"][kind]["raw"]
        assert pair[kind+"_sha256"]==authority[kind]["sha256"]
    if label in ("NineRun","Predecessor","Interior"):
        assert root["decimal196_resolved"] is False
    else:
        assert root["actual196_resolved"] is False

def collect_previous141_members(manifest,registry,get):
    INPUT_PAIRS=141;INPUT_MEMBERS=282;TOTAL_RAW_MEMBER_BYTES=76662134
    base=manifest["base136"]
    old_manifest=json.loads(get(base["manifest"]))
    old_registry=json.loads(get(base["registry"]))
    projection=json.loads(get(base["runtime_projection"]))
    metadata=json.loads(get(manifest["module_map"]))
    prior_manifest=json.loads(get(manifest["baseline140"]["manifest"]))
    prior_registry=json.loads(get(manifest["baseline140"]["registry"]))
    prior_metadata=json.loads(get(manifest["baseline140"]["module_map"]))
    actual_registry=json.loads(get(manifest["actual6_catalog"]["registry"]))
    actual_metadata=json.loads(get(manifest["actual6_catalog"]["metadata"]))
    assert old_manifest["schema"]=="p196.actual196-a0-historical136.restoration-manifest.v1"
    assert old_manifest["status"]=="DATA_ONLY_EXACT_HISTORICAL_DEPENDENCIES_NO_ACCEPTED_REBUILD"
    assert old_registry["schema"]=="p196.actual196-a0-historical136.accepted-registry.v1"
    assert old_manifest["registry"]==base["registry"]
    assert old_manifest["input_pairs"]==base["input_pairs"]==BASE_INPUT_PAIRS
    assert old_manifest["input_members"]==base["input_members"]==BASE_INPUT_MEMBERS
    assert old_manifest["input_raw_bytes"]==base["input_raw_bytes"]==BASE_TOTAL_RAW_MEMBER_BYTES
    assert old_manifest["accepted_project_edges"]==base["accepted_project_edges"]==226
    assert old_manifest["toolchain"]==manifest["toolchain"]==TOOLCHAIN
    assert old_manifest["transport_policy"]==manifest["transport_policy"]=={
        "name":"SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_ONLY",
        "elapsed_retry_budget_seconds":300,"maximum_retries":3,
        "shared_across_one_hydrate_invocation":True,"diagnostics_maximum":4}
    assert old_manifest["fetch_catalog"]==base["original_fetch_catalog"]==manifest["fetch_catalog"][:290]
    assert old_manifest["limits"]["exact_unique_fetch_blobs"]==base["exact_unique_fetch_blobs"]==290
    assert old_manifest["limits"]["total_exact_fetch_bytes"]==base["total_exact_fetch_bytes"]==34728737
    assert old_manifest["exporter04"]["original_authority"]["restoration_map"]==base["original39_restoration_map"]
    assert old_manifest["exporter04"]["original_authority"]["root_terminal_binding"]==base["original39_root_terminal_binding"]
    assert old_manifest["hydration_invoked"] is False
    assert all(value is True for value in old_manifest["requirements"].values())
    assert old_manifest["data_scope"]["historical_keys_replayed"] is False
    assert all(value is True for key,value in old_manifest["data_scope"].items() if key!="historical_keys_replayed")
    assert old_manifest["transport_partition"]=={"existing_exporter04":6,"original_recovery01":61,"original_recovery02":69}
    assert all(base[key] is True for key in (
        "registry_records_and_order_preserved","runtime_projection_records_and_order_preserved",
        "all_original_transport_records_unchanged"))
    assert prior_manifest["schema"]=="p196.actual196-a0-history140.restoration-manifest.v1"
    assert prior_manifest["status"]=="DATA_ONLY_EXACT_EXISTING_ACCEPTED_UNION_NO_REBUILD"
    assert prior_registry["schema"]=="p196.actual196-prefix-chain140.accepted-input-registry.v1"
    assert prior_registry["status"]=="EXACT_ROOT_ACCEPTED_INPUT_UNION_PENDING_RESTORATION_REVIEW"
    assert prior_registry["count"]==len(prior_registry["pairs"])==140
    assert prior_manifest["registry"]=={**manifest["baseline140"]["registry"],"mode":0o444}
    assert prior_manifest["module_map"]=={**manifest["baseline140"]["module_map"],"mode":0o444}
    assert prior_manifest["input_pairs"]==140 and prior_manifest["input_members"]==280
    assert prior_manifest["input_raw_bytes"]==73743076
    assert prior_manifest["fetch_catalog"]==manifest["fetch_catalog"][:304]
    assert prior_manifest["base136"]==base
    assert prior_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert prior_manifest["added_original_pairs"]==manifest["added_original_pairs"][:4]
    assert prior_manifest["transport_policy"]==manifest["transport_policy"]
    assert prior_manifest["topological_order"]==manifest["topological_order"][:140]
    assert all(manifest["baseline140"][key] is True for key in (
        "all140_registry_module_records_and_order_preserved",
        "all_original_base136_transports_and_four_original_pair_bindings_preserved"))
    assert prior_metadata["schema"]=="p196.actual196-prefix-chain140.accepted-module-metadata.v1"
    assert prior_metadata["status"]=="EXACT_ROOT_ACCEPTED_INPUT_UNION_PENDING_RESTORATION_REVIEW"
    assert prior_metadata["registry"]==prior_manifest["registry"]
    assert prior_metadata["counts"]=={"pairs":140,"members":280,"raw_member_bytes":73743076,
        "base_pairs":136,"base_members":272,"base_raw_bytes":66087263,
        "added_pairs":4,"added_members":8,"added_raw_bytes":7655813,"accepted_project_edges":231}
    assert prior_metadata["base136_registry"]==base["registry"]
    assert prior_metadata["base136_exact_runtime_projection"]==base["runtime_projection"]
    assert prior_metadata["all136_original_projection_records_and_order_unchanged"] is True
    assert prior_metadata["all_three_added_root_metadata_records_exact"] is True
    assert metadata["schema"]=="p196-actual196-a0-history05-input-metadata141-v1"
    assert metadata["status"]=="EXACT_ACCEPTED_141_PAIR_METADATA_NO_NEW_BINARY_DECODE"
    assert metadata["registry"]=={k:manifest["registry"][k] for k in ("blob","sha256","bytes")}
    assert metadata["counts"]=={"pairs":141,"members":282,"raw_member_bytes":76662134,
        "base_pairs":140,"base_members":280,"base_raw_bytes":73743076,
        "added_pairs":1,"added_members":2,"added_raw_bytes":2919058,"accepted_project_edges":233}
    assert metadata["original140_metadata"]==manifest["baseline140"]["module_map"]
    assert metadata["original140_registry"]==registry["base140_registry"]==manifest["baseline140"]["registry"]
    assert metadata["all140_original_metadata_records_and_order_unchanged"] is True
    assert registry["all140_original_records_and_order_unchanged"] is True
    assert metadata["added_module"]=="P196.Actual196AZeroInterior"
    assert registry["only_added_modules"]==[metadata["added_module"]]
    assert metadata["new_original_interior_root_record_exact"] is True
    assert registry["pairs"][:140]==prior_registry["pairs"]
    assert list(metadata["modules"])[:140]==list(prior_metadata["modules"])
    assert len(prior_metadata["modules"])==140
    assert all(metadata["modules"][name]==row for name,row in prior_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:231]==prior_metadata["accepted_project_edges"]
    assert actual_registry["schema"]=="p196.actual196-foundation-and-five-results6.accepted-registry.v1"
    assert actual_registry["count"]==len(actual_registry["pairs"])==6
    assert actual_metadata["schema"]=="p196.actual196-accepted6.source-object-metadata.v1"
    assert actual_metadata["status"]=="ROOT_ACCEPTED_ORIGINAL_PAIRS_CATALOG_WITH_EXPLICIT_EXTERNAL_DEPENDENCIES"
    assert actual_metadata["count"]==len(actual_metadata["modules"])==6
    assert actual_metadata["registry"]=={k:manifest["actual6_catalog"]["registry"][k] for k in ("blob","sha256","bytes")}
    names=manifest["topological_order"]
    added=manifest["added_original_pairs"]
    added_names=["P196.Actual196OverflowImage","P196.Actual196OverflowBlocks","P196.Actual196AZeroNineRun",
        "P196.Actual196OverflowPredecessor","P196.Actual196AZeroInterior"]
    assert [row["label"] for row in added]==["Image","Blocks","NineRun","Predecessor","Interior"]
    assert [row["module"] for row in added]==added_names
    assert manifest["actual6_catalog"]["selected_modules"]==added_names[:3]
    assert len(added)==5
    assert prior_metadata["original139_metadata"]==manifest["baseline139"]["module_map"]
    assert prior_registry["original139_registry"]==manifest["baseline139"]["registry"]
    assert prior_metadata["all139_original_metadata_records_and_order_unchanged"] is True
    assert prior_registry["all139_original_records_and_order_unchanged"] is True
    assert prior_metadata["new_original_predecessor_root_record_exact"] is True
    assert manifest["actual6_catalog"]["standalone_six_input_closure_claimed"] is False
    omitted=["P196.Actual196OverflowEarlier121","P196.Actual196AZeroMinimum"]
    assert manifest["actual6_catalog"]["excluded_result_modules"]==prior_registry["omitted_result_modules"]==omitted
    assert all(name not in names for name in omitted)
    assert names==[row["module"] for row in registry["pairs"]]
    assert names==old_manifest["topological_order"]+added_names
    assert registry["pairs"][:BASE_INPUT_PAIRS]==old_registry["pairs"]
    assert registry["pairs"][BASE_INPUT_PAIRS:]==[row["registry_pair"] for row in added]
    assert prior_registry["base136_records_and_order_unchanged"] is True
    assert len(projection)==BASE_INPUT_PAIRS
    assert list(metadata["modules"])==list(projection)+added_names
    assert all(metadata["modules"][name]==row for name,row in projection.items())
    assert set(projection)==set(old_manifest["topological_order"])
    actual_pairs={row["module"]:row for row in actual_registry["pairs"]}
    for row in added:
        name=row["module"]
        if row["label"]=="Interior":
            assert name=="P196.Actual196AZeroInterior"
            assert name not in actual_pairs
            assert row["accepted_metadata_record"]==metadata["modules"][name]
            assert metadata["interior_root_admission"]=={k:row["root_admission"][k] for k in ("blob","sha256","bytes")}
            assert metadata["interior_raw_authority"]=={k:row["original_record_text_authority"][k] for k in ("blob","sha256","bytes")}
            assert registry["root_admissions"]==[row["accepted_metadata_record"]["root_admission"]]
        elif row["label"]=="Predecessor":
            assert name=="P196.Actual196OverflowPredecessor"
            assert name not in actual_pairs
            assert row["accepted_metadata_record"]==metadata["modules"][name]
            assert prior_metadata["predecessor_root_admission"]=={k:row["root_admission"][k] for k in ("blob","sha256","bytes")}
            assert prior_metadata["predecessor_raw_authority"]=={k:row["original_record_text_authority"][k] for k in ("blob","sha256","bytes")}
        else:
            assert row["registry_pair"]==actual_pairs[name]
            assert row["accepted_metadata_record"]==actual_metadata["modules"][name]==metadata["modules"][name]
        assert row["accepted_metadata_record"]["root_admission"]=={k:row["root_admission"][k] for k in ("blob","sha256","bytes")}
        if row["label"]!="Interior":
            assert prior_registry["root_admissions"][name]==row["accepted_metadata_record"]["root_admission"]
    bodies,pins,base_expected,fingerprints,archive_evidence=collect_base_members(old_manifest,old_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==BASE_INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==BASE_TOTAL_RAW_MEMBER_BYTES
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    original_verification=[]
    for binding in added:
        name=binding["module"];label=binding["label"]
        context=binding["original_context"];pair=binding["original_complete_pair"]
        root=json.loads(get(binding["root_admission"]))
        validate_added_root_authority(binding,root)
        packet=json.loads(get(binding["packet"]))
        expected_packet_schema=("p196.actual196-a0-history141.original-pair-portable.v1" if label=="Interior" else
            "p196.actual196-a0-history140.original-pair-portable.v1" if label=="Predecessor"
            else "p196.actual196-a0-history139.original-pair-portable.v1")
        assert packet["schema"]==expected_packet_schema
        assert packet["status"]=="COPIED_ORIGINAL_COMPRESSED_RECORD_TEXTS_NO_RAW_REDECODE"
        assert packet["module"]==name and packet["original_complete_prefix"]==binding["original_complete_prefix"]
        assert packet["original_context"]==context and packet["original_complete_pair"]==pair
        assert packet["root_admission"]==binding["root_admission"]
        assert packet["record_count"]==len(packet["records"])==2
        assert packet["raw_source_object_bytes"]==binding["raw_source_object_bytes"]
        assert packet["compressed_data_texts_preserved"] is True
        assert packet["source_object_raw_bytes_decoded_here"]==0
        assert packet["proof_invocations"]==packet["accepted_rebuilds"]==packet["new_admissions"]==0
        assert binding["preparation_raw_decode"] is False
        assert context["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
        assert context["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
        assert context["captured_complete_targets"]==[name] and context["original_completed_targets"]==[name]
        assert context["captured_endpoint_count"]=={"Image":6,"Blocks":3,"NineRun":4,"Predecessor":4,"Interior":1}[label]
        assert context["accepted_input_count"]=={"Image":1,"Blocks":2,"NineRun":136,"Predecessor":139,"Interior":140}[label]
        assert context["accepted_dependency_payloads_embedded"] is False and context["acceptance_claimed"] is False
        assert context["original_master_was_not_rewritten"] is True
        assert context["terminal_or_missing_outcomes_were_not_synthesized"] is True
        assert context["run_attempt"]=="1" and context["unaccepted_object_inventory"]=={}
        assert pair["module"]==name and pair["index"]==0 and pair["receipt_path"]=="gate/target-0.json"
        if label in ("Image","Predecessor","Interior"):
            assert context["original_master_status"]=="failed" and context["original_process_returncode"]==1
            expected_blocked=(["P196.Actual196OverflowBlocks"] if label=="Image" else
                ["P196.Actual196AZeroFirstOddNine","P196.Actual196AZeroAlternatingRise",
                 "P196.Actual196AZeroOnsetTenExclusion","P196.Actual196AZeroOnsetTwelveExclusion"] if label=="Interior" else
                ["P196.Actual196OverflowSkewNine","P196.Actual196AZeroFirstOddNine",
                 "P196.Actual196AZeroAlternatingRise","P196.Actual196AZeroOnsetTenExclusion",
                 "P196.Actual196AZeroOnsetTwelveExclusion"])
            assert context["original_blocked_targets"]==expected_blocked
        else:
            assert context["original_master_status"]=="passed" and context["original_process_returncode"]==0
            assert context["original_blocked_targets"] is None
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            record=packet["records"][kind];selected=binding["record_bindings"][kind]
            assert {k:v for k,v in record.items() if k!="raw_record_text"}==selected
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==rel and selected["original_path"]=="gate/payload/"+rel
            assert pair[kind+"_path"]==selected["original_path"]
            assert selected["encoding"]=="zlib+base64"
            assert type(record["raw_record_text"]) is str
            record_text=record["raw_record_text"].encode("utf-8")
            check_pin(record_text,selected["record_text"])
            encoded=json.loads(record_text)
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]
            assert len(encoded["data"])==selected["compressed_base64_characters"]
            assert digest(encoded["data"].encode("utf-8"))==selected["compressed_base64_text_sha256"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body))
            assert rel not in bodies and rel not in pins
            assert binding["accepted_metadata_record"][kind]==rel
            assert binding["accepted_metadata_record"][kind+"_sha256"]==digest(body)
            assert binding["accepted_metadata_record"][kind+"_bytes"]==len(body)
            assert {k:binding["accepted_metadata_record"][kind+"_record"][k] for k in ("blob","sha256","bytes")}==selected["raw"]
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[binding["record_bindings"]["source"]["destination"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==binding["accepted_metadata_record"]["imports"]
        original_verification.append({"module":name,"root_admission":binding["root_admission"],
            "original_complete_prefix":binding["original_complete_prefix"],"original_context":context,
            "original_complete_pair":pair,"packet":binding["packet"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"record_texts_preserved":True,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    modules=metadata["modules"];position={name:index for index,name in enumerate(names)}
    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)
    edges=[]
    for name in names:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==233
    assert sorted((x["from"],x["to"]) for x in edges)==sorted((x["from"],x["to"]) for x in metadata["accepted_project_edges"])
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==1289286
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==75372848
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def validate_history05_root_authority(binding,root,raw_authority):
    name=binding["module"];context=binding["original_context"];pair=binding["original_complete_pair"]
    assert root["schema"]==binding["root_admission_schema"]=="p196.history05.root-original-four-pair-admission.v1"
    assert root["status"]==binding["root_admission_status"]=="ACCEPTED_FOUR_ORIGINAL_COMPLETE_PAIRS"
    assert root["reviewer"]=="/root" and root["checks_count"]==len(root["checks"])==32
    assert all(row["pass"] is True for row in root["checks"])
    assert root["run"]=={"id":51965485055,"attempt":1,
        "source_commit":"493be385f05b19468ff0325c25e9a576e981cec4",
        "terminal_commit":"35d863bfc49d3adb20f42ce9355e041a13e831a3","whole_outcome":"FAILURE"}
    assert root["totals"]=={"new_pairs":4,"endpoints":8,"source_bytes":26088,
        "object_bytes":2541288,"combined_bytes":2567376}
    assert root["future_union"]=={"pairs":145,"files":290,"raw_bytes":79229510,
        "metadata_preparation":"orbit_route","acceptance_of_other_modules":False}
    assert root["source_mathematics_reviews_repeated"]==root["original_runs_repeated"]==0
    assert root["accepted_old_binary_reaudits"]==root["new_proof_invocations"]==0
    assert root["actual196_resolved"] is False
    ordered=["P196.Actual196AZeroTagTwoFourteenInterface","P196.Actual196SmallPairPredecessors",
        "P196.Actual196TagTwoLastPairPredecessors","P196.Actual196OverflowSkewNine"]
    labels=["FourteenInterface","SmallPair","LastPair","SkewNine"]
    assert [row["module"] for row in root["records"]]==ordered
    position=labels.index(binding["label"]);authority=root["records"][position]
    assert authority["module"]==name==ordered[position]
    assert authority["accepted_status"]=="ACCEPTED_STRICT_COMPILED_ORIGINAL_OBJECT_REPLAYED_IMPORTED_AXIOMS_CHECKED"
    index=[0,1,2,0][position];group="positive_a0" if position<3 else "history"
    report="8ee1ac99bf94ef495c138d51a551555ff97f1a14" if position<3 else root["run"]["terminal_commit"]
    assert authority["index"]==binding["original_group_index"]==pair["index"]==index
    assert authority["group"]==binding["original_group"]==context["group"]==group
    assert authority["run_id"]==root["run"]["id"] and authority["attempt"]==1
    assert authority["source_commit"]==context["source_commit"]==root["run"]["source_commit"]
    assert authority["report_commit"]==binding["original_report_commit"]==report
    assert authority["final_report_commit"]==binding["original_terminal_report_commit"]==root["run"]["terminal_commit"]
    assert authority["metadata_binding"]==binding["original_metadata_binding"]
    assert authority["source_plan"]["sha256"]==context["source_plan_sha256"]
    assert authority["imports"]==binding["imports"]
    assert authority["endpoints"]==pair["endpoints"] and authority["axioms"]==pair["axioms"]
    assert len(pair["endpoints"])==len(set(pair["endpoints"]))==[2,3,2,1][position]
    assert set(pair["axioms"])==set(pair["endpoints"])
    assert all(set(values)<=set(("propext","Classical.choice","Quot.sound")) for values in pair["axioms"].values())
    assert pair["module"]==name and pair["receipt_path"]=="gate/target-"+str(index)+".json"
    assert authority["target_receipt"]["sha256"]==pair["receipt_sha256"]
    names=["strict-build-","official-same-object-replay-","audit-imported-endpoints-"]
    stage_keys=["strict_build","replay","endpoint_audit"]
    assert len(pair["stages"])==3
    for prefix,key,stage in zip(names,stage_keys,pair["stages"]):
        assert stage["name"]==prefix+str(index) and stage["exit_code"]==0
        assert authority[key]["sha256"]==stage["receipt_sha256"]
    assert authority["encoded_locator"]["packet"]==binding["original_complete_prefix"]
    assert authority["encoded_locator"]["receipt_path"]==pair["receipt_path"]
    assert authority["root_sole_raw_authority"]==binding["original_record_text_authority"]
    assert root["raw_authorities"][0 if position<3 else 1]==binding["original_record_text_authority"]
    expected_raw_schema=("p196.history05.positive-root-sole-raw-original-verification.v1" if position<3
        else "p196.history05.history-root-sole-raw-original-verification.v1")
    assert raw_authority["schema"]==expected_raw_schema
    assert raw_authority["status"]=="PASS_NEW_RAW_BYTES_METADATA_REVIEW_PENDING"
    assert raw_authority["source_commit"]==root["run"]["source_commit"] and raw_authority["attempt"]==1
    if position<3:
        assert raw_authority["run_id"]==51965485055 and raw_authority["original_report_commit"]==report
        assert len(raw_authority["records"])==3 and raw_authority["summary"]["checks"]==48
        raw_record=raw_authority["records"][position]
    else:
        assert raw_authority["run"]==51965485055 and raw_authority["report_commit"]==report
        assert len(raw_authority["records"])==1 and raw_authority["summary"]["checks"]==29
        raw_record=raw_authority["records"][0]
    assert raw_authority["summary"]["accepted_old_binary_decompressions"]==0
    assert raw_authority["summary"]["proof_invocations"]==0
    assert raw_record["module"]==name and raw_record["index"]==index
    assert raw_record["endpoints"]==pair["endpoints"] and raw_record["axioms"]==pair["axioms"]
    for kind in ("source","object"):
        selected=binding["record_bindings"][kind]
        assert authority[kind]==raw_record[kind]==selected["raw"]
        assert pair[kind+"_sha256"]==authority[kind]["sha256"]
        assert pair[kind+"_path"]==authority["encoded_locator"][kind+"_path"]==selected["original_path"]
    assert context["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert context["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert context["run_id"]=="51965485055" and context["run_attempt"]=="1"
    assert context["original_master_status"]=="failed" and context["original_process_returncode"]==1
    completed=ordered[:3] if position<3 else ordered[3:]
    assert context["original_completed_targets"]==context["captured_complete_targets"]==completed
    assert context["captured_endpoint_count"]==(7 if position<3 else 1)
    assert len(context["original_blocked_targets"])==(26 if position<3 else 3)
    assert context["accepted_input_count"]==141
    assert context["accepted_dependency_payloads_embedded"] is False and context["acceptance_claimed"] is False
    assert context["original_master_was_not_rewritten"] is True
    assert context["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert context["unaccepted_object_inventory"]=={}
    return authority

def collect_previous145_members(manifest,registry,get):
    INPUT_PAIRS=145;INPUT_MEMBERS=290;TOTAL_RAW_MEMBER_BYTES=79229510
    baseline=manifest["baseline141"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    root=json.loads(get(manifest["history05_original_authority"]["root_admission"]))
    evidence=json.loads(get(manifest["history05_original_authority"]["independent_metadata_review"]))
    raw_authorities=[json.loads(get(pin)) for pin in manifest["history05_original_authority"]["root_raw_authorities"]]
    assert all(baseline[key] is True for key in (
        "all141_registry_module_records_and_order_preserved",
        "all309_fetch_identities_and_order_preserved","all_five_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-a0-history141.restoration-manifest.v1"
    assert previous_manifest["registry"]=={**baseline["registry"],"mode":0o444}
    assert previous_manifest["module_map"]=={**baseline["module_map"],"mode":0o444}
    assert previous_manifest["input_pairs"]==141 and previous_manifest["input_members"]==282
    assert previous_manifest["input_raw_bytes"]==76662134
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:309]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:5]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:141]
    assert previous_registry["schema"]=="p196-actual196-a0-history05-input-registry141-v1"
    assert previous_registry["status"]=="EXACT_ACCEPTED_INPUT_UNION_140_PLUS_ORIGINAL_INTERIOR"
    assert previous_registry["count"]==len(previous_registry["pairs"])==141
    assert registry["base141_registry"]==metadata["original141_registry"]==baseline["registry"]
    assert metadata["original141_metadata"]==baseline["module_map"]
    assert registry["pairs"][:141]==previous_registry["pairs"]
    assert registry["all141_original_records_and_order_unchanged"] is True
    assert metadata["all141_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all233_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:141]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:233]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="p196-actual196-a0-history06-input-metadata145-v1"
    assert metadata["status"]=="EXACT_ACCEPTED_145_PAIR_METADATA_NO_NEW_BINARY_DECODE"
    assert metadata["registry"]=={k:manifest["registry"][k] for k in ("blob","sha256","bytes")}
    assert metadata["counts"]=={"pairs":145,"members":290,"raw_member_bytes":79229510,
        "base_pairs":141,"base_members":282,"base_raw_bytes":76662134,
        "added_pairs":4,"added_members":8,"added_raw_bytes":2567376,"accepted_project_edges":237}
    root_pin=manifest["history05_original_authority"]["root_admission"]
    assert registry["root_admission"]==metadata["root_admission"]==root_pin
    assert root["prior_fixed_inputs"]=={"pairs":141,"registry":baseline["registry"],"metadata":baseline["module_map"]}
    assert root["metadata_review"]==manifest["history05_original_authority"]["independent_metadata_review"]
    assert root["raw_authorities"]==manifest["history05_original_authority"]["root_raw_authorities"]
    assert evidence["schema"]=="p196.history05.original-independent-metadata-review.v1"
    assert evidence["status"]=="PASS_ORIGINAL_METADATA_ROOT_ADMISSION_PENDING" and evidence["checks"]==7989
    assert evidence["source_commit"]==root["run"]["source_commit"]
    assert evidence["original_run"]==51965485055 and evidence["original_attempt"]==1
    assert evidence["terminal_report"]==root["run"]["terminal_commit"]
    assert evidence["original_whole_outcome"]=="FAILURE"
    added=manifest["added_original_pairs"][5:]
    assert len(manifest["added_original_pairs"])==9 and len(added)==4
    assert [row["label"] for row in added]==["FourteenInterface","SmallPair","LastPair","SkewNine"]
    assert [row["module"] for row in added]==registry["only_added_modules"]==metadata["only_added_modules"]
    assert registry["pairs"][141:]==[row["registry_pair"] for row in added]
    assert list(metadata["modules"])[141:]==[row["module"] for row in added]
    assert manifest["topological_order"]==[row["module"] for row in registry["pairs"]]
    for binding in added:
        name=binding["module"]
        assert binding["accepted_metadata_record"]==metadata["modules"][name]
        assert binding["root_admission"]==metadata["modules"][name]["root_admission"]==root_pin
        assert metadata["modules"][name]["status"]=="ROOT_ACCEPTED_ORIGINAL_HISTORY05_STRICT_REPLAY_AXIOM_AUDIT_PAIR"
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous141_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==282
    assert sum(map(len,bodies.values()))==76662134
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for i,binding in enumerate(added):
        name=binding["module"];context=binding["original_context"];pair=binding["original_complete_pair"]
        authority=validate_history05_root_authority(binding,root,raw_authorities[0 if i<3 else 1])
        packet=json.loads(get(binding["packet"]))
        assert packet["schema"]=="p196.actual196-a0-history145.original-pair-portable.v1"
        assert packet["status"]=="COPIED_ORIGINAL_COMPRESSED_RECORD_TEXTS_NO_RAW_REDECODE"
        assert packet["module"]==name and packet["group"]==binding["original_group"]
        assert packet["original_complete_prefix"]==binding["original_complete_prefix"]
        assert packet["original_context"]==context and packet["original_complete_pair"]==pair
        assert packet["root_admission"]==binding["root_admission"]
        assert packet["independent_original_metadata_review"]==root["metadata_review"]
        assert packet["record_count"]==len(packet["records"])==2
        assert packet["raw_source_object_bytes"]==binding["raw_source_object_bytes"]
        assert packet["compressed_data_texts_preserved"] is True and packet["source_object_raw_bytes_decoded_here"]==0
        assert packet["proof_invocations"]==packet["accepted_rebuilds"]==packet["new_admissions"]==0
        assert binding["preparation_raw_decode"] is False
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            record=packet["records"][kind];selected=binding["record_bindings"][kind]
            assert {k:v for k,v in record.items() if k!="raw_record_text"}==selected
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==rel and selected["original_path"]=="gate/payload/"+rel
            assert pair[kind+"_path"]==selected["original_path"] and selected["encoding"]=="zlib+base64"
            assert type(record["raw_record_text"]) is str
            record_text=record["raw_record_text"].encode("utf-8")
            check_pin(record_text,selected["record_text"])
            encoded=json.loads(record_text)
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]
            assert len(encoded["data"])==selected["compressed_base64_characters"]
            assert digest(encoded["data"].encode("utf-8"))==selected["compressed_base64_text_sha256"]
            canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            assert digest(canonical)==authority["encoded_locator"][kind+"_record_sha256"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body))
            assert rel not in bodies and rel not in pins
            assert binding["accepted_metadata_record"][kind]==rel
            assert binding["accepted_metadata_record"][kind+"_sha256"]==digest(body)
            assert binding["accepted_metadata_record"][kind+"_bytes"]==len(body)
            assert {k:binding["accepted_metadata_record"][kind+"_record"][k] for k in ("blob","sha256","bytes")}==selected["raw"]
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[binding["record_bindings"]["source"]["destination"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==binding["accepted_metadata_record"]["imports"]
        original_verification.append({"module":name,"root_admission":binding["root_admission"],
            "original_complete_prefix":binding["original_complete_prefix"],"original_context":context,
            "original_complete_pair":pair,"packet":binding["packet"],"root_raw_authority":binding["original_record_text_authority"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"record_texts_preserved":True,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    modules=metadata["modules"];names=manifest["topological_order"];position={name:i for i,name in enumerate(names)}
    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)
    edges=[]
    for name in names:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==237
    assert sorted((x["from"],x["to"]) for x in edges)==sorted((x["from"],x["to"]) for x in metadata["accepted_project_edges"])
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==1315374
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==77914136
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def validate_history07_r5_authority(binding,admission,evidence,raw_authority,target_binding):
    ordered=[
        "P196.Actual196AZeroTagTwoFourteenPhysical",
        "P196.Actual196BSourceHistory",
        "P196.Actual196BEighteenTwoPredecessors",
        "P196.Actual196AZeroFirstOddNine",
        "P196.Actual196NongrowthTwoSevenRestriction"]
    name=binding["module"];position=ordered.index(name)
    group="a0_and_b" if position<3 else ("history" if position==3 else "nongrowth")
    index=position if position<3 else 0
    report=["9d3c048792414bd7199a7986cfa4c4ff7b10cf32",
        "84351f9cf3132bc6193f0a4c7c658628b88fbcd8",
        "d8046a904c7ced9fbdcc9a09f6471e7cce214d06"][0 if position<3 else position-2]
    context=binding["original_context"];pair=binding["original_complete_pair"]
    assert admission["schema"]=="p196.actual196.history07.r5.five-pair-original-admission.v1"
    assert admission["status"]=="ADMITTED_EXACTLY_FIVE_ORIGINAL_COMPLETE_PAIRS"
    assert admission["original_run_id"]==52004214516 and admission["run_attempt"]==1
    assert admission["original_source_commit"]=="52516729d3b42d25de35170bb3d1b935a0be99c4"
    assert admission["terminal_report_commit"]=="d8046a904c7ced9fbdcc9a09f6471e7cce214d06"
    assert admission["original_whole_run_conclusion"]=="failure"
    assert admission["base_pairs"]==145 and admission["base_members"]==290
    assert admission["base_raw_bytes"]==79229510
    assert admission["added_pairs"]==5 and admission["added_members"]==10
    assert admission["added_source_bytes"]==74219 and admission["added_object_bytes"]==8925072
    assert admission["added_raw_bytes"]==8999291
    assert admission["result_pairs"]==150 and admission["result_members"]==300
    assert admission["result_raw_bytes"]==88228801 and admission["endpoint_count"]==14
    assert admission["all145_prior_records_and_order_preserved"] is True
    assert all(admission[key]==0 for key in ("accepted_proof_rebuilds","accepted_binary_decodes",
        "original_attempt_reruns","new_gate_invocations"))
    assert [row["module"] for row in admission["pairs"]]==ordered
    authority=admission["pairs"][position]
    assert authority["module"]==name and authority["group"]==group
    assert authority["original_target_binding"]==binding["original_metadata_binding"]
    assert authority["raw_authority"]==binding["original_record_text_authority"]
    assert evidence["schema"]=="p196.history07.r5.original-complete-independent-review.v1"
    assert evidence["status"]=="PASS_ORIGINAL_FIVE_COMPLETE_PAIRS_ONLY"
    assert evidence["counts"]["independent_data_checks"]==8537
    assert evidence["counts"]["manual_source_scope_dispositions"]==12
    assert evidence["counts"]["total"]==8549 and evidence["counts"]["failed_checks"]==0
    assert evidence["counts"]["complete_pairs"]==5 and evidence["counts"]["printed_endpoints"]==14
    assert evidence["counts"]["failed_targets"]==2 and evidence["counts"]["blocked_targets"]==29
    assert evidence["original"]["run_id"]==52004214516 and evidence["original"]["attempt"]==1
    assert evidence["original"]["source_commit"]==admission["original_source_commit"]
    assert evidence["original"]["reports"][-1]==admission["terminal_report_commit"]
    assert evidence["original"]["whole_run_conclusion"]=="failure"
    assert evidence["bindings"][position]=={"module":name,"pin":binding["original_metadata_binding"]}
    assert target_binding["schema"]=="p196.history07.r5.original-target-binding.v1"
    assert target_binding["status"]=="ORIGINAL_STRICT_REPLAY_IMPORTED_AXIOM_TRIPLE_VERIFIED"
    assert target_binding["module"]==name and target_binding["group"]==group
    assert target_binding["index"]==index
    assert target_binding["original_run"]==52004214516 and target_binding["run_attempt"]==1
    assert target_binding["source_commit"]==admission["original_source_commit"]
    assert target_binding["terminal_report"]==admission["terminal_report_commit"]
    assert target_binding["whole_run_conclusion"]=="failure"
    assert target_binding["original_report"]==binding["original_report_commit"]==report
    assert target_binding["original_prefix"]==binding["original_complete_prefix"]
    assert target_binding["raw_authority"]==binding["original_record_text_authority"]
    assert target_binding["receipt"]==authority["receipt"]
    assert target_binding["source_unchanged"] is True
    assert target_binding["object_unchanged_after_replay"] is True
    assert target_binding["accepted_input_objects_rebuilt"] is False
    assert target_binding["proof_invocations_by_reviewer"]==target_binding["binary_redecodes"]==0
    assert pair["module"]==name and pair["index"]==index
    assert pair["endpoints"]==authority["endpoints"]==target_binding["endpoints"]
    assert pair["axioms"]==authority["axioms"]==target_binding["axioms"]
    assert set(pair["axioms"])==set(pair["endpoints"])
    assert all(set(values)<={"propext","Classical.choice","Quot.sound"}
        for values in pair["axioms"].values())
    expected_stages=["strict-build-"+str(index),"official-same-object-replay-"+str(index),
        "audit-imported-endpoints-"+str(index)]
    assert [row["name"] for row in pair["stages"]]==expected_stages
    assert [row["name"] for row in target_binding["stages"]]==expected_stages
    for old_stage,checked in zip(pair["stages"],target_binding["stages"]):
        assert old_stage["exit_code"]==checked["exit_code"]==0
        assert checked["wall_timeout"] is False
        assert old_stage["receipt_sha256"]==checked["receipt"]["sha256"]
        assert old_stage["log_sha256"]==checked["log"]["sha256"]
    assert pair["receipt_sha256"]==target_binding["receipt"]["sha256"]
    assert raw_authority["schema"]==("P196.History07R5.OriginalA0Prefix.RawAuthority.v1" if position<3
        else "P196.History07R5.OriginalCompletePrefix.RawAuthority.v1")
    assert raw_authority["status"]==("PASS_ONCE_ORIGINAL_RAW_BINDING_NO_ADMISSION" if position<3
        else "PASS_ORIGINAL_BYTES_BOUND_ADMISSION_PENDING")
    assert raw_authority["run_id"]==52004214516 and raw_authority["run_attempt"]==1
    assert raw_authority["source_commit"]==admission["original_source_commit"]
    assert raw_authority["report_commit"]==report and raw_authority["group"]==group
    assert raw_authority["prefix"]==binding["original_complete_prefix"]
    assert raw_authority["old_objects_decoded"]==raw_authority["proof_invocations"]==0
    original_records={row["path"]:row for row in raw_authority["records"]}
    assert len(original_records)==len(raw_authority["records"])
    for kind in ("source","object"):
        selected=binding["record_bindings"][kind];locator=authority[kind+"_encoded_locator"]
        assert authority[kind]==target_binding[kind]==selected["raw"]
        assert pair[kind+"_sha256"]==selected["raw"]["sha256"]
        assert pair[kind+"_path"]==selected["original_path"]
        assert locator["packet"]==binding["original_complete_prefix"]
        assert locator["key"]==selected["original_path"]
        assert locator["encoded_data_sha256"]==selected["compressed_base64_text_sha256"]
        observed=original_records[selected["original_path"]]
        assert observed["pin"]==selected["raw"]
        assert observed["encoded_data_sha256"]==selected["compressed_base64_text_sha256"]
        assert observed["encoded_characters"]==selected["compressed_base64_characters"]
        assert observed["packet_pin"]==binding["original_complete_prefix"]
        assert observed["record_key"]==selected["original_path"]
        assert observed["binary"] is (kind=="object")
    assert context["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert context["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert context["source_commit"]==admission["original_source_commit"]
    assert context["run_id"]=="52004214516" and context["run_attempt"]=="1"
    assert context["group"]==binding["original_group"]==group
    completed=ordered[:3] if position<3 else [ordered[position]]
    assert context["original_completed_targets"]==context["captured_complete_targets"]==completed
    assert context["captured_endpoint_count"]==(9 if position<3 else (3 if position==3 else 2))
    assert context["original_master_status"]==("passed" if position==4 else "failed")
    assert context["original_process_returncode"]==(0 if position==4 else 1)
    assert len(context["original_blocked_targets"] or [])==(27 if position<3 else (2 if position==3 else 0))
    assert context["accepted_input_count"]==145
    assert context["accepted_dependency_payloads_embedded"] is False
    assert context["acceptance_claimed"] is False
    assert context["original_master_was_not_rewritten"] is True
    assert context["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert context["unaccepted_object_inventory"]=={}
    return authority

def collect_previous150_members(manifest,registry,get):
    INPUT_PAIRS=150
    INPUT_MEMBERS=300
    TOTAL_RAW_MEMBER_BYTES=88228801
    baseline=manifest["baseline145"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["history07_r5_original_authority"]
    admission=json.loads(get(authority["admission"]))
    evidence=json.loads(get(authority["independent_evidence"]))
    qualification=json.loads(get(authority["capture_narrative_qualification"]))
    raw_authorities=[json.loads(get(pin)) for pin in authority["raw_authorities"]]
    assert all(baseline[key] is True for key in (
        "all145_registry_module_records_and_order_preserved",
        "all320_fetch_identities_and_order_preserved","all_nine_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-a0-history145.restoration-manifest.v1"
    assert previous_manifest["registry"]=={**baseline["registry"],"mode":0o444}
    assert previous_manifest["module_map"]=={**baseline["module_map"],"mode":0o444}
    assert previous_manifest["input_pairs"]==145 and previous_manifest["input_members"]==290
    assert previous_manifest["input_raw_bytes"]==79229510
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:320]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:9]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:145]
    assert previous_registry["schema"]=="p196-actual196-a0-history06-input-registry145-v1"
    assert previous_registry["status"]=="EXACT_ACCEPTED_INPUT_UNION_141_PLUS_FOUR_ORIGINAL_HISTORY05_PAIRS"
    assert previous_registry["count"]==len(previous_registry["pairs"])==145
    assert registry["base145_registry"]==metadata["original145_registry"]==baseline["registry"]
    assert metadata["original145_metadata"]==baseline["module_map"]
    assert registry["pairs"][:145]==previous_registry["pairs"]
    assert registry["all145_original_records_and_order_unchanged"] is True
    assert metadata["all145_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all237_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:145]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:237]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="p196-actual196-a0-history07-r6-input-metadata150-v1"
    assert metadata["status"]=="EXACT_ACCEPTED_150_PAIR_METADATA_NO_NEW_BINARY_DECODE"
    assert metadata["registry"]=={k:manifest["registry"][k] for k in ("blob","sha256","bytes")}
    assert metadata["counts"]=={"pairs":150,"members":300,"raw_member_bytes":88228801,
        "base_pairs":145,"base_members":290,"base_raw_bytes":79229510,
        "added_pairs":5,"added_members":10,"added_raw_bytes":8999291,"accepted_project_edges":247}
    admission_pin=authority["admission"]
    assert registry["original_admission"]==metadata["original_admission"]==admission_pin
    assert admission["base_registry"]==baseline["registry"]
    assert admission["base_metadata"]==baseline["module_map"]
    assert admission["original_evidence_review"]==authority["independent_evidence"]
    assert admission["original_raw_authorities"]==authority["raw_authorities"]
    assert evidence["original_raw_authorities"]==authority["raw_authorities"]
    assert registry["independent_original_evidence"]==metadata["independent_original_evidence"]==authority["independent_evidence"]
    assert registry["original_evidence_qualification"]==metadata["original_evidence_qualification"]==authority["capture_narrative_qualification"]
    assert qualification["schema"]=="p196.history07.r5.original-review-capture-narrative-correction.v1"
    assert qualification["status"]=="NARRATIVE_CORRECTION_NO_EVIDENCE_OR_ADMISSION_CHANGE"
    assert qualification["original_review"]==authority["independent_evidence"]
    assert qualification["original_admission"]==admission_pin
    assert qualification["all_five_admissions_unchanged"] is True
    assert qualification["object_redecodes"]==qualification["proof_invocations"]==0
    assert qualification["counts_unchanged"]["source_controls"]==529
    assert qualification["counts_unchanged"]["captured_controls_per_group"]==527
    added=manifest["added_original_pairs"][9:]
    assert len(manifest["added_original_pairs"])==14 and len(added)==5
    assert [row["label"] for row in added]==[
        "Physical","BSourceHistory","BEighteenPredecessors","FirstOddNine","NongrowthTwoSeven"]
    assert [row["module"] for row in added]==registry["only_added_modules"]==metadata["only_added_modules"]
    assert registry["pairs"][145:]==[row["registry_pair"] for row in added]
    assert list(metadata["modules"])[145:]==[row["module"] for row in added]
    assert manifest["topological_order"]==[row["module"] for row in registry["pairs"]]
    assert manifest["limits"]["maximum_original_record_text_slice_bytes"]==786432
    assert manifest["limits"]["maximum_original_record_text_slices"]==4
    for binding in added:
        name=binding["module"]
        assert binding["accepted_metadata_record"]==metadata["modules"][name]
        assert binding["original_admission"]==metadata["modules"][name]["original_admission"]==admission_pin
        assert metadata["modules"][name]["status"]=="ACCEPTED_ORIGINAL_HISTORY07_R5_STRICT_REPLAY_AXIOM_AUDIT_PAIR"
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous145_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==290
    assert sum(map(len,bodies.values()))==79229510
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for i,binding in enumerate(added):
        name=binding["module"];context=binding["original_context"];pair=binding["original_complete_pair"]
        target_binding=json.loads(get(binding["original_metadata_binding"]))
        accepted=validate_history07_r5_authority(binding,admission,evidence,
            raw_authorities[0 if i<3 else i-2],target_binding)
        packet=json.loads(get(binding["packet"]))
        assert packet["schema"]=="p196.actual196-a0-history150.original-pair-portable.v1"
        assert packet["status"]=="COPIED_ORIGINAL_COMPRESSED_RECORD_TEXTS_NO_RAW_REDECODE"
        assert packet["module"]==name and packet["group"]==binding["original_group"]
        assert packet["original_complete_prefix"]==binding["original_complete_prefix"]
        assert packet["original_context"]==context and packet["original_complete_pair"]==pair
        assert packet["original_admission"]==binding["original_admission"]
        assert packet["independent_original_evidence"]==authority["independent_evidence"]
        assert packet["original_evidence_qualification"]==authority["capture_narrative_qualification"]
        assert packet["record_count"]==len(packet["records"])==2
        assert packet["raw_source_object_bytes"]==binding["raw_source_object_bytes"]
        assert packet["compressed_data_texts_preserved"] is True
        assert packet["source_object_raw_bytes_decoded_here"]==0
        assert packet["proof_invocations"]==packet["accepted_rebuilds"]==packet["new_admissions"]==0
        assert binding["preparation_raw_decode"] is False
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            record=packet["records"][kind];selected=binding["record_bindings"][kind]
            assert {k:v for k,v in record.items() if k!="raw_record_text"}==selected
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==rel and selected["original_path"]=="gate/payload/"+rel
            assert pair[kind+"_path"]==selected["original_path"] and selected["encoding"]=="zlib+base64"
            record_transport=selected["record_text_transport"]
            if record_transport["kind"]=="INLINE_IN_PACKET":
                assert record_transport=={"kind":"INLINE_IN_PACKET"}
                assert type(record["raw_record_text"]) is str
                record_text=record["raw_record_text"].encode("ascii")
            else:
                assert record_transport["kind"]=="PINNED_ASCII_SLICES"
                assert "raw_record_text" not in record
                assert 1<=len(record_transport["parts"])<=4
                fragments=[];offset=0
                for part_index,part in enumerate(record_transport["parts"]):
                    assert part["index"]==part_index and part["offset"]==offset
                    assert 0<part["bytes"]==part["pin"]["bytes"]<=786432
                    fragment=get(part["pin"])
                    assert len(fragment)==part["bytes"]
                    fragment.decode("ascii")
                    fragments.append(fragment);offset+=len(fragment)
                assert offset==record_transport["total_bytes"]==selected["record_text"]["bytes"]
                assert offset<=MAX_RECORD_BYTES
                record_text=b"".join(fragments)
            check_pin(record_text,selected["record_text"])
            encoded=json.loads(record_text)
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]
            assert len(encoded["data"])==selected["compressed_base64_characters"]
            assert digest(encoded["data"].encode("ascii"))==selected["compressed_base64_text_sha256"]
            canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            assert digest(canonical)==selected["canonical_record_sha256"]
            assert digest(canonical)==binding["accepted_metadata_record"]["original_encoded_locator"][kind+"_record_sha256"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body))
            assert rel not in bodies and rel not in pins
            assert binding["accepted_metadata_record"][kind]==rel
            assert binding["accepted_metadata_record"][kind+"_sha256"]==digest(body)
            assert binding["accepted_metadata_record"][kind+"_bytes"]==len(body)
            assert {k:binding["accepted_metadata_record"][kind+"_record"][k] for k in ("blob","sha256","bytes")}==selected["raw"]
            assert accepted[kind]==selected["raw"]
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[binding["record_bindings"]["source"]["destination"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==binding["accepted_metadata_record"]["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["original_complete_prefix"],"original_context":context,
            "original_complete_pair":pair,"packet":binding["packet"],
            "original_raw_authority":binding["original_record_text_authority"],
            "original_target_binding":binding["original_metadata_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"record_texts_preserved":True,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    modules=metadata["modules"];names=manifest["topological_order"];position={name:i for i,name in enumerate(names)}
    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)
    edges=[]
    for name in names:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==247
    assert sorted((x["from"],x["to"]) for x in edges)==sorted((x["from"],x["to"]) for x in metadata["accepted_project_edges"])
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==1389593
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==86839208
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def validate_history07_r6_authority(binding,admission,evidence,raw_authority,target_binding,baseline,authority_pins):
    name="P196.Actual196BEighteenTwoFinite"
    source_commit="48f5afae3cfb2b50d80b027cee450db961f7b46b"
    report="9c3bdbf7888fcae7f4c8bb38c3d6f1108564ee02"
    terminal="4013e37c94dcef0eb4291682820685ccf342cdfa"
    context=binding["original_context"];pair=binding["original_complete_pair"]
    assert binding["module"]==name and binding["original_group"]=="a0_and_b" and binding["original_group_index"]==0
    assert admission["schema"]=="P196_HISTORY07_R6_ROOT_SINGLE_PAIR_ADMISSION_V1"
    assert admission["status"]=="ADMITTED_ONE_ORIGINAL_STRICT_VERIFIED_PAIR"
    assert admission["owner"]=="/root" and admission["repository"]==REPOSITORY
    assert admission["baseline"]=={"accepted_pair_count":150,"registry":baseline["registry"],"metadata":baseline["module_map"]}
    assert admission["independent_original_evidence"]==authority_pins["independent_evidence"]
    assert admission["raw_validation"]==authority_pins["raw_authority"]
    assert admission["target_binding"]==authority_pins["target_binding"]
    assert admission["original"]=={"source_commit":source_commit,"run":52012534837,"attempt":1,
        "job":160818040037,"group":"a0_and_b","source_index":0,"report_commit":report,
        "terminal_report_commit":terminal,"whole_run_conclusion":"failure","complete":1,"failed":2,"blocked":28}
    assert admission["complete_prefix"]=={**binding["original_complete_prefix"],"mode":0o444}
    assert admission["portable_records"]=={**binding["packet"],"mode":0o444}
    assert admission["collector_manifest"]=={**binding["accepted_metadata_record"]["original_collector_manifest"],"mode":0o444}
    assert admission["only_added_modules"]==[name] and len(admission["added_pairs"])==1
    admitted=admission["added_pairs"][0]
    assert admitted["module"]==name and admitted["strict_status"]=="BUILD_REPLAY_IMPORTED_AXIOM_AUDIT_PASSED"
    assert admitted["imports"]==binding["imports"]==["P196.Actual196AZeroTagTwoFourteenInterface"]
    assert admitted["printed_endpoints"]==pair["endpoints"] and admitted["axioms"]==pair["axioms"]
    assert admitted["target_receipt"]==target_binding["target_receipt"]
    assert admitted["stage_bindings"]==target_binding["exact_stage_bindings"]
    assert admitted["source_reviews"]==binding["accepted_metadata_record"]["source_reviews"]
    for kind in ("source","object"):
        assert admitted[kind]==binding["record_bindings"][kind]["raw"]
        assert admitted[kind+"_record"]==raw_authority[kind+"_record"]
    assert admission["resulting_inputs"]=={"pairs":151,"members":302,"raw_member_bytes":88997065,
        "source_bytes":1398777,"object_bytes":87598288,"accepted_project_edges":248}
    assert admission["root_check_count"]==len(admission["root_checks"])==24
    assert all(row["pass"] is True for row in admission["root_checks"])
    assert all(admission[key]==0 for key in ("new_binary_decodes","accepted_proof_rebuilds",
        "accepted_proof_replays","original_attempt_reruns","failed_and_blocked_admitted"))
    assert admission["repository_active_source_promotion"] is False and admission["actual196_resolved"] is False
    assert evidence["schema"]=="p196.actual196.history07.r6.independent-original-evidence-review.v1"
    assert evidence["status"]=="PASS_COMPLETE_ORIGINAL_ONE_PAIR_EVIDENCE_RAW_IDENTITY_AND_STRICT_SEMANTICS"
    assert evidence["check_count"]==8393
    original=evidence["original"];outcome=evidence["outcome"];verified=evidence["verified_new_pair"]
    assert original["source_commit"]==source_commit and original["run"]==52012534837 and original["attempt"]==1
    assert original["first_report"]==report and original["terminal_report"]==terminal
    assert original["terminal_tree"]=="36a5a8ebd8dc068cc4c447cf7817934daac816cb"
    assert original["event"]=="push" and original["branch"]=="research/2fda-hosted-actual196-a0-history07"
    assert outcome["whole_run_status"]=="completed" and outcome["whole_run_conclusion"]=="failure"
    assert outcome["selected_targets"]==31 and outcome["complete_targets"]==outcome["complete_endpoint_prints"]==1
    assert outcome["failed_targets"]==2 and outcome["blocked_targets"]==28
    assert [row["name"] for row in outcome["groups"]]==["a0_and_b","history"]
    assert outcome["groups"][0]["complete_modules"]==[name] and outcome["groups"][0]["blocked"]==26
    assert outcome["groups"][1]["complete_modules"]==[] and outcome["groups"][1]["blocked"]==2
    assert verified["module"]==name and verified["index"]==0 and verified["raw_bytes"]==768264
    assert verified["source"]==binding["record_bindings"]["source"]["raw"]
    assert verified["object"]==binding["record_bindings"]["object"]["raw"]
    assert verified["imports"]==["P196.Actual196AZeroTagTwoFourteenInterface"]
    assert verified["printed_endpoints"]==["Actual196BEighteenTwoFinite.three_columns_impossible"]
    assert verified["build_axioms"]==verified["imported_endpoint_axioms"]==["propext","Quot.sound"]
    assert all(verified[key]==0 for key in ("strict_compile_exit","official_same_object_replay_exit","imported_endpoint_audit_exit"))
    assert verified["object_unchanged"] is True and verified["source_unchanged"] is True
    assert verified["target_binding"]=={**authority_pins["target_binding"],"mode":0o444}
    assert verified["raw_identity_seal"]=={**authority_pins["raw_authority"],"mode":0o444}
    assert verified["copied_encoded_packet"]=={**binding["packet"],"mode":0o444}
    assert verified["original_complete_prefix"]=={**binding["original_complete_prefix"],"mode":0o444}
    assert evidence["prospective_append"]["from_pairs"]==150 and evidence["prospective_append"]["to_pairs"]==151
    assert evidence["prospective_append"]["from_members"]==300 and evidence["prospective_append"]["to_members"]==302
    assert evidence["prospective_append"]["from_raw_bytes"]==88228801 and evidence["prospective_append"]["to_raw_bytes"]==88997065
    assert evidence["prospective_append"]["source_bytes"]==1398777 and evidence["prospective_append"]["object_bytes"]==87598288
    assert evidence["prospective_append"]["project_edges"]==248
    assert evidence["authorities_reused"]["restoration_review"]==baseline["complete_independent_review"]
    assert evidence["new_object_decodes"]==1 and evidence["old_accepted_binary_decodes"]==0
    assert all(evidence[key]==0 for key in ("proof_invocations","original_reruns","activation_ref_mutations"))
    assert evidence["accepted_registry_mutated"] is False and evidence["actual196_resolved"] is False
    assert target_binding["schema"]=="p196.actual196.history07.r6.original-target-binding.v1"
    assert target_binding["status"]=="PASS_COMPLETE_ORIGINAL_TARGET_EVIDENCE"
    assert target_binding["module"]==name and target_binding["index"]==0
    assert target_binding["source_commit"]==source_commit
    assert target_binding["run"]==52012534837 and target_binding["attempt"]==1
    assert target_binding["job"]==160818040037 and target_binding["group"]=="a0_and_b"
    assert target_binding["complete_prefix"]=={**binding["original_complete_prefix"],"mode":0o444}
    assert target_binding["portable_records"]=={**binding["packet"],"mode":0o444}
    assert target_binding["collector_manifest"]=={**binding["accepted_metadata_record"]["original_collector_manifest"],"mode":0o444}
    assert target_binding["prefix_pair"]==pair
    assert target_binding["only_admissible_new_module"]==name
    assert target_binding["whole_original_outcome"]=={"targets":31,"complete":1,"failed":2,"blocked":28,
        "completed_prints":1,"whole_run_conclusion":"failure"}
    assert target_binding["failed_modules"]==["P196.Actual196BEighteenTwo","P196.Actual196AZeroAlternatingRise"]
    assert target_binding["no_failed_or_blocked_target_promoted"] is True
    assert target_binding["no_full_actual196_claim"] is True
    assert target_binding["accepted_registry_mutated"] is False and target_binding["admission_owner"]=="Root"
    target=target_binding["exact_target"]
    assert target["module"]==name and target["status"]=="passed" and target["stage"]=="complete"
    assert target["completed_predecessors"]==[] and target["predecessor_objects"]=={}
    assert all(target[key] is True for key in ("source_unchanged","object_unchanged",
        "strict_object_and_replayed_object_identical","object_unchanged_after_replay"))
    assert pair["module"]==name and pair["index"]==0
    assert pair["endpoints"]==target["endpoints"]==["Actual196BEighteenTwoFinite.three_columns_impossible"]
    assert pair["axioms"]==target["axioms"]==target["build_axioms"]=={
        "Actual196BEighteenTwoFinite.three_columns_impossible":["propext","Quot.sound"]}
    assert pair["receipt_sha256"]==target_binding["target_receipt"]["sha256"]
    assert pair["receipt_path"]=="gate/target-0.json"
    expected_stages=["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0"]
    assert [row["name"] for row in pair["stages"]]==expected_stages
    assert [row["name"] for row in target_binding["exact_stage_bindings"]]==expected_stages
    for original,checked,receipt_key in zip(pair["stages"],target_binding["exact_stage_bindings"],
            ("build","replay","endpoint_audit")):
        receipt=target[receipt_key]
        assert receipt["name"]==original["name"]==checked["name"]
        assert original["exit_code"]==receipt["exit_code"]==0
        assert receipt["status"]=="passed" and receipt["wall_timeout"] is False
        assert original["receipt_sha256"]==checked["receipt"]["sha256"]
        assert original["log_sha256"]==checked["log"]["sha256"]==receipt["log_sha256"]
        assert receipt["LEAN_NUM_THREADS"]=="1" and receipt["cpu_affinity"]==[0]
        assert receipt["cpu_limit_seconds"]==1200 and receipt["wall_limit_seconds"]==1210
        assert receipt["address_space_limit_bytes"]==8589934592
    assert target["audit_source_sha256"]==target_binding["imported_audit_source"]["sha256"]
    assert target["build"]["command"][1:3]==["-j1","-DwarningAsError=true"]
    assert target["endpoint_audit"]["command"][1:3]==["-j1","-DwarningAsError=true"]
    assert target["replay"]["command"][-1]==name
    assert raw_authority["schema"]=="p196.actual196.history07.r6.original-new-pair-raw-validation.v1"
    assert raw_authority["status"]=="PASS_ONCE_ONLY_NEW_SOURCE_OBJECT_RAW_VALIDATION"
    assert raw_authority["module"]==name and raw_authority["original_group"]=="a0_and_b"
    assert raw_authority["original_source_commit"]==source_commit
    assert raw_authority["original_run"]==52012534837 and raw_authority["original_attempt"]==1
    assert raw_authority["original_job"]==160818040037 and raw_authority["original_group_index"]==0
    assert raw_authority["original_report_commit"]==binding["original_report_commit"]==report
    assert raw_authority["original_terminal_report_commit"]==binding["original_terminal_report_commit"]==terminal
    assert raw_authority["original_complete_prefix"]==target_binding["complete_prefix"]
    assert raw_authority["original_collector_manifest"]==target_binding["collector_manifest"]
    assert raw_authority["portable_copied_records"]==target_binding["portable_records"]
    assert raw_authority["raw_pair_bytes"]==768264 and raw_authority["new_object_decode_count"]==1
    assert all(raw_authority[key]==0 for key in ("old_accepted_binary_decodes","source_object_recompression",
        "proof_invocations","native_invocations","original_reruns","accepted_proof_rebuilds"))
    assert raw_authority["accepted_registry_mutated"] is False and raw_authority["admission_owner"]=="Root"
    assert raw_authority["binary_raw_retained"] is False
    raw_checks=raw_authority["validation_checks"]
    assert raw_checks["section"]=="new_raw_pair" and raw_checks["status"]=="PASS"
    assert raw_checks["count"]==len(raw_checks["checks"])==23
    check_map={row["id"]:row for row in raw_checks["checks"]}
    assert len(check_map)==23 and all(row["pass"] is True for row in check_map.values())
    for kind in ("source","object"):
        selected=binding["record_bindings"][kind];observed=raw_authority[kind+"_record"]
        assert target_binding[kind]==selected["raw"]==observed["raw_pin"]
        assert pair[kind+"_sha256"]==target[kind+"_sha256"]==selected["raw"]["sha256"]
        assert pair[kind+"_path"]==selected["original_path"]==observed["path"]
        assert observed["original_tree_blob"]==selected["raw"]["blob"]
        assert observed["binary"] is (kind=="object") and observed["pass"] is True
        assert observed["reused_decode"] is False
        check=check_map[kind+".copied_record_text_identity"]
        assert {key:check[key] for key in ("blob","sha256","bytes","mode")}==selected["record_text"]
        assert check_map[kind+".canonical_record_sha"]["sha256"]==selected["canonical_record_sha256"]
        check=check_map[kind+".compressed_stream_unchanged"]
        assert check["encoding"]=="zlib+base64" and check["compressed_chars"]==selected["compressed_base64_characters"]
        check=check_map[kind+".copied_record_exact_slice"]
        assert {"start":check["start"],"end_exclusive":check["end_exclusive"]}==selected["original_character_slice"]
        assert check_map[kind+".copied_record_exact_value"]["packet"]==target_binding["portable_records"]
    assert context["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert context["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert context["source_commit"]==source_commit
    assert context["run_id"]=="52012534837" and context["run_attempt"]=="1"
    assert context["group"]=="a0_and_b"
    assert context["source_plan_sha256"]=="1c2b15eac53fe85db3d4b05cfe6229e028c8b7045a553e5d7c5052c3fd511c9f"
    assert context["original_completed_targets"]==context["captured_complete_targets"]==[name]
    assert context["captured_endpoint_count"]==1
    assert context["original_master_status"]=="failed" and context["original_process_returncode"]==1
    assert len(context["original_blocked_targets"])==26 and name not in context["original_blocked_targets"]
    assert context["accepted_input_count"]==150
    assert context["accepted_dependency_payloads_embedded"] is False and context["acceptance_claimed"] is False
    assert context["original_master_was_not_rewritten"] is True
    assert context["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert context["unaccepted_object_inventory"]=={}
    return {"source":target_binding["source"],"object":target_binding["object"]}

def collect_previous151_members(manifest,registry,get):
    INPUT_PAIRS=151
    INPUT_MEMBERS=302
    TOTAL_RAW_MEMBER_BYTES=88997065
    baseline=manifest["baseline150"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["history07_r6_original_authority"]
    admission=json.loads(get(authority["admission"]))
    evidence=json.loads(get(authority["independent_evidence"]))
    raw_authority=json.loads(get(authority["raw_authority"]))
    assert all(baseline[key] is True for key in (
        "all150_registry_module_records_and_order_preserved",
        "all343_fetch_identities_and_order_preserved","all_fourteen_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-a0-history150.restoration-manifest.v1"
    assert previous_manifest["registry"]=={**baseline["registry"],"mode":0o444}
    assert previous_manifest["module_map"]=={**baseline["module_map"],"mode":0o444}
    assert previous_manifest["input_pairs"]==150 and previous_manifest["input_members"]==300
    assert previous_manifest["input_raw_bytes"]==88228801
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:343]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:14]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:150]
    assert previous_registry["schema"]=="p196-actual196-a0-history07-r6-input-registry150-v1"
    assert previous_registry["status"]=="EXACT_ACCEPTED_INPUT_UNION_145_PLUS_FIVE_ORIGINAL_R5_PAIRS"
    assert previous_registry["count"]==len(previous_registry["pairs"])==150
    assert registry["base150_registry"]==metadata["original150_registry"]==baseline["registry"]
    assert metadata["original150_metadata"]==baseline["module_map"]
    assert registry["pairs"][:150]==previous_registry["pairs"]
    assert registry["all150_original_records_and_order_unchanged"] is True
    assert metadata["all150_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all247_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:150]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:247]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="p196-actual196-a0-history07-r7-input-metadata151-v1"
    assert metadata["status"]=="EXACT_ACCEPTED_151_PAIR_METADATA_NO_NEW_BINARY_DECODE"
    assert metadata["registry"]=={k:manifest["registry"][k] for k in ("blob","sha256","bytes")}
    assert metadata["counts"]=={"pairs":151,"members":302,"raw_member_bytes":88997065,
        "base_pairs":150,"base_members":300,"base_raw_bytes":88228801,
        "added_pairs":1,"added_members":2,"added_raw_bytes":768264,"accepted_project_edges":248}
    admission_pin=authority["admission"]
    assert registry["original_admission"]==metadata["original_admission"]==admission_pin
    assert registry["independent_original_evidence"]==metadata["independent_original_evidence"]==authority["independent_evidence"]
    assert metadata["original_raw_authorities"]==[authority["raw_authority"]]
    added=manifest["added_original_pairs"][14:]
    assert len(manifest["added_original_pairs"])==15 and len(added)==1
    assert [row["label"] for row in added]==["BEighteenTwoFinite"]
    assert [row["module"] for row in added]==registry["only_added_modules"]==metadata["only_added_modules"]==[
        "P196.Actual196BEighteenTwoFinite"]
    assert registry["pairs"][150:]==[row["registry_pair"] for row in added]
    assert list(metadata["modules"])[150:]==[row["module"] for row in added]
    assert manifest["topological_order"]==[row["module"] for row in registry["pairs"]]
    binding=added[0];name=binding["module"]
    assert binding["accepted_metadata_record"]==metadata["modules"][name]
    assert binding["original_admission"]==metadata["modules"][name]["original_admission"]==admission_pin
    assert metadata["modules"][name]["status"]=="ACCEPTED_ORIGINAL_HISTORY07_R6_STRICT_REPLAY_AXIOM_AUDIT_PAIR"
    assert binding["original_metadata_binding"]==authority["target_binding"]
    assert binding["original_record_text_authority"]==authority["raw_authority"]
    assert binding["raw_source_object_bytes"]==768264
    target_binding=json.loads(get(binding["original_metadata_binding"]))
    accepted=validate_history07_r6_authority(binding,admission,evidence,raw_authority,target_binding,baseline,authority)
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous150_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==300
    assert sum(map(len,bodies.values()))==88228801
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    context=binding["original_context"];pair=binding["original_complete_pair"]
    packet=json.loads(get(binding["packet"]))
    assert packet["schema"]=="p196.actual196-a0-history151.original-pair-portable.v1"
    assert packet["status"]=="COPIED_ORIGINAL_COMPRESSED_RECORD_TEXTS_NO_RAW_REDECODE"
    assert packet["module"]==name and packet["group"]==binding["original_group"]=="a0_and_b"
    assert packet["original_complete_prefix"]=={**binding["original_complete_prefix"],"mode":0o444}
    assert packet["original_context"]==context and packet["original_complete_pair"]==pair
    assert packet["record_count"]==len(packet["records"])==2 and set(packet["records"])=={"source","object"}
    assert packet["raw_source_object_bytes"]==binding["raw_source_object_bytes"]
    assert packet["compressed_data_texts_preserved"] is True
    assert packet["source_object_raw_bytes_decoded_here"]==0
    assert packet["proof_invocations"]==packet["accepted_rebuilds"]==packet["new_admissions"]==0
    assert packet["future_runtime_manifest_authority_required"] is True
    assert binding["preparation_raw_decode"] is False
    for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
        record=packet["records"][kind];selected=binding["record_bindings"][kind]
        assert {k:v for k,v in record.items() if k!="raw_record_text"}==selected
        rel=prefix+name.replace(".","/")+suffix;safe(rel)
        assert selected["destination"]==rel and selected["original_path"]=="gate/payload/"+rel
        assert pair[kind+"_path"]==selected["original_path"] and selected["encoding"]=="zlib+base64"
        assert selected["record_text_transport"]=={"kind":"INLINE_IN_PACKET"}
        assert type(record["raw_record_text"]) is str
        record_text=record["raw_record_text"].encode("ascii")
        assert 0<len(record_text)<=MAX_RECORD_BYTES
        check_pin(record_text,selected["record_text"])
        encoded=json.loads(record_text)
        assert set(encoded)=={"bytes","sha256","encoding","data"}
        assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
        assert encoded["encoding"]==selected["encoding"]
        assert len(encoded["data"])==selected["compressed_base64_characters"]
        assert digest(encoded["data"].encode("ascii"))==selected["compressed_base64_text_sha256"]
        canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
        assert digest(canonical)==selected["canonical_record_sha256"]
        assert digest(canonical)==binding["accepted_metadata_record"]["original_encoded_locator"][kind+"_record_sha256"]
        body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
        assert expected[rel]==(name,kind,digest(body))
        assert rel not in bodies and rel not in pins
        assert binding["accepted_metadata_record"][kind]==rel
        assert binding["accepted_metadata_record"][kind+"_sha256"]==digest(body)
        assert binding["accepted_metadata_record"][kind+"_bytes"]==len(body)
        assert {k:binding["accepted_metadata_record"][kind+"_record"][k] for k in ("blob","sha256","bytes")}==selected["raw"]
        assert accepted[kind]==selected["raw"]
        bodies[rel]=body;pins[rel]=selected["raw"]
    assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==768264
    imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[binding["record_bindings"]["source"]["destination"]].decode("utf-8"),re.MULTILINE)
    assert imports==binding["imports"]==binding["accepted_metadata_record"]["imports"]==[
        "P196.Actual196AZeroTagTwoFourteenInterface"]
    original_verification.append({"module":name,"original_admission":binding["original_admission"],
        "original_complete_prefix":binding["original_complete_prefix"],"original_context":context,
        "original_complete_pair":pair,"packet":binding["packet"],
        "original_raw_authority":binding["original_record_text_authority"],
        "original_target_binding":binding["original_metadata_binding"],
        "raw_source_object_bytes":binding["raw_source_object_bytes"],
        "both_original_raw_identities_verified":True,"record_texts_preserved":True,
        "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    modules=metadata["modules"];names=manifest["topological_order"];position={name:i for i,name in enumerate(names)}
    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)
    edges=[]
    for name in names:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==248
    assert sorted((x["from"],x["to"]) for x in edges)==sorted((x["from"],x["to"]) for x in metadata["accepted_project_edges"])
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==1398777
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==87598288
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def pin_identity158(value):
    return {key:value[key] for key in ("blob","sha256","bytes")}

def validate_history07_r7_authority(binding,admission,evidence,raw_authority,target_binding,baseline,authority):
    group=binding["original_group"]
    profiles={
        "a0":("A0",4,8,26,21,160837415096,"ba6d2cb9d42f6137337fb8cbeb4bcf442570ee64",4870,
              "ADMITTED_EXACT_FOUR_ORIGINAL_SOURCE_OBJECT_PAIRS"),
        "b":("B",2,4,43,40,160837415073,"282c90ccfa2a5b6d73f4a808473d263cb2eb5e8e",4756,
             "ADMITTED_EXACT_TWO_ORIGINAL_SOURCE_OBJECT_PAIRS"),
        "history":("HISTORY",1,1,3,1,160837414687,"914701b608dce8abc3d663185b728f6d12329911",4469,
                   "ADMITTED_EXACT_ONE_ORIGINAL_SOURCE_OBJECT_PAIR")}
    assert group in profiles
    title,count,prints,targets,blocked,job,report,checks,status=profiles[group]
    source_commit="936ff1446d1a60f6677453db331e5383488668d3"
    run=52018608697
    name=binding["module"];index=binding["original_group_index"]
    assert type(index) is int and 0<=index<count
    assert admission["schema"]=="P196_R7_"+title+"_ROOT_ORIGINAL_STRICT_ADMISSION_V1"
    assert admission["status"]==status and admission["repository"]==REPOSITORY
    assert admission["source_commit"]==source_commit and admission["run"]==run and admission["attempt"]==1
    assert admission["job"]==job and admission["report_commit"]==report
    assert admission["native_or_proof_invocations"]==admission["raw_decodes_by_root"]==0
    assert admission["original_strict_gates_unchanged"] is True
    assert pin_identity158(admission["independent_review"])==pin_identity158(authority["independent_evidence"])
    assert pin_identity158(admission["complete_original_target_binding"])==pin_identity158(authority["target_binding"])
    assert len(admission["admitted"])==count
    admitted=admission["admitted"][index]
    assert admitted["module"]==name
    assert evidence["schema"]=="P196_R7_"+title+"_ORIGINAL_EVIDENCE_INDEPENDENT_REVIEW_V1"
    assert evidence["status"]=="PASS_COMPLETE_ORIGINAL_"+title+"_EVIDENCE_ROOT_ADMISSION_PENDING"
    assert evidence["reviewer"]=="cap_analysis" and evidence["repository"]==REPOSITORY
    assert evidence["checks"]==checks==sum(row["count"] for row in evidence["audits"])
    assert len(evidence["audits"])==5 and all(row["status"]=="PASS" for row in evidence["audits"])
    original=evidence["original_execution"];outcome=evidence["outcome"]
    assert original["source_commit"]==source_commit and original["run"]==run and original["attempt"]==1
    assert original["event"]=="push" and original["job"]==job and original["report_commit"]==report
    assert original["job_status"]=="completed" and original["job_conclusion"]=="failure"
    assert outcome.get("targets",outcome.get("planned_targets"))==targets
    assert outcome["complete"]==count and outcome["failed"]==1 and outcome["blocked"]==blocked
    assert outcome.get("completed_endpoint_prints",outcome.get("endpoint_count"))==prints
    assert len(outcome["completed"])==count and outcome["completed"][index]["module"]==name
    assert len(outcome["blocked_modules"])==blocked
    assert name not in outcome["blocked_modules"] and name!=outcome["failed_module"]
    assert evidence["admission_claimed"] is False
    assert all(value==0 for value in evidence["new_invocations"].values())
    assert evidence["raw_validation"].get("accepted_binary_decodes",
        evidence["raw_validation"].get("old_accepted_binary_decodes"))==0
    assert evidence["raw_validation"]["new_sources"]==evidence["raw_validation"]["new_objects"]==count
    frozen=evidence["authorities_reused"]["frozen_accepted151"]
    assert frozen["pairs"]==151 and frozen["members"]==302 and frozen["raw_bytes"]==88997065
    assert frozen["project_edges"]==248 and frozen["old_binary_decoding_allowed"] is False
    assert pin_identity158(frozen["registry"])==pin_identity158(baseline["registry"])
    assert pin_identity158(frozen["metadata"])==pin_identity158(baseline["module_map"])
    assert pin_identity158(frozen["restoration_manifest"])==pin_identity158(baseline["manifest"])
    assert pin_identity158(evidence["target_binding"])==pin_identity158(authority["target_binding"])
    expected_schema=("P196_R7_A0_FOUR_ORIGINAL_COMPLETE_PAIR_BINDING_V1" if group=="a0"
                     else "P196_R7_ORIGINAL_GROUP_COMPLETE_PAIR_BINDING_V1")
    assert target_binding["schema"]==expected_schema
    assert target_binding["status"]=="INDEPENDENT_ORIGINAL_EVIDENCE_PASS_ROOT_ADMISSION_PENDING"
    assert target_binding.get("group","a0")==group
    assert target_binding["source_commit"]==source_commit and target_binding["run"]==run and target_binding["attempt"]==1
    assert target_binding["job"]==job and target_binding["report_commit"]==report
    assert target_binding["repository"]==REPOSITORY and target_binding["admission_claimed"] is False
    assert len(target_binding["pairs"])==count
    target=target_binding["pairs"][index]
    assert target["module"]==name and target["index"]==index
    assert target["status"]=="ORIGINAL_STRICT_REPLAY_IMPORTED_AUDIT_AND_RAW_IDENTITY_PASS_ROOT_ADMISSION_PENDING"
    for key in ("module","source","object","imports","endpoints","axioms","original_target_receipt"):
        assert admitted[key]==target[key]
    assert pin_identity158(admitted["encoded_original_pair"])==pin_identity158(binding["packet"])
    assert pin_identity158(admitted["independent_new_raw_seal"])==pin_identity158(binding["original_record_text_authority"])
    assert pin_identity158(target["encoded_original_pair"])==pin_identity158(binding["packet"])
    assert pin_identity158(target["independent_new_raw_seal"])==pin_identity158(binding["original_record_text_authority"])
    assert target["imports"]==binding["imports"]
    assert target["source_reviews"]==binding["accepted_metadata_record"]["source_reviews"]
    assert target["source_provenances"]==binding["accepted_metadata_record"]["source_provenances"]
    assert target["current_source_binding"]==binding["accepted_metadata_record"]["current_source_binding"]
    pair=target["original_pair_receipt"]
    assert pair==binding["original_complete_pair"]
    assert pair["module"]==name and pair["index"]==index
    assert pair["endpoints"]==target["endpoints"]==binding["accepted_metadata_record"]["printed_endpoints"]
    assert pair["axioms"]==target["axioms"]==binding["accepted_metadata_record"]["axioms"]
    assert list(pair["axioms"])==pair["endpoints"]
    assert all(set(values)<={"propext","Classical.choice","Quot.sound"} for values in pair["axioms"].values())
    assert pair["receipt_sha256"]==target["original_target_receipt"]["sha256"]
    assert pair["receipt_path"]=="gate/target-"+str(index)+".json"
    assert [row["name"] for row in pair["stages"]]==[
        "strict-build-"+str(index),"official-same-object-replay-"+str(index),"audit-imported-endpoints-"+str(index)]
    assert len(pair["stages"])==3 and all(row["exit_code"]==0 for row in pair["stages"])
    assert all(re.fullmatch(r"[0-9a-f]{64}",row[key]) for row in pair["stages"]
        for key in ("receipt_sha256","log_sha256"))
    assert pin_identity158(target_binding["original_complete_prefix"])==pin_identity158(binding["original_complete_prefix"])
    assert pin_identity158(target_binding["original_manifest"])==pin_identity158(binding["original_collector_manifest"])
    assert raw_authority["schema"]=="P196_R7_ORIGINAL_NEW_RAW_PAIR_IDENTITY_SEAL_V1"
    assert raw_authority["status"]=="PASS_RAW_AND_ORIGINAL_TARGET_IDENTITY_ROOT_ADMISSION_PENDING"
    assert raw_authority["source_commit"]==source_commit and raw_authority["run"]==run and raw_authority["attempt"]==1
    assert raw_authority["group"]==group and raw_authority["report_commit"]==report
    assert raw_authority["module"]==name and raw_authority["index"]==index
    assert raw_authority["new_source_decode_count"]==raw_authority["new_object_decode_count"]==1
    assert raw_authority["old_accepted_binary_decodes"]==raw_authority["proof_invocations"]==0
    assert raw_authority["admission_claimed"] is False and raw_authority["checks"]["status"]=="PASS"
    assert raw_authority["new_raw_pair_bytes"]==binding["raw_source_object_bytes"]
    assert raw_authority["imports"]==target["imports"]
    assert raw_authority["endpoints"]==target["endpoints"] and raw_authority["axioms"]==target["axioms"]
    assert pin_identity158(raw_authority["encoded_packet"])==pin_identity158(binding["packet"])
    assert raw_authority["original_target_receipt"]==target["original_target_receipt"]
    completed=outcome["completed"][index]
    for kind in ("source","object"):
        selected=binding["record_bindings"][kind];observed=raw_authority[kind]
        assert target[kind]==selected["raw"]==completed[kind]
        assert pair[kind+"_sha256"]==selected["raw"]["sha256"]
        assert pair[kind+"_path"]==selected["original_path"]==observed["path"]
        assert observed["raw_pin"]==selected["raw"] and observed["original_tree_blob"]==selected["raw"]["blob"]
        assert observed["pass"] is True and observed["new_decode_count"]==1
        assert pin_identity158(observed["original_record_text"])==pin_identity158(selected["record_text"])
        assert observed["canonical_record_sha256"]==selected["canonical_record_sha256"]
        assert observed["compressed_base64_text_sha256"]==selected["compressed_base64_text_sha256"]
    return {"source":target["source"],"object":target["object"]}

def collect_previous158_members(manifest,registry,get):
    INPUT_PAIRS=158;INPUT_MEMBERS=316;TOTAL_RAW_MEMBER_BYTES=109290628
    baseline=manifest["baseline151"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authorities=manifest["history07_r7_original_authority"]
    admissions_index=json.loads(get(authorities["all_admissions"]))
    assert all(baseline[key] is True for key in (
        "all151_registry_module_records_and_order_preserved",
        "all351_fetch_identities_and_order_preserved","all_fifteen_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-a0-history151.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==pin_identity158(baseline["registry"])
    assert pin_identity158(previous_manifest["module_map"])==pin_identity158(baseline["module_map"])
    assert previous_manifest["input_pairs"]==151 and previous_manifest["input_members"]==302
    assert previous_manifest["input_raw_bytes"]==88997065
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:351]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:15]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:151]
    assert previous_registry["schema"]=="p196-actual196-a0-history07-r7-input-registry151-v1"
    assert previous_registry["status"]=="EXACT_ACCEPTED_INPUT_UNION_150_PLUS_ONE_ORIGINAL_R6_PAIR"
    assert previous_registry["count"]==len(previous_registry["pairs"])==151
    assert registry["base151_registry"]==metadata["original151_registry"]==baseline["registry"]
    assert metadata["original151_metadata"]==baseline["module_map"]
    assert registry["pairs"][:151]==previous_registry["pairs"]
    assert registry["all151_original_records_and_order_unchanged"] is True
    assert metadata["all151_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all248_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:151]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:248]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="p196-actual196-a0-history08-input-metadata158-v1"
    assert metadata["status"]=="EXACT_ACCEPTED_158_PAIR_METADATA_NO_NEW_BINARY_DECODE"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":158,"members":316,"raw_member_bytes":109290628,
        "source_bytes":1958772,"object_bytes":107331856,"base_pairs":151,"base_members":302,
        "base_raw_bytes":88997065,"added_pairs":7,"added_members":14,"added_raw_bytes":20293563,
        "accepted_project_edges":258}
    assert admissions_index["schema"]=="P196_ORIGINAL_R7_COMPLETE_ROOT_ADMISSIONS_V1"
    assert admissions_index["status"]=="EXACT_SEVEN_ORIGINAL_PAIRS_ADMITTED_REGISTRY_MATERIALIZATION_PENDING"
    assert admissions_index["source_commit"]=="936ff1446d1a60f6677453db331e5383488668d3"
    assert admissions_index["run"]==52018608697 and admissions_index["attempt"]==1
    assert admissions_index["terminal_report"]=="914701b608dce8abc3d663185b728f6d12329911"
    assert admissions_index["original_outcome"]=={"complete":7,"prints":13,"failed":3,"blocked":62}
    assert admissions_index["append"]=={"pairs":158,"members":316,"raw_bytes":109290628,
        "source_bytes":1958772,"object_bytes":107331856,"project_edges":258}
    assert admissions_index["new_proof_invocations"]==admissions_index["new_raw_decodes"]==0
    assert admissions_index["original_gates_unchanged"] is True and admissions_index["decimal196"]=="OPEN"
    assert [pin_identity158(x) for x in admissions_index["admissions"]]==[
        pin_identity158(x["admission"]) for x in authorities["groups"]]
    assert registry["original_admissions_index"]==metadata["original_admissions_index"]==authorities["all_admissions"]
    assert registry["original_admissions"]==metadata["original_admissions"]==authorities["groups"]
    added=manifest["added_original_pairs"][15:]
    assert len(manifest["added_original_pairs"])==22 and len(added)==7
    assert [row["module"] for row in added]==registry["only_added_modules"]==metadata["only_added_modules"]==admissions_index["completed_modules"]
    assert registry["pairs"][151:]==[row["registry_pair"] for row in added]
    assert list(metadata["modules"])[151:]==[row["module"] for row in added]
    assert manifest["topological_order"]==metadata["topological_order"]==[row["module"] for row in registry["pairs"]]
    assert [row["original_group"] for row in added]==["a0","a0","a0","a0","b","b","history"]
    assert [row["original_group_index"] for row in added]==[0,1,2,3,0,1,0]
    assert metadata["original_raw_authorities"]==[
        {"module":row["module"],"pin":row["original_record_text_authority"]} for row in added]
    group_inputs={}
    for authority in authorities["groups"]:
        group=authority["group"]
        assert group not in group_inputs
        group_inputs[group]=(json.loads(get(authority["admission"])),
            json.loads(get(authority["independent_evidence"])),
            json.loads(get(authority["target_binding"])),authority)
    assert set(group_inputs)=={"a0","b","history"}
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous151_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==302
    assert sum(map(len,bodies.values()))==88997065
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for binding in added:
        name=binding["module"];group=binding["original_group"];index=binding["original_group_index"]
        row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        admission,evidence,target_binding,authority=group_inputs[group]
        assert binding["original_admission"]==row["original_admission"]==authority["admission"]
        assert binding["original_metadata_binding"]==row["original_target_metadata_binding"]==authority["target_binding"]
        assert binding["original_record_text_authority"]==row["original_raw_authority"]
        assert row["original_metadata_review"]==authority["independent_evidence"]
        assert row["status"]=="ACCEPTED_ORIGINAL_HISTORY07_R7_STRICT_REPLAY_AXIOM_AUDIT_PAIR"
        raw_authority=json.loads(get(binding["original_record_text_authority"]))
        accepted=validate_history07_r7_authority(binding,admission,evidence,raw_authority,
            target_binding,baseline,authority)
        packet=json.loads(get(binding["packet"]))
        fragmented=(group=="history")
        assert packet["schema"]==("P196_R7_ORIGINAL_COMPLETE_PAIR_FRAGMENTED_ENCODED_TEXT_COPY_V1" if fragmented
            else "P196_R7_ORIGINAL_COMPLETE_PAIR_ENCODED_TEXT_COPY_V1")
        assert packet["status"]=="COPY_ONLY_RAW_VALIDATION_AND_ROOT_ADMISSION_SEPARATE"
        assert packet["repository"]==REPOSITORY and packet["module"]==name and packet["group"]==group
        assert packet["index"]==index and packet["original_source_commit"]==admission["source_commit"]
        assert packet["original_run"]==52018608697 and packet["original_attempt"]==1
        assert packet["original_report_commit"]==binding["original_report_commit"]==admission["report_commit"]
        assert packet["original_group_tree"]==target_binding["group_tree"]
        assert pin_identity158(packet["original_prefix"])==pin_identity158(binding["original_complete_prefix"])
        assert pin_identity158(packet["original_manifest"])==pin_identity158(binding["original_collector_manifest"])
        assert packet["record_count"]==len(packet["records"])==2 and set(packet["records"])=={"source","object"}
        assert packet["raw_source_object_bytes"]==binding["raw_source_object_bytes"]
        assert packet["compressed_data_texts_preserved"] is True and packet["admission_claimed"] is False
        assert packet["source_object_raw_bytes_decoded_here"]==packet["accepted_binary_decodes"]==0
        assert packet["copy_checks"]["status"]=="PASS" and binding["preparation_raw_decode"] is False
        pair=binding["original_complete_pair"]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            record=packet["records"][kind];selected=binding["record_bindings"][kind]
            selected_original={k:v for k,v in selected.items() if k not in ("destination","encoding")}
            assert {k:v for k,v in record.items() if k!="raw_record_text"}==selected_original
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==rel and selected["original_path"]=="gate/payload/"+rel
            assert pair[kind+"_path"]==selected["original_path"] and selected["encoding"]=="zlib+base64"
            if "raw_record_text" in record:
                assert type(record["raw_record_text"]) is str and "raw_record_text_fragments" not in record
                record_text=record["raw_record_text"].encode("ascii")
            else:
                assert fragmented and kind=="object"
                fragments=record["raw_record_text_fragments"]
                assert len(fragments)==manifest["limits"]["r7_maximum_record_text_fragments"]==3
                chunks=[];position=0
                for part,fragment in enumerate(fragments):
                    assert fragment["part"]==part and fragment["start"]==position
                    assert 0<fragment["pin"]["bytes"]<=manifest["limits"]["r7_maximum_record_text_fragment_bytes"]==1048576
                    body=get(fragment["pin"]);body.decode("ascii")
                    assert len(body)==fragment["end_exclusive"]-fragment["start"]
                    position=fragment["end_exclusive"];chunks.append(body)
                record_text=b"".join(chunks)
                assert position==len(record_text)==2241469
                assert fragments==row["original_encoded_locator"]["object_record_text_fragments"]
            assert 0<len(record_text)<=manifest["limits"]["r7_maximum_record_text_bytes"]==2241469
            check_pin(record_text,selected["record_text"])
            assert selected["original_character_slice"]["end_exclusive"]-selected["original_character_slice"]["start"]==len(record_text)
            encoded=json.loads(record_text)
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]
            assert len(encoded["data"])==selected["compressed_base64_characters"]
            assert digest(encoded["data"].encode("ascii"))==selected["compressed_base64_text_sha256"]
            canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            assert digest(canonical)==selected["canonical_record_sha256"]==row["original_encoded_locator"][kind+"_record_sha256"]
            assert digest(encoded["data"].encode("ascii"))==row["original_encoded_locator"][kind+"_encoded_data_sha256"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind]==rel and row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            assert pin_identity158(row[kind+"_record"])==selected["raw"]==accepted[kind]
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",
            bodies[binding["record_bindings"]["source"]["destination"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["original_complete_prefix"],
            "original_complete_pair":pair,"packet":binding["packet"],
            "original_raw_authority":binding["original_record_text_authority"],
            "original_target_binding":binding["original_metadata_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"record_texts_preserved":True,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==22
    modules=metadata["modules"];names=manifest["topological_order"];position={name:i for i,name in enumerate(names)}
    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)
    edges=[]
    for name in names:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==258
    assert sorted((x["from"],x["to"]) for x in edges)==sorted((x["from"],x["to"]) for x in metadata["accepted_project_edges"])
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==1958772
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==107331856
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def read_history08_original_packet(binding,manifest,get):
    fragments=binding.get("packet_text_fragments")
    if fragments is None:
        return json.loads(get(binding["packet"]))
    assert binding["module"]=="P196.Actual196AZeroOnsetTenExclusion"
    assert binding["original_group"]=="history" and binding["original_group_index"]==0
    assert len(fragments)==manifest["limits"]["r8_maximum_packet_fragments"]==3
    position=0;chunks=[]
    for part,fragment in enumerate(fragments):
        assert fragment["part"]==part and fragment["start"]==position
        assert 0<fragment["pin"]["bytes"]<=manifest["limits"]["r8_maximum_packet_fragment_bytes"]==1048576
        body=get(fragment["pin"]);body.decode("ascii")
        assert len(body)==fragment["end_exclusive"]-fragment["start"]
        position=fragment["end_exclusive"];chunks.append(body)
    packet=b"".join(chunks)
    assert position==len(packet)==manifest["limits"]["r8_fragmented_packet_bytes"]==2253302
    check_pin(packet,binding["packet"])
    return json.loads(packet)

def validate_history08_original_authority(binding,row,admission,evidence,review,pair_bindings,raw,target,baseline,authority):
    source="6c47eb6ac0613dbae36fe9f5c441f78a87545e8a"
    terminal="703fda43d1b39b2d1f80b476912b202ecabd2546"
    run=52027582555
    profiles={"a0":(1,2,24,1,22,160866066489,"c47ebb8df40df491f5ff884e78134742264c7f58"),
        "b":(2,5,43,1,40,160866066285,"a9f2986ff224fd1654f275b5bebe27d2f2135db0"),
        "history":(2,5,2,0,0,160866066655,terminal)}
    group=binding["original_group"];index=binding["original_group_index"];name=binding["module"]
    assert group in profiles
    count,prints,total,failed,blocked,job,report=profiles[group]
    assert type(index) is int and 0<=index<count
    assert admission["schema"]=="P196_R8_ROOT_ADMISSION_OF_FIVE_ORIGINAL_COMPLETE_PAIRS_V1"
    assert admission["status"]=="ROOT_ADMITTED_FIVE_ORIGINAL_PAIRS_FOR_APPEND_TO_FROZEN158"
    assert admission["reviewer"]=="/root" and admission["checks"]==61
    assert admission["existing158_records_changed"]==admission["new_raw_decodes"]==admission["new_proof_invocations"]==admission["reruns"]==0
    assert admission["source_or_object_replaced"] is False and admission["FullB01_frozen158_unchanged"] is True
    assert admission["append"]=={"pairs":163,"members":326,"source_bytes":2045914,
        "object_bytes":119053216,"raw_bytes":121099130,"project_edges":267}
    assert admission["new_endpoint_prints"]==12 and admission["blocked_not_admitted"]==62
    assert admission["failed_not_admitted"]==["P196.Actual196AZeroEarlierInverse","P196.Actual196BNongrowthSixthFinite"]
    assert pin_identity158(admission["prior_registry"])==pin_identity158(baseline["registry"])
    assert pin_identity158(admission["prior_metadata"])==pin_identity158(baseline["module_map"])
    for field in ("independent_review","independent_pair_bindings","original_evidence"):
        assert pin_identity158(admission[field])==pin_identity158(authority[field])
    assert review["schema"]=="P196_R8_ORIGINAL_FIVE_PAIR_INDEPENDENT_EVIDENCE_REVIEW_V1"
    assert review["status"]=="PASS20056_ORIGINAL_EVIDENCE_ROOT_ADMISSION_PENDING"
    assert review["reviewer"]=="/root/orbit_route" and review["repository"]==REPOSITORY
    assert review["counts"]=={"data":20044,"manual_scope":12,"total":20056,
        "source_object_pairs":5,"endpoint_prints":12,"failed_targets":2,"blocked_targets":62}
    assert review["candidate_changes"]==0 and review["candidate_findings"]==[]
    assert all(value==0 for value in review["execution"].values())
    assert review["admission_claimed"] is False and review["whole_run_conclusion"]=="failure"
    assert review["FullB01_input_union_unchanged"] is True
    assert pin_identity158(review["five_pair_bindings"])==pin_identity158(authority["independent_pair_bindings"])
    assert pin_identity158(review["intake"])==pin_identity158(authority["original_evidence"])
    assert review["unchanged_accepted158"]["pairs"]==158 and review["unchanged_accepted158"]["members"]==316
    assert review["unchanged_accepted158"]["bytes"]==109290628
    assert pin_identity158(review["unchanged_accepted158"]["registry"])==pin_identity158(baseline["registry"])
    assert pin_identity158(review["unchanged_accepted158"]["metadata"])==pin_identity158(baseline["module_map"])
    assert evidence["schema"]=="P196_R8_ORIGINAL_RUN_EVIDENCE_INTAKE_V1"
    assert evidence["status"]=="ALL_FIVE_COMPLETE_ORIGINAL_PAIRS_VALIDATED_INDEPENDENT_ADMISSION_REVIEW_PENDING"
    assert pair_bindings["schema"]=="P196_R8_FIVE_ORIGINAL_PAIRS_INDEPENDENT_EVIDENCE_BINDINGS_V1"
    assert pair_bindings["status"]=="PASS_ORIGINAL_EVIDENCE_ROOT_ADMISSION_PENDING"
    assert pair_bindings["prior158_records_changed"]==0 and pair_bindings["prospective_append"]==admission["append"]
    assert pin_identity158(pair_bindings["prior_accepted_registry"])==pin_identity158(baseline["registry"])
    assert pin_identity158(pair_bindings["prior_accepted_metadata"])==pin_identity158(baseline["module_map"])
    for document in (admission,evidence,review,pair_bindings):
        assert document["source_commit"]==source and document["run"]==run and document["attempt"]==1
        assert document["terminal_report"]==terminal
    assert len(admission["admitted"])==len(pair_bindings["pairs"])==len(review["complete_pairs"])==5
    admitted=[p for p in admission["admitted"] if p["module"]==name and p["group"]==group and p["index"]==index]
    independent=[p for p in pair_bindings["pairs"] if p["module"]==name and p["group"]==group and p["index"]==index]
    assert len(admitted)==len(independent)==1
    accepted=admitted[0];independent=independent[0]
    assert accepted["status"]=="ROOT_ADMITTED_ORIGINAL_COMPLETE_PAIR"
    assert independent["status"]=="INDEPENDENT_ORIGINAL_EVIDENCE_PASS_ROOT_ADMISSION_PENDING"
    for field in ("module","group","index","source","object","endpoints","imports","original_receipt",
                  "original_stage_receipts","encoded_packet","sole_root_raw_seal"):
        assert accepted[field]==independent[field]
    assert target["schema"]=="P196_R8_ORIGINAL_GROUP_COMPLETE_PAIR_BINDING_V1"
    assert target["status"]=="INDEPENDENT_ORIGINAL_EVIDENCE_PASS_ROOT_ADMISSION_PENDING"
    assert target["repository"]==REPOSITORY and target["group"]==group and target["job"]==job
    assert target["source_commit"]==source and target["run"]==run and target["attempt"]==1
    assert target["report_commit"]==report==binding["original_report_commit"]
    original=evidence["groups"][group]
    assert original["report_commit"]==report and original["group_tree"]==target["group_tree"]
    assert original["outcome"]==review["original_outcomes"][group]==pair_bindings["original_outcomes"][group]
    outcome=original["outcome"]
    assert (outcome["planned_targets"],outcome["complete"],outcome["endpoint_count"],outcome["failed"],outcome["blocked"])==(total,count,prints,failed,blocked)
    assert pin_identity158(original["target_binding"])==pin_identity158(binding["original_metadata_binding"])
    assert pin_identity158(original["original_prefix"])==pin_identity158(binding["original_complete_prefix"])
    assert pin_identity158(original["original_manifest"])==pin_identity158(binding["original_collector_manifest"])
    assert len(target["pairs"])==count
    selected=target["pairs"][index]
    assert selected["module"]==name and selected["index"]==index
    assert selected["source"]==accepted["source"] and selected["object"]==accepted["object"]
    assert selected["imports"]==binding["imports"]==row["imports"]==accepted["imports"]
    assert selected["endpoints"]==accepted["endpoints"]==row["printed_endpoints"]
    assert selected["axioms"]==accepted["axioms"]==row["axioms"]
    assert selected["printed_endpoint_literals"]==accepted["printed_endpoint_literals"]==row["printed_endpoint_literals"]
    assert selected["namespace"]==accepted["namespace"]==row["namespace"]
    assert selected["resource_options"]==accepted["resource_options"]==row["resource_options"]
    for field in ("source_reviews","source_provenances","current_source_binding"):
        assert selected[field]==row[field]
    pair=selected["original_pair_receipt"]
    assert pair==binding["original_complete_pair"]==row["original_complete_pair"]
    assert pair["module"]==name and pair["index"]==index
    assert pair["stages"]==accepted["original_stage_receipts"]
    assert len(pair["stages"])==3 and all(stage["exit_code"]==0 for stage in pair["stages"])
    assert [stage["name"] for stage in pair["stages"]]==[
        "strict-build-"+str(index),"official-same-object-replay-"+str(index),"audit-imported-endpoints-"+str(index)]
    assert pin_identity158(selected["original_target_receipt"])==pin_identity158(accepted["original_receipt"])
    assert pair["receipt_sha256"]==accepted["original_receipt"]["sha256"]
    assert pin_identity158(selected["encoded_original_pair"])==pin_identity158(binding["packet"])==pin_identity158(accepted["encoded_packet"])
    assert pin_identity158(selected["independent_new_raw_seal"])==pin_identity158(binding["original_record_text_authority"])==pin_identity158(accepted["sole_root_raw_seal"])
    assert raw["schema"]=="P196_R8_ORIGINAL_NEW_RAW_PAIR_IDENTITY_SEAL_V1"
    assert raw["status"]=="PASS_RAW_AND_ORIGINAL_TARGET_IDENTITY_ROOT_ADMISSION_PENDING"
    assert raw["source_commit"]==source and raw["run"]==run and raw["attempt"]==1
    assert raw["group"]==group and raw["index"]==index and raw["module"]==name and raw["report_commit"]==report
    assert raw["new_source_decode_count"]==raw["new_object_decode_count"]==1
    assert raw["old_accepted_binary_decodes"]==raw["proof_invocations"]==0 and raw["admission_claimed"] is False
    assert pin_identity158(raw["encoded_packet"])==pin_identity158(binding["packet"])
    assert pin_identity158(raw["original_target_receipt"])==pin_identity158(accepted["original_receipt"])
    assert raw["imports"]==accepted["imports"] and raw["endpoints"]==accepted["endpoints"] and raw["axioms"]==accepted["axioms"]
    for kind in ("source","object"):
        descriptor=binding["record_bindings"][kind];seal=raw[kind]
        assert seal["pass"] is True and seal["new_decode_count"]==1
        assert pin_identity158(seal["raw_pin"])==descriptor["raw"]==accepted[kind]
        assert seal["original_tree_blob"]==accepted[kind]["blob"]
        assert seal["path"]==descriptor["original_path"]==pair[kind+"_path"]
        assert pin_identity158(seal["original_record_text"])==pin_identity158(descriptor["record_text"])
        assert seal["canonical_record_sha256"]==descriptor["canonical_record_sha256"]
        assert seal["compressed_base64_text_sha256"]==descriptor["compressed_base64_text_sha256"]
    assert raw["new_raw_pair_bytes"]==binding["raw_source_object_bytes"]
    assert all(set(values)<=set(("propext","Classical.choice","Quot.sound")) for values in accepted["axioms"].values())
    assert set(accepted["axioms"])==set(accepted["endpoints"])
    return accepted

def collect_previous163_members(manifest,registry,get):
    INPUT_PAIRS=163
    INPUT_MEMBERS=326
    TOTAL_RAW_MEMBER_BYTES=121099130
    baseline=manifest["baseline158"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["history08_original_authority"]
    admission=json.loads(get(authority["root_admission"]))
    evidence=json.loads(get(authority["original_evidence"]))
    review=json.loads(get(authority["independent_review"]))
    pair_bindings=json.loads(get(authority["independent_pair_bindings"]))
    assert all(baseline[key] is True for key in (
        "all158_registry_module_records_and_order_preserved",
        "all381_fetch_identities_and_order_preserved","all_twenty_two_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-a0-history158.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==pin_identity158(baseline["registry"])
    assert pin_identity158(previous_manifest["module_map"])==pin_identity158(baseline["module_map"])
    assert previous_manifest["input_pairs"]==158 and previous_manifest["input_members"]==316
    assert previous_manifest["input_raw_bytes"]==109290628
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:381]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:22]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:158]
    assert previous_registry["schema"]=="p196-actual196-a0-history08-input-registry158-v1"
    assert previous_registry["status"]=="EXACT_ACCEPTED_INPUT_UNION_151_PLUS_SEVEN_ORIGINAL_R7_PAIRS"
    assert previous_registry["count"]==len(previous_registry["pairs"])==158
    assert registry["base158_registry"]==metadata["original158_registry"]==baseline["registry"]
    assert metadata["original158_metadata"]==baseline["module_map"]
    assert registry["pairs"][:158]==previous_registry["pairs"]
    assert registry["all158_original_records_and_order_unchanged"] is True
    assert metadata["all158_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all258_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:158]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:258]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="p196-actual196-a0-history09-input-metadata163-v1"
    assert metadata["status"]=="EXACT_ACCEPTED_163_PAIR_METADATA_NO_NEW_BINARY_DECODE"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":163,"members":326,"raw_member_bytes":121099130,
        "source_bytes":2045914,"object_bytes":119053216,"base_pairs":158,"base_members":316,
        "base_raw_bytes":109290628,"added_pairs":5,"added_members":10,"added_raw_bytes":11808502,
        "accepted_project_edges":267}
    assert registry["original_admission"]==metadata["original_admission"]==authority["root_admission"]
    assert registry["independent_original_review"]==metadata["independent_original_review"]==authority["independent_review"]
    assert metadata["original_evidence"]==authority["original_evidence"]
    added=manifest["added_original_pairs"][22:]
    assert len(manifest["added_original_pairs"])==27 and len(added)==5
    assert [row["module"] for row in added]==registry["only_added_modules"]==metadata["only_added_modules"]==[
        row["module"] for row in admission["admitted"]]
    assert registry["pairs"][158:]==[row["registry_pair"] for row in added]
    assert list(metadata["modules"])[158:]==[row["module"] for row in added]
    assert manifest["topological_order"]==metadata["topological_order"]==[row["module"] for row in registry["pairs"]]
    assert [row["original_group"] for row in added]==["a0","b","b","history","history"]
    assert [row["original_group_index"] for row in added]==[0,0,1,0,1]
    assert metadata["original_raw_authorities"]==[
        {"module":row["module"],"pin":row["original_record_text_authority"]} for row in added]
    assert set(authority["groups"])=={"a0","b","history"}
    targets={group:json.loads(get(value["target_binding"])) for group,value in authority["groups"].items()}
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous158_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==316
    assert sum(map(len,bodies.values()))==109290628
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for binding in added:
        name=binding["module"];group=binding["original_group"];index=binding["original_group_index"]
        row=metadata["modules"][name];target=targets[group]
        assert binding["accepted_metadata_record"]==row
        assert binding["original_admission"]==row["original_admission"]==authority["root_admission"]
        assert binding["original_metadata_binding"]==row["original_target_metadata_binding"]==authority["groups"][group]["target_binding"]
        assert binding["original_record_text_authority"]==row["original_raw_authority"]
        assert row["original_metadata_review"]==authority["independent_review"]
        assert row["status"]=="ACCEPTED_ORIGINAL_HISTORY08_STRICT_REPLAY_AXIOM_AUDIT_PAIR"
        raw=json.loads(get(binding["original_record_text_authority"]))
        accepted=validate_history08_original_authority(binding,row,admission,evidence,review,
            pair_bindings,raw,target,baseline,authority)
        packet=read_history08_original_packet(binding,manifest,get)
        assert packet["schema"]=="P196_R8_ORIGINAL_COMPLETE_PAIR_ENCODED_TEXT_COPY_V1"
        assert packet["status"]=="COPY_ONLY_RAW_VALIDATION_AND_ROOT_ADMISSION_SEPARATE"
        assert packet["repository"]==REPOSITORY and packet["module"]==name and packet["group"]==group
        assert packet["index"]==index and packet["original_source_commit"]==admission["source_commit"]
        assert packet["original_run"]==52027582555 and packet["original_attempt"]==1
        assert packet["original_report_commit"]==binding["original_report_commit"]==target["report_commit"]
        assert packet["original_group_tree"]==target["group_tree"]
        assert pin_identity158(packet["original_prefix"])==pin_identity158(binding["original_complete_prefix"])
        assert pin_identity158(packet["original_manifest"])==pin_identity158(binding["original_collector_manifest"])
        assert packet["record_count"]==len(packet["records"])==2 and set(packet["records"])=={"source","object"}
        assert packet["raw_source_object_bytes"]==binding["raw_source_object_bytes"]
        assert packet["compressed_data_texts_preserved"] is True and packet["admission_claimed"] is False
        assert packet["source_object_raw_bytes_decoded_here"]==packet["accepted_binary_decodes"]==0
        assert packet["copy_checks"]["status"]=="PASS" and binding["preparation_raw_decode"] is False
        assert binding.get("packet_text_fragments")==row["original_encoded_locator"].get("packet_text_fragments")
        pair=binding["original_complete_pair"]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            record=packet["records"][kind];selected=binding["record_bindings"][kind]
            selected_original={k:v for k,v in selected.items() if k not in ("destination","encoding")}
            assert {k:v for k,v in record.items() if k!="raw_record_text"}==selected_original
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==rel and selected["original_path"]=="gate/payload/"+rel
            assert pair[kind+"_path"]==selected["original_path"] and selected["encoding"]=="zlib+base64"
            assert type(record["raw_record_text"]) is str
            record_text=record["raw_record_text"].encode("ascii")
            assert 0<len(record_text)<=manifest["limits"]["r8_maximum_record_text_bytes"]==2242809
            check_pin(record_text,selected["record_text"])
            assert selected["original_character_slice"]["end_exclusive"]-selected["original_character_slice"]["start"]==len(record_text)
            encoded=json.loads(record_text)
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]
            assert len(encoded["data"])==selected["compressed_base64_characters"]
            assert digest(encoded["data"].encode("ascii"))==selected["compressed_base64_text_sha256"]
            canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            assert digest(canonical)==selected["canonical_record_sha256"]==row["original_encoded_locator"][kind+"_record_sha256"]
            assert digest(encoded["data"].encode("ascii"))==row["original_encoded_locator"][kind+"_encoded_data_sha256"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind]==rel and row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            assert pin_identity158(row[kind+"_record"])==selected["raw"]==accepted[kind]
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",
            bodies[binding["record_bindings"]["source"]["destination"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["original_complete_prefix"],
            "original_complete_pair":pair,"packet":binding["packet"],
            "packet_text_fragments":binding.get("packet_text_fragments"),
            "original_raw_authority":binding["original_record_text_authority"],
            "original_target_binding":binding["original_metadata_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"record_texts_preserved":True,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==27
    modules=metadata["modules"];names=manifest["topological_order"];position={name:i for i,name in enumerate(names)}
    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)
    edges=[]
    for name in names:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==267
    assert sorted((x["from"],x["to"]) for x in edges)==sorted((x["from"],x["to"]) for x in metadata["accepted_project_edges"])
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2045914
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==119053216
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def validate_history09_original_authority(binding,row,entry,admission,raw,review,baseline,authority):
    name=binding["module"];group=binding["original_group"];index=binding["original_group_index"]
    assert binding["original_admission"]==row["original_admission"]==entry["root_admission"]
    assert admission["schema"]==binding["original_admission_schema"]==entry["schema"]
    assert admission["status"]==binding["original_admission_status"]==entry["status"]
    assert admission["reviewer"]=="/root" and admission["base_input_registry"]==baseline["registry"]
    assert [pair["module"] for pair in admission["accepted_pairs"]]==entry["modules"]
    assert admission["new_accepted_pairs"]==len(entry["modules"])
    selected=[pair for pair in admission["accepted_pairs"] if pair["module"]==name]
    assert len(selected)==1
    pair=selected[0]
    for key in ("source","object","source_blob","source_sha256","object_sha256","source_bytes",
                "object_bytes","object_git_blob_sha1_computed","imports","printed_endpoints","axioms",
                "original_source_ref","original_terminal_report_ref","original_run","original_attempt",
                "original_group","original_group_index","original_target_metadata_binding",
                "original_metadata_review","original_complete_prefix","original_collector_manifest",
                "source_reviews","status","accepted_scope","original_whole_run_conclusion"):
        assert pair[key]==row[key]
    assert pair["object_standalone_git_publication_claimed"] is False
    assert pair["new_compilation"] is False and pair["accepted_rebuild_required"] is False
    assert row["status"]=="ACCEPTED_ORIGINAL_HISTORY09_STRICT_REPLAY_AXIOM_AUDIT_PAIR"
    assert pair["original_source_ref"]==authority["source_commit"]=="060ae34ac2d06f77fe0d8d33170e32123588b4a1"
    assert pair["original_run"]==authority["run"]==52037402676
    assert pair["original_attempt"]==authority["attempt"]==1
    assert pair["original_terminal_report_ref"]==authority["terminal_report"]=="5e544d75f8befa1878432b3f116c07f9f473c457"
    assert pair["original_whole_run_conclusion"]==authority["whole_conclusion"]=="failure"
    assert admission["once_only_raw_seal"]==entry["raw_seal"]==binding["original_record_text_authority"]
    assert row["original_raw_authority"]==pair["original_raw_seal"]==entry["raw_seal"]
    assert row["original_metadata_review"]==binding["original_metadata_review"]==entry["metadata_review"]
    assert raw["status"]=="PASS_ONCE_ONLY_ORIGINAL_COMPLETED_PAIR_BYTES"
    assert raw["proof_invocations"]==0 and raw["admission"] is False
    assert raw["object_Git_SHA_is_computed_identity"] is True
    assert raw["object_standalone_Git_publication_claimed"] is False
    assert raw["actual196_resolved"] is False and admission["actual196_resolved"] is False
    if entry["schema"]=="P196_HISTORY09_A0_EARLIER_INVERSE_ROOT_ADMISSION_V1":
        assert entry["status"]=="ADMITTED_ONE_COMPLETE_ORIGINAL_SOURCE_OBJECT_PAIR"
        assert entry["modules"]==["P196.Actual196AZeroEarlierInverse"]
        assert admission["independent_review"]==entry["metadata_review"]
        assert admission["proof_invocations"]==admission["raw_object_redecodes"]==0
        assert admission["registry_mutated"] is False
        assert admission["independent_checks"]==1342 and admission["new_printed_endpoints"]==3
        assert raw["schema"]=="P196_HISTORY09_A0_COMPLETED_PAIR_RAW_SEAL_V1"
        assert raw["module"]==name and raw["source_commit"]==authority["source_commit"]
        assert raw["run"]==52037402676 and raw["attempt"]==1
        assert raw["report_commit"]==pair["original_report_ref"]==row["original_report_ref"]
        assert raw["prefix"]==binding["packet"]==row["original_complete_prefix"]
        assert raw["raw_source_decodes"]==raw["raw_object_decodes"]==1
        assert raw["old_accepted163_objects_decoded"]==0 and len(raw["records"])==2
        assert review["schema"]=="P196_HISTORY09_A0_EARLIER_INVERSE_INDEPENDENT_ORIGINAL_EVIDENCE_REVIEW_V1"
        assert review["status"]=="PASS_1342_ORIGINAL_SINGLE_PAIR_EVIDENCE_ROOT_ADMISSION_SEPARATE"
        assert review["counts"]["total_checks"]==1342 and review["counts"]["findings"]==0
        assert review["counts"]["complete_pairs"]==1 and review["counts"]["prints"]==3
        assert review["authority"]["raw_seal"]==entry["raw_seal"]
        assert review["authority"]["complete_prefix"]==binding["packet"]
        assert review["original_inputs"]["registry"]==baseline["registry"]
        assert review["original_inputs"]["metadata"]==baseline["module_map"]
        assert review["exact_pair"]["module"]==name
        assert review["exact_pair"]["endpoints"]==row["printed_endpoints"]
        assert review["exact_pair"]["axioms"]==row["axioms"]
        assert review["exact_pair"]["receipt"]==row["original_target_receipt"]
        complete=binding["original_complete_pair"]
        assert len(review["stages"])==len(complete["stages"])==3
        for reviewed,stage in zip(review["stages"],complete["stages"]):
            assert reviewed["name"]==stage["name"] and reviewed["exit_code"]==stage["exit_code"]==0
            assert reviewed["receipt"]["sha256"]==stage["receipt_sha256"]
            assert reviewed["log"]["sha256"]==stage["log_sha256"]
            assert reviewed["strict_object_unchanged"] is True
    else:
        assert entry["schema"]=="P196_HISTORY09_THREE_ORIGINAL_PAIR_ADMISSION_V1"
        assert entry["status"]=="ADMITTED_THREE_COMPLETE_ORIGINAL_SOURCE_OBJECT_PAIRS"
        assert entry["modules"]==["P196.Actual196FullBCentreFinite",
            "P196.Direct196Overflow.Finite110","P196.Actual196Finite129"]
        assert admission["metadata_review"]==entry["metadata_review"]
        assert admission["review_proof_invocations"]==admission["review_finite_or_inverse_queries"]==0
        assert admission["new_printed_endpoints"]==7
        assert all(value is False for value in admission["preservation"].values())
        assert raw["schema"]=="P196_HISTORY09_THREE_COMPLETED_PAIRS_RAW_SEAL_V1"
        assert raw["original_source"]==authority["source_commit"] and raw["original_run"]==52037402676
        assert raw["attempt"]==1 and raw["metadata_review"]==entry["metadata_review"]
        assert raw["prefixes"][group]==binding["packet"]
        assert raw["raw_source_decodes"]==raw["raw_object_decodes"]==3 and len(raw["records"])==6
        assert raw["old_accepted163_object_decodes"]==raw["EarlierInverse_redecodes"]==0
        assert raw["A6_historical_redecodes"]==raw["failed_object_decodes"]==0
        assert review["schema"]=="P196_HISTORY09_THREE_COMPLETED_OUTPUTS_METADATA_REVIEW_V1"
        assert review["status"]=="PASS_METADATA_RAW_SEAL_PENDING"
        assert review["pass"] is True and review["data_checks"]==len(review["checks"])==1428
        assert all(check["pass"] is True for check in review["checks"])
        assert review["raw_source_decodes"]==review["raw_object_decodes"]==0
        assert review["accepted_binary_decodes"]==review["proof_invocations"]==0
        assert review["admission"] is False
        completed=[item for item in review["completed"] if item["module"]==name]
        assert len(completed)==1
        completed=completed[0]
        assert completed["group"]==group and completed["index"]==index
        assert completed["endpoints"]==row["printed_endpoints"] and completed["axioms"]==row["axioms"]
        assert completed["receipt"]==row["original_target_receipt"]
        assert completed["source_path"]==pair["original_encoded_locator"]["source_path"]
        assert completed["object_path"]==pair["original_encoded_locator"]["object_path"]
        assert completed["source"]==binding["record_bindings"]["source"]["raw"]
        assert completed["object"]=={key:row["object_"+key] for key in ("sha256","bytes")}
    accepted={}
    for kind in ("source","object"):
        selected=binding["record_bindings"][kind]
        path=selected["original_path"]
        assert path==pair["original_encoded_locator"][kind+"_path"]
        sealed=[record for record in raw["records"] if record["path"]==path]
        assert len(sealed)==1
        sealed=sealed[0]
        assert sealed==selected["raw_seal_record"] and sealed["raw_decodes"]==1
        assert sealed["encoding"]==selected["encoding"]=="zlib+base64"
        assert pin_identity158(sealed)==selected["raw"]==pin_identity158(row[kind+"_record"])
        assert sealed["sha256"]==row[kind+"_sha256"] and sealed["bytes"]==row[kind+"_bytes"]
        if group=="a0":
            assert review["exact_pair"][kind]==sealed
        else:
            assert sealed["module"]==name and sealed["group"]==group
            assert sealed["kind"]==kind and sealed["state"]=="SEALED"
        accepted[kind]=selected["raw"]
    return accepted

def collect_previous167_members(manifest,registry,get):
    INPUT_PAIRS=167
    INPUT_MEMBERS=334
    TOTAL_RAW_MEMBER_BYTES=125963588
    baseline=manifest["baseline163"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["history09_original_authority"]
    copy_authority=json.loads(get(manifest["history09_encoded_copy_authority"]))
    assert all(baseline[key] is True for key in (
        "all163_registry_module_records_and_order_preserved",
        "all403_fetch_identities_and_order_preserved","all_twenty_seven_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-a0-history163.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==pin_identity158(baseline["registry"])
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==163 and previous_manifest["input_members"]==326
    assert previous_manifest["input_raw_bytes"]==121099130
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:403]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:27]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:163]
    assert previous_registry["schema"]=="p196-actual196-a0-history09-input-registry163-v1"
    assert previous_registry["status"]=="EXACT_ACCEPTED_INPUT_UNION_158_PLUS_FIVE_ORIGINAL_R8_PAIRS"
    assert previous_registry["count"]==len(previous_registry["pairs"])==163
    assert registry["base163_registry"]==metadata["original163_registry"]==baseline["registry"]
    assert metadata["original163_metadata"]==baseline["module_map"]
    assert registry["pairs"][:163]==previous_registry["pairs"]
    assert registry["all163_original_records_and_order_unchanged"] is True
    assert metadata["all163_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all267_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:163]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:267]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="p196-actual196-a0-history10-input-metadata167-v1"
    assert metadata["status"]=="EXACT_ACCEPTED_167_PAIR_METADATA_NO_NEW_BINARY_DECODE"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":167,"members":334,"raw_member_bytes":125963588,
        "source_bytes":2089820,"object_bytes":123873768,"base_pairs":163,"base_members":326,
        "base_raw_bytes":121099130,"added_pairs":4,"added_members":8,"added_raw_bytes":4864458,
        "accepted_project_edges":271}
    entries=authority["admissions"]
    assert len(entries)==2
    assert registry["original_admissions"]==metadata["original_admissions"]==[e["root_admission"] for e in entries]
    assert registry["original_metadata_reviews"]==metadata["original_metadata_reviews"]==[e["metadata_review"] for e in entries]
    assert metadata["original_raw_authorities"]==[e["raw_seal"] for e in entries]
    assert metadata["original_encoded_copy_authority"]==manifest["history09_encoded_copy_authority"]
    assert copy_authority["schema"]=="p196.actual196.history09.four-original-encoded-record-binding.v1"
    assert copy_authority["status"]=="PASS_DATA_ONLY_ENCODED_TEXT_BINDING_NO_RAW_DECODE"
    assert copy_authority["baseline_registry"]==baseline["registry"]
    assert copy_authority["baseline_metadata"]==baseline["module_map"]
    assert copy_authority["root_admissions"]==registry["original_admissions"]
    assert copy_authority["raw_seals"]==metadata["original_raw_authorities"]
    assert copy_authority["data_checks"]==len(copy_authority["checks"])==99
    assert all(check["pass"] is True for check in copy_authority["checks"])
    assert copy_authority["raw_source_decodes"]==copy_authority["raw_object_decodes"]==0
    assert copy_authority["accepted_proofs_rebuilt"]==copy_authority["new_mathematical_admissions"]==0
    assert copy_authority["source_or_object_bytes_modified"] is False
    assert copy_authority["transport_uses_original_complete_prefixes"] is True
    added=manifest["added_original_pairs"][27:]
    assert len(manifest["added_original_pairs"])==31 and len(added)==4
    names=[row["module"] for row in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==[
        name for entry in entries for name in entry["modules"]]
    assert names==["P196.Actual196AZeroEarlierInverse","P196.Actual196FullBCentreFinite",
        "P196.Direct196Overflow.Finite110","P196.Actual196Finite129"]
    assert [row["original_group"] for row in added]==["a0","full_b","finite_recovery","finite_recovery"]
    assert [row["original_group_index"] for row in added]==[0,0,0,1]
    assert registry["pairs"][163:]==[row["registry_pair"] for row in added]
    assert list(metadata["modules"])[163:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[row["module"] for row in registry["pairs"]]
    assert authority["complete_pairs"]==4 and authority["printed_endpoints"]==10
    assert set(authority["original_prefixes"])=={"a0","full_b","finite_recovery"}
    assert copy_authority["original_prefixes"]==[authority["original_prefixes"][group]
        for group in ("a0","full_b","finite_recovery")]
    admissions={entry["root_admission"]["blob"]:json.loads(get(entry["root_admission"])) for entry in entries}
    reviews={entry["metadata_review"]["blob"]:json.loads(get(entry["metadata_review"])) for entry in entries}
    raw_seals={entry["raw_seal"]["blob"]:json.loads(get(entry["raw_seal"])) for entry in entries}
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous163_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==326
    assert sum(map(len,bodies.values()))==121099130
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for binding in added:
        name=binding["module"];group=binding["original_group"];index=binding["original_group_index"]
        row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        candidates=[entry for entry in entries if name in entry["modules"]]
        assert len(candidates)==1
        entry=candidates[0]
        admission=admissions[entry["root_admission"]["blob"]]
        raw=raw_seals[entry["raw_seal"]["blob"]]
        review=reviews[entry["metadata_review"]["blob"]]
        accepted=validate_history09_original_authority(binding,row,entry,admission,raw,review,baseline,authority)
        copied=[item for item in copy_authority["records"] if item["module"]==name]
        assert len(copied)==1
        copied=copied[0]
        assert copied["group"]==group and copied["index"]==index
        assert copied["original_admission"]==binding["original_admission"]
        assert copied["original_raw_seal"]==binding["original_record_text_authority"]
        assert copied["original_prefix"]==binding["packet"]==binding["original_complete_prefix"]
        assert copied["complete_pair"]==binding["original_complete_pair"]==row["original_complete_pair"]
        assert binding["packet"]==authority["original_prefixes"][group]
        packet_bytes=get(binding["packet"])
        assert 0<len(packet_bytes)<=manifest["limits"]["r9_maximum_original_prefix_bytes"]==2033233
        packet_text=packet_bytes.decode("ascii")
        packet=json.loads(packet_text)
        assert packet["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
        assert packet["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
        assert packet["source_commit"]==authority["source_commit"] and packet["group"]==group
        assert str(packet["run_id"])=="52037402676" and str(packet["run_attempt"])=="1"
        assert packet["accepted_input_count"]==163 and packet["accepted_dependency_payloads_embedded"] is False
        assert packet["acceptance_claimed"] is False and packet["original_master_was_not_rewritten"] is True
        assert packet["terminal_or_missing_outcomes_were_not_synthesized"] is True
        complete=[item for item in packet["captured_complete_pairs"] if item["module"]==name]
        assert len(complete)==1 and complete[0]==binding["original_complete_pair"]
        pair=complete[0]
        assert name in packet["captured_complete_targets"] and name in packet["original_completed_targets"]
        assert pair["index"]==index and pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==row["original_target_receipt"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        stages=pair["stages"]
        assert len(stages)==3
        for stage,prefix in zip(stages,("strict-build-","official-same-object-replay-","audit-imported-endpoints-")):
            assert stage["name"]==prefix+str(index) and stage["exit_code"]==0
            assert re.fullmatch(r"[0-9a-f]{64}",stage["receipt_sha256"])
            assert re.fullmatch(r"[0-9a-f]{64}",stage["log_sha256"])
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            assert {key:value for key,value in selected.items() if key!="destination"}==copied["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            bounds=selected["original_character_slice"]
            start=bounds["start"];end=bounds["end_exclusive"]
            assert type(start) is int and type(end) is int and 0<=start<end<=len(packet_text)
            record_text=packet_text[start:end].encode("ascii")
            assert len(record_text)<=manifest["limits"]["r9_maximum_original_record_text_bytes"]==1785989
            check_pin(record_text,selected["record_text"])
            encoded=json.loads(record_text)
            assert encoded==packet["files"][selected["original_path"]]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_data_characters"]
            assert digest(encoded["data"].encode("ascii"))==selected["compressed_base64_text_sha256"]
            canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            assert digest(canonical)==selected["canonical_record_sha256"]==row["original_encoded_locator"][kind+"_record_sha256"]
            assert selected["compressed_base64_text_sha256"]==row["original_encoded_locator"][kind+"_encoded_data_sha256"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            assert pin_identity158(row[kind+"_record"])==selected["raw"]==accepted[kind]
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",
            bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["original_complete_prefix"],"original_complete_pair":pair,
            "packet":binding["packet"],"original_raw_authority":binding["original_record_text_authority"],
            "original_metadata_review":binding["original_metadata_review"],
            "original_target_binding":binding["original_metadata_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"record_texts_preserved":True,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==31
    modules=metadata["modules"];names=manifest["topological_order"];position={name:i for i,name in enumerate(names)}
    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)
    edges=[]
    for name in names:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==271
    assert sorted((x["from"],x["to"]) for x in edges)==sorted((x["from"],x["to"]) for x in metadata["accepted_project_edges"])
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2089820
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==123873768
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def validate_core01_original_authority(binding,row,admission,raw,review,target_binding,authority):
    name=binding["module"];index=binding["original_group_index"]
    assert binding["original_group"]=="core" and index in (0,1)
    assert binding["original_admission"]==row["original_admission"]==authority["root_admission"]
    assert admission["schema"]=="P196_CORE01_TWO_ORIGINAL_PAIR_ROOT_ADMISSION_V1"
    assert admission["status"]=="ADMITTED_TWO_COMPLETE_ORIGINAL_SOURCE_OBJECT_PAIRS"
    assert admission["reviewer"]=="/root" and admission["independent_reviewer"]=="/root/cap_analysis"
    assert admission["original_source_ref"]==authority["source_commit"]=="fabb5a79c146bf58fbd5a0478d9af69852286568"
    assert admission["original_terminal_report_ref"]==authority["terminal_report"]=="1e008ce5a60cbfd1c4a9b1a56e2fc1786c191774"
    assert admission["original_run"]==authority["run"]==52041558093 and admission["attempt"]==authority["attempt"]==1
    assert admission["base_input_registry"]==authority["original_input_registry"]
    assert admission["independent_metadata_review"]==binding["original_metadata_review"]==authority["metadata_review"]
    assert admission["once_only_raw_seal"]==binding["original_raw_authority"]==authority["raw_seal"]
    assert [pair["module"] for pair in admission["accepted_pairs"]]==authority["modules"]
    assert admission["new_accepted_pairs"]==admission["new_printed_endpoints"]==2
    assert all(item["pass"] is True for item in admission["root_identity_checks"])
    assert admission["review_proof_invocations"]==admission["review_inverse_queries"]==0
    assert admission["registry_mutated"] is False and admission["actual196_resolved"] is False
    assert all(value is False for value in admission["preservation"].values())
    selected=[pair for pair in admission["accepted_pairs"] if pair["module"]==name]
    assert len(selected)==1
    pair=selected[0]
    for key,value in pair.items():
        if key=="module":
            assert value==name
        elif key=="original_encoded_locator":
            assert all(row[key][field]==expected for field,expected in value.items())
        else:
            assert row[key]==value
    assert row["status"]=="ACCEPTED_ORIGINAL_CORE01_STRICT_REPLAY_AXIOM_AUDIT_PAIR"
    assert row["original_whole_run_conclusion"]==authority["whole_conclusion"]=="success"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["object_standalone_git_publication_claimed"] is False
    assert row["original_raw_authority"]==row["original_raw_seal"]==authority["raw_seal"]
    assert row["original_metadata_review"]==authority["metadata_review"]
    assert row["original_target_binding"]==binding["original_target_binding"]==authority["target_binding"]
    assert review["schema"]=="P196_CORE01_ORIGINAL_COMPLETE_INDEPENDENT_EVIDENCE_REVIEW_V1"
    assert review["status"]=="PASS_COMPLETE_METADATA_REVIEW_ROOT_RAW_SEAL_AND_ADMISSION_SEPARATE"
    assert review["reviewer"]=="/root/cap_analysis"
    assert review["original"]["source_commit"]==authority["source_commit"]
    assert review["original"]["report_commit"]==authority["terminal_report"]
    assert review["original"]["run_id"]==52041558093 and review["original"]["attempt"]==1
    assert review["original"]["job_id"]==160911218248 and review["original"]["group"]=="core"
    assert review["original"]["run_conclusion"]=="success"
    assert pin_identity158(review["fixed_authorities"]["accepted_registry"])==authority["original_input_registry"]
    assert pin_identity158(review["fixed_authorities"]["accepted_metadata"])==authority["original_input_metadata"]
    assert pin_identity158(review["fixed_authorities"]["source_cut"])==admission["source_cut"]
    assert admission["independent_checks"]==review["checks"]
    assert review["checks"]["data_total"]==4539 and review["checks"]["source_scope_dispositions"]==8
    assert review["checks"]["total"]==4547
    assert review["counts"]=={"original_accepted_pairs":163,"original_accepted_members":326,
        "original_accepted_raw_bytes":121099130,"new_complete_pairs":2,"new_complete_prints":2,
        "new_source_bytes":8287,"new_object_bytes":478304,"new_pair_raw_bytes":486591,
        "strict_builds":2,"same_object_replays":2,"imported_endpoint_audits":2,
        "failed_targets":0,"blocked_targets":0}
    assert review["raw_payload_decodes"]==review["accepted_proof_rebuilds"]==review["review_proof_invocations"]==0
    assert review["root_admission_claimed"] is False and review["actual196_resolved"] is False
    assert pin_identity158(review["target_binding"])==authority["target_binding"]
    assert pin_identity158(review["original_evidence"]["prefix"])==authority["original_prefix"]==binding["packet"]
    assert raw["schema"]=="P196_CORE01_ORIGINAL_ONCE_ONLY_RAW_SEAL_V1"
    assert raw["status"]=="PASS_FOUR_ORIGINAL_COMPLETE_RECORD_IDENTITIES"
    assert raw["original_source"]==authority["source_commit"] and raw["original_report"]==authority["terminal_report"]
    assert raw["original_run"]==52041558093 and raw["attempt"]==1
    assert raw["prefix"]==authority["original_prefix"] and raw["metadata_review"]==authority["metadata_review"]
    assert raw["target_bindings"]==authority["target_binding"]
    assert raw["raw_source_decodes"]==raw["raw_object_decodes"]==2 and len(raw["records"])==4
    assert raw["old_accepted163_object_decodes"]==raw["previously_sealed_object_decodes"]==0
    assert raw["raw_bytes"]==486591 and raw["proof_invocations"]==0 and raw["admission"] is False
    assert raw["object_Git_SHA_is_computed_identity"] is True
    assert raw["object_standalone_Git_publication_claimed"] is False and raw["actual196_resolved"] is False
    assert target_binding["schema"]=="P196_CORE01_ORIGINAL_TWO_TARGET_BINDING_V1"
    assert target_binding["status"]=="METADATA_SOURCE_RECEIPT_BINDINGS_COMPLETE_RAW_SEAL_AND_ROOT_ADMISSION_SEPARATE"
    assert target_binding["original_source_commit"]==authority["source_commit"]
    assert target_binding["original_report_commit"]==authority["terminal_report"]
    assert target_binding["original_run"]==52041558093 and target_binding["original_attempt"]==1
    assert target_binding["original_job"]==160911218248
    assert target_binding["totals"]=={"pairs":2,"source_bytes":8287,"object_bytes":478304,
        "raw_pair_bytes":486591,"prints":2}
    assert target_binding["raw_object_decodes"]==target_binding["raw_source_decodes"]==0
    assert target_binding["accepted"] is False and target_binding["actual196_resolved"] is False
    assert pin_identity158(target_binding["complete_originals"]["prefix"])==binding["packet"]
    assert [item["module"] for item in target_binding["targets"]]==authority["modules"]
    target=target_binding["targets"][index]
    assert target["module"]==name and target["index"]==index
    assert target["imports"]==row["imports"] and target["endpoints"]==row["printed_endpoints"]
    assert target["axioms"]==row["axioms"] and target["stages"]==row["original_stages"]
    assert target["receipt"]==row["original_target_metadata_binding"]
    assert target["predecessor_objects"]==row["original_predecessor_objects"]
    assert target["raw_identity_status"]=="METADATA_JOIN_ONLY_ROOT_ONCE_ONLY_RAW_SEAL_REQUIRED"
    assert len(target["stages"])==3 and all(stage["exit_code"]==0 for stage in target["stages"])
    for endpoint in target["endpoints"]:
        assert target["axioms"][endpoint]==["propext","Classical.choice","Quot.sound"]
    accepted={}
    for kind in ("source","object"):
        record=binding["record_bindings"][kind]
        matches=[item for item in raw["records"] if item["module"]==name and item["kind"]==kind]
        assert len(matches)==1
        sealed=matches[0]
        assert sealed==record["raw_seal_record"] and sealed["state"]=="SEALED" and sealed["raw_decodes"]==1
        assert sealed["path"]==record["original_path"]==row["original_encoded_locator"][kind+"_path"]
        assert sealed["encoding"]==record["encoding"]=="zlib+base64"
        assert pin_identity158(sealed)==record["raw"]==target[kind]==pin_identity158(row[kind+"_record"])
        assert sealed["sha256"]==row[kind+"_sha256"] and sealed["bytes"]==row[kind+"_bytes"]
        accepted[kind]=record["raw"]
    return accepted

def collect_previous169_members(manifest,registry,get):
    INPUT_PAIRS,INPUT_MEMBERS,TOTAL_RAW_MEMBER_BYTES=169,338,126450179
    baseline=manifest["baseline167"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["core01_original_authority"]
    copy_authority=json.loads(get(manifest["core01_encoded_copy_authority"]))
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    target_binding=json.loads(get(authority["target_binding"]))
    assert all(baseline[key] is True for key in (
        "all167_registry_module_records_and_order_preserved",
        "all416_fetch_identities_and_order_preserved","all_thirty_one_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-a0-history167.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==167 and previous_manifest["input_members"]==334
    assert previous_manifest["input_raw_bytes"]==125963588
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:416]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:31]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:167]
    assert previous_registry["schema"]=="p196-actual196-a0-history10-input-registry167-v1"
    assert previous_registry["status"]=="EXACT_ACCEPTED_INPUT_UNION_163_PLUS_FOUR_ORIGINAL_R9_PAIRS"
    assert previous_registry["count"]==len(previous_registry["pairs"])==167
    assert registry["base167_registry"]==metadata["original167_registry"]==baseline["registry"]
    assert metadata["original167_metadata"]==baseline["module_map"]
    assert registry["pairs"][:167]==previous_registry["pairs"]
    assert registry["all167_original_records_and_order_unchanged"] is True
    assert metadata["all167_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all271_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:167]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:271]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="p196.actual196.core02.accepted169-metadata.v1"
    assert metadata["status"]=="EXACT_ACCEPTED_INPUT_METADATA_167_PLUS_TWO_ORIGINAL_CORE01_PAIRS"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":169,"members":338,"raw_member_bytes":126450179,
        "source_bytes":2098107,"object_bytes":124352072,"base_pairs":167,"base_members":334,
        "base_raw_bytes":125963588,"added_pairs":2,"added_members":4,"added_raw_bytes":486591,
        "accepted_project_edges":274}
    assert authority["original_input_registry"]==previous_manifest["baseline163"]["registry"]
    assert authority["original_input_metadata"]==previous_manifest["baseline163"]["module_map"]
    assert registry["original_admission"]==metadata["original_admission"]==authority["root_admission"]
    assert registry["independent_original_review"]==metadata["independent_original_review"]==authority["metadata_review"]
    assert metadata["original_raw_authority"]==authority["raw_seal"]
    assert metadata["original_encoded_copy_authority"]==manifest["core01_encoded_copy_authority"]
    assert copy_authority["schema"]=="P196_CORE02_ACCEPTED169_ORIGINAL_CORE01_ENCODED_BINDINGS_V1"
    assert copy_authority["status"]=="AUTHOR_EXACT_ORIGINAL_JSON_AND_ENCODED_STREAM_BINDINGS_NO_DECODE"
    assert copy_authority["original_packets_modified"] is False
    assert copy_authority["original_encoded_streams_changed"] is False
    assert copy_authority["raw_payload_decodes"]==copy_authority["proof_invocations"]==0
    added=manifest["added_original_pairs"][31:]
    assert len(manifest["added_original_pairs"])==33 and len(added)==2
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==["P196.Actual196BSecondNongrowingElevenAncestryCore",
        "P196.Actual196BSecondNongrowingElevenAncestrySecondCore"]
    assert [binding["original_group"] for binding in added]==["core","core"]
    assert [binding["original_group_index"] for binding in added]==[0,1]
    assert registry["pairs"][167:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[167:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert [record["module"] for record in copy_authority["records"]]==names
    assert authority["complete_pairs"]==authority["printed_endpoints"]==2
    assert authority["creation_time_pending_labels_are_historical"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0
    assert registry["frozen_R10_inputs_changed"] is False and metadata["frozen_R10_inputs_changed"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous167_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==334 and len(original_verification)==31
    assert sum(map(len,bodies.values()))==125963588
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    packet_bytes=get(authority["original_prefix"])
    assert len(packet_bytes)==manifest["limits"]["core01_maximum_original_prefix_bytes"]==411052
    packet_text=packet_bytes.decode("ascii")
    packet=json.loads(packet_text)
    assert packet["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert packet["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert packet["source_commit"]==authority["source_commit"] and packet["group"]=="core"
    assert str(packet["run_id"])=="52041558093" and str(packet["run_attempt"])=="1"
    assert packet["source_plan_sha256"]==target_binding["source_plan"]["sha256"]
    assert packet["original_master_status"]=="passed" and packet["original_process_returncode"]==0
    assert packet["accepted_input_count"]==163 and packet["accepted_dependency_payloads_embedded"] is False
    assert packet["acceptance_claimed"] is False and packet["original_master_was_not_rewritten"] is True
    assert packet["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert packet["original_completed_targets"]==packet["captured_complete_targets"]==names
    assert packet["captured_endpoint_count"]==2 and packet["original_blocked_targets"] is None
    assert packet["unaccepted_object_inventory"]=={}
    assert [pair["module"] for pair in packet["captured_complete_pairs"]]==names
    for binding,copied,pair in zip(added,copy_authority["records"],packet["captured_complete_pairs"]):
        name=binding["module"];index=binding["original_group_index"]
        row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        accepted=validate_core01_original_authority(binding,row,admission,raw,review,target_binding,authority)
        assert copied["module"]==name and copied["original_admission"]==binding["original_admission"]
        assert copied["prior_once_only_raw_seal"]==binding["original_raw_authority"]
        assert copied["original_prefix"]==binding["packet"]==authority["original_prefix"]
        assert copied["encoded_locator"]==row["original_encoded_locator"]
        assert copied["complete_pair"]==binding["original_complete_pair"]==row["original_complete_pair"]==pair
        assert pair["index"]==index and pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==row["original_target_metadata_binding"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        receipt_record=packet["files"][pair["receipt_path"]]
        assert receipt_record["sha256"]==pair["receipt_sha256"]
        assert receipt_record["bytes"]==row["original_target_metadata_binding"]["bytes"]
        stages=pair["stages"]
        assert len(stages)==len(row["original_stages"])==3
        for stage,record,prefix in zip(stages,row["original_stages"],
                ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")):
            assert stage["name"]==record["name"]==prefix+str(index)
            assert stage["exit_code"]==record["exit_code"]==0
            assert stage["receipt_sha256"]==record["receipt"]["sha256"]
            assert stage["log_sha256"]==record["log"]["sha256"]
            for extension,key in (("json","receipt"),("log","log")):
                saved=packet["files"]["gate/"+stage["name"]+"."+extension]
                assert saved["sha256"]==record[key]["sha256"] and saved["bytes"]==record[key]["bytes"]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            assert copied[kind+"_record"]==row[kind+"_record"]
            assert pin_identity158(copied[kind+"_record"])==selected["raw"]==accepted[kind]
            bounds=selected["original_character_slice"]
            start=bounds["start"];end=bounds["end_exclusive"]
            assert type(start) is int and type(end) is int and 0<=start<end<=len(packet_text)
            record_text=packet_text[start:end].encode("ascii")
            assert 0<len(record_text)<=manifest["limits"]["core01_maximum_original_record_text_bytes"]==130564
            check_pin(record_text,selected["record_text"])
            assert selected["record_text"]==row["original_encoded_locator"][kind+"_record_text"]
            encoded=json.loads(record_text)
            assert encoded==packet["files"][selected["original_path"]]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_data_characters"]
            assert digest(encoded["data"].encode("ascii"))==selected["compressed_base64_text_sha256"]
            canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            assert digest(canonical)==selected["canonical_record_sha256"]==row["original_encoded_locator"][kind+"_record_sha256"]
            assert selected["compressed_base64_text_sha256"]==row["original_encoded_locator"][kind+"_encoded_data_sha256"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",
            bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["packet"],"original_complete_pair":pair,
            "original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],
            "original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"record_texts_preserved":True,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==33
    modules=metadata["modules"];names=manifest["topological_order"];position={name:i for i,name in enumerate(names)}
    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)
    edges=[]
    for name in names:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==274
    assert edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2098107
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==124352072
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def validate_history10_original_authority(binding,row,admission,raw,review,target_binding,authority):
    name=binding["module"];group=binding["original_group"];index=binding["original_group_index"]
    assert group in ("b","full_b") and index==0
    assert binding["original_admission"]==pin_identity158(row["original_admission"])==authority["root_admission"]
    assert admission["schema"]=="p196.root.original-r10-two-pair-admission.v1"
    assert admission["status"]=="ADMITTED_ORIGINAL_STRICT_REPLAY_ENDPOINT_AUDIT_AND_RAW_IDENTITY"
    assert admission["reviewer"]=="root"
    original=admission["original_run"]
    assert original==review["original_run"]==target_binding["original_run"]
    assert original["run_id"]==authority["run"]==52045560636 and original["attempt"]==authority["attempt"]==1
    assert original["source_commit"]==authority["source_commit"]=="e69f5b299fb8d5f42659a63e7d915569da24b473"
    assert original["terminal_report"]==authority["terminal_report"]=="99f7cc5fcf2a8f2514a3cff681ff93f3f73fc234"
    assert original["overall_conclusion"]==authority["whole_conclusion"]=="failure"
    assert original["groups"]=={"a0":{"completed":0,"failed":1,"blocked":21,"completed_endpoint_prints":0,"master_status":"failed"},
        "b":{"completed":1,"failed":1,"blocked":41,"completed_endpoint_prints":2,"master_status":"failed"},
        "full_b":{"completed":1,"failed":0,"blocked":0,"completed_endpoint_prints":2,"master_status":"passed"}}
    assert pin_identity158(admission["independent_metadata_review"])==binding["original_metadata_review"]==authority["metadata_review"]
    assert pin_identity158(admission["independent_pair_binding"])==binding["original_target_binding"]==authority["target_binding"]
    assert pin_identity158(admission["raw_seal"])==binding["original_raw_authority"]==authority["raw_seal"]
    assert admission["delta"]=={"pairs":2,"members":4,"source_bytes":36323,"object_bytes":1553384,
        "raw_bytes":1589707,"printed_endpoints":4,"direct_project_edges_added":3}
    assert admission["preservation"]=={"overall_run_conclusion":"failure","failed_targets":2,"blocked_targets":62,
        "old_accepted_pairs_rebuilt":0,"old_raw_records_redecoded":0,"original_attempt_reruns":0,"source_changes":0}
    assert admission["strict_gate"]["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
    assert admission["strict_gate"]["resource_parameters_unchanged"] is True
    assert admission["actual196_resolved"] is False
    assert [pair["module"] for pair in admission["completed_pairs"]]==authority["modules"]
    selected=[pair for pair in admission["completed_pairs"] if pair["module"]==name]
    assert len(selected)==1
    pair=selected[0]
    target_matches=[item for item in target_binding["completed_pairs"] if item["module"]==name]
    assert len(target_matches)==1
    target=target_matches[0]
    updates={"raw_identity_status":"COMPLETE_SEALED_ORIGINAL_BYTES",
        "raw_byte_identity_status":"COMPLETE_SEALED_ORIGINAL_BYTES","admission_status":"ROOT_ADMITTED"}
    assert set(pair)==set(target)|{"root_raw_records"}
    for key,value in target.items():
        assert pair[key]==(updates[key] if key in updates else value)
    assert pair["group"]==group and pair["index"]==index
    assert pair["run_id"]==52045560636 and pair["run_attempt"]==1
    assert pair["original_source_ref"]==row["original_source_ref"]==authority["source_commit"]
    assert pair["original_terminal_report_ref"]==row["original_terminal_report_ref"]==authority["terminal_report"]
    assert pair["receipt"]==row["original_target_metadata_binding"]
    assert pair["imports"]==binding["imports"]==row["imports"]
    assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
    assert pair["stages"]==row["original_stages"] and pair["predecessor_objects"]==row["original_predecessor_objects"]=={}
    assert len(pair["stages"])==3 and all(stage["exit_code"]==0 for stage in pair["stages"])
    assert row["status"]=="ACCEPTED_ORIGINAL_HISTORY10_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["original_run"]==52045560636 and row["original_attempt"]==1
    assert row["original_group"]==group and row["original_group_index"]==0
    assert row["original_whole_run_conclusion"]=="failure"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["object_standalone_git_publication_claimed"] is False
    assert pin_identity158(row["original_raw_authority"])==pin_identity158(row["original_raw_seal"])==authority["raw_seal"]
    assert pin_identity158(row["original_metadata_review"])==authority["metadata_review"]
    assert pin_identity158(row["original_target_binding"])==authority["target_binding"]
    assert pin_identity158(row["original_complete_prefix"])==binding["packet"]==authority["groups"][group]["prefix"]
    assert pin_identity158(row["original_collector_manifest"])==binding["original_collector_manifest"]==authority["groups"][group]["manifest"]
    assert review["schema"]=="P196_HISTORY10_ORIGINAL_TWO_COMPLETE_INDEPENDENT_METADATA_REVIEW_V1"
    assert review["status"]=="PASS11139_DATA_PLUS8_SCOPE_RAW_SEAL_AND_ROOT_ADMISSION_REQUIRED"
    assert review["reviewer"]=="/root/cap_analysis" and review["result"]=="NO_ORIGINAL_EVIDENCE_FINDING"
    assert review["counts"]=={"data_checks":11139,"scope_dispositions":8,"total_checks":11147,
        "new_original_complete_pairs":2,"new_members":4,"new_raw_declared_bytes":1589707,
        "new_endpoint_prints":4,"raw_payload_decodes":0}
    assert pin_identity158(review["pair_binding"])==authority["target_binding"]
    assert review["frozen_input_scope"]==target_binding["frozen_input_scope"]
    frozen=review["frozen_input_scope"]
    assert frozen["pairs"]==167 and frozen["members"]==334 and frozen["raw_bytes"]==125963588 and frozen["edges"]==271
    assert pin_identity158(frozen["registry"])==authority["original_input_registry"]
    assert pin_identity158(frozen["metadata"])==authority["original_input_metadata"]
    assert review["source_changes"]==review["original_outcome_changes"]==0
    assert review["accepted_proofs_rebuilt"]==review["original_attempt_reruns"]==review["execution_ref_mutations"]==0
    assert review["new_accepted_pairs_claimed"]==0 and review["candidate_findings"]==[]
    assert review["actual196_resolved"] is False
    assert target_binding["schema"]=="P196_HISTORY10_TWO_ORIGINAL_COMPLETE_TARGET_METADATA_BINDING_V1"
    assert target_binding["status"]=="COMPLETE_INDEPENDENT_METADATA_PASS_RAW_IDENTITY_AND_ROOT_ADMISSION_PENDING"
    assert target_binding["raw_payload_decodes"]==target_binding["proof_invocations"]==target_binding["new_admissions"]==0
    assert target_binding["activation_ref_mutations"]==0 and target_binding["actual196_resolved"] is False
    assert [item["module"] for item in target_binding["completed_pairs"]]==authority["modules"]
    assert raw["schema"]=="p196.root.original-r10-two-pair-raw-seal.v1" and raw["status"]=="COMPLETE"
    ro=raw["original_run"]
    assert ro["id"]==52045560636 and ro["attempt"]==1 and ro["event"]=="push"
    assert ro["source_commit"]==authority["source_commit"] and ro["final_report_commit"]==authority["terminal_report"]
    assert ro["overall_conclusion"]=="failure"
    assert pin_identity158(raw["independent_metadata_review"])==authority["metadata_review"]
    assert pin_identity158(raw["pair_binding"])==authority["target_binding"]
    assert raw["delta"]=={"pairs":2,"members":4,"raw_bytes":1589707,"printed_endpoints":4}
    assert len(raw["records"])==raw["raw_decode_count"]==4
    assert raw["old_accepted_raw_redecodes"]==raw["proof_invocations"]==raw["original_attempt_reruns"]==0
    assert raw["original_failures_preserved"] is True and raw["actual196_resolved"] is False
    assert pair["root_raw_records"]==[item for item in raw["records"] if item["module"]==name]
    for endpoint in pair["endpoints"]:
        assert set(pair["axioms"][endpoint])<=set(admission["strict_gate"]["allowed_axioms"])
    accepted={}
    for kind in ("source","object"):
        record=binding["record_bindings"][kind]
        matches=[item for item in raw["records"] if item["module"]==name and item["kind"]==kind]
        assert len(matches)==1
        sealed=matches[0]
        assert sealed==record["raw_seal_record"] and sealed["state"]=="SEALED" and sealed["raw_decodes"]==1
        assert sealed["group"]==group
        assert sealed["path"]==record["original_path"]==row["original_encoded_locator"][kind+"_path"]
        assert sealed["encoding"]==record["encoding"]=="zlib+base64"
        assert pin_identity158(sealed)==record["raw"]==target[kind]==pin_identity158(row[kind+"_record"])
        assert sealed["sha256"]==row[kind+"_sha256"] and sealed["bytes"]==row[kind+"_bytes"]
        accepted[kind]=record["raw"]
    return accepted

def collect_previous171_members(manifest,registry,get):
    INPUT_PAIRS,INPUT_MEMBERS,TOTAL_RAW_MEMBER_BYTES=171,342,128039886
    baseline=manifest["baseline169"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["history10_original_authority"]
    copy_authority=json.loads(get(manifest["history10_encoded_copy_authority"]))
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    target_binding=json.loads(get(authority["target_binding"]))
    assert all(baseline[key] is True for key in (
        "all169_registry_module_records_and_order_preserved",
        "all425_fetch_identities_and_order_preserved","all_thirty_three_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-eleven-core169.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==169 and previous_manifest["input_members"]==338
    assert previous_manifest["input_raw_bytes"]==126450179
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:425]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:33]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:169]
    assert previous_registry["schema"]=="p196-actual196-eleven-core02-input-registry169-v1"
    assert previous_registry["status"]=="EXACT_ACCEPTED_INPUT_UNION_167_PLUS_TWO_ORIGINAL_CORE01_PAIRS"
    assert previous_registry["count"]==len(previous_registry["pairs"])==169
    assert pin_identity158(registry["base169_registry"])==pin_identity158(metadata["original169_registry"])==baseline["registry"]
    assert pin_identity158(metadata["original169_metadata"])==baseline["module_map"]
    assert registry["pairs"][:169]==previous_registry["pairs"]
    assert registry["all169_original_records_and_order_unchanged"] is True
    assert metadata["all169_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all274_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:169]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:274]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_171_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT171_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert metadata["registry"]==manifest["registry"]
    assert metadata["counts"]=={"pairs":171,"members":342,"raw_member_bytes":128039886,
        "source_bytes":2134430,"object_bytes":125905456,"base_pairs":169,"base_members":338,
        "base_raw_bytes":126450179,"added_pairs":2,"added_members":4,"added_raw_bytes":1589707,
        "accepted_project_edges":277}
    assert authority["original_input_registry"]==previous_manifest["baseline167"]["registry"]
    assert authority["original_input_metadata"]==previous_manifest["baseline167"]["module_map"]
    assert pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])==authority["root_admission"]
    assert pin_identity158(registry["independent_original_review"])==pin_identity158(metadata["independent_original_review"])==authority["metadata_review"]
    assert pin_identity158(metadata["original_raw_authority"])==authority["raw_seal"]
    assert pin_identity158(metadata["original_encoded_copy_authority"])==manifest["history10_encoded_copy_authority"]
    assert copy_authority["schema"]=="P196_HISTORY10_ORIGINAL_TWO_PAIRS_PORTABLE_ENCODED_COPY_V1"
    assert copy_authority["status"]=="EXACT_ORIGINAL_ENCODED_TEXT_COPY_ONLY_NOT_RAW_SEAL_OR_ADMISSION"
    assert copy_authority["original_run"]==admission["original_run"]
    assert pin_identity158(copy_authority["metadata_binding"])==authority["target_binding"]
    assert copy_authority["counts"]=={"pairs":2,"members":4,"raw_declared_bytes":1589707}
    assert copy_authority["raw_payload_decodes"]==copy_authority["proof_invocations"]==0
    assert copy_authority["root_admission_required_separately"] is True
    added=manifest["added_original_pairs"][33:]
    assert len(manifest["added_original_pairs"])==35 and len(added)==2
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==["P196.Actual196BNongrowthSixthFinite","P196.Actual196FullBExclusion"]
    assert [binding["original_group"] for binding in added]==["b","full_b"]
    assert [binding["original_group_index"] for binding in added]==[0,0]
    assert registry["pairs"][169:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[169:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert [record["module"] for record in copy_authority["pairs"]]==names
    assert authority["complete_pairs"]==2 and authority["printed_endpoints"]==4
    assert authority["creation_time_pending_labels_are_historical"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["original167_execution_scope_unchanged"] is True
    assert registry["frozen_R10_and_Core02_inputs_changed"] is False and metadata["frozen_R10_and_Core02_inputs_changed"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    assert registry["new_proof_admissions"]==metadata["new_proof_admissions"]==0
    assert registry["root_prior_admissions_materialized"]==metadata["root_prior_admissions_materialized"]==2
    assert set(copy_authority["files"])==set(copy_authority["original_record_texts"])
    assert set(copy_authority["files"])=={binding["record_bindings"][kind]["original_path"]
        for binding in added for kind in ("source","object")}
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous169_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==338 and len(original_verification)==33
    assert sum(map(len,bodies.values()))==126450179
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for binding,copied in zip(added,copy_authority["pairs"]):
        name=binding["module"];group=binding["original_group"];index=binding["original_group_index"]
        row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        accepted=validate_history10_original_authority(binding,row,admission,raw,review,target_binding,authority)
        assert copied["module"]==name and copied["group"]==group
        assert pin_identity158(copied["original_prefix"])==binding["packet"]==authority["groups"][group]["prefix"]
        assert pin_identity158(copied["original_manifest"])==binding["original_collector_manifest"]
        packet_bytes=get(binding["packet"])
        assert 0<len(packet_bytes)<=manifest["limits"]["r10_maximum_original_prefix_bytes"]==612644
        packet_text=packet_bytes.decode("ascii")
        packet=json.loads(packet_text)
        assert packet["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
        assert packet["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
        assert packet["source_commit"]==authority["source_commit"] and packet["group"]==group
        assert str(packet["run_id"])=="52045560636" and str(packet["run_attempt"])=="1"
        target=[item for item in target_binding["completed_pairs"] if item["module"]==name][0]
        assert packet["source_plan_sha256"]==target["plan"]["sha256"]
        assert packet["original_master_status"]==authority["groups"][group]["original_master_status"]
        assert packet["original_process_returncode"]==(1 if group=="b" else 0)
        assert packet["accepted_input_count"]==167 and packet["accepted_dependency_payloads_embedded"] is False
        assert packet["acceptance_claimed"] is False and packet["original_master_was_not_rewritten"] is True
        assert packet["terminal_or_missing_outcomes_were_not_synthesized"] is True
        assert packet["original_completed_targets"]==packet["captured_complete_targets"]==[name]
        assert packet["captured_endpoint_count"]==2 and packet["unaccepted_object_inventory"]=={}
        if group=="b":
            assert type(packet["original_blocked_targets"]) is list and len(packet["original_blocked_targets"])==41
        else:
            assert packet["original_blocked_targets"] is None
        assert len(packet["captured_complete_pairs"])==authority["groups"][group]["complete_pair_count"]==1
        pair=packet["captured_complete_pairs"][0]
        assert copied["original_complete_pair"]==binding["original_complete_pair"]==row["original_complete_pair"]==pair
        assert pair["index"]==index and pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==row["original_target_metadata_binding"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        receipt_record=packet["files"][pair["receipt_path"]]
        assert receipt_record["sha256"]==pair["receipt_sha256"]
        assert receipt_record["bytes"]==row["original_target_metadata_binding"]["bytes"]
        stages=pair["stages"]
        assert len(stages)==len(row["original_stages"])==3
        for stage,record,prefix in zip(stages,row["original_stages"],
                ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")):
            assert stage["name"]==record["name"]==prefix+str(index)
            assert stage["exit_code"]==record["exit_code"]==0
            assert stage["receipt_sha256"]==record["receipt"]["sha256"]
            assert stage["log_sha256"]==record["log"]["sha256"]
            for extension,key in (("json","receipt"),("log","log")):
                saved=packet["files"]["gate/"+stage["name"]+"."+extension]
                assert saved["sha256"]==record[key]["sha256"] and saved["bytes"]==record[key]["bytes"]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            assert selected["raw"]==accepted[kind]
            bounds=selected["original_character_slice"]
            start=bounds["start"];end=bounds["end_exclusive"]
            assert type(start) is int and type(end) is int and 0<=start<end<=len(packet_text)
            record_text=packet_text[start:end].encode("ascii")
            assert 0<len(record_text)<=manifest["limits"]["r10_maximum_original_record_text_bytes"]==389440
            check_pin(record_text,selected["record_text"])
            assert pin_identity158(selected["record_text"])==pin_identity158(row["original_encoded_locator"][kind+"_record_text"])
            assert record_text==copy_authority["original_record_texts"][selected["original_path"]].encode("ascii")
            encoded=json.loads(record_text)
            assert encoded==packet["files"][selected["original_path"]]==copy_authority["files"][selected["original_path"]]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_data_characters"]
            assert digest(encoded["data"].encode("ascii"))==selected["compressed_base64_text_sha256"]
            canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            assert digest(canonical)==selected["canonical_record_sha256"]==row["original_encoded_locator"][kind+"_record_sha256"]
            assert selected["compressed_base64_text_sha256"]==row["original_encoded_locator"][kind+"_encoded_data_sha256"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",
            bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["packet"],"original_complete_pair":pair,
            "original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],
            "original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"record_texts_preserved":True,
            "original_overall_run_conclusion":"failure",
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==35
    modules=metadata["modules"];names=manifest["topological_order"];position={name:i for i,name in enumerate(names)}
    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)
    edges=[]
    for name in names:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==277
    assert edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2134430
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==125905456
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def validate_core02_original_authority(binding,row,admission,raw,review,target,authority):
    name=binding["module"];index=binding["original_group_index"]
    assert binding["original_group"]=="core" and index in (0,1)
    assert binding["original_admission"]==row["original_admission"]==authority["root_admission"]
    assert admission["schema"]=="p196.root.original-core02-two-pair-admission.v1"
    assert admission["status"]=="ADMITTED_ORIGINAL_STRICT_REPLAY_ENDPOINT_AUDIT_AND_RAW_IDENTITY"
    assert admission["reviewer"]=="root" and admission["independent_reviewer"]=="orbit_route"
    assert admission["original_run"]=={"id":52048175893,"attempt":1,"event":"push",
        "job_id":160932636347,"source":authority["source_commit"],"terminal":authority["terminal_report"],
        "conclusion":"success","accepted_inputs":169,"complete_targets":2,"printed_endpoints":2,
        "failed":0,"blocked":0}
    assert authority["source_commit"]=="1320039647ec54d8df7b39772a7aa8a9f31e7fad"
    assert authority["terminal_report"]=="e94d5885dc558c1c9508b869e29f15f4af73f8c5"
    assert authority["run"]==52048175893 and authority["attempt"]==1 and authority["job"]==160932636347
    assert admission["independent_metadata_review"]==binding["original_metadata_review"]==authority["metadata_review"]
    assert admission["independent_target_bindings"]==authority["target_bindings"]
    assert admission["once_only_raw_seal"]==binding["original_raw_authority"]==authority["raw_seal"]
    assert admission["original_complete_prefix"]==binding["packet"]==authority["original_prefix"]
    assert admission["delta"]=={"pairs":2,"members":4,"source_bytes":14193,"object_bytes":420072,
        "raw_bytes":434265,"printed_endpoints":2,"direct_project_edges_added":2}
    assert admission["preservation"]=={"accepted_proofs_rebuilt":0,"old_raw_redecodes":0,
        "original_reruns":0,"source_changes":0,"R11_frozen171_scope_changed":False}
    assert admission["actual196_resolved"] is False
    assert [item["module"] for item in admission["completed_pairs"]]==authority["modules"]
    assert target["schema"]=="p196.core02.original-target-metadata-binding.v1"
    assert target["status"]=="ORIGINAL_COMPLETE_THREE_STAGE_METADATA_VERIFIED_ROOT_RAW_IDENTITY_AND_ADMISSION_SEPARATE"
    assert target["module"]==name and target["index"]==index
    assert target["original"]=={"source_commit":authority["source_commit"],
        "terminal_commit":authority["terminal_report"],"run_id":52048175893,
        "run_attempt":1,"job_id":160932636347,
        "report_prefix":"reports/research/TwoFdaActual196ElevenCore02/52048175893_1/core/"}
    assert target["raw_decodes"]==target["proof_invocations"]==0
    assert target["root_admission_claimed"] is False and target["same_object_replay_observed"] is True
    assert binding["original_target_binding"]==row["original_target_metadata_binding"]==authority["target_bindings"][index]
    assert target["complete_prefix"]==row["original_complete_prefix"]==binding["packet"]
    assert target["receipt_manifest"]==row["original_collector_manifest"]==binding["original_collector_manifest"]
    assert target["target_receipt"]==row["original_target_receipt"]
    assert target["stages"]==row["original_stages"]
    assert target["imports"]==row["imports"]==["P196.Actual196BSecondNongrowingElevenAncestryCore"]
    assert target["endpoints"]==row["printed_endpoints"] and len(target["endpoints"])==1
    assert target["axioms"]==row["axioms"]
    assert target["accepted_import_bindings"]==row["original_accepted_import_bindings"]
    assert len(target["accepted_import_bindings"])==1
    assert target["source_reviews"]==row["source_reviews"]
    assert target["accepted_input_authority"]["pairs"]==169 and target["accepted_input_authority"]["members"]==338
    assert target["accepted_input_authority"]["raw_bytes"]==126450179
    for field,key in (("registry","original_input_registry"),("metadata","original_input_metadata"),
                      ("restoration_manifest","original_input_restoration_manifest")):
        assert target["accepted_input_authority"][field]==authority[key]
    assert row["status"]=="ACCEPTED_ORIGINAL_CORE02_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["original_source_ref"]==authority["source_commit"]
    assert row["original_terminal_report_ref"]==authority["terminal_report"]
    assert row["original_run"]==52048175893 and row["original_attempt"]==1
    assert row["original_group"]=="core" and row["original_group_index"]==index
    assert row["original_whole_run_conclusion"]==authority["whole_conclusion"]=="success"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["object_standalone_git_publication_claimed"] is False
    assert row["original_raw_authority"]==authority["raw_seal"]
    assert row["original_metadata_review"]==authority["metadata_review"]
    assert review["schema"]=="p196.core02.complete-independent-original-metadata-review.v1"
    assert review["status"]=="PASS_8499_DATA_PLUS10_EVIDENCE_SCOPE_DISPOSITIONS_ROOT_RAW_AND_ADMISSION_SEPARATE"
    assert review["reviewer"]=="/root/orbit_route"
    for key,value in (("source_commit",authority["source_commit"]),("terminal_commit",authority["terminal_report"]),
                      ("run_id",52048175893),("attempt",1),("job_id",160932636347)):
        assert review["original"][key]==value
    assert review["checks"]=={"lineage":452,"controls_inputs":7528,"stages_prefix":457,
        "encoded_record_copy":62,"data_total":8499,"manual_scope_dispositions":10,"combined":8509,"findings":0}
    assert review["current_result"]=={"whole_original_run":"success","complete_targets":2,
        "printed_endpoints":2,"failed_targets":0,"blocked_targets":0,"accepted_inputs":169,
        "new_source_bytes":14193,"new_object_bytes":420072,"new_raw_declared_bytes":434265}
    assert review["target_binding_records"]==authority["target_bindings"]
    assert review["original_complete_prefix"]==authority["original_prefix"]
    assert review["original_receipt_manifest"]==authority["original_collector_manifest"]
    assert review["raw_source_object_decodes"]==review["accepted_object_decodes"]==review["proof_invocations"]==0
    assert review["original_reruns"]==review["ref_mutations"]==0 and review["root_admission_claimed"] is False
    assert raw["schema"]=="p196.root.original-core02-complete-four-record-raw-seal.v1"
    assert raw["status"]=="COMPLETE" and raw["intent"]==admission["once_only_raw_intent"]
    assert raw["independent_metadata_review"]==authority["metadata_review"]
    assert raw["original_run"]=={"id":52048175893,"attempt":1,"source":authority["source_commit"],
        "terminal":authority["terminal_report"],"conclusion":"success"}
    assert raw["original_prefix"]==authority["original_prefix"]
    assert raw["raw_decodes"]==len(raw["records"])==4 and raw["raw_bytes"]==434265
    assert raw["old_raw_redecodes"]==raw["proof_invocations"]==raw["original_reruns"]==0
    assert raw["actual196_resolved"] is False
    sealed=[item for item in raw["records"] if item["module"]==name]
    assert len(sealed)==2 and {item["kind"] for item in sealed}=={"source","object"}
    admitted=admission["completed_pairs"][index]
    reconstructed=json.loads(json.dumps(target))
    reconstructed["status"]="ROOT_ADMITTED_ORIGINAL_PAIR"
    reconstructed["object"]["raw_identity_status"]="ROOT_ORIGINAL_RAW_IDENTITY_SEALED"
    reconstructed["object"]["standalone_git_publication_claimed"]=False
    reconstructed["root_admission_claimed"]=True
    reconstructed["raw_byte_identity_status"]="COMPLETE_SEALED_ORIGINAL_BYTES"
    reconstructed["admission_status"]="ROOT_ADMITTED"
    reconstructed["root_raw_records"]=sealed
    assert reconstructed==admitted
    accepted={}
    for kind in ("source","object"):
        record=binding["record_bindings"][kind]
        matching=[item for item in sealed if item["kind"]==kind]
        assert len(matching)==1 and matching[0]==record["raw_seal_record"]
        observed=matching[0]
        assert observed["state"]=="SEALED" and observed["raw_decodes"]==1
        assert observed["path"]==record["original_path"]==row["original_encoded_locator"][kind+"_path"]
        assert observed["encoding"]==record["encoding"]=="zlib+base64"
        assert pin_identity158(observed)==record["raw"]==pin_identity158(target[kind])==pin_identity158(row[kind+"_record"])
        assert observed["sha256"]==row[kind+"_sha256"] and observed["bytes"]==row[kind+"_bytes"]
        assert target[kind]["report_path"]==observed["path"]
        accepted[kind]=record["raw"]
    assert len(target["stages"])==3
    for stage,role,prefix in zip(target["stages"],("build","replay","endpoint_audit"),
            ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")):
        assert stage["role"]==role and stage["name"]==prefix+str(index) and stage["exit_code"]==0
    for endpoint in target["endpoints"]:
        assert target["axioms"][endpoint]==["propext","Classical.choice","Quot.sound"]
    return accepted


def collect_previous173_members(manifest,registry,get):
    INPUT_PAIRS=173
    INPUT_MEMBERS=346
    TOTAL_RAW_MEMBER_BYTES=128474151
    MAX_DECODED_BYTES=134217728
    baseline=manifest["baseline171"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["core02_original_authority"]
    copy_authority=json.loads(get(manifest["core02_encoded_copy_authority"]))
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    targets=[json.loads(get(pin)) for pin in authority["target_bindings"]]
    packet_bytes=get(authority["original_prefix"])
    assert all(baseline[key] is True for key in (
        "all171_registry_module_records_and_order_preserved",
        "all435_fetch_identities_and_order_preserved","all_thirty_five_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-a0-history171.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==171 and previous_manifest["input_members"]==342
    assert previous_manifest["input_raw_bytes"]==128039886
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:435]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:35]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:171]
    assert previous_registry["schema"]=="P196_ACCEPTED_171_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT171_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==171
    assert pin_identity158(registry["base171_registry"])==pin_identity158(metadata["original171_registry"])==baseline["registry"]
    assert pin_identity158(metadata["original171_metadata"])==baseline["module_map"]
    assert registry["pairs"][:171]==previous_registry["pairs"]
    assert registry["all171_original_records_and_order_unchanged"] is True
    assert metadata["all171_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all277_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:171]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:277]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_173_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT173_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":173,"members":346,"raw_member_bytes":128474151,
        "source_bytes":2148623,"object_bytes":126325528,"base_pairs":171,"base_members":342,
        "base_raw_bytes":128039886,"added_pairs":2,"added_members":4,"added_raw_bytes":434265,
        "accepted_project_edges":279}
    assert authority["original_input_registry"]==previous_manifest["baseline169"]["registry"]
    assert authority["original_input_metadata"]==previous_manifest["baseline169"]["module_map"]
    assert authority["original_input_restoration_manifest"]==previous_manifest["baseline169"]["manifest"]
    assert pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])==authority["root_admission"]
    assert pin_identity158(registry["independent_original_review"])==pin_identity158(metadata["independent_original_review"])==authority["metadata_review"]
    assert pin_identity158(metadata["original_raw_authority"])==authority["raw_seal"]
    assert pin_identity158(metadata["original_encoded_copy_authority"])==manifest["core02_encoded_copy_authority"]
    assert admission["original_encoded_copy"]==manifest["core02_encoded_copy_authority"]
    assert review["exact_original_encoded_record_copy"]==manifest["core02_encoded_copy_authority"]
    assert copy_authority["schema"]=="p196.core02.original-two-pair-encoded-record-copy.v1"
    assert copy_authority["status"]=="EXACT_ORIGINAL_ENCODED_JSON_AND_LEXEMES_DATA_ONLY_NOT_ADMISSION"
    assert copy_authority["source_commit"]==authority["source_commit"]
    assert copy_authority["terminal_commit"]==authority["terminal_report"]
    assert copy_authority["run_id"]==52048175893 and copy_authority["run_attempt"]==1
    assert copy_authority["job_id"]==160932636347
    assert copy_authority["original_complete_prefix"]==authority["original_prefix"]
    assert copy_authority["original_receipt_manifest"]==authority["original_collector_manifest"]
    assert copy_authority["counts"]=={"new_pairs":2,"new_records":4,"new_sources_bytes":14193,
        "new_objects_bytes":420072,"new_raw_declared_bytes":434265,"accepted_input_pairs":169}
    assert copy_authority["raw_decodes"]==copy_authority["proof_invocations"]==copy_authority["accepted_payloads_copied"]==0
    assert copy_authority["root_admission_claimed"] is False
    added=manifest["added_original_pairs"][35:]
    assert len(manifest["added_original_pairs"])==37 and len(added)==2
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==["P196.Actual196BSecondNongrowingElevenAncestryThirdCore",
                   "P196.Actual196BSecondNongrowingElevenAncestryFourthCore"]
    assert [binding["original_group"] for binding in added]==["core","core"]
    assert [binding["original_group_index"] for binding in added]==[0,1]
    assert registry["pairs"][171:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[171:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert authority["complete_pairs"]==authority["printed_endpoints"]==2
    assert authority["creation_time_pending_labels_are_historical"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["original169_execution_scope_unchanged"] is True
    assert registry["frozen_R11_inputs_changed"] is False and metadata["frozen_R11_inputs_changed"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    assert registry["new_proof_admissions"]==metadata["new_proof_admissions"]==0
    assert registry["root_prior_admissions_materialized"]==metadata["root_prior_admissions_materialized"]==2
    paths={binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")}
    assert len(paths)==4
    assert set(copy_authority["files"])==set(copy_authority["exact_original_lexemes"])==paths
    assert len(copy_authority["record_bindings"])==4
    assert {record["record_key"] for record in copy_authority["record_bindings"]}==paths
    assert 0<len(packet_bytes)<=manifest["limits"]["core02_maximum_original_prefix_bytes"]==402253
    packet_text=packet_bytes.decode("ascii");packet=json.loads(packet_text)
    assert packet["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert packet["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert packet["source_commit"]==authority["source_commit"] and packet["group"]=="core"
    assert str(packet["run_id"])=="52048175893" and str(packet["run_attempt"])=="1"
    assert packet["source_plan_sha256"]==authority["original_plan_sha256"]=="7a1e060db8098a17bd1c85ce8d96aa6f1954a74b6b13c4adcebc2607599729f8"
    assert packet["original_master_status"]=="passed" and packet["original_process_returncode"]==0
    assert packet["accepted_input_count"]==169 and packet["accepted_dependency_payloads_embedded"] is False
    assert packet["acceptance_claimed"] is False and packet["original_master_was_not_rewritten"] is True
    assert packet["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert packet["original_completed_targets"]==packet["captured_complete_targets"]==names
    assert packet["captured_endpoint_count"]==2 and packet["unaccepted_object_inventory"]=={}
    assert packet["original_blocked_targets"] is None and len(packet["captured_complete_pairs"])==2
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous171_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==342 and len(original_verification)==35
    assert sum(map(len,bodies.values()))==128039886
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for binding,target in zip(added,targets):
        name=binding["module"];index=binding["original_group_index"];row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        accepted=validate_core02_original_authority(binding,row,admission,raw,review,target,authority)
        assert target["encoded_copy_packet"]==manifest["core02_encoded_copy_authority"]
        assert binding["packet"]==authority["original_prefix"]
        assert binding["original_collector_manifest"]==authority["original_collector_manifest"]
        pair=packet["captured_complete_pairs"][index]
        assert binding["original_complete_pair"]==row["original_complete_pair"]==pair
        assert pair["module"]==name and pair["index"]==index
        assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==row["original_target_receipt"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        receipt_record=packet["files"][pair["receipt_path"]]
        assert receipt_record["sha256"]==pair["receipt_sha256"]
        assert receipt_record["bytes"]==row["original_target_receipt"]["bytes"]
        assert len(pair["stages"])==3
        for stage,record in zip(pair["stages"],target["stages"]):
            assert stage["name"]==record["name"] and stage["exit_code"]==record["exit_code"]==0
            assert stage["receipt_sha256"]==record["receipt"]["sha256"] and stage["log_sha256"]==record["log"]["sha256"]
            for extension,key in (("json","receipt"),("log","log")):
                saved=packet["files"]["gate/"+stage["name"]+"."+extension]
                assert saved["sha256"]==record[key]["sha256"] and saved["bytes"]==record[key]["bytes"]
        assert len(target["encoded_records"])==2
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            assert selected["raw"]==accepted[kind]
            path=selected["original_path"]
            descriptors=[item for item in copy_authority["record_bindings"] if item["record_key"]==path]
            assert len(descriptors)==1 and descriptors[0] in target["encoded_records"]
            descriptor=descriptors[0]
            assert descriptor["original_prefix_packet"]==authority["original_prefix"]
            assert descriptor["raw_declared"]=={"bytes":selected["raw"]["bytes"],"sha256":selected["raw"]["sha256"]}
            bounds=selected["original_character_slice"];start=bounds["start"];end=bounds["end_exclusive"]
            assert type(start) is int and type(end) is int and 0<=start<end<=len(packet_text)
            assert start==descriptor["record_start_character"] and end==descriptor["record_end_character"]
            record_text=packet_text[start:end].encode("ascii")
            assert 0<len(record_text)<=manifest["limits"]["core02_maximum_original_record_text_bytes"]==92484
            check_pin(record_text,selected["record_text"])
            assert selected["record_text"]==descriptor["exact_record_lexeme_identity"]
            assert pin_identity158(selected["record_text"])==pin_identity158(row["original_encoded_locator"][kind+"_record_text"])
            copied=copy_authority["exact_original_lexemes"][path]
            assert copied["text"].encode("ascii")==record_text and copied["identity"]==selected["record_text"]
            assert copied["start_character"]==start and copied["end_character"]==end
            encoded=json.loads(record_text)
            assert encoded==packet["files"][path]==copy_authority["files"][path]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]==descriptor["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str
            assert len(encoded["data"])==selected["encoded_data_characters"]==descriptor["encoded_characters"]
            encoded_bytes=encoded["data"].encode("ascii")
            check_pin(encoded_bytes,descriptor["encoded_string_identity"])
            assert digest(encoded_bytes)==selected["compressed_base64_text_sha256"]
            canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            check_pin(canonical,descriptor["compact_record_identity"])
            assert digest(canonical)==selected["canonical_record_sha256"]==row["original_encoded_locator"][kind+"_record_sha256"]
            assert selected["compressed_base64_text_sha256"]==row["original_encoded_locator"][kind+"_encoded_data_sha256"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        for observed_import in target["accepted_import_bindings"]:
            assert observed_import["module"] in previous_metadata["modules"]
            original_import=previous_metadata["modules"][observed_import["module"]]
            assert observed_import["source_sha256"]==original_import["source_sha256"]
            assert observed_import["object_sha256"]==original_import["object_sha256"]
        observed_predecessors={} if index==0 else {names[0]:metadata["modules"][names[0]]["object_sha256"]}
        assert row["original_predecessor_objects"]==observed_predecessors
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["packet"],"original_complete_pair":pair,
            "original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],
            "original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"record_texts_preserved":True,
            "original_overall_run_conclusion":"success","original_accepted_input_pairs":169,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==37
    modules=metadata["modules"];names=manifest["topological_order"];position={name:i for i,name in enumerate(names)}
    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)
    edges=[]
    for name in names:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==279 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2148623
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==126325528
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_bounded_original_copy(authority,manifest,get):
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport==authority["transport_descriptor"]
    assert transport["status"]=="COMPLETE_EXACT_READBACK"
    assert transport["whole_copy"]==authority["encoded_copy"]
    assert transport["original_raw_seal"]==authority["raw_seal"]
    assert transport["per_fetch_limit_bytes"]==MAX_FETCH_BYTES==2097152
    assert transport["raw_objects_decoded"]==transport["proof_invocations"]==0
    assert transport["acceptance_claimed"] is False
    family=authority["family"]
    if family=="history11":
        assert transport["schema"]=="p196.r11.original-encoded-copy-bounded-transport.v1"
        assert len(transport["chunks"])==4
        assert transport["member_count"]==6 and transport["pair_count"]==3
        assert transport["raw_bytes"]==8812222
        assert authority["encoded_copy"]["bytes"]==manifest["limits"]["r11_encoded_copy_bytes"]==3824542
        maximum_chunk=manifest["limits"]["r11_maximum_copy_chunk_bytes"]
        assert maximum_chunk==1048576
    else:
        assert family=="core03"
        assert transport["schema"]=="p196.core03.original-encoded-copy-transport.v1"
        assert len(transport["chunks"])==1
        assert authority["encoded_copy"]["bytes"]==manifest["limits"]["core03_encoded_copy_bytes"]==1455539
        maximum_chunk=MAX_FETCH_BYTES
    fragments=[];position=0
    for index,chunk in enumerate(transport["chunks"]):
        assert chunk["index"]==index
        assert 0<chunk["pin"]["bytes"]<=maximum_chunk
        body=get(chunk["pin"]);body.decode("ascii")
        if family=="history11":
            assert chunk["offset_chars"]==position
            assert chunk["length_chars"]==len(body)
        assert position+len(body)<=authority["encoded_copy"]["bytes"]
        fragments.append(body);position+=len(body)
    packet=b"".join(fragments)
    assert position==len(packet)==authority["encoded_copy"]["bytes"]
    check_pin(packet,authority["encoded_copy"])
    copy=json.loads(packet)
    assert copy["schema"]==authority["encoded_copy_schema"]
    assert copy["status"]=="EXACT_ORIGINAL_ENCODED_RECORDS_NO_RAW_REDECODE"
    assert copy["source_commit"]==authority["source_commit"]
    assert copy["terminal_commit"]==authority["terminal_report"]
    assert copy["run_id"]==str(authority["run"]) and copy["run_attempt"]==1
    descriptors=transport["bindings"]
    assert len(descriptors)==6
    assert [item["module"] for item in descriptors[::2]]==authority["modules"]
    assert [item["kind"] for item in descriptors]==["source","object"]*3
    paths=[item["path"] for item in descriptors]
    assert len(set(paths))==6 and set(copy["files"])==set(paths)
    for item in descriptors:
        record=copy["files"][item["path"]]
        record_text=json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8")
        check_pin(record_text,item["original_record"])
        assert record["encoding"]=="zlib+base64"
        assert type(record["bytes"]) is int and 0<=record["bytes"]<=MAX_RECORD_BYTES
        assert record["bytes"]==item["raw"]["bytes"] and record["sha256"]==item["raw"]["sha256"]
        assert len(record["data"])<=2*PACKET_BYTES
    return copy,transport

def validate_history11_original_authority(binding,row,admission,raw,review,target,authority):
    name=binding["module"];slot=binding["authority_index"]
    assert authority["family"]=="history11" and slot in (0,1,2)
    assert authority["modules"]==["P196.Actual196AZeroTaggedClock",
        "P196.Actual196BNongrowthSixth","P196.Actual196BSixthAlternatives"]
    assert name==authority["modules"][slot]
    assert authority["source_commit"]=="ba09fbd0d14ab6617b141b058155f6347e5a43e3"
    assert authority["terminal_report"]=="916e363e3ad1fba2b141b83bbf8cc6321420726d"
    assert authority["run"]==52053814653 and authority["attempt"]==1
    assert admission["schema"]=="p196.r11.original-three-pair-root-admission.v1"
    assert admission["status"]=="ACCEPTED_EXACT_THREE_ORIGINAL_COMPLETE_PAIRS_ONLY"
    assert admission["owner"]=="/root"
    assert admission["source_commit"]==authority["source_commit"]
    assert admission["terminal_commit"]==authority["terminal_report"]
    assert admission["original_run"]==authority["run"] and admission["original_attempt"]==1
    assert admission["event"]=="push" and admission["whole_run_conclusion"]=="failure"
    assert admission["counts"]=={"pairs":3,"members":6,"raw_bytes":8812222,
        "source_bytes":106342,"object_bytes":8705880,"printed_endpoints":7,"root_binding_checks":74}
    assert admission["metadata_review"]==binding["original_metadata_review"]==authority["metadata_review"]
    assert admission["raw_authority"]==binding["original_raw_authority"]==authority["raw_seal"]
    assert admission["encoded_copy"]==binding["packet"]==authority["encoded_copy"]
    assert admission["bounded_transport"]==binding["bounded_transport"]==authority["bounded_transport"]
    assert admission["prior173"]==authority["original_future173_registry"]
    assert admission["failed_and_blocked_targets_admitted"]==admission["source_or_proof_changes"]==0
    assert admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["actual196_resolved"] is False
    assert admission["strict_limits"]=={"cpu_seconds":1200,"wall_seconds":1210,
        "address_space_bytes":8589934592,"threads":1,"min_free_output_bytes":67108864}
    assert admission["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
    assert len(admission["checks"])==74 and all(item["passed"] is True for item in admission["checks"])
    admitted=admission["accepted_pairs"][slot]
    assert [item["module"] for item in admission["accepted_pairs"]]==authority["modules"]
    assert all(row[key]==value for key,value in admitted.items())
    assert set(row)==set(admitted)|set(binding["metadata_added_fields"])
    assert all(row[key]==value for key,value in binding["metadata_added_fields"].items())
    assert row["original_admission"]==binding["original_admission"]==authority["root_admission"]
    assert row["status"]=="ACCEPTED_ORIGINAL_R11_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["object_standalone_git_publication_claimed"] is True
    assert target["schema"]=="p196.history11.original-completed-target-binding.v1"
    assert target["status"]=="ORIGINAL_STRICT_BUILD_REPLAY_IMPORTED_AXIOMS_COMPLETE_ROOT_ADMISSION_PENDING"
    assert target["reviewer"]=="/root/orbit_route" and target["module"]==name
    assert target["group"]==binding["original_group"]==row["original_group"]==("a0","b","b")[slot]
    assert target["index"]==binding["original_group_index"]==row["original_group_index"]==(0,0,1)[slot]
    assert target["source_commit"]==row["original_source_ref"]==authority["source_commit"]
    assert target["terminal_commit"]==row["original_terminal_report_ref"]==authority["terminal_report"]
    assert target["run_id"]==authority["run"] and target["run_attempt"]==1 and target["event"]=="push"
    assert target["job_id"]==authority["jobs"][target["group"]]
    assert target["independent_raw_decodes"]==0 and target["root_admission_claimed"] is False
    assert target["original_failed_group_preserved"] is True
    assert binding["original_target_binding"]==row["original_metadata_binding"]==authority["target_bindings"][slot]
    assert target["receipt_pin"]==row["original_target_receipt"]==binding["original_target_receipt"]
    assert target["prefix_pin"]==row["original_complete_prefix"]==binding["original_prefix"]
    assert target["receipt_manifest_pin"]==row["original_collector_manifest"]==binding["original_collector_manifest"]
    assert target["raw_identity_authority"]==authority["raw_seal"]
    assert target["imports"]==row["imports"]==binding["imports"]
    assert target["endpoints"]==row["printed_endpoints"]
    assert len(target["endpoints"])==(2,2,3)[slot]
    assert target["axioms"]==row["axioms"]
    contract=target["target_contract"]
    for field in ("source","object","imports","namespace","namespace_declarations","resource_options",
                  "printed_endpoint_literals","source_reviews","source_provenances","current_source_binding"):
        assert row[field]==contract[field]
    receipt=target["receipt"]
    assert receipt["status"]=="passed" and receipt["stage"]=="complete" and receipt["module"]==name
    assert receipt["source_sha256"]==row["source_sha256"]
    assert receipt["object_sha256"]==row["object_sha256"]
    assert receipt["endpoints"]==row["printed_endpoints"] and receipt["axioms"]==row["axioms"]
    assert all(receipt[key] is True for key in ("source_unchanged","object_unchanged",
        "object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    for key,prefix in (("build","strict-build-"),("replay","official-same-object-replay-"),
                       ("endpoint_audit","audit-imported-endpoints-")):
        stage=receipt[key]
        assert stage["name"]==prefix+str(target["index"])
        assert stage["exit_code"]==0 and stage["status"]=="passed" and stage["wall_timeout"] is False
        assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
        assert stage["address_space_limit_bytes"]==8589934592 and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["cpu_affinity"]==[0] and stage["seconds"]<=1210
    for endpoint in row["printed_endpoints"]:
        assert row["axioms"][endpoint]==["propext","Classical.choice","Quot.sound"]
    assert review["schema"]=="p196.history11.independent-original-three-pair-evidence-review.v1"
    assert review["status"]=="PASS9621_DATA_PLUS11_SCOPE_ROOT_ADMISSION_READY_WITH_SEPARATE_RAW_SEAL"
    assert review["reviewer"]=="orbit_route"
    assert review["data_checks"]=={"lineage_and_inputs":6977,"targets_stages_and_closure":313,
        "capture_and_original_record_lexemes":2273,"bounded_original_copy":58,"total":9621,"failed":0}
    assert review["scope_count"]==11 and review["aggregate_checks_and_dispositions"]==9632
    assert review["original_context"]["run_id"]==str(authority["run"])
    assert review["original_context"]["source_commit"]==authority["source_commit"]
    assert review["original_context"]["terminal_commit"]==authority["terminal_report"]
    assert review["original_outcomes"]=={"whole_run":"failure","targets":64,"completed_targets":3,
        "completed_endpoint_prints":7,"failed_targets":2,"blocked_targets":59,
        "groups":{"a0":{"targets":22,"complete":1,"failed":1,"blocked":20},
                  "b":{"targets":42,"complete":2,"failed":1,"blocked":39}}}
    assert [item["binding"] for item in review["completed_pairs"]]==authority["target_bindings"]
    assert review["independent_raw_decodes"]==review["proof_invocations"]==review["original_reruns"]==0
    assert review["source_mutations"]==review["ref_mutations"]==0 and review["root_admission_claimed"] is False
    assert raw["schema"]=="p196.r11.original-three-pair-once-only-raw-seal.v1"
    assert raw["status"]=="COMPLETE_ALL_SIX_NEW_RAW_MEMBERS_EXACT"
    assert raw["source_commit"]==authority["source_commit"] and raw["terminal_commit"]==authority["terminal_report"]
    assert raw["run_id"]==str(authority["run"]) and raw["run_attempt"]==1 and raw["event"]=="push"
    assert raw["new_pairs"]==3 and raw["new_members"]==6 and raw["new_raw_bytes"]==8812222
    assert raw["accepted_prior_member_redecodes"]==raw["proof_invocations"]==0
    assert raw["new_member_zlib_decodes"]==6 and raw["original_strings_preserved"] is True
    assert raw["acceptance_claimed"] is False and len(raw["results"])==6
    accepted={}
    for offset,kind in enumerate(("source","object")):
        item=binding["record_bindings"][kind]
        sealed=raw["results"][2*slot+offset]
        assert sealed["member"]==2*slot+offset and sealed==item["raw_seal_record"]
        assert pin_identity158(target[kind])==sealed["raw"]==item["raw"]
        assert item["raw"]==pin_identity158(row[kind+"_record"])
        assert item["raw"]["sha256"]==row[kind+"_sha256"] and item["raw"]["bytes"]==row[kind+"_bytes"]
        assert item["original_path"]==target[kind]["original_report_path"]
        assert row["original_encoded_locator"][kind+"_path"]==item["original_path"]
        assert row["original_encoded_locator"][kind+"_record"]==item["original_record"]
        accepted[kind]=item["raw"]
    return accepted

def validate_core03_original_authority(binding,row,admission,raw,review,target_context,authority):
    name=binding["module"];slot=binding["authority_index"]
    document=target_context["document"];target=target_context["target"];receipt=target_context["receipt"]
    assert authority["family"]=="core03" and slot in (0,1,2)
    assert authority["modules"]==["P196.Actual196BSecondNongrowingElevenAncestryFifthCore",
        "P196.Actual196BSecondNongrowingElevenAncestrySixthCore",
        "P196.Actual196BSecondNongrowingElevenAncestrySeventhCore"]
    assert name==authority["modules"][slot]
    assert authority["source_commit"]=="72cda6d2e63fc6960b5f904f1c3339624f5967d2"
    assert authority["terminal_report"]=="be01e7e33a9c9d9eb0f2e55431a32eea8bc8d79f"
    assert authority["run"]==52056191784 and authority["attempt"]==1 and authority["job"]==160958450348
    assert admission["schema"]=="p196.core03.original-three-pair-root-admission.v1"
    assert admission["status"]=="ACCEPTED_THREE_EXACT_ORIGINAL_COMPLETE_PAIRS" and admission["owner"]=="/root"
    assert admission["source_commit"]==authority["source_commit"] and admission["terminal_commit"]==authority["terminal_report"]
    assert admission["original_run"]==authority["run"] and admission["original_attempt"]==1
    assert admission["event"]=="push" and admission["whole_run_conclusion"]=="success"
    assert admission["counts"]=={"pairs":3,"members":6,"raw_bytes":3976484,"source_bytes":331988,
        "object_bytes":3644496,"printed_endpoints":3,"root_binding_checks":72}
    assert admission["metadata_review"]==binding["original_metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==binding["original_target_binding"]==authority["target_bindings_packet"]
    assert admission["raw_authority"]==binding["original_raw_authority"]==authority["raw_seal"]
    assert admission["encoded_copy"]==binding["packet"]==authority["encoded_copy"]
    assert admission["bounded_transport"]==binding["bounded_transport"]==authority["bounded_transport"]
    assert admission["prior173"]==authority["original_input_registry"]
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["actual196_resolved"] is False
    assert admission["strict_limits"]=={"cpu_seconds":1200,"wall_seconds":1210,
        "address_space_bytes":8589934592,"threads":1,"min_free_output_bytes":67108864}
    assert admission["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
    assert len(admission["checks"])==72 and all(item["passed"] is True for item in admission["checks"])
    admitted=admission["accepted_pairs"][slot]
    assert [item["module"] for item in admission["accepted_pairs"]]==authority["modules"]
    assert all(row[key]==value for key,value in admitted.items())
    assert set(row)==set(admitted)|set(binding["metadata_added_fields"])
    assert all(row[key]==value for key,value in binding["metadata_added_fields"].items())
    assert row["original_admission"]==binding["original_admission"]==authority["root_admission"]
    assert row["status"]=="ACCEPTED_ORIGINAL_CORE03_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["object_standalone_git_publication_claimed"] is True
    assert document["schema"]=="p196.core03.cap-original-three-target-bindings.v1"
    assert document["status"]=="COMPLETE_ORIGINAL_METADATA_PASS_ROOT_ADMISSION_SEPARATE"
    assert document["reviewer"]=="/root/cap_analysis"
    assert document["original"]["source_commit"]==authority["source_commit"]
    assert document["original"]["terminal_commit"]==authority["terminal_report"]
    assert document["original"]["run_id"]==str(authority["run"]) and document["original"]["run_attempt"]==1
    assert document["original"]["job_id"]==authority["job"] and document["original"]["event"]=="push"
    assert document["original"]["whole_run_conclusion"]=="success" and document["original"]["group"]=="core"
    assert document["targets"][slot]==target and len(document["targets"])==3
    assert document["counts"]=={"new_pairs":3,"new_members":6,"new_source_bytes":331988,
        "new_object_bytes":3644496,"new_raw_bytes":3976484,"new_endpoint_prints":3,
        "strict_builds":3,"same_object_replays":3,"imported_endpoint_audits":3}
    assert all(value==0 for value in document["metadata_review_operations"].values())
    assert document["acceptance_claimed"] is False
    assert pin_identity158(document["root_once_only_raw_seal"])==authority["raw_seal"]
    assert pin_identity158(document["frozen_authorities"]["accepted173_registry"])==authority["original_input_registry"]
    assert pin_identity158(document["frozen_authorities"]["accepted173_metadata"])==authority["original_input_metadata"]
    assert target["status"]=="ORIGINAL_COMPLETE_TRIPLE_INDEPENDENT_METADATA_PASS_ROOT_ADMISSION_SEPARATE"
    assert target["module"]==name and target["index"]==slot and target["group"]=="core"
    assert target["imports"]==row["imports"]==binding["imports"]==["P196.Actual196BSecondNongrowingElevenAncestryCore"]
    assert target["endpoints"]==row["printed_endpoints"] and len(target["endpoints"])==1
    assert target["axioms"]==row["axioms"]
    assert row["original_group"]==binding["original_group"]=="core"
    assert row["original_group_index"]==binding["original_group_index"]==slot
    assert row["original_target_metadata_binding"]==authority["target_bindings_packet"]
    assert row["original_target_metadata_field"]=="targets" and row["original_target_metadata_index"]==slot
    assert target["original_target_receipt"]==row["original_target_receipt"]==binding["original_target_receipt"]
    assert pin_identity158(document["completed_prefix"])==pin_identity158(row["original_complete_prefix"])==binding["original_prefix"]
    assert pin_identity158(document["original_manifest"])==pin_identity158(row["original_collector_manifest"])==pin_identity158(binding["original_collector_manifest"])
    assert target["stage_receipts"]==row["original_stage_receipts"]
    assert target["stage_logs"]==row["original_stage_logs"]
    assert receipt["status"]=="passed" and receipt["stage"]=="complete" and receipt["module"]==name
    assert receipt["source_sha256"]==row["source_sha256"] and receipt["object_sha256"]==row["object_sha256"]
    assert receipt["endpoints"]==row["printed_endpoints"] and receipt["axioms"]==row["axioms"]
    assert all(receipt[key] is True for key in ("source_unchanged","object_unchanged",
        "object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    for key,prefix in (("build","strict-build-"),("replay","official-same-object-replay-"),
                       ("endpoint_audit","audit-imported-endpoints-")):
        stage=receipt[key]
        assert stage["name"]==prefix+str(slot)
        assert stage["exit_code"]==0 and stage["status"]=="passed" and stage["wall_timeout"] is False
        assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
        assert stage["address_space_limit_bytes"]==8589934592 and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["cpu_affinity"]==[0] and stage["seconds"]<=1210
        assert stage["log_sha256"]==target["stage_logs"][key]["sha256"]
    for endpoint in row["printed_endpoints"]:
        assert row["axioms"][endpoint]==["propext","Classical.choice","Quot.sound"]
    assert review["schema"]=="p196.core03.cap-complete-original-metadata-review.v1"
    assert review["status"]=="PASS_COMPLETE_ORIGINAL_METADATA_REVIEW_ROOT_ADMISSION_SEPARATE"
    assert review["reviewer"]=="/root/cap_analysis" and review["original"]==document["original"]
    assert review["counts"]["data_checks"]==11685 and review["counts"]["source_scope_dispositions"]==12
    assert review["counts"]["total_checks"]==11697 and review["counts"]["failed"]==0
    assert review["counts"]["accepted_input_pairs"]==173 and review["counts"]["accepted_input_members"]==346
    assert review["counts"]["accepted_raw_bytes"]==128474151
    assert review["whole_original_result"]=={"success":True,"completed_targets":3,"failed_targets":0,
        "blocked_targets":0,"endpoint_prints":3,"strict_builds":3,"same_object_replays":3,"imported_endpoint_audits":3}
    assert pin_identity158(review["complete_target_bindings"])==authority["target_bindings_packet"]
    assert pin_identity158(review["sole_raw_authority"]["root_once_only_seal"])==authority["raw_seal"]
    assert review["raw_member_decodes"]==review["proof_invocations"]==review["original_run_reruns"]==0
    assert review["source_changes"]==review["ref_mutations"]==0 and review["acceptance_claimed"] is False
    assert raw["schema"]=="p196.core03.original-three-pair-raw-seal.v1"
    assert raw["status"]=="COMPLETE_SIX_NEW_ORIGINAL_RAW_MEMBERS"
    assert raw["source_commit"]==authority["source_commit"] and raw["terminal_commit"]==authority["terminal_report"]
    assert raw["run_id"]==str(authority["run"]) and raw["run_attempt"]==1 and raw["event"]=="push"
    assert raw["new_pairs"]==3 and raw["new_members"]==6 and raw["new_raw_bytes"]==3976484
    assert raw["prior_accepted_redecodes"]==raw["proof_invocations"]==0 and raw["new_raw_decodes"]==6
    assert raw["acceptance_claimed"] is False and len(raw["members"])==6
    assert raw["original_prefix"]==binding["original_prefix"]
    accepted={}
    for offset,kind in enumerate(("source","object")):
        item=binding["record_bindings"][kind];sealed=raw["members"][2*slot+offset]
        assert sealed["index"]==2*slot+offset and sealed==item["raw_seal_record"]
        assert pin_identity158(target[kind])==sealed["raw"]==item["raw"]
        assert item["raw"]==pin_identity158(row[kind+"_record"])
        assert item["raw"]["sha256"]==row[kind+"_sha256"] and item["raw"]["bytes"]==row[kind+"_bytes"]
        assert item["original_path"]=="gate/payload/"+target[kind+"_path"]
        assert item["original_path"]==row["original_encoded_locator"][kind+"_path"]
        assert pin_identity158(target["encoded_"+kind+"_record"])==item["original_record"]
        assert row["original_encoded_locator"][kind+"_record"]==item["original_record"]
        assert pin_identity158(target["raw_result_"+kind])==sealed["result"]
        accepted[kind]=item["raw"]
    return accepted

def collect_previous179_members(manifest,registry,get):
    INPUT_PAIRS=179
    INPUT_MEMBERS=358
    TOTAL_RAW_MEMBER_BYTES=141262857
    MAX_DECODED_BYTES=141262857
    baseline=manifest["baseline173"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    assert previous_manifest["schema"]=="p196.actual196-eleven-core173.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==173 and previous_manifest["input_members"]==346
    assert previous_manifest["input_raw_bytes"]==128474151
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:445]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:37]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:173]
    assert previous_manifest["limits"]["maximum_decoded_bytes"]==134217728
    assert all(baseline[key] is True for key in ("all173_registry_metadata_records_and_order_preserved",
        "all279_project_edges_and_order_preserved","all445_fetch_identities_and_order_preserved",
        "all_thirty_seven_original_pair_bindings_preserved"))
    assert previous_registry["schema"]=="P196_ACCEPTED_173_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT173_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==173
    assert registry["base173_registry"]==metadata["original173_registry"]==baseline["registry"]
    assert metadata["original173_metadata"]==baseline["module_map"]
    assert registry["pairs"][:173]==previous_registry["pairs"]
    assert registry["all173_original_records_and_order_unchanged"] is True
    assert metadata["all173_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all279_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:173]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:279]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_179_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT179_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":179,"members":358,"raw_member_bytes":141262857,
        "source_bytes":2586953,"object_bytes":138675904,"base_pairs":173,"base_members":346,
        "base_raw_bytes":128474151,"added_pairs":6,"added_members":12,"added_raw_bytes":12788706,
        "accepted_project_edges":289}
    assert manifest["limits"]["maximum_decoded_bytes"]==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==141262857
    capacity=manifest["observed_fixed_membership_capacity_adjustment"]
    assert capacity["before_maximum_decoded_bytes"]==134217728
    assert capacity["after_maximum_decoded_bytes"]==141262857
    assert capacity["exact_current_member_sum"]==141262857
    assert capacity["before_original173_unchanged"] is True
    assert capacity["per_fetch_bytes"]==MAX_FETCH_BYTES==2097152
    assert capacity["per_record_bytes"]==MAX_RECORD_BYTES==67108864
    added=manifest["added_original_pairs"][37:]
    assert len(manifest["added_original_pairs"])==43 and len(added)==6
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]
    assert names==["P196.Actual196AZeroTaggedClock","P196.Actual196BNongrowthSixth",
        "P196.Actual196BSixthAlternatives",
        "P196.Actual196BSecondNongrowingElevenAncestryFifthCore",
        "P196.Actual196BSecondNongrowingElevenAncestrySixthCore",
        "P196.Actual196BSecondNongrowingElevenAncestrySeventhCore"]
    assert registry["pairs"][173:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[173:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    contexts={}
    for family,key in (("history11","history11_original_authority"),("core03","core03_original_authority")):
        authority=manifest[key]
        assert authority["family"]==family
        assert authority["root_admission"]==registry["original_admissions"][family]==metadata["original_admissions"][family]
        assert authority["metadata_review"]==metadata["independent_original_reviews"][family]
        assert authority["raw_seal"]==metadata["original_raw_authorities"][family]
        assert authority["bounded_transport"]==metadata["original_encoded_transports"][family]
        assert authority["original_input_registry"]==baseline["original_input_authorities"][family]["registry"]
        assert authority["original_input_metadata"]==baseline["original_input_authorities"][family]["metadata"]
        assert authority["original_input_restoration_manifest"]==baseline["original_input_authorities"][family]["restoration_manifest"]
        assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["creation_time_pending_labels_are_historical"] is True
        admission=json.loads(get(authority["root_admission"]))
        review=json.loads(get(authority["metadata_review"]))
        raw=json.loads(get(authority["raw_seal"]))
        if family=="history11":
            assert authority["target_binding_mode"]=="individual_documents"
            targets=[json.loads(get(pin)) for pin in authority["target_bindings"]]
        else:
            assert authority["target_binding_mode"]=="packet_targets_array"
            document=json.loads(get(authority["target_bindings_packet"]))
            targets=[{"document":document,"target":item,
                "receipt":json.loads(get(item["original_target_receipt"]))} for item in document["targets"]]
        copy,transport=read_bounded_original_copy(authority,manifest,get)
        assert len(targets)==3
        contexts[family]=(authority,admission,review,raw,targets,copy,transport)
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous173_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==346 and len(original_verification)==37
    assert sum(map(len,bodies.values()))==128474151
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS==358 and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for position,binding in enumerate(added):
        family="history11" if position<3 else "core03"
        slot=position%3
        authority,admission,review,raw,targets,copy,transport=contexts[family]
        assert binding["family"]==family and binding["authority_index"]==slot
        name=binding["module"];row=metadata["modules"][name];target=targets[slot]
        assert binding["accepted_metadata_record"]==row
        if family=="history11":
            accepted=validate_history11_original_authority(binding,row,admission,raw,review,target,authority)
        else:
            accepted=validate_core03_original_authority(binding,row,admission,raw,review,target,authority)
        assert binding["packet"]==authority["encoded_copy"]
        assert binding["bounded_transport"]==authority["bounded_transport"]
        assert row["original_encoded_transport"]==authority["bounded_transport"]
        assert binding["preparation_raw_decode"] is False
        for offset,(kind,prefix,suffix) in enumerate((("source","sources/",".lean"),("object","lib/",".olean"))):
            selected=binding["record_bindings"][kind]
            descriptor=transport["bindings"][slot*2+offset]
            assert descriptor==selected["transport_binding"]
            assert descriptor["module"]==name and descriptor["kind"]==kind
            assert descriptor["original_prefix"]==binding["original_prefix"]
            assert descriptor["original_record"]==selected["original_record"]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==descriptor["path"]=="gate/payload/"+rel
            assert selected["raw"]==descriptor["raw"]==accepted[kind]
            assert selected["raw_decodes_by_preparer"]==0
            encoded=copy["files"][descriptor["path"]]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str
            assert len(encoded["data"])==selected["encoded_data_characters"]
            assert len(encoded["data"])<=manifest["limits"]["new179_maximum_base64_characters"]==2816604
            encoded_text=encoded["data"].encode("ascii")
            check_pin(encoded_text,selected["encoded_string_identity"])
            canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            check_pin(canonical,selected["original_record"])
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        for observed in row["original_accepted_import_bindings"]:
            assert observed["module"] in previous_metadata["modules"]
            prior=previous_metadata["modules"][observed["module"]]
            assert observed["source_sha256"]==prior["source_sha256"]
            assert observed["object_sha256"]==prior["object_sha256"]
        for observed in row["original_same_run_import_bindings"]:
            assert observed["module"] in names[:position]
            prior=metadata["modules"][observed["module"]]
            assert observed["source_sha256"]==prior["source_sha256"]
            assert observed["object_sha256"]==prior["object_sha256"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["original_prefix"],"original_encoded_copy":binding["packet"],
            "original_bounded_transport":binding["bounded_transport"],
            "original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],
            "original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"original_record_values_and_base64_strings_preserved":True,
            "original_overall_run_conclusion":authority["whole_conclusion"],
            "original_accepted_input_pairs":authority["original_input_pairs"],
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS==358
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==141262857
    assert len(original_verification)==43
    modules=metadata["modules"];order=manifest["topological_order"];position={name:i for i,name in enumerate(order)}
    assert len(modules)==len(position)==INPUT_PAIRS==179 and set(modules)==set(module_bindings)
    edges=[]
    for name in order:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==289 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2586953
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==138675904
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def read_history12_original_copy(authority,manifest,get):
    assert authority["family"]=="history12"
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport==authority["transport_descriptor"]
    assert transport["schema"]=="P196_R12_OPAQUE_COPY_TEXT_TRANSPORT_V1"
    assert transport["copy"]==authority["encoded_copy"]
    assert transport["raw_seal"]==authority["raw_seal"]
    assert transport["ascii_only"] is True and transport["copy_records_unchanged"] is True
    assert transport["decodes_during_copy"]==0 and transport["acceptance_claimed"] is False
    assert transport["all_new_raw_seal_members_complete"] is True
    assert transport["complete_pairs"]==3 and transport["raw_members"]==6
    assert transport["total_chars"]==transport["total_bytes"]==authority["encoded_copy"]["bytes"]==569389
    assert manifest["limits"]["history12_encoded_copy_bytes"]==569389
    assert len(transport["chunks"])==manifest["limits"]["history12_exact_copy_chunks"]==2
    maximum_chunk=manifest["limits"]["history12_maximum_copy_chunk_bytes"]
    assert maximum_chunk==450000 and maximum_chunk<=MAX_FETCH_BYTES==2097152
    fragments=[];position=0;chunk_ids=set()
    for index,chunk in enumerate(transport["chunks"]):
        assert chunk["index"]==index and chunk["start"]==position
        assert chunk["end"]-chunk["start"]==chunk["pin"]["bytes"]
        assert 0<chunk["pin"]["bytes"]<=maximum_chunk
        assert git_identity(chunk["pin"]) not in chunk_ids
        chunk_ids.add(git_identity(chunk["pin"]))
        body=get(chunk["pin"]);body.decode("ascii")
        assert len(body)==chunk["end"]-chunk["start"]
        assert position+len(body)<=authority["encoded_copy"]["bytes"]
        fragments.append(body);position+=len(body)
    packet=b"".join(fragments)
    assert position==len(packet)==authority["encoded_copy"]["bytes"]
    check_pin(packet,authority["encoded_copy"])
    copy=json.loads(packet)
    assert copy["schema"]==authority["encoded_copy_schema"]=="P196_R12_COMPLETE_ORIGINAL_PAIRS_OPAQUE_COPY_V1"
    assert copy["source_commit"]==authority["source_commit"] and copy["terminal_commit"]==authority["terminal_report"]
    assert copy["run_id"]==str(authority["run"]) and copy["run_attempt"]==1
    assert copy["raw_seal"]==authority["raw_seal"]
    assert [group["group"] for group in copy["groups"]]==["a0","b"]
    added=manifest["added_original_pairs"][43:]
    assert len(added)==3 and [binding["module"] for binding in added]==authority["modules"]
    all_paths=set()
    for group in copy["groups"]:
        selected=[binding for binding in added if binding["original_group"]==group["group"]]
        assert [pair["module"] for pair in group["pairs"]]==[binding["module"] for binding in selected]
        paths=[binding["record_bindings"][kind]["original_path"] for binding in selected for kind in ("source","object")]
        assert len(paths)==len(set(paths)) and set(group["files"])==set(paths)
        assert not all_paths.intersection(paths)
        all_paths.update(paths)
        for binding,pair in zip(selected,group["pairs"]):
            row=binding["accepted_metadata_record"]
            assert pin_identity158(group["original_prefix"])==binding["original_prefix"]
            assert pin_identity158(group["original_manifest"])==binding["original_collector_manifest"]
            assert pair["module"]==binding["module"] and pair["index"]==binding["original_group_index"]
            assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
            assert pair["receipt_sha256"]==binding["original_target_receipt"]["sha256"]
            assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
            assert pair["receipt_path"]=="gate/target-"+str(pair["index"])+".json"
            assert len(pair["stages"])==3
            for stage,key,prefix in zip(pair["stages"],("build","replay","endpoint_audit"),
                    ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")):
                assert stage["name"]==prefix+str(pair["index"]) and stage["exit_code"]==0
                assert stage["receipt_sha256"]==row["original_stage_receipts"][key]["sha256"]
                assert stage["log_sha256"]==row["original_stage_logs"][key]["sha256"]
            for kind in ("source","object"):
                item=binding["record_bindings"][kind]
                assert pair[kind+"_path"]==item["original_path"]
                record=group["files"][item["original_path"]]
                assert set(record)=={"bytes","sha256","encoding","data"}
                assert record["encoding"]==item["encoding"]=="zlib+base64"
                assert type(record["bytes"]) is int and 0<=record["bytes"]<=MAX_RECORD_BYTES
                assert record["bytes"]==item["raw"]["bytes"] and record["sha256"]==item["raw"]["sha256"]
                assert type(record["data"]) is str and len(record["data"])==item["encoded_data_characters"]
                assert len(record["data"])<=manifest["limits"]["history12_maximum_base64_characters"]==283544
                check_pin(record["data"].encode("ascii"),item["encoded_string_identity"])
                check_pin(json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8"),item["original_record"])
    assert len(all_paths)==6
    return copy,transport

def validate_history12_original_authority(binding,row,admission,raw,review,target_context,authority):
    name=binding["module"];slot=binding["authority_index"]
    document=target_context["document"];target=target_context["target"];receipt=target_context["receipt"]
    assert authority["family"]=="history12" and slot in (0,1,2)
    assert authority["modules"]==["P196.Actual196AZeroTagTwoPredecessor",
        "P196.Actual196BSeventeenElevenPredecessors","P196.Actual196BSeventeenElevenFinite"]
    assert name==authority["modules"][slot]
    assert authority["source_commit"]=="3f16cbc38d0a5c9e06636b0956742bfb3fc1d49d"
    assert authority["terminal_report"]=="f01ed02bd703025220c61dfa29207bed1ee34510"
    assert authority["run"]==52068617780 and authority["attempt"]==1
    assert authority["event"]=="push" and authority["whole_conclusion"]=="failure"
    assert admission["schema"]=="P196_ROOT_R12_ORIGINAL_THREE_PAIR_ADMISSION_V1"
    assert admission["status"]=="ACCEPTED_ORIGINAL_THREE_PAIRS_NO_REBUILD" and admission["owner"]=="/root"
    assert admission["source_commit"]==authority["source_commit"] and admission["terminal_commit"]==authority["terminal_report"]
    assert admission["original_run"]==authority["run"] and admission["original_attempt"]==1
    assert admission["event"]=="push" and admission["whole_run_conclusion"]=="failure"
    assert admission["counts"]=={"pairs":3,"members":6,"raw_bytes":1292244,"source_bytes":25052,
        "object_bytes":1267192,"printed_endpoints":6,"root_binding_checks":169,"failed_targets":2,"blocked_targets":56}
    assert admission["metadata_review"]==binding["original_metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==binding["original_target_binding"]==authority["target_bindings_packet"]
    assert admission["raw_authority"]==binding["original_raw_authority"]==authority["raw_seal"]
    assert admission["encoded_copy"]==binding["packet"]==authority["encoded_copy"]
    assert admission["bounded_transport"]==binding["bounded_transport"]==authority["bounded_transport"]
    assert pin_identity158(admission["input179_registry"])==authority["original_input_registry"]
    assert pin_identity158(admission["input179_metadata"])==authority["original_input_metadata"]
    assert admission["original_failure_unchanged"] is True
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["actual196_resolved"] is False
    assert len(admission["failed_modules"])==2 and len(admission["blocked_modules"])==56
    assert name not in admission["failed_modules"] and name not in admission["blocked_modules"]
    assert admission["strict_limits"]=={"cpu_seconds":1200,"wall_seconds":1210,
        "address_space_bytes":8589934592,"threads":1,"min_free_output_bytes":67108864}
    assert admission["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
    assert len(admission["checks"])==169 and all(item["passed"] is True for item in admission["checks"])
    admitted=admission["accepted_pairs"][slot]
    assert [item["module"] for item in admission["accepted_pairs"]]==authority["modules"]
    assert all(row[key]==value for key,value in admitted.items())
    assert set(row)==set(admitted)|set(binding["metadata_added_fields"])
    assert all(row[key]==value for key,value in binding["metadata_added_fields"].items())
    assert row["original_admission"]==binding["original_admission"]==authority["root_admission"]
    assert row["status"]=="ACCEPTED_ORIGINAL_R12_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["object_standalone_git_publication_claimed"] is True
    assert row["original_target_metadata_field"]=="bindings" and row["original_target_metadata_index"]==slot
    assert pin_identity158(row["original_target_metadata_binding"])==authority["target_bindings_packet"]
    assert document["schema"]=="p196.r12.original-complete-target-binding-table.v1"
    assert document["reviewer"]=="/root/cap_analysis" and len(document["bindings"])==3
    assert [item["module"] for item in document["bindings"]]==authority["modules"]
    assert document["source_commit"]==authority["source_commit"] and document["terminal_commit"]==authority["terminal_report"]
    assert document["original_run"]==str(authority["run"]) and document["run_attempt"]==1 and document["event"]=="push"
    assert document["original_overall_conclusion"]=="failure"
    assert pin_identity158(document["input_registry"])==authority["original_input_registry"]
    assert pin_identity158(document["input_metadata"])==authority["original_input_metadata"]
    assert pin_identity158(document["raw_seal"])==authority["raw_seal"]
    assert document["counts"]=={"complete_pairs":3,"endpoints":6,"new_raw_members":6,
        "source_bytes":25052,"object_bytes":1267192,"raw_bytes":1292244,"failed_targets":2,"blocked_targets":56}
    assert document["admission_claimed"] is False and document["canonical_admission_owner"]=="/root"
    assert document["operations"]=={"payload_decodes":0,"proof_invocations":0,"original_run_reruns":0}
    assert target==document["bindings"][slot] and target["module"]==name
    assert target["status"]=="ORIGINAL_COMPLETE_TRIPLE_METADATA_AND_EXISTING_ROOT_RAW_SEAL_MATCH_CANONICAL_ROOT_ADMISSION_SEPARATE"
    assert target["group"]==binding["original_group"]==row["original_group"]==("a0","b","b")[slot]
    assert target["index"]==binding["original_group_index"]==row["original_group_index"]==(0,0,1)[slot]
    assert row["original_source_ref"]==authority["source_commit"] and row["original_terminal_report_ref"]==authority["terminal_report"]
    assert row["original_run"]==authority["run"] and row["original_attempt"]==1 and row["original_whole_run_conclusion"]=="failure"
    assert pin_identity158(target["original_target_receipt"])==row["original_target_receipt"]==binding["original_target_receipt"]
    assert pin_identity158(target["original_prefix"])==row["original_complete_prefix"]==binding["original_prefix"]
    assert pin_identity158(target["original_manifest"])==row["original_collector_manifest"]==binding["original_collector_manifest"]
    assert pin_identity158(target["root_only_raw_seal"])==authority["raw_seal"]
    assert target["source_path"]==row["source"] and target["object_path"]==row["object"]
    assert target["imports"]==row["imports"]==binding["imports"]
    assert target["namespace"]==row["namespace"] and target["namespace_declarations"]==row["namespace_declarations"]
    assert target["resource_options"]==row["resource_options"]
    assert target["endpoints"]==row["printed_endpoints"] and len(target["endpoints"])==(2,3,1)[slot]
    assert target["printed_endpoint_literals"]==row["printed_endpoint_literals"]
    assert target["axioms"]==row["axioms"]
    contract=target["source_contract"]
    assert contract["module"]==name and pin_identity158(contract["source"])==pin_identity158(row["source_record"])
    for field in ("imports","namespace","namespace_declarations","resource_options"):
        assert contract[field]==row[field]
    assert contract["endpoints"]==row["printed_endpoints"]
    assert receipt["status"]=="passed" and receipt["stage"]=="complete" and receipt["module"]==name
    assert receipt["source_sha256"]==row["source_sha256"] and receipt["object_sha256"]==row["object_sha256"]
    assert receipt["source"].endswith("/payload/"+row["source"])
    assert receipt["object"].endswith("/payload/"+row["object"])
    assert receipt["endpoints"]==row["printed_endpoints"] and receipt["axioms"]==row["axioms"]
    assert receipt["build_axioms"]==receipt["axioms"]
    assert all(receipt[key] is True for key in ("source_unchanged","object_unchanged",
        "object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    assert receipt["predecessor_objects"]==target["earlier_completed_objects"]
    assert receipt["completed_predecessors"]==list(target["earlier_completed_objects"])
    for key,prefix in (("build","strict-build-"),("replay","official-same-object-replay-"),
                       ("endpoint_audit","audit-imported-endpoints-")):
        assert pin_identity158(target["stage_receipts"][key])==pin_identity158(row["original_stage_receipts"][key])
        assert pin_identity158(target["stage_logs"][key])==pin_identity158(row["original_stage_logs"][key])
        stage=receipt[key]
        assert stage["name"]==prefix+str(target["index"])
        assert stage["log_sha256"]==target["stage_logs"][key]["sha256"]
        assert stage["exit_code"]==0 and stage["status"]=="passed" and stage["wall_timeout"] is False
        assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
        assert stage["address_space_limit_bytes"]==8589934592 and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["cpu_affinity"]==[0] and 0<=stage["seconds"]<=1210
    assert set(row["axioms"])==set(row["printed_endpoints"])
    for endpoint in row["printed_endpoints"]:
        assert row["axioms"][endpoint]==(["propext"] if slot==2 else ["propext","Classical.choice","Quot.sound"])
    assert review["schema"]=="p196.r12.complete-independent-original-metadata-review.v1"
    assert review["status"]=="PASS29383_DATA_PLUS12_SCOPE_ORIGINAL3_PAIRS_ROOT_CANONICAL_ADMISSION_SEPARATE"
    assert review["reviewer"]=="/root/cap_analysis" and review["raw_authority_owner"]=="/root"
    assert review["source_commit"]==authority["source_commit"] and review["terminal_commit"]==authority["terminal_report"]
    assert review["original_run"]==str(authority["run"]) and review["run_attempt"]==1 and review["event"]=="push"
    assert review["original_overall_conclusion"]=="failure"
    assert review["counts"]==authority["metadata_review_counts"]
    assert review["counts"]=={"input_pairs":179,"input_members":358,"input_raw_bytes":141262857,
        "scheduled_targets":61,"complete_pairs":3,"successful_endpoints":6,"failed_targets":2,"blocked_targets":56,
        "new_raw_members":6,"new_source_bytes":25052,"new_object_bytes":1267192,"new_raw_bytes":1292244,
        "complete_stage_receipts":9,"original_failed_build_receipts":2,"DATA_checks":29383,"scope_dispositions":12,"total":29395}
    assert pin_identity158(review["input_registry"])==authority["original_input_registry"]
    assert pin_identity158(review["input_metadata"])==authority["original_input_metadata"]
    assert pin_identity158(review["complete_target_bindings"])==authority["target_bindings_packet"]
    assert pin_identity158(review["root_raw_seal"])==authority["raw_seal"]
    assert pin_identity158(review["opaque_copy"])==authority["encoded_copy"]
    assert pin_identity158(review["opaque_transport"])==authority["bounded_transport"]
    assert [item["module"] for item in review["completed_modules"]]==authority["modules"]
    completed=review["completed_modules"][slot]
    assert completed["group"]==target["group"] and completed["index"]==target["index"]
    assert completed["endpoints"]==row["printed_endpoints"] and completed["axioms"]==row["axioms"]
    assert pin_identity158(completed["source"])==pin_identity158(target["source"])
    assert pin_identity158(completed["object"])==pin_identity158(target["object"])
    assert review["candidate_findings"]==[] and review["candidate_changes"]==[]
    assert all(review[key]==0 for key in ("raw_decode_operations","proof_invocations","inverse_queries",
        "original_attempt_reruns","accepted_proof_rebuilds","accepted_proof_replays","source_or_ref_mutations"))
    assert review["canonical_admission_claimed"] is False and review["actual196_resolved"] is False
    assert raw["schema"]=="P196_R12_ORIGINAL_RAW_SEAL_V1" and raw["status"]=="PASS_ALL_SIX_ORIGINAL_RAW_MEMBERS_ONCE"
    assert raw["source_commit"]==authority["source_commit"] and raw["terminal_commit"]==authority["terminal_report"]
    assert raw["original_run"]==str(authority["run"]) and raw["run_attempt"]==1
    assert raw["complete_pairs"]==3 and len(raw["members"])==6
    assert raw["raw_bytes"]==1292244 and raw["source_bytes"]==25052 and raw["object_bytes"]==1267192
    assert raw["base64_calls"]==raw["zlib_decodes"]==6
    assert raw["prior_accepted_redecodes"]==raw["proof_invocations"]==raw["failed_target_payloads_decoded"]==0
    assert raw["actual196_resolved"] is False
    accepted={}
    for offset,kind in enumerate(("source","object")):
        item=binding["record_bindings"][kind];sealed=raw["members"][2*slot+offset]
        assert sealed==item["raw_seal_record"] and sealed["index"]==2*slot+offset
        assert sealed["module"]==name and sealed["group"]==target["group"] and sealed["kind"]==kind
        assert sealed["state"]=="COMPLETE"
        assert item["raw"]==sealed["raw"]==pin_identity158(target[kind])==pin_identity158(row[kind+"_record"])
        assert item["raw"]["sha256"]==row[kind+"_sha256"] and item["raw"]["bytes"]==row[kind+"_bytes"]
        assert item["original_path"]==target["opaque_records"][kind]["path"]==row["original_encoded_locator"][kind+"_path"]
        assert item["original_record"]==target["opaque_records"][kind]["record"]==row["original_encoded_locator"][kind+"_record"]
        assert item["encoded_string_identity"]==pin_identity158(target["opaque_records"][kind]["data"])
        assert target["opaque_records"][kind]["raw_member_index"]==2*slot+offset
        assert item["raw_decodes_by_preparer"]==0
        accepted[kind]=item["raw"]
    return accepted

def collect_previous182_members(manifest,registry,get):
    INPUT_PAIRS=182
    INPUT_MEMBERS=364
    TOTAL_RAW_MEMBER_BYTES=142555101
    MAX_DECODED_BYTES=142555101
    baseline=manifest["baseline179"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_review=json.loads(get(manifest["independent_input_union_review"]))
    assert previous_manifest["schema"]=="p196.actual196-a0-history179.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==179 and previous_manifest["input_members"]==358
    assert previous_manifest["input_raw_bytes"]==141262857
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:468]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:43]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:179]
    assert previous_manifest["limits"]["maximum_decoded_bytes"]==141262857
    assert previous_manifest["limits"]["total_exact_fetch_bytes"]==baseline["old_fetch_bytes"]==83931922
    assert baseline["old_raw_bytes"]==141262857
    assert all(baseline[key] is True for key in ("all179_registry_metadata_records_and_order_preserved",
        "all289_project_edges_and_order_preserved","all468_fetch_identities_and_order_preserved",
        "all_forty_three_original_pair_bindings_preserved"))
    assert previous_registry["schema"]=="P196_ACCEPTED_179_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT179_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==179
    assert registry["base179_registry"]==metadata["original179_registry"]==baseline["registry"]
    assert metadata["original179_metadata"]==baseline["module_map"]
    assert pin_identity158(metadata["original179_union_review"])==baseline["complete_independent_union_review"]
    assert registry["pairs"][:179]==previous_registry["pairs"]
    assert registry["all179_original_records_and_order_unchanged"] is True
    assert metadata["all179_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all289_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:179]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:289]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_182_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT182_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":182,"members":364,"raw_member_bytes":142555101,
        "source_bytes":2612005,"object_bytes":139943096,"base_pairs":179,"base_members":358,
        "base_raw_bytes":141262857,"added_pairs":3,"added_members":6,"added_raw_bytes":1292244,
        "accepted_project_edges":292}
    assert union_review["schema"]=="P196_ROOT_ACCEPTED182_COMPLETE_UNION_REVIEW_V1"
    assert union_review["status"]=="PASS_COMPLETE179_PLUS_THREE_ORIGINAL_PAIRS_UNION_RESTORATION_REVIEW_PENDING"
    assert union_review["reviewer"]=="/root" and union_review["author"]=="/root/orbit_route"
    assert union_review["registry"]==pin_identity158(manifest["registry"])
    assert union_review["metadata"]==manifest["module_map"]
    assert union_review["baseline179"]["registry"]==baseline["registry"]
    assert union_review["baseline179"]["metadata"]==baseline["module_map"]
    assert union_review["baseline179"]["restoration_manifest"]==baseline["manifest"]
    assert union_review["baseline179"]["hydration_helper"]==baseline["helper"]
    assert all(union_review["counts"][key]==value for key,value in metadata["counts"].items())
    assert union_review["counts"]["DATA_checks"]==651
    assert union_review["candidate_findings"]==[] and union_review["candidate_changes"]==0
    assert union_review["raw_objects_decoded"]==union_review["proof_invocations"]==0
    assert union_review["accepted_rebuilds"]==union_review["new_admissions"]==0
    assert union_review["activation"] is False and union_review["actual196_resolved"] is False
    assert manifest["limits"]["maximum_decoded_bytes"]==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==142555101
    capacity=manifest["observed_fixed_membership_capacity_adjustment"]
    assert capacity["before_maximum_decoded_bytes"]==141262857
    assert capacity["after_maximum_decoded_bytes"]==capacity["exact_current_member_sum"]==142555101
    assert capacity["added_original_member_bytes"]==1292244 and capacity["before_original179_unchanged"] is True
    assert capacity["per_fetch_bytes"]==MAX_FETCH_BYTES==2097152
    assert capacity["per_record_bytes"]==MAX_RECORD_BYTES==67108864
    assert capacity["current_union_review"]==manifest["independent_input_union_review"]
    added=manifest["added_original_pairs"][43:]
    assert len(manifest["added_original_pairs"])==46 and len(added)==3
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]
    assert names==["P196.Actual196AZeroTagTwoPredecessor","P196.Actual196BSeventeenElevenPredecessors",
        "P196.Actual196BSeventeenElevenFinite"]
    assert registry["pairs"][179:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[179:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    authority=manifest["history12_original_authority"]
    assert authority["family"]=="history12" and authority["modules"]==names
    assert authority["root_admission"]==registry["original_admission"]==metadata["original_admission"]
    assert authority["metadata_review"]==metadata["independent_original_review"]
    assert authority["raw_seal"]==metadata["original_raw_authority"]
    assert authority["bounded_transport"]==metadata["original_encoded_transport"]
    assert authority["original_input_registry"]==baseline["registry"]
    assert authority["original_input_metadata"]==baseline["module_map"]
    assert authority["original_input_restoration_manifest"]==baseline["manifest"]
    assert authority["original_input_pairs"]==179 and authority["original_input_members"]==358
    assert authority["original_input_raw_bytes"]==141262857
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["creation_time_pending_labels_are_historical"] is True
    for key,field in (("admission","root_admission"),("metadata_review","metadata_review"),("raw_seal","raw_seal"),
                      ("target_bindings","target_bindings_packet"),("encoded_copy","encoded_copy"),("bounded_transport","bounded_transport")):
        assert union_review["new_original_authority"][key]==authority[field]
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    assert authority["target_binding_mode"]=="packet_bindings_array"
    document=json.loads(get(authority["target_bindings_packet"]))
    assert len(document["bindings"])==3
    targets=[{"document":document,"target":item,"receipt":json.loads(get(item["original_target_receipt"]))}
        for item in document["bindings"]]
    assert [pin_identity158(item["original_target_receipt"]) for item in document["bindings"]]==authority["target_receipts"]
    copy,transport=read_history12_original_copy(authority,manifest,get)
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous179_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==358 and len(original_verification)==43
    assert sum(map(len,bodies.values()))==141262857
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS==364 and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    groups={group["group"]:group for group in copy["groups"]}
    assert len(groups)==2 and set(groups)=={"a0","b"}
    for position,binding in enumerate(added):
        assert binding["family"]=="history12" and binding["authority_index"]==position
        name=binding["module"];row=metadata["modules"][name];target=targets[position]
        assert binding["accepted_metadata_record"]==row
        accepted=validate_history12_original_authority(binding,row,admission,raw,review,target,authority)
        assert binding["packet"]==authority["encoded_copy"] and binding["bounded_transport"]==authority["bounded_transport"]
        assert row["original_encoded_transport"]==authority["bounded_transport"]
        assert binding["preparation_raw_decode"] is False
        assert binding["original_input_scope"]=={"pairs":179,"members":358,"raw_bytes":141262857}
        assert binding["original_whole_run_conclusion"]=="failure"
        group=groups[binding["original_group"]]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]=="gate/payload/"+rel
            assert selected["raw"]==accepted[kind] and selected["raw_decodes_by_preparer"]==0
            encoded=group["files"][selected["original_path"]]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_data_characters"]
            assert len(encoded["data"])<=manifest["limits"]["history12_maximum_base64_characters"]==283544
            check_pin(encoded["data"].encode("ascii"),selected["encoded_string_identity"])
            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8"),selected["original_record"])
            assert sum(map(len,bodies.values()))+encoded["bytes"]<=MAX_DECODED_BYTES
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        assert row["original_same_run_import_bindings"]==[]
        assert [item["module"] for item in row["original_accepted_import_bindings"]]==imports
        for observed in row["original_accepted_import_bindings"]:
            assert observed["module"] in previous_metadata["modules"]
            prior=previous_metadata["modules"][observed["module"]]
            assert observed["source_sha256"]==prior["source_sha256"]
            assert observed["object_sha256"]==prior["object_sha256"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["original_prefix"],"original_encoded_copy":binding["packet"],
            "original_bounded_transport":binding["bounded_transport"],"original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],"original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],"both_original_raw_identities_verified":True,
            "original_record_values_and_base64_strings_preserved":True,"original_overall_run_conclusion":"failure",
            "original_accepted_input_pairs":179,"new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS==364
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==142555101
    assert len(original_verification)==46
    modules=metadata["modules"];order=manifest["topological_order"];position={name:i for i,name in enumerate(order)}
    assert len(modules)==len(position)==INPUT_PAIRS==182 and set(modules)==set(module_bindings)
    edges=[]
    for name in order:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel])
            assert row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==292 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2612005
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==139943096
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def read_history13_original_copy(authority,manifest,get):
    assert authority["family"]=="history13"
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport==authority["transport_descriptor"]
    assert transport["schema"]=="P196_R13_ORIGINAL_FOUR_PAIR_ENCODED_TRANSPORT_V1"
    assert transport["status"]=="EXACT_UNCHANGED_ORIGINAL_RECORDS_BOUNDED_TEXT_PACKET"
    assert transport["packet"]==authority["encoded_copy"]
    assert transport["encoding"]=="raw_utf8_json" and transport["files_field"]=="files"
    assert transport["records"]==8 and transport["raw_member_bytes"]==4680290
    assert transport["maximum_text_fetch_bytes"]==MAX_FETCH_BYTES==2097152
    assert transport["root_once_only_raw_authority"]==authority["raw_seal"]
    assert transport["records_modified"] is False and transport["raw_decodes"]==transport["proof_invocations"]==0
    assert authority["encoded_copy"]["bytes"]==manifest["limits"]["history13_encoded_copy_bytes"]==2082511
    assert authority["encoded_copy"]["bytes"]<=MAX_FETCH_BYTES
    copy=json.loads(get(authority["encoded_copy"]))
    assert copy["schema"]==authority["encoded_copy_schema"]=="P196_R13_ORIGINAL_FOUR_PAIR_OPAQUE_ENCODED_COPY_V1"
    assert copy["source_commit"]==authority["source_commit"] and copy["terminal_commit"]==authority["terminal_report"]
    assert copy["run"]==authority["run"] and copy["attempt"]==1
    assert copy["original_prefixes"]==authority["original_prefixes"]
    assert copy["records_unchanged"] is True and copy["raw_decode_count"]==0
    added=manifest["added_original_pairs"][46:]
    assert len(added)==4 and [item["module"] for item in added]==authority["modules"]
    expected_paths=[binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")]
    assert len(set(expected_paths))==8 and set(copy["files"])==set(expected_paths)
    assert set(authority["original_prefixes"])=={"a0","b"}
    for group,pin in authority["original_prefixes"].items():
        assert pin["bytes"]<=manifest["limits"]["history13_maximum_original_prefix_bytes"]==1401311
        prefix=json.loads(get(pin))
        assert prefix["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
        assert prefix["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
        assert prefix["group"]==group and prefix["source_commit"]==authority["source_commit"]
        assert prefix["run_id"]==str(authority["run"]) and prefix["run_attempt"]=="1"
        assert prefix["original_master_status"]=="failed" and prefix["original_process_returncode"]==1
        assert prefix["accepted_input_count"]==182 and prefix["accepted_dependency_payloads_embedded"] is False
        assert prefix["acceptance_claimed"] is False and prefix["original_master_was_not_rewritten"] is True
        assert prefix["terminal_or_missing_outcomes_were_not_synthesized"] is True
        assert prefix["unaccepted_object_inventory"]=={}
        selected=[binding for binding in added if binding["original_group"]==group]
        names=[binding["module"] for binding in selected]
        assert len(selected)==2 and prefix["captured_complete_targets"]==prefix["original_completed_targets"]==names
        assert [item["module"] for item in prefix["captured_complete_pairs"]]==names
        assert len(prefix["original_blocked_targets"])==({"a0":17,"b":35}[group])
        assert prefix["captured_endpoint_count"]==({"a0":6,"b":5}[group])
        for binding,pair in zip(selected,prefix["captured_complete_pairs"]):
            row=binding["accepted_metadata_record"]
            assert binding["original_prefix"]==pin and pair["module"]==binding["module"]
            assert pair["index"]==binding["original_group_index"]
            assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
            assert pair["receipt_sha256"]==binding["original_target_receipt"]["sha256"]
            assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
            assert pair["receipt_path"]=="gate/target-"+str(pair["index"])+".json"
            assert len(pair["stages"])==3
            for stage,key,name in zip(pair["stages"],("build","replay","endpoint_audit"),
                    ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")):
                assert stage["name"]==name+str(pair["index"]) and stage["exit_code"]==0
                assert stage["receipt_sha256"]==row["original_stage_receipts"][key]["sha256"]
                assert stage["log_sha256"]==row["original_stage_logs"][key]["sha256"]
            for kind in ("source","object"):
                item=binding["record_bindings"][kind];path=item["original_path"]
                record=copy["files"][path]
                assert record==prefix["files"][path] and pair[kind+"_path"]==path
                assert set(record)=={"bytes","sha256","encoding","data"}
                assert record["encoding"]==item["encoding"]=="zlib+base64"
                assert type(record["bytes"]) is int and 0<=record["bytes"]<=MAX_RECORD_BYTES
                assert record["bytes"]==item["raw"]["bytes"] and record["sha256"]==item["raw"]["sha256"]
                assert type(record["data"]) is str and len(record["data"])==item["encoded_data_characters"]
                assert len(record["data"])<=manifest["limits"]["history13_maximum_base64_characters"]==807144
                check_pin(record["data"].encode("ascii"),item["encoded_string_identity"])
                check_pin(json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8"),item["original_record"])
    return copy,transport

def validate_history13_original_authority(binding,row,admission,raw,raw_manifest,review,target_context,authority):
    name=binding["module"];slot=binding["authority_index"]
    document=target_context["document"];target=target_context["target"];receipt=target_context["receipt"]
    assert authority["family"]=="history13" and slot in (0,1,2,3)
    assert authority["modules"]==["P196.Actual196AZeroTagTwoEarlierGrowth","P196.Actual196FourteenBackwardSelector",
        "P196.Actual196BSeventeenEleven","P196.Actual196BFourEighteenPredecessors"]
    assert name==authority["modules"][slot]
    assert authority["source_commit"]=="707fd935b895e8e8f4149b718260fa8592196001"
    assert authority["terminal_report"]=="d2c1968b627dbca2c62bcc7fcf1efc4be4b836ae"
    assert authority["run"]==52087804133 and authority["attempt"]==1
    assert authority["event"]=="push" and authority["whole_conclusion"]=="failure"
    assert admission["schema"]=="P196_ROOT_R13_ORIGINAL_FOUR_PAIR_ADMISSION_V1"
    assert admission["status"]=="ACCEPTED_ORIGINAL_FOUR_PAIRS_NO_REBUILD" and admission["owner"]=="/root"
    assert admission["source_commit"]==authority["source_commit"] and admission["terminal_commit"]==authority["terminal_report"]
    assert admission["original_run"]==authority["run"] and admission["original_attempt"]==1
    assert admission["event"]=="push" and admission["whole_run_conclusion"]=="failure"
    assert admission["counts"]=={"pairs":4,"members":8,"raw_bytes":4680290,"source_bytes":63946,
        "object_bytes":4616344,"printed_endpoints":11,"root_binding_checks":226,"failed_targets":2,"blocked_targets":52}
    assert admission["metadata_review"]==binding["original_metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==binding["original_target_binding"]==authority["target_bindings_packet"]
    assert admission["raw_authority"]==binding["original_raw_authority"]==authority["raw_seal"]
    assert admission["encoded_copy"]==binding["packet"]==authority["encoded_copy"]
    assert admission["bounded_transport"]==binding["bounded_transport"]==authority["bounded_transport"]
    assert pin_identity158(admission["input182_registry"])==authority["original_input_registry"]
    assert pin_identity158(admission["input182_metadata"])==authority["original_input_metadata"]
    assert admission["original_failure_unchanged"] is True
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["actual196_resolved"] is False
    assert len(admission["failed_modules"])==2 and len(admission["blocked_modules"])==52
    assert name not in admission["failed_modules"] and name not in admission["blocked_modules"]
    assert admission["strict_limits"]=={"cpu_seconds":1200,"wall_seconds":1210,
        "address_space_bytes":8589934592,"threads":1,"min_free_output_bytes":67108864}
    assert admission["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
    assert len(admission["checks"])==226 and all(item["passed"] is True for item in admission["checks"])
    admitted=admission["accepted_pairs"][slot]
    assert [item["module"] for item in admission["accepted_pairs"]]==authority["modules"]
    assert all(row[key]==value for key,value in admitted.items())
    assert set(row)==set(admitted)|set(binding["metadata_added_fields"])
    assert all(row[key]==value for key,value in binding["metadata_added_fields"].items())
    assert pin_identity158(row["original_admission"])==binding["original_admission"]==authority["root_admission"]
    assert row["status"]=="ACCEPTED_ORIGINAL_R13_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["object_standalone_git_publication_claimed"] is True
    assert row["original_target_metadata_field"]=="complete_target_bindings" and row["original_target_metadata_index"]==slot
    assert pin_identity158(row["original_target_metadata_binding"])==authority["target_bindings_packet"]
    assert document["schema"]=="p196.r13.cap-complete-original-target-bindings.v1"
    assert document["reviewer"]=="/root/cap_analysis" and len(document["complete_target_bindings"])==4
    assert [item["module"] for item in document["complete_target_bindings"]]==authority["modules"]
    assert document["source_commit"]==authority["source_commit"] and document["terminal_commit"]==authority["terminal_report"]
    assert document["run"]==authority["run"] and document["attempt"]==1 and document["original_overall_result"]=="failure"
    assert pin_identity158(document["input_registry"])==authority["original_input_registry"]
    assert pin_identity158(document["input_metadata"])==authority["original_input_metadata"]
    assert pin_identity158(document["original_raw_seal"])==authority["raw_seal"] and document["frozen_input_pairs"]==182
    assert document["counts"]=={"scheduled":58,"completed_pairs":4,"endpoints":11,"failed":2,"blocked":52,
        "raw_members":8,"raw_source_bytes":63946,"raw_object_bytes":4616344,"raw_bytes":4680290}
    assert all(value==0 for value in document["operations"].values())
    assert target==document["complete_target_bindings"][slot] and target["module"]==name
    assert target["status"]=="ORIGINAL_COMPLETE_TRIPLE_METADATA_AND_EXISTING_ROOT_RAW_SEAL_MATCH_CANONICAL_ROOT_ADMISSION_SEPARATE"
    assert target["group"]==binding["original_group"]==row["original_group"]==("a0","a0","b","b")[slot]
    assert target["index"]==binding["original_group_index"]==row["original_group_index"]==(0,1,0,1)[slot]
    assert row["original_source_ref"]==authority["source_commit"] and row["original_terminal_report_ref"]==authority["terminal_report"]
    assert row["original_run"]==authority["run"] and row["original_attempt"]==1 and row["original_whole_run_conclusion"]=="failure"
    assert pin_identity158(target["original_target_receipt"])==row["original_target_receipt"]==binding["original_target_receipt"]
    assert pin_identity158(target["original_prefix"])==row["original_complete_prefix"]==binding["original_prefix"]
    assert pin_identity158(target["original_manifest"])==row["original_collector_manifest"]==binding["original_collector_manifest"]
    assert pin_identity158(target["root_only_raw_seal"])==authority["raw_seal"]
    assert target["source_path"]==row["source"] and target["object_path"]==row["object"]
    assert target["imports"]==row["imports"]==binding["imports"]
    assert target["namespace"]==row["namespace"] and target["namespace_declarations"]==row["namespace_declarations"]
    assert target["resource_options"]==row["resource_options"]
    assert target["endpoints"]==row["printed_endpoints"] and len(target["endpoints"])==(3,3,2,3)[slot]
    assert target["printed_endpoint_literals"]==row["printed_endpoint_literals"] and target["axioms"]==row["axioms"]
    contract=target["source_contract"]
    assert contract["module"]==name and pin_identity158(contract["source"])==pin_identity158(row["source_record"])
    for field in ("imports","namespace","namespace_declarations","resource_options"):
        assert contract[field]==row[field]
    assert contract["endpoints"]==row["printed_endpoints"]
    assert receipt["status"]=="passed" and receipt["stage"]=="complete" and receipt["module"]==name
    assert receipt["source_sha256"]==row["source_sha256"] and receipt["object_sha256"]==row["object_sha256"]
    assert receipt["source"].endswith("/payload/"+row["source"]) and receipt["object"].endswith("/payload/"+row["object"])
    assert receipt["endpoints"]==row["printed_endpoints"] and receipt["axioms"]==row["axioms"]
    assert receipt["build_axioms"]==receipt["axioms"]
    assert all(receipt[key] is True for key in ("source_unchanged","object_unchanged",
        "object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    assert receipt["predecessor_objects"]==target["earlier_completed_objects"]
    assert receipt["completed_predecessors"]==list(target["earlier_completed_objects"])
    for key,prefix in (("build","strict-build-"),("replay","official-same-object-replay-"),
                       ("endpoint_audit","audit-imported-endpoints-")):
        assert pin_identity158(target["stage_receipts"][key])==pin_identity158(row["original_stage_receipts"][key])
        assert pin_identity158(target["stage_logs"][key])==pin_identity158(row["original_stage_logs"][key])
        stage=receipt[key]
        assert stage["name"]==prefix+str(target["index"])
        assert stage["log_sha256"]==target["stage_logs"][key]["sha256"]
        assert stage["exit_code"]==0 and stage["status"]=="passed" and stage["wall_timeout"] is False
        assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
        assert stage["address_space_limit_bytes"]==8589934592 and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["cpu_affinity"]==[0] and 0<=stage["seconds"]<=1210
    assert set(row["axioms"])==set(row["printed_endpoints"])
    assert all(set(axioms)<=set(admission["allowed_axioms"]) for axioms in row["axioms"].values())
    assert review["schema"]=="p196.r13.cap-complete-original-metadata-independent-review.v1"
    assert review["status"]=="PASS29908_DATA_PLUS12_SCOPE_ORIGINAL_FOUR_COMPLETE_PAIRS_ROOT_CANONICAL_ADMISSION_SEPARATE"
    assert review["reviewer"]=="/root/cap_analysis"
    assert review["original"]["source_commit"]==authority["source_commit"] and review["original"]["terminal_commit"]==authority["terminal_report"]
    assert review["original"]["run"]==authority["run"] and review["original"]["attempt"]==1
    assert review["original"]["event"]=="push" and review["original"]["overall_conclusion"]=="failure"
    assert review["counts"]==authority["metadata_review_counts"]
    assert review["counts"]["total"]==29920 and review["counts"]["completed_pairs"]==4
    assert review["counts"]["fixed_input_pairs"]==182 and review["counts"]["new_raw_bytes"]==4680290
    assert pin_identity158(review["current_frozen_authorities"]["registry"])==authority["original_input_registry"]
    assert pin_identity158(review["current_frozen_authorities"]["metadata"])==authority["original_input_metadata"]
    assert pin_identity158(review["complete_target_bindings"])==authority["target_bindings_packet"]
    assert pin_identity158(review["root_original_raw_authority"]["complete_seal"])==authority["raw_seal"]
    assert [item["module"] for item in review["targets"]]==authority["modules"]
    completed=review["targets"][slot]
    assert completed["group"]==target["group"] and completed["index"]==target["index"]
    assert completed["endpoints"]==row["printed_endpoints"] and completed["axioms"]==row["axioms"]
    assert pin_identity158(completed["source"])==pin_identity158(target["source"])
    assert pin_identity158(completed["object"])==pin_identity158(target["object"])
    assert review["candidate_findings"]==[] and review["candidate_changes"]==[]
    assert all(value==0 for value in review["operations"].values())
    assert review["canonical_admission_claimed"] is False and review["actual196_resolved"] is False
    assert raw["schema"]=="P196_R13_ROOT_COMPLETE_ONCE_ONLY_RAW_SEAL_V1"
    assert raw["status"]=="COMPLETE_EIGHT_NEW_ORIGINAL_MEMBERS"
    assert raw["source"]==authority["source_commit"] and raw["terminal"]==authority["terminal_report"]
    assert raw["run"]==authority["run"] and raw["attempt"]==1
    assert raw["raw_members"]==len(raw["member_results"])==len(raw_manifest)==8
    assert raw["raw_bytes"]==4680290 and raw["base64_calls"]==raw["zlib_decodes"]==8
    assert raw["prior_accepted_redecodes"]==0 and raw["actual196_resolved"] is False
    assert raw["manifest"]==authority["raw_member_manifest"]
    accepted={}
    for offset,kind in enumerate(("source","object")):
        item=binding["record_bindings"][kind];sealed=raw["member_results"][2*slot+offset];raw_row=raw_manifest[2*slot+offset]
        assert sealed==item["raw_seal_record"] and raw_row==item["raw_manifest_record"]
        assert sealed["index"]==raw_row["index"]==2*slot+offset
        assert sealed["module"]==raw_row["module"]==name and sealed["role"]==raw_row["role"]==kind
        assert raw_row["group"]==target["group"]
        assert item["raw"]==sealed["raw"]==raw_row["raw"]==pin_identity158(target[kind])==pin_identity158(row[kind+"_record"])
        assert item["raw"]["sha256"]==row[kind+"_sha256"] and item["raw"]["bytes"]==row[kind+"_bytes"]
        assert item["original_path"]==raw_row["path"]==target["opaque_records"][kind]["path"]==row["original_encoded_locator"][kind+"_path"]
        assert item["original_record"]==raw_row["original_encoded_record"]==target["opaque_records"][kind]["record"]==row["original_encoded_locator"][kind+"_record"]
        assert item["encoded_data_characters"]==raw_row["encoded_chars"]
        assert item["encoded_string_identity"]==pin_identity158(target["opaque_records"][kind]["data"])
        assert target["opaque_records"][kind]["raw_member_index"]==2*slot+offset
        assert raw_row["prefix"]==binding["original_prefix"] and item["raw_decodes_by_preparer"]==0
        accepted[kind]=item["raw"]
    return accepted

def collect_previous186_members(manifest,registry,get):
    INPUT_PAIRS=186
    INPUT_MEMBERS=372
    TOTAL_RAW_MEMBER_BYTES=147235391
    MAX_DECODED_BYTES=147235391
    baseline=manifest["baseline182"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_review=json.loads(get(manifest["independent_input_union_review"]))
    root_binding=json.loads(get(manifest["current_input_union_root_binding"]))
    assert previous_manifest["schema"]=="p196.actual196-a0-history182.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==182 and previous_manifest["input_members"]==364
    assert previous_manifest["input_raw_bytes"]==142555101
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:482]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:46]
    assert previous_manifest["base136"]==manifest["base136"] and previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:182]
    assert previous_manifest["limits"]["maximum_decoded_bytes"]==142555101
    assert previous_manifest["limits"]["total_exact_fetch_bytes"]==baseline["old_fetch_bytes"]==86647753
    assert baseline["old_raw_bytes"]==142555101
    assert all(baseline[key] is True for key in ("all182_registry_metadata_records_and_order_preserved",
        "all292_project_edges_and_order_preserved","all482_fetch_identities_and_order_preserved",
        "all_forty_six_original_pair_bindings_preserved"))
    assert previous_registry["schema"]=="P196_ACCEPTED_182_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT182_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==182
    assert pin_identity158(registry["base182_registry"])==pin_identity158(metadata["original182_registry"])==baseline["registry"]
    assert pin_identity158(metadata["original182_metadata"])==baseline["module_map"]
    assert pin_identity158(metadata["original182_union_review"])==baseline["complete_independent_union_review"]
    assert registry["pairs"][:182]==previous_registry["pairs"]
    assert registry["all182_original_records_and_order_unchanged"] is True
    assert metadata["all182_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all292_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:182]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:292]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_186_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT186_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert pin_identity158(metadata["registry"])==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":186,"members":372,"raw_member_bytes":147235391,
        "source_bytes":2675951,"object_bytes":144559440,"base_pairs":182,"base_members":364,
        "base_raw_bytes":142555101,"added_pairs":4,"added_members":8,"added_raw_bytes":4680290,
        "accepted_project_edges":302}
    assert union_review["schema"]=="p196.orbit.accepted186.complete-independent-union-review.v1"
    assert union_review["status"]=="COMPLETE_PASS_FIXED186_APPEND_ONLY_UNION_ROOT_FINAL_BINDING_SEPARATE"
    assert union_review["reviewer"]=="/root/orbit_route" and union_review["author"]=="/root/cap_analysis"
    assert union_review["registry"]==pin_identity158(manifest["registry"])
    assert union_review["metadata"]==manifest["module_map"]
    assert union_review["baseline182"]["registry"]==baseline["registry"]
    assert union_review["baseline182"]["metadata"]==baseline["module_map"]
    assert union_review["baseline182"]["complete_independent_review"]==baseline["complete_independent_union_review"]
    assert all(union_review["counts"][key]==value for key,value in metadata["counts"].items())
    assert union_review["counts"]["DATA_checks"]==4302 and union_review["counts"]["total_PASS"]==4310
    assert union_review["candidate_findings"]==union_review["candidate_changes"]==0
    assert all(union_review[key]==0 for key in ("raw_object_reads","raw_decodes","proof_invocations",
        "accepted_rebuilds","new_proof_admissions","inverse_queries"))
    assert union_review["activation"] is False and union_review["actual196_resolved"] is False
    assert root_binding["schema"]=="P196_ROOT_HISTORY14_FIXED186_UNION_BINDING_V1"
    assert root_binding["status"]=="PASS_FIXED186_COMPLETE_INDEPENDENT_UNION_BOUND" and root_binding["reviewer"]=="/root"
    assert root_binding["registry"]==pin_identity158(manifest["registry"]) and root_binding["metadata"]==manifest["module_map"]
    assert root_binding["independent_review"]==manifest["independent_input_union_review"]
    assert root_binding["counts"]==union_review["counts"]
    assert len(root_binding["checks"])==9 and all(item["passed"] is True for item in root_binding["checks"])
    assert root_binding["new_admissions"]==root_binding["raw_decodes"]==root_binding["proof_invocations"]==0
    assert root_binding["activation"] is False and root_binding["actual196_resolved"] is False
    assert manifest["limits"]["maximum_decoded_bytes"]==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==147235391
    capacity=manifest["observed_fixed_membership_capacity_adjustment"]
    assert capacity["before_maximum_decoded_bytes"]==142555101
    assert capacity["after_maximum_decoded_bytes"]==capacity["exact_current_member_sum"]==147235391
    assert capacity["added_original_member_bytes"]==4680290 and capacity["before_original182_unchanged"] is True
    assert capacity["per_fetch_bytes"]==MAX_FETCH_BYTES==2097152
    assert capacity["per_record_bytes"]==MAX_RECORD_BYTES==67108864
    assert capacity["current_union_review"]==manifest["independent_input_union_review"]
    assert capacity["current_Root_binding"]==manifest["current_input_union_root_binding"]
    added=manifest["added_original_pairs"][46:]
    assert len(manifest["added_original_pairs"])==50 and len(added)==4
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]
    assert names==["P196.Actual196AZeroTagTwoEarlierGrowth","P196.Actual196FourteenBackwardSelector",
        "P196.Actual196BSeventeenEleven","P196.Actual196BFourEighteenPredecessors"]
    assert registry["pairs"][182:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[182:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    authority=manifest["history13_original_authority"]
    assert authority["family"]=="history13" and authority["modules"]==names
    assert authority["root_admission"]==pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])
    assert authority["metadata_review"]==metadata["independent_original_review"]
    assert authority["raw_seal"]==metadata["original_raw_authority"]
    assert authority["bounded_transport"]==pin_identity158(metadata["original_encoded_transport"])
    assert root_binding["original_R13_admission"]==authority["root_admission"]
    assert authority["original_input_registry"]==baseline["registry"] and authority["original_input_metadata"]==baseline["module_map"]
    assert authority["original_input_restoration_manifest"]==baseline["manifest"]
    assert authority["original_input_pairs"]==182 and authority["original_input_members"]==364
    assert authority["original_input_raw_bytes"]==142555101
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["creation_time_pending_labels_are_historical"] is True
    for key,field in (("Root_admission","root_admission"),("complete_original_metadata_review","metadata_review"),
                      ("once_only_raw_seal","raw_seal"),("raw_manifest","raw_member_manifest"),
                      ("complete_target_bindings","target_bindings_packet"),("opaque_copy","encoded_copy"),
                      ("bounded_transport","bounded_transport")):
        assert union_review["new_original_authority"][key]==authority[field]
    assert union_review["new_original_authority"]["original_prefixes"]==authority["original_prefixes"]
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    raw_manifest=json.loads(get(authority["raw_member_manifest"]))
    assert authority["target_binding_mode"]=="packet_complete_target_bindings_array"
    document=json.loads(get(authority["target_bindings_packet"]))
    assert len(document["complete_target_bindings"])==4
    targets=[{"document":document,"target":item,"receipt":json.loads(get(item["original_target_receipt"]))}
        for item in document["complete_target_bindings"]]
    assert [pin_identity158(item["original_target_receipt"]) for item in document["complete_target_bindings"]]==authority["target_receipts"]
    copy,transport=read_history13_original_copy(authority,manifest,get)
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous182_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==364 and len(original_verification)==46
    assert sum(map(len,bodies.values()))==142555101
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS==372 and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for position,binding in enumerate(added):
        assert binding["family"]=="history13" and binding["authority_index"]==position
        name=binding["module"];row=metadata["modules"][name];target=targets[position]
        assert binding["accepted_metadata_record"]==row
        accepted=validate_history13_original_authority(binding,row,admission,raw,raw_manifest,review,target,authority)
        assert binding["packet"]==authority["encoded_copy"] and binding["bounded_transport"]==authority["bounded_transport"]
        assert pin_identity158(row["original_encoded_transport"])==authority["bounded_transport"]
        assert binding["preparation_raw_decode"] is False
        assert binding["original_input_scope"]=={"pairs":182,"members":364,"raw_bytes":142555101}
        assert binding["original_whole_run_conclusion"]=="failure"
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel and selected["original_path"]=="gate/payload/"+rel
            assert selected["raw"]==accepted[kind] and selected["raw_decodes_by_preparer"]==0
            encoded=copy["files"][selected["original_path"]]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_data_characters"]
            assert len(encoded["data"])<=manifest["limits"]["history13_maximum_base64_characters"]==807144
            check_pin(encoded["data"].encode("ascii"),selected["encoded_string_identity"])
            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8"),selected["original_record"])
            assert sum(map(len,bodies.values()))+encoded["bytes"]<=MAX_DECODED_BYTES
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        assert row["original_same_run_import_bindings"]==[]
        assert [item["module"] for item in row["original_accepted_import_bindings"]]==imports
        for observed in row["original_accepted_import_bindings"]:
            assert observed["module"] in previous_metadata["modules"]
            prior=previous_metadata["modules"][observed["module"]]
            assert observed["source_sha256"]==prior["source_sha256"] and observed["object_sha256"]==prior["object_sha256"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["original_prefix"],"original_encoded_copy":binding["packet"],
            "original_bounded_transport":binding["bounded_transport"],"original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],"original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],"both_original_raw_identities_verified":True,
            "original_record_values_and_base64_strings_preserved":True,"original_overall_run_conclusion":"failure",
            "original_accepted_input_pairs":182,"new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS==372
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==147235391
    assert len(original_verification)==50
    modules=metadata["modules"];order=manifest["topological_order"];position={name:i for i,name in enumerate(order)}
    assert len(modules)==len(position)==INPUT_PAIRS==186 and set(modules)==set(module_bindings)
    edges=[]
    for name in order:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel]) and row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==302 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2675951
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==144559440
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def read_history14_original_copy(authority,manifest,get):
    assert authority["family"]=="history14"
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport==authority["transport_descriptor"]
    assert transport["schema"]=="P196_R14_ORIGINAL_FOUR_PAIR_ENCODED_TRANSPORT_V1"
    assert transport["status"]=="COMPLETE_OPAQUE_TEXT_COPY_RAW_SEALS_REUSED"
    assert transport["whole"]==authority["encoded_copy"] and transport["fetches"]==[authority["encoded_copy"]]
    assert transport["fetch_count"]==1 and transport["total_fetch_bytes"]==1208657
    assert transport["per_fetch_limit"]==MAX_FETCH_BYTES==2097152 and transport["raw_decodes"]==0
    assert transport["original_admission"]==authority["root_admission"]
    assert transport["original_raw_seal"]==authority["raw_seal"]
    assert len(transport["records"])==8
    assert authority["encoded_copy"]["bytes"]==manifest["limits"]["history14_encoded_copy_bytes"]==1208657
    copy_bytes=get(authority["encoded_copy"])
    copy_text=copy_bytes.decode("ascii")
    copy=json.loads(copy_text)
    assert copy["schema"]==authority["encoded_copy_schema"]=="P196_R14_ORIGINAL_FOUR_PAIR_ENCODED_COPY_V1"
    assert copy["status"]=="OPAQUE_ORIGINAL_ENCODED_RECORDS_ONLY_NO_RAW_DECODE"
    assert copy["original_admission"]==authority["root_admission"] and copy["original_raw_seal"]==authority["raw_seal"]
    assert copy["original_complete_prefixes"]==list(authority["original_prefixes"].values())
    assert copy["record_count"]==8 and copy["raw_bytes"]==2741901
    assert copy["original_whole_run_conclusion"]=="failure" and copy["failed_or_blocked_members_included"] is False
    assert copy["prior_or_new_raw_decodes"]==copy["proof_invocations"]==copy["original_reruns"]==0
    assert copy["actual196_resolved"] is False
    added=manifest["added_original_pairs"][50:]
    assert len(added)==4 and [item["module"] for item in added]==authority["modules"]
    expected_paths=[binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")]
    assert len(set(expected_paths))==8 and set(copy["files"])==set(expected_paths)
    assert list(authority["original_prefixes"])==["a0","b"]
    for group,pin in authority["original_prefixes"].items():
        assert pin["bytes"]<=manifest["limits"]["history14_maximum_original_prefix_bytes"]==1114507
        prefix_text=get(pin).decode("ascii")
        prefix=json.loads(prefix_text)
        assert prefix["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
        assert prefix["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
        assert prefix["group"]==group and prefix["source_commit"]==authority["source_commit"]
        assert prefix["run_id"]==str(authority["run"]) and prefix["run_attempt"]=="1"
        assert prefix["original_master_status"]=="failed" and prefix["original_process_returncode"]==1
        assert prefix["accepted_input_count"]==186 and prefix["accepted_dependency_payloads_embedded"] is False
        assert prefix["acceptance_claimed"] is False and prefix["original_master_was_not_rewritten"] is True
        assert prefix["terminal_or_missing_outcomes_were_not_synthesized"] is True
        assert prefix["unaccepted_object_inventory"]=={}
        selected=[binding for binding in added if binding["original_group"]==group]
        names=[binding["module"] for binding in selected]
        assert len(selected)==({"a0":1,"b":3}[group])
        assert prefix["captured_complete_targets"]==prefix["original_completed_targets"]==names
        assert [item["module"] for item in prefix["captured_complete_pairs"]]==names
        assert len(prefix["original_blocked_targets"])==({"a0":16,"b":32}[group])
        assert prefix["captured_endpoint_count"]==({"a0":3,"b":5}[group])
        for binding,pair in zip(selected,prefix["captured_complete_pairs"]):
            row=binding["accepted_metadata_record"]
            assert binding["original_prefix"]==pin and pair["module"]==binding["module"]
            assert pair["index"]==binding["original_group_index"]
            assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
            assert pair["receipt_sha256"]==binding["original_target_receipt"]["sha256"]
            assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
            assert pair["receipt_path"]=="gate/target-"+str(pair["index"])+".json"
            assert len(pair["stages"])==3
            for stage,key in zip(pair["stages"],("strict-build","official-same-object-replay","audit-imported-endpoints")):
                assert stage["name"]==key+"-"+str(pair["index"]) and stage["exit_code"]==0
                assert stage["receipt_sha256"]==row["original_stage_evidence"][key]["receipt"]["sha256"]
                assert stage["log_sha256"]==row["original_stage_evidence"][key]["log"]["sha256"]
            for kind in ("source","object"):
                item=binding["record_bindings"][kind];path=item["original_path"]
                record=copy["files"][path];loc=item["original_locator"];tr=item["transport_record"]
                assert record==prefix["files"][path] and pair[kind+"_path"]==path
                assert tr==transport["records"][2*binding["authority_index"]+(0 if kind=="source" else 1)]
                assert tr["module"]==binding["module"] and tr["kind"]==kind and tr["path"]==path
                assert tr["original_locator"]==loc and tr["original_raw_seal_member"]==item["raw_seal_record"]
                assert loc["original_prefix"]==pin and loc["record_path"]==path
                assert 0<=loc["record_utf16_start"]<loc["record_utf16_end"]<=len(prefix_text)
                assert 0<=tr["copy_record_utf16_start"]<tr["copy_record_utf16_end"]<=len(copy_text)
                original_text=prefix_text[loc["record_utf16_start"]:loc["record_utf16_end"]]
                copied_text=copy_text[tr["copy_record_utf16_start"]:tr["copy_record_utf16_end"]]
                assert copied_text==original_text and json.loads(original_text)==record
                assert len(original_text)<=manifest["limits"]["history14_maximum_original_record_text_bytes"]==536441
                check_pin(original_text.encode("ascii"),item["original_text_record"])
                assert set(record)=={"bytes","sha256","encoding","data"}
                assert record["encoding"]==item["encoding"]=="zlib+base64"
                assert type(record["bytes"]) is int and 0<=record["bytes"]<=MAX_RECORD_BYTES
                assert record["bytes"]==item["raw"]["bytes"] and record["sha256"]==item["raw"]["sha256"]
                assert type(record["data"]) is str and len(record["data"])==item["encoded_data_characters"]
                assert len(record["data"])<=manifest["limits"]["history14_maximum_base64_characters"]==536276
                check_pin(record["data"].encode("ascii"),item["encoded_string_identity"])
                check_pin(json.dumps(record["data"],ensure_ascii=False,separators=(",",":")).encode("ascii"),item["original_data_json_lexeme"])
                check_pin(json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8"),item["original_record"])
    return copy,transport

def validate_history14_original_authority(binding,row,admission,raw,raw_manifest,review,target_context,authority):
    name=binding["module"];slot=binding["authority_index"]
    document=target_context["document"];target=target_context["target"];receipt=target_context["receipt"]
    assert authority["family"]=="history14" and slot in (0,1,2,3)
    assert authority["modules"]==["P196.Actual196ThreeElevenPredecessor","P196.Actual196BFourEighteenFinite",
        "P196.Actual196BFourEighteenHistory","P196.Actual196BLateTwoPredecessors"]
    assert name==authority["modules"][slot]
    assert authority["source_commit"]=="54aabf129810b10c827144f86a5fcb3f181a1c37"
    assert authority["terminal_report"]=="96b3c3223399cba1ad42d7388db53d8c9271b96d"
    assert authority["run"]==52113772671 and authority["attempt"]==1
    assert authority["event"]=="push" and authority["whole_conclusion"]=="failure"
    assert admission["schema"]=="p196.r14.root-original-four-pair-canonical-admission.v1"
    assert admission["status"]=="ACCEPTED_ORIGINAL_FOUR_PAIRS_NO_REBUILD" and admission["owner"]=="/root"
    assert admission["source_commit"]==authority["source_commit"] and admission["terminal_commit"]==authority["terminal_report"]
    assert admission["original_run"]==authority["run"] and admission["original_attempt"]==1
    assert admission["event"]=="push" and admission["whole_run_conclusion"]=="failure"
    assert admission["counts"]==authority["canonical_admission_counts"]
    assert admission["counts"]=={"pairs":4,"members":8,"raw_bytes":2741901,"source_bytes":47789,
        "object_bytes":2694112,"printed_endpoints":8,"root_binding_checks":1583,"failed_checks":0,
        "prior_owned_distinct":198,"current_owned_distinct":202,"future_fixed190_union":190,
        "failed_targets":2,"blocked_targets":48}
    assert admission["metadata_review"]==binding["original_metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==binding["original_target_binding"]==authority["target_bindings_packet"]
    assert admission["raw_authority"]==binding["original_raw_authority"]==authority["raw_seal"]
    assert pin_identity158(admission["input186_registry"])==authority["original_input_registry"]
    assert pin_identity158(admission["input186_metadata"])==authority["original_input_metadata"]
    assert admission["original_failure_unchanged"] is True
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["original_run_repeated"] is False and admission["actual196_resolved"] is False
    assert len(admission["failed_modules"])==2 and len(admission["blocked_modules"])==48
    assert name not in admission["failed_modules"] and name not in admission["blocked_modules"]
    assert admission["strict_limits"]=={"cpu_seconds":1200,"wall_seconds":1210,
        "address_space_bytes":8589934592,"threads":1,"min_free_output_bytes":67108864}
    assert admission["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
    assert len(admission["checks"])==1583 and all(item["passed"] is True for item in admission["checks"])
    admitted=admission["accepted_pairs"][slot]
    assert [item["module"] for item in admission["accepted_pairs"]]==authority["modules"]
    assert all(row[key]==value for key,value in admitted.items())
    assert set(row)==set(admitted)|set(binding["metadata_added_fields"])
    assert all(row[key]==value for key,value in binding["metadata_added_fields"].items())
    assert pin_identity158(row["original_admission"])==binding["original_admission"]==authority["root_admission"]
    assert row["status"]=="ACCEPTED_ORIGINAL_R14_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["source_or_object_redecodes"]==0 and row["object_standalone_git_publication_claimed"] is False
    assert row["original_target_metadata_field"]=="targets" and row["original_target_metadata_index"]==slot
    assert pin_identity158(row["original_target_metadata_binding"])==authority["target_bindings_packet"]
    assert document["schema"]=="p196.r14.cap-final-admission-ready-original-target-bindings.v1"
    assert document["status"]=="COMPLETE_ORIGINAL_METADATA_AND_ROOT_ONCE_ONLY_RAW_SEAL_JOINED_ROOT_ADMISSION_PENDING"
    assert document["reviewer"]=="/root/cap_analysis" and len(document["targets"])==4
    assert [item["module"] for item in document["targets"]]==authority["modules"]
    assert document["source"]==authority["source_commit"] and document["terminal"]==authority["terminal_report"]
    assert document["run"]==authority["run"] and document["attempt"]==1
    assert document["total_complete_pairs"]==4 and document["total_endpoints"]==8 and document["total_new_raw_bytes"]==2741901
    assert document["original_overall_failure_preserved"] is True and document["failed"]==2 and document["blocked"]==48
    assert document["reviewer_raw_object_reads"]==document["reviewer_raw_member_decodes"]==document["proof_invocations"]==0
    assert document["root_acceptance_claimed"] is False and document["root_original_raw_seal"]==authority["raw_seal"]
    assert target==document["targets"][slot] and target["module"]==name
    assert target["current_admission_readiness"]=="ELIGIBLE_FOR_ROOT_CANONICAL_ADMISSION"
    assert target["root_acceptance_claimed"] is False and target["Root_original_raw_seal"]==authority["raw_seal"]
    assert target["group"]==binding["original_group"]==row["original_group"]==("a0","b","b","b")[slot]
    assert target["index"]==binding["original_group_index"]==row["original_group_index"]==(0,0,1,2)[slot]
    assert target["original"]["source_commit"]==row["original_source_ref"]==authority["source_commit"]
    assert target["original"]["terminal_commit"]==row["original_terminal_report_ref"]==authority["terminal_report"]
    assert target["original"]["run"]==row["original_run"]==authority["run"]
    assert target["original"]["attempt"]==row["original_attempt"]==1 and row["original_whole_run_conclusion"]=="failure"
    assert pin_identity158(target["original_target_receipt"])==row["original_target_receipt"]==binding["original_target_receipt"]
    assert pin_identity158(target["original"]["prefix"])==row["original_complete_prefix"]==binding["original_prefix"]
    assert pin_identity158(target["original"]["manifest"])==row["original_collector_manifest"]==binding["original_collector_manifest"]
    assert target["imports"]==row["imports"]==binding["imports"] and target["resource_options"]==row["resource_options"]
    assert target["endpoints"]==row["printed_endpoints"] and len(target["endpoints"])==(3,1,2,2)[slot]
    assert target["axioms"]==row["axioms"] and target["joined_original_raw_members"]==row["joined_original_raw_members"]
    assert receipt["status"]=="passed" and receipt["stage"]=="complete" and receipt["module"]==name
    assert receipt["source_sha256"]==row["source_sha256"] and receipt["object_sha256"]==row["object_sha256"]
    assert receipt["source"].endswith("/payload/"+row["source"]) and receipt["object"].endswith("/payload/"+row["object"])
    assert receipt["endpoints"]==row["printed_endpoints"] and receipt["axioms"]==row["axioms"]
    assert receipt["build_axioms"]==receipt["axioms"]
    assert all(receipt[key] is True for key in ("source_unchanged","object_unchanged",
        "object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    assert receipt["predecessor_objects"]==target["predecessor_objects"]
    assert receipt["completed_predecessors"]==target["completed_predecessors"]==list(target["predecessor_objects"])
    assert len(target["stages"])==3
    for observed,key,prefix in zip(target["stages"],("build","replay","endpoint_audit"),
            ("strict-build","official-same-object-replay","audit-imported-endpoints")):
        assert observed["stage"]==prefix
        assert pin_identity158(observed["receipt"])==row["original_stage_evidence"][prefix]["receipt"]
        assert pin_identity158(observed["log"])==row["original_stage_evidence"][prefix]["log"]
        stage=receipt[key]
        assert stage["name"]==prefix+"-"+str(target["index"]) and stage["command"]==observed["command"]
        assert stage["log_sha256"]==observed["log"]["sha256"]
        assert stage["exit_code"]==observed["exit_code"]==0 and stage["status"]==observed["status"]=="passed"
        assert stage["wall_timeout"] is False and observed["whole_receipt_in_original_report"] is True
        assert observed["limits"]=={"cpu":1200,"wall":1210,"address_space":8589934592,"threads":"1"}
        assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
        assert stage["address_space_limit_bytes"]==8589934592 and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["cpu_affinity"]==[0] and 0<=stage["seconds"]<=1210
    assert set(row["axioms"])==set(row["printed_endpoints"])
    assert all(set(axioms)<=set(admission["allowed_axioms"]) for axioms in row["axioms"].values())
    assert review["schema"]=="p196.r14.cap-complete-original-metadata-and-raw-join-review.v1"
    assert review["status"]=="PASS_COMPLETE_ORIGINAL_METADATA_AND_ROOT_RAW_SEAL_JOIN_ADMISSION_READY"
    assert review["reviewer"]=="/root/cap_analysis"
    assert review["source_commit"]==authority["source_commit"] and review["terminal_commit"]==authority["terminal_report"]
    assert review["run"]==authority["run"] and review["attempt"]==1
    assert review["original_event"]=="push" and review["original_overall_conclusion"]=="failure"
    assert review["counts"]==authority["metadata_review_counts"] and review["counts"]["total"]==12291 and review["counts"]["FAIL"]==0
    assert review["complete_target_count"]==4 and review["complete_endpoint_count"]==8
    assert review["failed_target_count"]==2 and review["blocked_target_count"]==48
    assert review["new_member_count"]==8 and review["new_raw_bytes"]==2741901
    assert review["full_final_admission_ready_target_bindings"]==authority["target_bindings_packet"]
    assert review["Root_raw_authority"]["seal"]==authority["raw_seal"] and review["Root_raw_authority"]["manifest"]==authority["raw_member_manifest"]
    assert review["candidate_findings"]==[] and review["candidate_changes"]==[]
    assert all(value==0 for value in review["reviewer_operations"].values())
    assert raw["schema"]=="p196.r14.root-original-once-only-raw-seal.v1"
    assert raw["status"]=="PASS_ALL_EIGHT_ORIGINAL_RAW_IDENTITIES_NO_REDECODE_PERMITTED"
    assert raw["source"]==authority["source_commit"] and raw["terminal"]==authority["terminal_report"]
    assert raw["run"]==authority["run"] and raw["attempt"]==1
    assert raw["counts"]=={"pairs":4,"members":8,"raw_bytes":2741901,"base64_calls":8,"zlib_decodes":8,"raw_identity_checks":24,"failures":0}
    assert len(raw["members"])==len(raw_manifest["members"])==8
    assert raw["all_original_encoded_records_unchanged"] is True and raw["manifest"]==authority["raw_member_manifest"]
    assert raw["prior_accepted_redecodes"]==raw["failed_or_blocked_member_decodes"]==raw["proof_invocations"]==raw["original_attempt_reruns"]==0
    assert raw["actual196_resolved"] is False
    assert raw_manifest["schema"]=="p196.r14.root-original-once-only-member-manifest.v1"
    assert raw_manifest["count"]==8 and raw_manifest["expected_raw_bytes"]==2741901 and raw_manifest["raw_decodes"]==0
    accepted={}
    for offset,kind in enumerate(("source","object")):
        item=binding["record_bindings"][kind];sealed=raw["members"][2*slot+offset];raw_row=raw_manifest["members"][2*slot+offset]
        joined=target["joined_original_raw_members"][offset];loc=target["opaque_members"][kind]
        assert sealed==item["raw_seal_record"] and raw_row==item["raw_manifest_record"]
        assert sealed["index"]==joined["global_index"]==2*slot+offset
        assert sealed["module"]==raw_row["module"]==joined["module"]==name
        assert sealed["kind"]==raw_row["kind"]==joined["kind"]==kind
        assert sealed["group"]==raw_row["group"]==joined["group"]==target["group"]
        assert raw_row["index"]==joined["target_index"]==target["index"]
        assert item["raw"]==sealed["raw"]==raw_row["expected_raw"]==joined["raw_identity"]==pin_identity158(target[kind])==pin_identity158(row[kind+"_record"])
        assert item["raw"]["sha256"]==row[kind+"_sha256"] and item["raw"]["bytes"]==row[kind+"_bytes"]
        assert item["original_path"]==sealed["original_path"]==raw_row["record_path"]==loc["record_path"]==joined["original_record_path"]
        assert item["original_record"]==sealed["original_encoded_record"]==raw_row["original_compact_record_pin"]==joined["original_compact_record"]
        assert item["original_text_record"]==loc["exact_original_record_text_pin"]==raw_row["exact_original_record_text_pin"]==joined["original_record_text"]
        assert item["original_data_json_lexeme"]==loc["exact_original_data_json_lexeme_pin"]==joined["original_data_json_lexeme"]
        assert item["encoded_string_identity"]==loc["base64_ascii_pin"]==raw_row["base64_ascii_pin"]==joined["original_base64_ASCII"]
        assert item["encoded_data_characters"]==raw_row["encoded_character_count"]==item["encoded_string_identity"]["bytes"]
        assert sealed["original_prefix"]==raw_row["original_prefix"]==joined["original_prefix"]==binding["original_prefix"]
        assert joined["Root_raw_seal"]==authority["raw_seal"] and joined["Root_start"]==sealed["start"] and joined["Root_result"]==sealed["result"]
        assert sealed["base64_calls"]==sealed["zlib_decodes"]==1 and item["raw_decodes_by_preparer"]==0
        assert joined["reviewer_raw_member_decodes"]==joined["reviewer_raw_object_reads"]==0
        assert loc==item["original_locator"]==row["original_encoded_locators"][kind]
        accepted[kind]=item["raw"]
    return accepted

def collect_previous190_members(manifest,registry,get):
    INPUT_PAIRS=190
    INPUT_MEMBERS=380
    TOTAL_RAW_MEMBER_BYTES=149977292
    MAX_DECODED_BYTES=149977292
    baseline=manifest["baseline186"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_review=json.loads(get(manifest["independent_input_union_review"]))
    assert previous_manifest["schema"]=="p196.actual196-a0-history186.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==186 and previous_manifest["input_members"]==372
    assert previous_manifest["input_raw_bytes"]==147235391
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:500]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:50]
    assert previous_manifest["base136"]==manifest["base136"] and previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:186]
    assert previous_manifest["limits"]["maximum_decoded_bytes"]==147235391
    assert previous_manifest["limits"]["total_exact_fetch_bytes"]==baseline["old_fetch_bytes"]==93649007
    assert baseline["old_raw_bytes"]==147235391
    assert all(baseline[key] is True for key in ("all186_registry_metadata_records_and_order_preserved",
        "all302_project_edges_and_order_preserved","all500_fetch_identities_and_order_preserved",
        "all_fifty_original_pair_bindings_preserved"))
    assert previous_registry["schema"]=="P196_ACCEPTED_186_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT186_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==186
    assert pin_identity158(registry["base186_registry"])==pin_identity158(metadata["original186_registry"])==baseline["registry"]
    assert pin_identity158(metadata["original186_metadata"])==baseline["module_map"]
    assert pin_identity158(metadata["original186_union_review"])==baseline["complete_independent_union_review"]
    assert pin_identity158(metadata["original186_final_binding"])==baseline["final_union_binding"]
    assert registry["pairs"][:186]==previous_registry["pairs"]
    assert registry["all186_original_records_and_order_unchanged"] is True
    assert metadata["all186_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all302_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:186]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:302]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_190_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT190_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert pin_identity158(metadata["registry"])==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":190,"members":380,"raw_member_bytes":149977292,
        "source_bytes":2723740,"object_bytes":147253552,"base_pairs":186,"base_members":372,
        "base_raw_bytes":147235391,"added_pairs":4,"added_members":8,"added_raw_bytes":2741901,
        "accepted_project_edges":308}
    assert union_review["schema"]=="p196.r15.root-fixed190-complete-independent-review.v1"
    assert union_review["status"]=="PASS_COMPLETE_FIXED190_UNION_REVIEW"
    assert union_review["reviewer"]=="/root" and union_review["author"]=="/root/orbit_route"
    assert union_review["registry"]==pin_identity158(manifest["registry"]) and union_review["metadata"]==manifest["module_map"]
    assert manifest["current_input_union_root_binding"]==manifest["independent_input_union_review"]
    assert union_review["counts"]=={"independent_DATA":1241,"failed":0,"author_whole_output_reproductions":7,
        "old_pairs":186,"added_previously_admitted_pairs":4,"total_pairs":190,"total_members":380,
        "source_bytes":2723740,"object_bytes":147253552,"raw_member_bytes":149977292,
        "project_edges":308,"retained_old_edges":302,"new_edges":6,"opaque_original_members":8}
    assert union_review["candidate_findings"]==[] and union_review["candidate_changes"]==0
    assert union_review["original_audits_repeated"] is False
    assert union_review["raw_decodes"]==union_review["proof_invocations"]==union_review["new_mathematical_admissions"]==0
    assert union_review["activation"] is False and union_review["actual196_resolved"] is False
    assert manifest["limits"]["maximum_decoded_bytes"]==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==149977292
    capacity=manifest["observed_fixed_membership_capacity_adjustment"]
    assert capacity["before_maximum_decoded_bytes"]==147235391
    assert capacity["after_maximum_decoded_bytes"]==capacity["exact_current_member_sum"]==149977292
    assert capacity["added_original_member_bytes"]==2741901 and capacity["before_original186_unchanged"] is True
    assert capacity["per_fetch_bytes"]==MAX_FETCH_BYTES==2097152 and capacity["per_record_bytes"]==MAX_RECORD_BYTES==67108864
    assert capacity["current_union_review"]==manifest["independent_input_union_review"]
    added=manifest["added_original_pairs"][50:]
    assert len(manifest["added_original_pairs"])==54 and len(added)==4
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]
    assert names==["P196.Actual196ThreeElevenPredecessor","P196.Actual196BFourEighteenFinite",
        "P196.Actual196BFourEighteenHistory","P196.Actual196BLateTwoPredecessors"]
    assert registry["pairs"][186:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[186:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    authority=manifest["history14_original_authority"]
    assert authority["family"]=="history14" and authority["modules"]==names
    assert authority["root_admission"]==pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])
    assert authority["metadata_review"]==metadata["independent_original_review"]
    assert authority["raw_seal"]==metadata["original_raw_authority"]
    assert authority["bounded_transport"]==pin_identity158(metadata["original_encoded_transport"])
    assert authority["encoded_copy"]==pin_identity158(metadata["original_encoded_copy"])
    assert authority["original_input_registry"]==baseline["registry"] and authority["original_input_metadata"]==baseline["module_map"]
    assert authority["original_input_restoration_manifest"]==baseline["manifest"]
    assert authority["original_input_pairs"]==186 and authority["original_input_members"]==372 and authority["original_input_raw_bytes"]==147235391
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["creation_time_pending_labels_are_historical"] is True
    assert authority["original_target_publication_flags_preserved"] is True and authority["canonical_object_publication_flag"] is False
    for key,field in (("canonical_original_admission","root_admission"),("closed_once_only_raw_seal","raw_seal"),
                      ("opaque_copy","encoded_copy"),("opaque_transport","bounded_transport")):
        assert union_review[key]==authority[field]
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    raw_manifest=json.loads(get(authority["raw_member_manifest"]))
    assert authority["target_binding_mode"]=="packet_targets_array"
    document=json.loads(get(authority["target_bindings_packet"]))
    assert len(document["targets"])==4
    targets=[{"document":document,"target":item,"receipt":json.loads(get(item["original_target_receipt"]))}
        for item in document["targets"]]
    assert [pin_identity158(item["original_target_receipt"]) for item in document["targets"]]==authority["target_receipts"]
    copy,transport=read_history14_original_copy(authority,manifest,get)
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous186_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==372 and len(original_verification)==50
    assert sum(map(len,bodies.values()))==147235391
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS==380 and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for position,binding in enumerate(added):
        assert binding["family"]=="history14" and binding["authority_index"]==position
        name=binding["module"];row=metadata["modules"][name];target=targets[position]
        assert binding["accepted_metadata_record"]==row
        accepted=validate_history14_original_authority(binding,row,admission,raw,raw_manifest,review,target,authority)
        assert binding["packet"]==authority["encoded_copy"] and binding["bounded_transport"]==authority["bounded_transport"]
        assert pin_identity158(row["original_encoded_transport"])==authority["bounded_transport"]
        assert pin_identity158(row["original_encoded_copy"])==authority["encoded_copy"]
        assert binding["preparation_raw_decode"] is False
        assert binding["original_input_scope"]=={"pairs":186,"members":372,"raw_bytes":147235391}
        assert binding["original_whole_run_conclusion"]=="failure"
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel and selected["original_path"]=="gate/payload/"+rel
            assert selected["raw"]==accepted[kind] and selected["raw_decodes_by_preparer"]==0
            encoded=copy["files"][selected["original_path"]]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_data_characters"]
            assert len(encoded["data"])<=manifest["limits"]["history14_maximum_base64_characters"]==536276
            check_pin(encoded["data"].encode("ascii"),selected["encoded_string_identity"])
            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8"),selected["original_record"])
            assert sum(map(len,bodies.values()))+encoded["bytes"]<=MAX_DECODED_BYTES
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        accepted_imports=row["original_accepted_import_bindings"];same_run_imports=row["original_same_run_import_bindings"]
        assert [item["module"] for item in accepted_imports]==[dependency for dependency in imports if dependency in previous_metadata["modules"]]
        assert [item["module"] for item in same_run_imports]==[dependency for dependency in imports if dependency not in previous_metadata["modules"]]
        for observed in accepted_imports:
            prior=previous_metadata["modules"][observed["module"]]
            assert observed["source_sha256"]==prior["source_sha256"] and observed["object_sha256"]==prior["object_sha256"]
        for observed in same_run_imports:
            dependency=observed["module"]
            assert dependency in names[:position]
            prior=metadata["modules"][dependency]
            assert observed["source_sha256"]==prior["source_sha256"] and observed["object_sha256"]==prior["object_sha256"]
            assert observed["original_run"]==prior["original_run"]==authority["run"] and observed["original_attempt"]==prior["original_attempt"]==1
            assert observed["original_group"]==prior["original_group"]==row["original_group"]=="b"
            assert observed["original_group_index"]==prior["original_group_index"]<row["original_group_index"]
            assert observed["original_target_receipt"]==prior["original_target_receipt"]
            assert pin_identity158(observed["original_admission"])==authority["root_admission"]
        assert len(same_run_imports)==(1 if position==2 else 0)
        if position==2:
            assert same_run_imports[0]["module"]=="P196.Actual196BFourEighteenFinite"
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["original_prefix"],"original_encoded_copy":binding["packet"],
            "original_bounded_transport":binding["bounded_transport"],"original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],"original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],"both_original_raw_identities_verified":True,
            "original_record_values_and_base64_strings_preserved":True,"original_overall_run_conclusion":"failure",
            "original_accepted_input_pairs":186,"same_run_imports":same_run_imports,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS==380
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==149977292
    assert len(original_verification)==54
    modules=metadata["modules"];order=manifest["topological_order"];position={name:i for i,name in enumerate(order)}
    assert len(modules)==len(position)==INPUT_PAIRS==190 and set(modules)==set(module_bindings)
    edges=[]
    for name in order:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel]) and row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==308 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2723740
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==147253552
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def read_history15_original_copy(authority,manifest,get):
    assert authority["family"]=="history15"
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport==authority["transport_descriptor"]
    assert transport["schema"]=="P196_R15_ORIGINAL_TWO_PAIR_ENCODED_TRANSPORT_V1"
    assert transport["status"]=="COMPLETE_OPAQUE_TEXT_COPY_ROOT_RAW_SEALS_REUSED"
    assert transport["whole"]==authority["encoded_copy"] and transport["fetches"]==[authority["encoded_copy"]]
    assert transport["fetch_count"]==1 and transport["total_fetch_bytes"]==1265401
    assert transport["per_fetch_limit"]==MAX_FETCH_BYTES==2097152
    assert transport["raw_decodes"]==transport["proof_invocations"]==0
    assert transport["original_admission"]==authority["root_admission"]
    assert transport["original_raw_seal"]==authority["raw_seal"]
    assert len(transport["records"])==4
    assert authority["encoded_copy"]["bytes"]==manifest["limits"]["history15_encoded_copy_bytes"]==1265401
    copy_text=get(authority["encoded_copy"]).decode("ascii")
    copy=json.loads(copy_text)
    assert copy["schema"]==authority["encoded_copy_schema"]=="P196_R15_ORIGINAL_TWO_PAIR_ENCODED_COPY_V1"
    assert copy["status"]=="OPAQUE_ORIGINAL_RECORDS_ONLY_NO_RAW_DECODE"
    assert copy["author"]=="/root/orbit_route"
    assert copy["original_admission"]==authority["root_admission"] and copy["original_raw_seal"]==authority["raw_seal"]
    assert copy["original_run"]==authority["original_run"]
    assert copy["original_complete_prefixes"]==list(authority["original_prefixes"].values())
    assert copy["record_count"]==4 and copy["raw_bytes"]==2935647
    assert copy["failed_or_blocked_members_included"] is False
    assert copy["prior_or_new_raw_decodes"]==copy["proof_invocations"]==copy["original_reruns"]==0
    assert copy["actual196_resolved"] is False
    added=manifest["added_original_pairs"][54:]
    assert len(added)==2 and [item["module"] for item in added]==authority["modules"]
    expected_paths=[binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")]
    assert len(set(expected_paths))==4 and set(copy["files"])==set(expected_paths)
    assert list(authority["original_prefixes"])==["a0","b"]
    for group,pin in authority["original_prefixes"].items():
        assert pin["bytes"]<=manifest["limits"]["history15_maximum_original_prefix_bytes"]==1460746
        prefix_text=get(pin).decode("ascii")
        prefix=json.loads(prefix_text)
        assert prefix["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
        assert prefix["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
        assert prefix["group"]==group and prefix["source_commit"]==authority["source_commit"]
        assert prefix["run_id"]==str(authority["run"]) and prefix["run_attempt"]=="1"
        assert prefix["original_master_status"]=="failed" and prefix["original_process_returncode"]==1
        assert prefix["accepted_input_count"]==190 and prefix["accepted_dependency_payloads_embedded"] is False
        assert prefix["acceptance_claimed"] is False and prefix["original_master_was_not_rewritten"] is True
        assert prefix["terminal_or_missing_outcomes_were_not_synthesized"] is True
        assert prefix["unaccepted_object_inventory"]=={}
        selected=[binding for binding in added if binding["original_group"]==group]
        names=[binding["module"] for binding in selected]
        assert len(selected)==1
        assert prefix["captured_complete_targets"]==prefix["original_completed_targets"]==names
        assert [item["module"] for item in prefix["captured_complete_pairs"]]==names
        assert len(prefix["original_blocked_targets"])==({"a0":15,"b":31}[group])
        assert prefix["captured_endpoint_count"]==2
        for binding,pair in zip(selected,prefix["captured_complete_pairs"]):
            row=binding["accepted_metadata_record"]
            assert binding["original_prefix"]==pin and pair["module"]==binding["module"]
            assert pair["index"]==binding["original_group_index"]==0
            assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
            assert pair["receipt_sha256"]==binding["original_target_receipt"]["sha256"]
            assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
            assert pair["receipt_path"]=="gate/target-0.json"
            assert len(pair["stages"])==3
            for stage,key,role in zip(pair["stages"],
                    ("strict-build","official-same-object-replay","audit-imported-endpoints"),
                    ("strict_compile","official_same_object_kernel_replay","imported_endpoint_axiom_audit")):
                assert stage["name"]==key+"-0" and stage["exit_code"]==0
                assert stage["receipt_sha256"]==row["original_stage_evidence"][role]["receipt"]["sha256"]
                assert stage["log_sha256"]==row["original_stage_evidence"][role]["log"]["sha256"]
            for kind in ("source","object"):
                item=binding["record_bindings"][kind];path=item["original_path"]
                record=copy["files"][path];loc=item["original_locator"];tr=item["transport_record"]
                assert record==prefix["files"][path] and pair[kind+"_path"]==path
                assert tr==transport["records"][2*binding["authority_index"]+(0 if kind=="source" else 1)]
                assert tr["module"]==binding["module"] and tr["kind"]==kind and tr["path"]==path
                assert tr["original_locator"]==loc and tr["original_raw_seal_member"]==item["raw_seal_record"]
                assert loc["original_prefix"]==pin and loc["record_path"]==path
                assert 0<=loc["original_record_lexeme_start_utf16"]<loc["original_record_lexeme_end_utf16_exclusive"]<=len(prefix_text)
                assert 0<=tr["copy_record_utf16_start"]<tr["copy_record_utf16_end"]<=len(copy_text)
                original_text=prefix_text[loc["original_record_lexeme_start_utf16"]:loc["original_record_lexeme_end_utf16_exclusive"]]
                copied_text=copy_text[tr["copy_record_utf16_start"]:tr["copy_record_utf16_end"]]
                assert copied_text==original_text and json.loads(original_text)==record
                assert len(original_text)<=manifest["limits"]["history15_maximum_original_record_text_bytes"]==1128309
                check_pin(original_text.encode("ascii"),item["original_text_record"])
                assert loc["original_encoded_value_unchanged"] is True and loc["raw_decoded_by_reviewer"] is False
                assert set(record)=={"bytes","sha256","encoding","data"} and loc["record_schema"]==["bytes","sha256","encoding","data"]
                assert record["encoding"]==item["encoding"]==loc["encoding"]=="zlib+base64"
                assert type(record["bytes"]) is int and 0<=record["bytes"]<=MAX_RECORD_BYTES
                assert record["bytes"]==item["raw"]["bytes"]==loc["raw_bytes"]
                assert record["sha256"]==item["raw"]["sha256"]==loc["raw_sha256"]
                assert type(record["data"]) is str and len(record["data"])==item["encoded_data_characters"]==loc["encoded_ascii_bytes"]
                assert len(record["data"])<=manifest["limits"]["history15_maximum_base64_characters"]==1128144
                check_pin(record["data"].encode("ascii"),item["encoded_string_identity"])
                assert item["encoded_string_identity"]["sha256"]==loc["encoded_ascii_sha256"]
                check_pin(json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8"),item["original_record"])
                assert item["original_record"]==loc["record_JSON_stringify_identity"]
    return copy,transport


def validate_history15_original_authority(binding,row,admission,raw,raw_manifest,review,target_context,authority):
    name=binding["module"];slot=binding["authority_index"]
    document=target_context["document"];target=target_context["target"];receipt=target_context["receipt"]
    assert authority["family"]=="history15" and slot in (0,1)
    assert authority["modules"]==["P196.Actual196AZeroTagTwoFourteenActual","P196.Actual196BLateTwoFinite"]
    assert name==authority["modules"][slot]
    assert authority["source_commit"]=="8bdd7b629c2adbed41ea312d250f2416fc12ad0e"
    assert authority["terminal_report"]=="a9a218fd0a8201b1db36606a21058a0ce9658965"
    assert authority["run"]==52149287237 and authority["attempt"]==1
    assert authority["event"]=="push" and authority["whole_conclusion"]=="failure"
    assert admission["schema"]=="p196.r15.root-original-two-pair-canonical-admission.v1"
    assert admission["status"]=="ACCEPTED_ORIGINAL_TWO_PAIRS_NO_REBUILD" and admission["owner"]=="/root"
    assert admission["original_run"]==authority["original_run"]
    assert admission["original_run"]["source"]==authority["source_commit"]
    assert admission["original_run"]["terminal"]==authority["terminal_report"]
    assert admission["original_run"]["run_id"]==authority["run"] and admission["original_run"]["attempt"]==1
    assert admission["original_run"]["event"]=="push" and admission["original_run"]["whole_status"]=="failure"
    assert admission["counts"]==authority["canonical_admission_counts"]
    assert admission["counts"]=={"pairs":2,"members":4,"raw_bytes":2935647,"source_bytes":65271,
        "object_bytes":2870376,"printed_endpoints":4,"root_binding_checks":168,"failed_checks":0,
        "prior_owned_distinct":205,"current_owned_distinct":207,"future_fixed192_union":192,
        "failed_targets":2,"blocked_targets":46}
    assert admission["metadata_review"]==binding["original_metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==binding["original_target_binding"]==authority["target_bindings_packet"]
    assert admission["raw_authority"]==binding["original_raw_authority"]==authority["raw_seal"]
    assert admission["input190_registry"]==authority["original_input_registry"]
    assert admission["input190_metadata"]==authority["original_input_metadata"]
    assert admission["original_failure_unchanged"] is True and admission["source_review_scope_preserved"] is True
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["original_run_repeated"] is False and admission["actual196_resolved"] is False
    assert len(admission["failed_modules"])==2 and len(admission["blocked_modules"])==46
    assert name not in admission["failed_modules"] and name not in admission["blocked_modules"]
    assert len(admission["checks"])==168 and all(item["passed"] is True for item in admission["checks"])
    admitted=admission["accepted_pairs"][slot]
    assert [item["module"] for item in admission["accepted_pairs"]]==authority["modules"]
    assert all(row[key]==value for key,value in admitted.items())
    assert set(row)==set(admitted)|set(binding["metadata_added_fields"])
    assert all(row[key]==value for key,value in binding["metadata_added_fields"].items())
    assert row["original_admission"]==binding["original_admission"]==authority["root_admission"]
    assert row["status"]=="ACCEPTED_ORIGINAL_R15_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["source_or_object_redecodes"]==0 and row["object_standalone_git_publication_claimed"] is False
    assert row["original_target_metadata_field"]=="targets" and row["original_target_metadata_key"]==name
    assert row["original_target_metadata_binding"]==authority["target_bindings_packet"]
    assert document["schema"]=="p196.actual196.history15.original-two-pair-independent-bindings.v1"
    assert document["reviewer"]=="/root/orbit_route" and len(document["targets"])==2
    assert list(document["targets"])==authority["modules"]
    assert document["original_source"]==authority["source_commit"] and document["original_terminal"]==authority["terminal_report"]
    assert document["original_run_id"]==authority["run"] and document["original_attempt"]==1
    assert document["original_event"]=="push" and document["original_whole_run_status"]=="failure"
    assert document["counts"]=={"completed_pairs":2,"new_source_object_members":4,
        "successful_endpoint_prints":4,"new_raw_bytes":2935647,"failed_targets":2,"blocked_targets":46}
    assert document["raw_decodes"]==document["proof_invocations"]==document["original_reruns"]==document["branch_or_ref_mutations"]==0
    assert document["actual196_resolved"] is False
    assert target==document["targets"][name] and target["module"]==name
    assert target["status"]=="ORIGINAL_COMPLETE_TRIPLE_METADATA_VERIFIED_ROOT_RAW_SEAL_AND_CANONICAL_ADMISSION_PENDING"
    assert target["accepted"] is False and target["canonical_admission"]=="ROOT_RESERVED"
    assert target["raw_seal"]=="ROOT_ONCE_ONLY_VERIFICATION_NOT_PERFORMED_BY_REVIEWER"
    assert target["raw_decodes"]==target["proof_invocations"]==0
    assert target["object_standalone_git_publication_claimed"] is True
    assert target["group"]==binding["original_group"]==row["original_group"]==("a0","b")[slot]
    assert target["index"]==binding["original_group_index"]==row["original_group_index"]==0
    assert target["original_source_commit"]==row["original_source_ref"]==authority["source_commit"]
    assert target["original_terminal_commit"]==row["original_terminal_report_ref"]==authority["terminal_report"]
    assert target["original_run_id"]==row["original_run"]==authority["run"]
    assert target["original_run_attempt"]==row["original_attempt"]==1 and row["original_whole_run_conclusion"]=="failure"
    assert target["original_job_id"]==row["original_job_id"]==authority["original_run"]["jobs"][target["group"]]
    assert target["original_report_commit"]==row["original_report_commit"]
    assert target["original_target_receipt"]==row["original_target_receipt"]==binding["original_target_receipt"]
    assert target["original_complete_prefix"]==row["original_complete_prefix"]==binding["original_prefix"]
    assert target["original_receipt_manifest"]==row["original_collector_manifest"]==binding["original_collector_manifest"]
    assert target["source"]==row["source"] and target["object"]==row["object"]
    for key in ("source_blob","source_sha256","source_bytes","object_sha256","object_bytes","object_git_blob_sha1_computed",
                "imports","namespace","namespace_declarations","resource_options","printed_endpoint_literals"):
        assert target[key]==row[key]
    assert target["imports"]==binding["imports"]
    assert target["endpoints"]==row["printed_endpoints"] and len(target["endpoints"])==2
    assert target["axioms"]==row["axioms"]
    assert target["original_target_unchanged"] is True and target["source_object_identity_unchanged_through_all_three_original_stages"] is True
    assert target["exact_current190_registry"]==authority["original_input_registry"]
    assert target["exact_current190_metadata"]==authority["original_input_metadata"]
    assert target["exact_source_review_chain"]==row["source_reviews"]
    assert target["exact_source_provenances"]==row["source_provenances"]
    assert target["complete_executed_source_contract"]==row["full_executed_source_contract"]
    assert receipt["status"]=="passed" and receipt["stage"]=="complete" and receipt["module"]==name
    assert receipt["source_sha256"]==row["source_sha256"] and receipt["object_sha256"]==row["object_sha256"]
    assert receipt["source"].endswith("/payload/"+row["source"]) and receipt["object"].endswith("/payload/"+row["object"])
    assert receipt["endpoints"]==row["printed_endpoints"] and receipt["axioms"]==row["axioms"]==receipt["build_axioms"]
    assert all(receipt[key] is True for key in ("source_unchanged","object_unchanged",
        "object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    assert receipt["predecessor_objects"]=={} and receipt["completed_predecessors"]==[]
    dependency=target["completed_dependency_scope"]
    assert dependency["accepted_input_count"]==190 and dependency["accepted_input_member_count"]==380
    assert dependency["accepted_input_raw_bytes"]==149977292 and dependency["no_pending_predecessor_required"] is True
    assert dependency["direct_imports"]==row["imports"]
    assert dependency["predecessor_objects"]=={} and dependency["completed_predecessors"]==[]
    assert len(target["original_stages"])==3
    for observed,key,prefix,role in zip(target["original_stages"],("build","replay","endpoint_audit"),
            ("strict-build","official-same-object-replay","audit-imported-endpoints"),
            ("strict_compile","official_same_object_kernel_replay","imported_endpoint_axiom_audit")):
        assert observed["role"]==role
        assert observed["receipt"]==row["original_stage_evidence"][role]["receipt"]
        assert pin_identity158(observed["log"])==row["original_stage_evidence"][role]["log"]
        stage=receipt[key]
        assert stage==observed["complete_original_receipt"]
        assert stage["name"]==prefix+"-0" and stage["log_sha256"]==observed["log"]["sha256"]
        assert stage["exit_code"]==0 and stage["status"]=="passed" and stage["wall_timeout"] is False
        assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
        assert stage["address_space_limit_bytes"]==8589934592 and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["cpu_affinity"]==[0] and 0<=stage["seconds"]<=1210
        if role!="official_same_object_kernel_replay":
            assert "-j1" in stage["command"] and "-DwarningAsError=true" in stage["command"]
        else:
            assert stage["command"][1:]==[name]
    assert target["runtime_environment"]["strict_limits"]=={"cpu_seconds":1200,"wall_seconds":1210,
        "address_space_bytes":8589934592,"threads":1,"min_free_output_bytes":67108864}
    assert set(row["axioms"])==set(row["printed_endpoints"])
    assert all(set(axioms)<={"propext","Classical.choice","Quot.sound"} for axioms in row["axioms"].values())
    assert review["schema"]=="p196.actual196.history15.complete-independent-original-metadata-review.v1"
    assert review["status"]=="COMPLETE_PASS17694_DATA_PLUS12_SCOPE_ROOT_RAW_VERIFICATION_AND_CANONICAL_ADMISSION_PENDING"
    assert review["reviewer"]=="/root/orbit_route" and review["original_run"]==authority["original_run"]
    assert review["counts"]==authority["metadata_review_counts"]
    assert review["counts"]["total"]==17706 and review["counts"]["failed_checks"]==0
    assert review["counts"]["completed_pairs"]==2 and review["counts"]["completed_endpoint_prints"]==4
    assert review["counts"]["new_raw_members"]==4 and review["counts"]["new_raw_bytes"]==2935647
    assert review["counts"]["failed_targets"]==2 and review["counts"]["blocked_targets"]==46
    assert review["complete_target_bindings"]==authority["target_bindings_packet"]
    assert review["candidate_findings"]==[] and review["candidate_changes"]==[]
    assert all(value==0 for value in review["operations"].values())
    assert review["actual196_resolved"] is False
    assert raw["schema"]=="p196.r15.root-complete-original-raw-seal.v1"
    assert raw["status"]=="PASS_ALL_FOUR_ORIGINAL_RAW_IDENTITIES_NO_REDECODE_PERMITTED"
    assert raw["owner"]=="/root"
    assert raw["source"]==authority["source_commit"] and raw["terminal"]==authority["terminal_report"]
    assert raw["run"]==authority["run"] and raw["attempt"]==1
    assert raw["complete_metadata_review"]==authority["metadata_review"] and raw["complete_original_target_bindings"]==authority["target_bindings_packet"]
    assert raw["counts"]=={"pairs":2,"members":4,"raw_bytes":2935647,"source_bytes":65271,
        "object_bytes":2870376,"base64_decodes":4,"zlib_decodes":4,"raw_hash_length_checks":12,"failures":0}
    assert len(raw["members"])==len(raw_manifest)==4
    assert raw["all_original_encoded_records_unchanged"] is True and raw["manifest"]==authority["raw_member_manifest"]
    assert raw["prior_accepted_redecodes"]==raw["failed_or_blocked_member_decodes"]==raw["proof_invocations"]==raw["original_attempt_reruns"]==0
    assert raw["actual196_resolved"] is False
    accepted={}
    for offset,kind in enumerate(("source","object")):
        item=binding["record_bindings"][kind];sealed=raw["members"][2*slot+offset];raw_row=raw_manifest[2*slot+offset]
        joined=row["joined_original_raw_members"][kind];loc=target["original_encoded_records"][kind]
        assert sealed==item["raw_seal_record"] and raw_row==item["raw_manifest_record"]
        assert sealed["index"]==raw_row["index"]==2*slot+offset
        assert sealed["module"]==raw_row["module"]==name and sealed["kind"]==raw_row["kind"]==kind
        assert raw_row["group"]==target["group"]
        assert item["raw"]==sealed["raw"]==raw_row["expected_raw"]==joined["expected_raw"]==pin_identity158(row[kind+"_record"])
        assert item["raw"]["sha256"]==row[kind+"_sha256"] and item["raw"]["bytes"]==row[kind+"_bytes"]
        assert item["original_path"]==sealed["original_path"]==raw_row["record_path"]==loc["record_path"]==joined["original_path"]
        assert item["original_record"]==sealed["original_compact_record_pin"]==raw_row["original_compact_record_pin"]==loc["record_JSON_stringify_identity"]
        assert item["original_text_record"]==loc["original_record_lexeme_identity"]==raw_row["original_exact_record_pin"]
        assert item["encoded_string_identity"]==sealed["base64_ascii_pin"]==raw_row["base64_ascii_pin"]
        assert item["encoded_string_identity"]["bytes"]==loc["encoded_ascii_bytes"]==item["encoded_data_characters"]
        assert item["encoded_string_identity"]["sha256"]==loc["encoded_ascii_sha256"]
        assert sealed["original_prefix"]==raw_row["prefix"]==joined["original_prefix"]==binding["original_prefix"]
        assert joined["root_start"]==sealed["start"] and joined["root_result"]==sealed["result"]
        assert joined["raw_state"]=="ROOT_ONCE_ONLY_SEALED_NEVER_DECODE_AGAIN"
        assert raw_row["codec"]=="zlib+base64" and raw_row["prior_raw_decodes"]==item["raw_decodes_by_preparer"]==0
        assert raw_row["record_utf16_start"]==loc["original_record_lexeme_start_utf16"]
        assert raw_row["record_utf16_end"]==loc["original_record_lexeme_end_utf16_exclusive"]
        assert loc==item["original_locator"]==row["original_encoded_locators"][kind]
        accepted[kind]=item["raw"]
    return accepted


def collect_previous192_members(manifest,registry,get):
    INPUT_PAIRS=192
    INPUT_MEMBERS=384
    TOTAL_RAW_MEMBER_BYTES=152912939
    MAX_DECODED_BYTES=152912939
    baseline=manifest["baseline190"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_review=json.loads(get(manifest["independent_input_union_review"]))
    assert previous_manifest["schema"]=="p196.actual196-a0-history190.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==190 and previous_manifest["input_members"]==380
    assert previous_manifest["input_raw_bytes"]==149977292
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:517]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:54]
    assert previous_manifest["base136"]==manifest["base136"] and previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:190]
    assert previous_manifest["limits"]["maximum_decoded_bytes"]==149977292
    assert previous_manifest["limits"]["total_exact_fetch_bytes"]==baseline["old_fetch_bytes"]==99537993
    assert baseline["old_raw_bytes"]==149977292
    assert all(baseline[key] is True for key in ("all190_registry_metadata_records_and_order_preserved",
        "all308_project_edges_and_order_preserved","all517_fetch_identities_and_order_preserved",
        "all54_original_pair_bindings_preserved"))
    assert previous_registry["schema"]=="P196_ACCEPTED_190_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT190_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==190
    assert registry["base190_registry"]==metadata["original190_registry"]==baseline["registry"]
    assert metadata["original190_metadata"]==baseline["module_map"]
    assert metadata["original190_union_review"]==baseline["complete_independent_union_review"]
    assert registry["pairs"][:190]==previous_registry["pairs"]
    assert registry["all190_original_records_and_order_unchanged"] is True
    assert metadata["all190_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all308_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:190]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:308]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_192_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT192_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":192,"members":384,"raw_member_bytes":152912939,
        "source_bytes":2789011,"object_bytes":150123928,"base_pairs":190,"base_members":380,
        "base_raw_bytes":149977292,"added_pairs":2,"added_members":4,"added_raw_bytes":2935647,
        "accepted_project_edges":315}
    assert union_review["schema"]=="P196_FIXED192_COMPLETE_INDEPENDENT_CAP_REVIEW_V1"
    assert union_review["reviewer"]=="/root/cap_analysis" and union_review["author"]=="/root/orbit_route"
    assert union_review["status"]=="COMPLETE_PASS4533_DATA_PLUS12_SCOPE_ROOT_UNION_ADOPTION_SEPARATE"
    assert union_review["current_registry"]==pin_identity158(manifest["registry"])
    assert union_review["current_metadata"]==manifest["module_map"]
    prior=union_review["prior_complete190_authority"]
    assert prior["registry"]==baseline["registry"] and prior["metadata"]==baseline["module_map"]
    assert prior["independent_Root_review"]==baseline["complete_independent_union_review"]
    assert prior["repeat_original_proofs_or_raw_seals"] is False
    joined=union_review["original_R15_authorities"]
    assert joined["canonical_admission"]==manifest["history15_original_authority"]["root_admission"]
    assert joined["closed_once_only_raw_seal"]==manifest["history15_original_authority"]["raw_seal"]
    assert joined["complete_independent_metadata_review"]==manifest["history15_original_authority"]["metadata_review"]
    assert joined["complete_original_target_bindings"]==manifest["history15_original_authority"]["target_bindings_packet"]
    assert joined["original_prefixes"]==list(manifest["history15_original_authority"]["original_prefixes"].values())
    assert union_review["original_encoded_copy"]==manifest["history15_original_authority"]["encoded_copy"]
    assert union_review["original_encoded_transport"]==manifest["history15_original_authority"]["bounded_transport"]
    assert union_review["counts"]=={"independent_DATA":4533,"manual_scope":12,"total":4545,"failed":0,
        "named_input_bindings":42,"unique_exact_input_blobs":39,"prior_pairs":190,
        "prior_full_registry_records_unchanged":190,"prior_full_metadata_records_unchanged":190,
        "added_canonically_admitted_pairs":2,"current_pairs":192,"current_members":384,
        "prior_project_edges":308,"new_project_edges":7,"current_project_edges":315,
        "source_bytes":2789011,"object_bytes":150123928,"raw_member_bytes":152912939,
        "added_raw_bytes":2935647,"original_stage_receipts":6,"original_complete_target_receipts":2,
        "unique_original_logs":3,"endpoint_audit_source_texts":2,"original_completed_endpoints":4,
        "opaque_original_member_lexemes":4,"opaque_single_fetch_bytes":1265401,"Root_owned_distinct_pairs":207}
    assert union_review["candidate_findings"]==[] and union_review["candidate_changes"]==[]
    assert union_review["operations"]=={"immutable_review_artifact_publication":True,
        "raw_member_reads":0,"raw_decodes":0,"accepted_rebuilds":0,"proof_invocations":0,"inverse_queries":0,
        "original_attempt_reruns":0,"source_changes":0,"ref_changes":0,"canonical_admissions":0,"activation":False}
    assert union_review["actual196_resolved"] is False
    assert union_review["current_role_binding"]["actual_independent_reviewer"]=="/root/cap_analysis"
    assert union_review["current_role_binding"]["Root_final_adoption"]=="SEPARATE_PENDING_ROOT_BINDING"
    assert manifest["current_input_union_peer_binding"]==manifest["independent_input_union_review"]
    root_adoption=json.loads(get(manifest["current_input_union_root_binding"]))
    assert root_adoption["schema"]=="p196.fixed192.root-union-adoption.v1"
    assert root_adoption["owner"]=="/root" and root_adoption["independent_reviewer"]=="/root/cap_analysis"
    assert root_adoption["status"]=="ADOPTED_EXACT_CAP_REVIEWED_FIXED192_INPUT_UNION"
    assert root_adoption["complete_independent_review"]==manifest["independent_input_union_review"]
    assert root_adoption["current_registry"]==pin_identity158(manifest["registry"])
    assert root_adoption["current_metadata"]==manifest["module_map"]
    assert root_adoption["canonical_admission"]==manifest["history15_original_authority"]["root_admission"]
    assert root_adoption["closed_raw_seal"]==manifest["history15_original_authority"]["raw_seal"]
    assert root_adoption["counts"]==union_review["counts"]
    assert len(root_adoption["checks"])==8 and all(item["pass"] is True for item in root_adoption["checks"])
    assert root_adoption["accepted_proof_rebuilds"]==root_adoption["raw_redecodes"]==root_adoption["original_attempt_reruns"]==0
    assert root_adoption["activation"] is False and root_adoption["actual196_resolved"] is False
    assert manifest["current_input_union_role_binding"]=={"actual_independent_reviewer":"/root/cap_analysis",
        "Root_final_adoption":"COMPLETE_SEPARATE_ROOT_ADOPTION",
        "prior_Root190_binding_preserved_in":"baseline190.final_union_binding"}
    assert manifest["limits"]["maximum_decoded_bytes"]==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==152912939
    capacity=manifest["observed_fixed_membership_capacity_adjustment"]
    assert capacity["before_maximum_decoded_bytes"]==149977292
    assert capacity["after_maximum_decoded_bytes"]==capacity["exact_current_member_sum"]==152912939
    assert capacity["added_original_member_bytes"]==2935647 and capacity["before_original190_unchanged"] is True
    assert capacity["per_fetch_bytes"]==MAX_FETCH_BYTES==2097152 and capacity["per_record_bytes"]==MAX_RECORD_BYTES==67108864
    assert capacity["current_union_review"]==manifest["independent_input_union_review"]
    added=manifest["added_original_pairs"][54:]
    assert len(manifest["added_original_pairs"])==56 and len(added)==2
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]
    assert names==["P196.Actual196AZeroTagTwoFourteenActual","P196.Actual196BLateTwoFinite"]
    assert registry["pairs"][190:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[190:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    authority=manifest["history15_original_authority"]
    assert authority["family"]=="history15" and authority["modules"]==names
    assert authority["root_admission"]==registry["original_admission"]==metadata["original_admission"]
    assert authority["metadata_review"]==metadata["independent_original_review"]
    assert authority["raw_seal"]==metadata["original_raw_authority"]
    assert authority["bounded_transport"]==metadata["original_encoded_transport"]
    assert authority["encoded_copy"]==metadata["original_encoded_copy"]
    assert authority["original_input_registry"]==baseline["registry"] and authority["original_input_metadata"]==baseline["module_map"]
    assert authority["original_input_restoration_manifest"]==baseline["manifest"]
    assert authority["original_input_pairs"]==190 and authority["original_input_members"]==380 and authority["original_input_raw_bytes"]==149977292
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["creation_time_pending_labels_are_historical"] is True
    assert authority["original_target_publication_flags_preserved"] is True and authority["canonical_object_publication_flag"] is False
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    raw_manifest=json.loads(get(authority["raw_member_manifest"]))
    assert authority["target_binding_mode"]=="packet_targets_by_module"
    document=json.loads(get(authority["target_bindings_packet"]))
    assert list(document["targets"])==names
    targets=[{"document":document,"target":document["targets"][name],
        "receipt":json.loads(get(document["targets"][name]["original_target_receipt"]))} for name in names]
    assert [document["targets"][name]["original_target_receipt"] for name in names]==authority["target_receipts"]
    copy,transport=read_history15_original_copy(authority,manifest,get)
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous190_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==380 and len(original_verification)==54
    assert sum(map(len,bodies.values()))==149977292
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS==384 and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for position,binding in enumerate(added):
        assert binding["family"]=="history15" and binding["authority_index"]==position
        name=binding["module"];row=metadata["modules"][name];target=targets[position]
        assert binding["accepted_metadata_record"]==row
        accepted=validate_history15_original_authority(binding,row,admission,raw,raw_manifest,review,target,authority)
        assert binding["packet"]==authority["encoded_copy"] and binding["bounded_transport"]==authority["bounded_transport"]
        assert row["original_encoded_transport"]==authority["bounded_transport"]
        assert row["original_encoded_copy"]==authority["encoded_copy"]
        assert binding["preparation_raw_decode"] is False
        assert binding["original_input_scope"]=={"pairs":190,"members":380,"raw_bytes":149977292}
        assert binding["original_whole_run_conclusion"]=="failure"
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel and selected["original_path"]=="gate/payload/"+rel
            assert selected["raw"]==accepted[kind] and selected["raw_decodes_by_preparer"]==0
            encoded=copy["files"][selected["original_path"]]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_data_characters"]
            assert len(encoded["data"])<=manifest["limits"]["history15_maximum_base64_characters"]==1128144
            check_pin(encoded["data"].encode("ascii"),selected["encoded_string_identity"])
            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8"),selected["original_record"])
            assert sum(map(len,bodies.values()))+encoded["bytes"]<=MAX_DECODED_BYTES
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        accepted_imports=row["original_accepted_import_bindings"];same_run_imports=row["original_same_run_import_bindings"]
        assert same_run_imports==[] and all(dependency in previous_metadata["modules"] for dependency in imports)
        assert [item["module"] for item in accepted_imports]==imports
        for observed in accepted_imports:
            prior=previous_metadata["modules"][observed["module"]]
            assert observed["source_sha256"]==prior["source_sha256"] and observed["object_sha256"]==prior["object_sha256"]
        dependency=target["target"]["completed_dependency_scope"]
        assert dependency["topological_order"]==[item["module"] for item in dependency["full_current_input_identity_bindings"]]
        assert len(dependency["topological_order"])==dependency["used_accepted_count"]
        assert len(set(dependency["topological_order"]))==dependency["used_accepted_count"]
        for observed in dependency["full_current_input_identity_bindings"]:
            prior=previous_metadata["modules"][observed["module"]]
            assert observed["imports"]==prior["imports"] and observed["original_and_payload_identities_equal"] is True
            for kind in ("source","object"):
                assert observed[kind]["sha256"]==prior[kind+"_sha256"] and observed[kind]["bytes"]==prior[kind+"_bytes"]
                assert observed[kind]["original_mode"]==observed[kind]["payload_mode"]==292
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["original_prefix"],"original_encoded_copy":binding["packet"],
            "original_bounded_transport":binding["bounded_transport"],"original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],"original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],"both_original_raw_identities_verified":True,
            "original_record_values_and_base64_strings_preserved":True,"original_overall_run_conclusion":"failure",
            "original_accepted_input_pairs":190,"same_run_imports":same_run_imports,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS==384
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==152912939
    assert len(original_verification)==56
    modules=metadata["modules"];order=manifest["topological_order"];position={name:i for i,name in enumerate(order)}
    assert len(modules)==len(position)==INPUT_PAIRS==192 and set(modules)==set(module_bindings)
    edges=[]
    for name in order:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel]) and row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==315 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2789011
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==150123928
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_history16_original_copy(authority,manifest,get):
    assert authority["family"]=="history16"
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport==authority["transport_descriptor"]
    assert transport["schema"]=="P196_R16_ORIGINAL_THREE_PAIR_ENCODED_TRANSPORT_V1"
    assert transport["status"]=="COMPLETE_OPAQUE_TEXT_COPY_ROOT_RAW_SEALS_REUSED"
    assert transport["whole"]==authority["encoded_copy"] and transport["fetches"]==authority["copy_chunks"]
    assert transport["fetch_count"]==2 and transport["total_fetch_bytes"]==2289056
    assert [pin["bytes"] for pin in transport["fetches"]]==[1500000,789056]
    assert all(0<pin["bytes"]<=MAX_FETCH_BYTES for pin in transport["fetches"])
    assert transport["per_fetch_limit"]==MAX_FETCH_BYTES==2097152
    assert transport["raw_decodes"]==transport["proof_invocations"]==0
    assert transport["original_admission"]==authority["root_admission"]
    assert transport["original_raw_seal"]==authority["raw_seal"]
    assert len(transport["records"])==6
    assert authority["encoded_copy"]["bytes"]==manifest["limits"]["history16_encoded_copy_bytes"]==2289056
    copy_bytes=b"".join(get(pin) for pin in transport["fetches"])
    check_pin(copy_bytes,authority["encoded_copy"])
    copy_text=copy_bytes.decode("ascii")
    copy=json.loads(copy_text)
    assert copy["schema"]==authority["encoded_copy_schema"]=="P196_R16_ORIGINAL_THREE_PAIR_ENCODED_COPY_V1"
    assert copy["status"]=="OPAQUE_ORIGINAL_RECORDS_ONLY_NO_RAW_DECODE"
    assert copy["author"]=="/root"
    assert copy["original_admission"]==authority["root_admission"] and copy["original_raw_seal"]==authority["raw_seal"]
    assert copy["original_run"]==authority["original_run"]
    assert copy["original_complete_prefixes"]==list(authority["original_prefixes"].values())
    assert copy["record_count"]==6 and copy["raw_bytes"]==5321085
    assert copy["failed_or_blocked_members_included"] is False
    assert copy["prior_or_new_raw_decodes"]==copy["proof_invocations"]==copy["original_reruns"]==0
    assert copy["actual196_resolved"] is False
    added=manifest["added_original_pairs"][56:]
    assert len(added)==3 and [item["module"] for item in added]==authority["modules"]
    expected_paths=[binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")]
    assert len(set(expected_paths))==6 and set(copy["files"])==set(expected_paths)
    assert list(authority["original_prefixes"])==["a0","b"]
    for group,pin in authority["original_prefixes"].items():
        assert pin["bytes"]<=manifest["limits"]["history16_maximum_original_prefix_bytes"]==1540480
        prefix_text=get(pin).decode("ascii")
        prefix=json.loads(prefix_text)
        assert prefix["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
        assert prefix["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
        assert prefix["group"]==group and prefix["source_commit"]==authority["source_commit"]
        assert prefix["run_id"]==str(authority["run"]) and prefix["run_attempt"]=="1"
        assert prefix["original_master_status"]=="failed" and prefix["original_process_returncode"]==1
        assert prefix["accepted_input_count"]==192 and prefix["accepted_dependency_payloads_embedded"] is False
        assert prefix["acceptance_claimed"] is False and prefix["original_master_was_not_rewritten"] is True
        assert prefix["terminal_or_missing_outcomes_were_not_synthesized"] is True
        assert prefix["unaccepted_object_inventory"]=={}
        selected=[binding for binding in added if binding["original_group"]==group]
        names=[binding["module"] for binding in selected]
        assert len(selected)==({"a0":1,"b":2}[group])
        assert prefix["captured_complete_targets"]==prefix["original_completed_targets"]==names
        assert [item["module"] for item in prefix["captured_complete_pairs"]]==names
        assert len(prefix["original_blocked_targets"])==({"a0":14,"b":29}[group])
        assert prefix["captured_endpoint_count"]==({"a0":1,"b":4}[group])
        for binding,pair in zip(selected,prefix["captured_complete_pairs"]):
            row=binding["accepted_metadata_record"]
            assert binding["original_prefix"]==pin and pair["module"]==binding["module"]
            assert pair["index"]==binding["original_group_index"]==row["original_group_index"]
            assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
            assert pair["receipt_sha256"]==binding["original_target_receipt"]["sha256"]
            assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
            assert pair["receipt_path"]=="gate/target-"+str(pair["index"])+".json"
            assert len(pair["stages"])==3
            for stage,key,role in zip(pair["stages"],
                    ("strict-build","official-same-object-replay","audit-imported-endpoints"),
                    ("strict_compile","official_same_object_kernel_replay","imported_endpoint_axiom_audit")):
                assert stage["name"]==key+"-"+str(pair["index"]) and stage["exit_code"]==0
                assert stage["receipt_sha256"]==row["original_stage_evidence"][role]["receipt"]["sha256"]
                assert stage["log_sha256"]==row["original_stage_evidence"][role]["log"]["sha256"]
            for kind in ("source","object"):
                item=binding["record_bindings"][kind];path=item["original_path"]
                record=copy["files"][path];loc=item["original_locator"];tr=item["transport_record"]
                assert record==prefix["files"][path] and pair[kind+"_path"]==path
                assert tr==transport["records"][2*binding["authority_index"]+(0 if kind=="source" else 1)]
                assert tr["module"]==binding["module"] and tr["kind"]==kind and tr["path"]==path
                assert tr["original_locator"]==loc and tr["original_root_raw_member"]==item["raw_seal_record"]
                assert loc["original_prefix"]==pin and loc["record_path"]==path
                assert 0<=loc["original_record_lexeme_start_utf16"]<loc["original_record_lexeme_end_utf16_exclusive"]<=len(prefix_text)
                assert 0<=tr["copy_record_utf16_start"]<tr["copy_record_utf16_end"]<=len(copy_text)
                original_text=prefix_text[loc["original_record_lexeme_start_utf16"]:loc["original_record_lexeme_end_utf16_exclusive"]]
                copied_text=copy_text[tr["copy_record_utf16_start"]:tr["copy_record_utf16_end"]]
                assert copied_text==original_text and json.loads(original_text)==record
                assert len(original_text)<=manifest["limits"]["history16_maximum_original_record_text_bytes"]==1196629
                check_pin(original_text.encode("ascii"),item["original_text_record"])
                assert loc["original_encoded_value_unchanged"] is True and loc["raw_decoded_by_reviewer"] is False
                assert set(record)=={"bytes","sha256","encoding","data"} and loc["record_schema"]==["bytes","sha256","encoding","data"]
                assert record["encoding"]==item["encoding"]==loc["encoding"]=="zlib+base64"
                assert type(record["bytes"]) is int and 0<=record["bytes"]<=MAX_RECORD_BYTES
                assert record["bytes"]==item["raw"]["bytes"]==loc["raw_bytes"]
                assert record["sha256"]==item["raw"]["sha256"]==loc["raw_sha256"]
                assert type(record["data"]) is str and len(record["data"])==item["encoded_data_characters"]==loc["encoded_ascii_bytes"]
                assert len(record["data"])<=manifest["limits"]["history16_maximum_base64_characters"]==1196464
                check_pin(record["data"].encode("ascii"),item["encoded_string_identity"])
                assert item["encoded_string_identity"]["sha256"]==loc["encoded_ascii_sha256"]
                check_pin(json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8"),item["original_record"])
                assert item["original_record"]==loc["record_JSON_stringify_identity"]
    return copy,transport


def validate_history16_original_authority(binding,row,admission,raw,raw_manifest,review,target_context,authority):
    name=binding["module"];slot=binding["authority_index"]
    document=target_context["document"];target=target_context["target"];receipt=target_context["receipt"]
    assert authority["family"]=="history16" and slot in (0,1,2)
    assert authority["modules"]==["P196.Actual196AZeroTagTwoSmallReturnCatalogue",
        "P196.Actual196BLateTwoHistory","P196.Actual196BSeventeenShortGapsFinite"]
    assert name==authority["modules"][slot]
    assert authority["source_commit"]=="289d4f62f15c991ca3fcecd173781d1acd0df385"
    assert authority["terminal_report"]=="ae23ab0e19b4afd7a3ec37ba69719432a9f946ea"
    assert authority["run"]==52170391475 and authority["attempt"]==1
    assert authority["event"]=="push" and authority["whole_conclusion"]=="failure"
    assert admission["schema"]=="p196.R16.root-original-three-pair-canonical-admission.v1"
    assert admission["status"]=="ACCEPTED_ORIGINAL_THREE_PAIRS_NO_REBUILD" and admission["owner"]=="/root"
    assert admission["original_run"]==authority["original_run"]
    assert admission["original_run"]=={"source_commit":authority["source_commit"],
        "terminal_commit":authority["terminal_report"],"run":authority["run"],"attempt":1,
        "event":"push","whole_run_status":"failure"}
    assert admission["counts"]==authority["canonical_admission_counts"]
    assert admission["counts"]=={"pairs":3,"members":6,"raw_bytes":5321085,"source_bytes":116949,
        "object_bytes":5204136,"printed_endpoints":5,"root_binding_checks":1513,"failed_checks":0,
        "prior_owned_distinct":209,"current_owned_distinct":212,"future_fixed195_union":195,
        "failed_targets":2,"blocked_targets":43}
    assert admission["metadata_review"]==binding["original_metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==binding["original_target_binding"]==authority["target_bindings_packet"]
    assert admission["raw_authority"]==binding["original_raw_authority"]==authority["raw_seal"]
    assert admission["input192_registry"]==authority["original_input_registry"]
    assert admission["input192_metadata"]==authority["original_input_metadata"]
    assert admission["original_failure_unchanged"] is True and admission["source_review_scope_preserved"] is True
    assert admission["unknown_inherited_full_math_authority_preserved"] is True
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["original_run_repeated"] is False and admission["actual196_resolved"] is False
    assert len(admission["failed_modules"])==2 and len(admission["blocked_modules"])==43
    assert name not in admission["failed_modules"] and name not in admission["blocked_modules"]
    assert len(admission["checks"])==1513 and all(item["pass"] is True for item in admission["checks"])
    admitted=admission["accepted_pairs"][slot]
    assert [item["module"] for item in admission["accepted_pairs"]]==authority["modules"]
    assert all(row[key]==value for key,value in admitted.items())
    assert set(row)==set(admitted)|set(binding["metadata_added_fields"])
    assert all(row[key]==value for key,value in binding["metadata_added_fields"].items())
    assert row["original_admission"]==binding["original_admission"]==authority["root_admission"]
    assert row["status"]=="ACCEPTED_ORIGINAL_R16_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["source_or_object_redecodes"]==0 and row["object_standalone_git_publication_claimed"] is False
    assert row["original_target_object_standalone_git_publication_claimed"] is True
    assert row["strict_success_does_not_expand_mathematical_provenance"] is True
    assert row["original_target_metadata_field"]=="targets" and row["original_target_metadata_key"]==name
    assert row["original_target_metadata_binding"]==authority["target_bindings_packet"]
    assert document["schema"]=="p196.actual196.history16.original-three-pair-independent-bindings.v1"
    assert document["reviewer"]=="/root/cap_analysis" and len(document["targets"])==3
    assert list(document["targets"])==authority["modules"]
    assert document["source_commit"]==authority["source_commit"] and document["terminal_commit"]==authority["terminal_report"]
    assert document["run"]==authority["run"] and document["attempt"]==1
    assert document["event"]=="push" and document["original_whole_run_status"]=="failure"
    assert document["counts"]=={"completed_pairs":3,"new_source_object_members":6,
        "successful_endpoint_prints":5,"new_source_bytes":116949,"new_object_bytes":5204136,
        "new_raw_bytes":5321085,"failed_targets":2,"blocked_targets":43}
    assert document["raw_decodes"]==document["proof_invocations"]==document["original_reruns"]==document["branch_or_ref_mutations"]==0
    assert document["actual196_resolved"] is False
    assert target==document["targets"][name] and target["module"]==name
    assert target["status"]=="ORIGINAL_COMPLETE_TRIPLE_METADATA_VERIFIED_ROOT_RAW_SEAL_AND_CANONICAL_ADMISSION_PENDING"
    assert target["accepted"] is False and target["canonical_admission"]=="ROOT_RESERVED"
    assert target["raw_seal"]=="ROOT_ONCE_ONLY_VERIFICATION_NOT_PERFORMED_BY_REVIEWER"
    assert target["raw_decodes"]==target["proof_invocations"]==0
    assert target["object_standalone_git_publication_claimed"] is True
    assert target["original_target_object_standalone_git_publication_claimed"] is True
    assert target["group"]==binding["original_group"]==row["original_group"]==("a0","b","b")[slot]
    assert target["index"]==binding["original_group_index"]==row["original_group_index"]==(0,0,1)[slot]
    assert target["original_source_commit"]==row["original_source_ref"]==authority["source_commit"]
    assert target["original_terminal_commit"]==row["original_terminal_report_ref"]==authority["terminal_report"]
    assert target["original_run_id"]==row["original_run"]==authority["run"]
    assert target["original_run_attempt"]==row["original_attempt"]==1 and row["original_whole_run_conclusion"]=="failure"
    assert target["original_job_id"]==row["original_job_id"]==authority["original_jobs"][target["group"]]
    assert target["original_report_commit"]==row["original_report_commit"]==authority["original_report_commits"][target["group"]]
    assert target["original_target_receipt"]==row["original_target_receipt"]==binding["original_target_receipt"]
    assert target["original_complete_prefix"]==row["original_complete_prefix"]==binding["original_prefix"]
    assert target["original_receipt_manifest"]==row["original_collector_manifest"]==binding["original_collector_manifest"]
    assert target["source"]==row["source"] and target["object"]==row["object"]
    for key in ("source_blob","source_sha256","source_bytes","object_sha256","object_bytes","object_git_blob_sha1_computed",
                "imports","namespace","namespace_declarations","resource_options","printed_endpoint_literals"):
        assert target[key]==row[key]
    assert target["imports"]==binding["imports"]
    assert target["endpoints"]==row["printed_endpoints"] and len(target["endpoints"])==(1,2,2)[slot]
    assert target["axioms"]==row["axioms"]
    assert target["original_target_unchanged"] is True and target["source_object_identity_unchanged_through_all_three_original_stages"] is True
    assert target["exact_current192_registry"]==authority["original_input_registry"]
    assert target["exact_current192_metadata"]==authority["original_input_metadata"]
    assert target["exact_source_review_chain"]==row["source_reviews"]
    assert target["exact_source_provenances"]==row["source_provenances"]
    assert target["complete_executed_source_contract"]==row["full_executed_source_contract"]
    assert target["full_mathematical_authority"]==row["full_mathematical_authority"]
    assert target["inherited_mathematical_review"]==row["inherited_mathematical_review"]
    assert target["strict_success_does_not_expand_mathematical_provenance"] is True
    if slot in (1,2):
        assert row["full_mathematical_authority"]=="UNKNOWN_PRESERVED_NO_PROMOTION"
    assert target["original_source_text"]==pin_identity158(row["source_record"])
    assert receipt==target["complete_original_target_receipt"]
    assert receipt["status"]=="passed" and receipt["stage"]=="complete" and receipt["module"]==name
    assert receipt["source_sha256"]==row["source_sha256"] and receipt["object_sha256"]==row["object_sha256"]
    assert receipt["source"].endswith("/payload/"+row["source"]) and receipt["object"].endswith("/payload/"+row["object"])
    assert receipt["endpoints"]==row["printed_endpoints"] and receipt["axioms"]==row["axioms"]==receipt["build_axioms"]
    assert all(receipt[key] is True for key in ("source_unchanged","object_unchanged",
        "object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    assert receipt["completed_predecessors"]==row["original_same_run_predecessors"]
    assert receipt["predecessor_objects"]==row["original_predecessor_objects"]
    assert receipt["completed_predecessors"]==([] if slot<2 else [authority["modules"][1]])
    assert receipt["predecessor_objects"]==({} if slot<2 else {
        authority["modules"][1]:admission["accepted_pairs"][1]["object_sha256"]})
    dependency=target["completed_dependency_scope"]
    assert dependency["accepted_input_count"]==192 and dependency["accepted_input_member_count"]==384
    assert dependency["accepted_input_raw_bytes"]==152912939 and dependency["no_pending_predecessor_required"] is True
    assert dependency["direct_imports"]==row["imports"]
    assert dependency["completed_predecessors"]==receipt["completed_predecessors"]
    assert dependency["predecessor_objects"]==receipt["predecessor_objects"]
    assert dependency["same_group_prefix_object_map_is_preserved_without_claiming_all_are_direct_imports"] is True
    assert row["original_dependency_scope_binding"]=={"full_binding":authority["target_bindings_packet"],
        "target":name,"field":"completed_dependency_scope"}
    assert len(target["original_stages"])==3
    for observed,key,prefix,role in zip(target["original_stages"],("build","replay","endpoint_audit"),
            ("strict-build","official-same-object-replay","audit-imported-endpoints"),
            ("strict_compile","official_same_object_kernel_replay","imported_endpoint_axiom_audit")):
        assert observed["role"]==role
        assert observed["receipt"]==row["original_stage_evidence"][role]["receipt"]
        assert pin_identity158(observed["log"])==row["original_stage_evidence"][role]["log"]
        stage=receipt[key]
        assert stage==observed["complete_original_receipt"]
        assert stage["name"]==prefix+"-"+str(target["index"]) and stage["log_sha256"]==observed["log"]["sha256"]
        assert stage["exit_code"]==0 and stage["status"]=="passed" and stage["wall_timeout"] is False
        assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
        assert stage["address_space_limit_bytes"]==8589934592 and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["cpu_affinity"]==[0] and 0<=stage["seconds"]<=1210
        if role!="official_same_object_kernel_replay":
            assert "-j1" in stage["command"] and "-DwarningAsError=true" in stage["command"]
        else:
            assert stage["command"][1:]==[name]
    assert target["runtime_environment"]["strict_limits"]=={"cpu_seconds":1200,"wall_seconds":1210,
        "address_space_bytes":8589934592,"threads":1,"min_free_output_bytes":67108864}
    assert target["runtime_environment"]["hydrator_sha256"]==authority["original_hydrator_sha256"]
    assert set(row["axioms"])==set(row["printed_endpoints"])
    assert all(set(axioms)<={"propext","Classical.choice","Quot.sound"} for axioms in row["axioms"].values())
    assert review["schema"]=="p196.R16.complete-independent-original-metadata-review.v1"
    assert review["status"]=="PASS18531_DATA_PLUS14_SCOPE_METADATA_ELIGIBLE_ROOT_RAW_SEAL_PENDING"
    assert review["reviewer"]=="/root/cap_analysis"
    assert review["source_commit"]==authority["source_commit"] and review["terminal_commit"]==authority["terminal_report"]
    assert review["run"]==authority["run"] and review["attempt"]==1 and review["event"]=="push"
    assert review["original_whole_run_status"]=="failure"
    assert review["counts"]==authority["metadata_review_counts"]
    assert review["counts"]["total"]==18545 and review["counts"]["failed"]==0
    assert review["counts"]["completed_pairs"]==3 and review["counts"]["successful_endpoint_prints"]==5
    assert review["counts"]["new_source_object_members"]==6 and review["counts"]["new_raw_bytes"]==5321085
    assert review["counts"]["failed_targets"]==2 and review["counts"]["blocked_targets"]==43
    assert review["full_final_admission_ready_target_bindings"]==authority["target_bindings_packet"]
    assert review["candidate_findings"]==[] and review["candidate_changes"]==0
    assert review["raw_decodes"]==review["raw_object_fetches"]==review["proof_invocations"]==review["original_reruns"]==review["branch_or_ref_mutations"]==0
    assert review["actual196_resolved"] is False
    assert raw["schema"]=="p196.R16.root-original-once-only-raw-seal.v1"
    assert raw["status"]=="CLOSED_COMPLETE_ORIGINAL_RAW_IDENTITIES_MATCH" and raw["owner"]=="/root"
    assert raw["source_commit"]==authority["source_commit"] and raw["terminal_commit"]==authority["terminal_report"]
    assert raw["run"]==authority["run"] and raw["attempt"]==1
    assert raw["metadata_review"]==authority["metadata_review"] and raw["complete_target_bindings"]==authority["target_bindings_packet"]
    assert raw["totals"]=={"pairs":3,"members":6,"source_bytes":116949,"object_bytes":5204136,
        "raw_bytes":5321085,"base64_calls":6,"zlib_decodes":6,"raw_identity_checks":18,"failed_checks":0}
    assert len(raw["members"])==len(raw_manifest)==6
    assert raw["all_six_members_complete"] is True and raw["further_original_decoding_forbidden"] is True
    assert raw["manifest"]==authority["raw_member_manifest"]
    assert raw["prior_raw_redecodes"]==raw["failed_or_blocked_raw_decodes"]==raw["proof_invocations"]==raw["new_canonical_admissions"]==0
    assert raw["actual196_resolved"] is False
    accepted={}
    for offset,kind in enumerate(("source","object")):
        item=binding["record_bindings"][kind];sealed=raw["members"][2*slot+offset];raw_row=raw_manifest[2*slot+offset]
        joined=row["joined_original_raw_members"][kind];loc=target["original_encoded_records"][kind]
        assert sealed==item["raw_seal_record"] and raw_row==item["raw_manifest_record"]
        assert sealed["index"]==raw_row["index"]==2*slot+offset
        assert sealed["module"]==raw_row["module"]==name and sealed["member"]==raw_row["member"]==kind
        assert sealed["group"]==raw_row["group"]==target["group"]
        assert item["raw"]==sealed["expected_raw"]==sealed["actual"]==raw_row["expected_raw"]==joined["expected_raw"]==pin_identity158(row[kind+"_record"])
        assert item["raw"]["sha256"]==row[kind+"_sha256"] and item["raw"]["bytes"]==row[kind+"_bytes"]
        assert item["original_path"]==raw_row["record_path"]==loc["record_path"]==joined["original_path"]
        assert item["original_record"]==raw_row["original_compact_record_pin"]==loc["record_JSON_stringify_identity"]
        assert item["original_text_record"]==loc["original_record_lexeme_identity"]==raw_row["original_record_lexeme_identity"]
        assert item["encoded_string_identity"]==raw_row["base64_ascii_pin"]
        assert item["encoded_string_identity"]["bytes"]==loc["encoded_ascii_bytes"]==item["encoded_data_characters"]
        assert item["encoded_string_identity"]["sha256"]==loc["encoded_ascii_sha256"]
        assert raw_row["original_prefix"]==joined["original_prefix"]==binding["original_prefix"]
        assert joined["root_start"]==sealed["start"] and joined["root_result"]==sealed["result"]
        assert joined["raw_state"]=="ROOT_ONCE_ONLY_SEALED_NEVER_DECODE_AGAIN"
        assert sealed["base64_calls"]==sealed["zlib_decodes"]==1 and sealed["original_encoded_record_unchanged"] is True
        assert sealed["raw_identity_checks"]==["git_blob_sha1","sha256","bytes"]
        assert raw_row["metadata_locator_index"]==2*slot+offset and item["raw_decodes_by_preparer"]==0
        assert loc==item["original_locator"]==row["original_encoded_locators"][kind]
        accepted[kind]=item["raw"]
    return accepted


def collect_previous195_members(manifest,registry,get):
    INPUT_PAIRS, INPUT_MEMBERS, TOTAL_RAW_MEMBER_BYTES, MAX_DECODED_BYTES = 195, 390, 158234024, 158234024
    baseline=manifest["baseline192"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_review=json.loads(get(manifest["independent_input_union_review"]))
    assert previous_manifest["schema"]=="p196.actual196-a0-history192.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==192 and previous_manifest["input_members"]==384
    assert previous_manifest["input_raw_bytes"]==152912939
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:533]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:56]
    assert previous_manifest["base136"]==manifest["base136"] and previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:192]
    assert previous_manifest["limits"]["maximum_decoded_bytes"]==152912939
    assert previous_manifest["limits"]["total_exact_fetch_bytes"]==baseline["old_fetch_bytes"]==105812130
    assert baseline["old_raw_bytes"]==152912939
    assert all(baseline[key] is True for key in ("all192_registry_metadata_records_and_order_preserved",
        "all315_project_edges_and_order_preserved","all533_fetch_identities_and_order_preserved",
        "all56_original_pair_bindings_preserved"))
    assert previous_registry["schema"]=="P196_ACCEPTED_192_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT192_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==192
    assert registry["base192_registry"]==metadata["original192_registry"]==baseline["registry"]
    assert metadata["original192_metadata"]==baseline["module_map"]
    assert metadata["original192_union_review"]==baseline["complete_independent_union_review"]
    assert registry["pairs"][:192]==previous_registry["pairs"]
    assert registry["all192_original_records_and_order_unchanged"] is True
    assert metadata["all192_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all315_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:192]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:315]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_195_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT195_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":195,"members":390,"raw_member_bytes":158234024,
        "source_bytes":2905960,"object_bytes":155328064,"base_pairs":192,"base_members":384,
        "base_raw_bytes":152912939,"added_pairs":3,"added_members":6,"added_raw_bytes":5321085,
        "accepted_project_edges":322}
    assert union_review["schema"]=="p196-fixed195-complete-independent-union-review-v1"
    assert union_review["status"]=="PASS_COMPLETE_EXACT_UNION_AND_OPAQUE_ORIGINAL_TRANSPORT"
    assert union_review["reviewer"]=="/root/orbit_route" and union_review["source_author"]=="/root"
    assert union_review["current_registry"]==pin_identity158(manifest["registry"])
    assert union_review["current_metadata"]==manifest["module_map"]
    assert union_review["baseline"]["registry"]==baseline["registry"]
    assert union_review["baseline"]["metadata"]==baseline["module_map"]
    assert union_review["baseline"]["complete_Cap4545_review"]==baseline["complete_independent_union_review"]
    assert union_review["baseline"]["separate_Root_adoption"]==baseline["final_union_binding"]
    assert union_review["fixed_scope"]=={"prior_pairs":192,"current_pairs":195,"members":390,
        "source_bytes":2905960,"object_bytes":155328064,"raw_bytes":158234024,
        "prior_project_edges":315,"current_project_edges":322,"added_pairs":3,"added_members":6,
        "added_raw_bytes":5321085,"original_successful_endpoints":5,
        "original_failed_targets":2,"original_blocked_targets":43}
    assert union_review["counts"]["independent_DATA"]==3132 and union_review["counts"]["scope_dispositions"]==14
    assert union_review["counts"]["total"]==3146 and union_review["counts"]["failed"]==0
    assert union_review["candidate_findings"]==[] and union_review["candidate_changes"]==0
    assert union_review["raw_decodes"]==union_review["proof_invocations"]==union_review["accepted_proof_rebuilds"]==0
    assert union_review["new_canonical_admissions_by_this_review"]==0
    assert union_review["activation"] is False and union_review["actual196_resolved"] is False
    assert union_review["union_ready_for_separate_restoration_integration"] is True
    assert union_review["separate_current_restoration_helper_review_required"] is True
    assert union_review["separate_sourcecut_runtime_integration_required"] is True
    assert union_review["final_Root_adoption_and_activation_separate"] is True
    assert manifest["current_input_union_peer_binding"]==manifest["independent_input_union_review"]
    root_author=json.loads(get(manifest["current_input_union_author_intake"]))
    assert root_author["schema"]=="p196.R17.fixed195-author-intake.v1"
    assert root_author["status"]=="COMPLETE_AUTHOR_UNION_INDEPENDENT_REVIEW_PENDING" and root_author["author"]=="/root"
    assert root_author["registry"]==pin_identity158(manifest["registry"]) and root_author["metadata"]==manifest["module_map"]
    assert union_review["author_intake"]==manifest["current_input_union_author_intake"]
    assert union_review["author_complete_helpers"]==root_author["complete_helpers"]
    assert root_author["author_audit"]==manifest["current_input_union_author_audit"]
    assert root_author["canonical_admission"]==manifest["history16_original_authority"]["root_admission"]
    assert root_author["closed_raw_seal"]==manifest["history16_original_authority"]["raw_seal"]
    assert root_author["opaque_copy"]==manifest["history16_original_authority"]["encoded_copy"]
    assert root_author["opaque_transport"]==manifest["history16_original_authority"]["bounded_transport"]
    assert root_author["final_independent_raw_metadata_join"]==manifest["history16_original_authority"]["final_metadata_raw_join"]
    assert root_author["final_join_Root_adoption"]==manifest["history16_original_authority"]["final_metadata_raw_join_Root_adoption"]
    assert root_author["counts"]=={"prior_pairs":192,"current_pairs":195,"members":390,"raw_bytes":158234024,
        "accepted_edges":322,"new_admissions_by_package":0,"union_author_checks":689,
        "opaque_author_checks":53,"opaque_transport_fetches":2}
    assert root_author["raw_decodes"]==root_author["proof_invocations"]==0
    assert root_author["activation"] is False and root_author["actual196_resolved"] is False
    assert manifest["current_input_union_role_binding"]=={"actual_independent_reviewer":"/root/orbit_route",
        "Root_author":"/root","Root_binding_kind":"ROOT_COMPLETE_FIXED195_ADOPTION_OF_ORBIT_INDEPENDENT_REVIEW",
        "Root_final_integration_and_activation":"SEPARATE_CURRENT_UNION_ADOPTION_COMPLETE",
        "prior_Root192_binding_preserved_in":"baseline192.final_union_binding"}
    root_adoption=json.loads(get(manifest["current_input_union_root_binding"]))
    assert root_adoption["schema"]=="p196.R17.Root-fixed195-union-adoption.v1"
    assert root_adoption["owner"]=="/root"
    assert root_adoption["status"]=="ADOPTED_EXACT_PREVIOUSLY_CANONICAL_PAIRS_NO_NEW_PROOF_ADMISSION"
    assert root_adoption["current_registry"]==pin_identity158(manifest["registry"])
    assert root_adoption["current_metadata"]==manifest["module_map"]
    assert root_adoption["author_intake"]==manifest["current_input_union_author_intake"]
    assert root_adoption["complete_independent_review"]==manifest["independent_input_union_review"]
    assert root_adoption["independent_reviewer"]=="/root/orbit_route" and root_adoption["independent_review_total"]==3146
    assert root_adoption["canonical_original_admission"]==manifest["history16_original_authority"]["root_admission"]
    assert root_adoption["closed_original_raw_seal"]==manifest["history16_original_authority"]["raw_seal"]
    assert root_adoption["counts"]=={"current_pairs":195,"current_members":390,"raw_member_bytes":158234024,
        "source_bytes":2905960,"object_bytes":155328064,"accepted_project_edges":322,
        "previous_pairs":192,"already_canonical_R16_pairs":3,"binding_checks":581,"failed":0}
    assert len(root_adoption["checks"])==581 and all(check["pass"] is True for check in root_adoption["checks"])
    assert root_adoption["new_canonical_admissions"]==root_adoption["accepted_proof_rebuilds"]==0
    assert root_adoption["raw_decodes"]==root_adoption["source_changes"]==0
    assert root_adoption["activation"] is False and root_adoption["actual196_resolved"] is False
    assert manifest["limits"]["maximum_decoded_bytes"]==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==158234024
    capacity=manifest["observed_fixed_membership_capacity_adjustment"]
    assert capacity["before_maximum_decoded_bytes"]==152912939
    assert capacity["after_maximum_decoded_bytes"]==capacity["exact_current_member_sum"]==158234024
    assert capacity["added_original_member_bytes"]==5321085 and capacity["before_original192_unchanged"] is True
    assert capacity["per_fetch_bytes"]==MAX_FETCH_BYTES==2097152 and capacity["per_record_bytes"]==MAX_RECORD_BYTES==67108864
    assert capacity["current_union_review"]==manifest["independent_input_union_review"]
    added=manifest["added_original_pairs"][56:]
    assert len(manifest["added_original_pairs"])==59 and len(added)==3
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]
    assert names==["P196.Actual196AZeroTagTwoSmallReturnCatalogue","P196.Actual196BLateTwoHistory","P196.Actual196BSeventeenShortGapsFinite"]
    assert registry["pairs"][192:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[192:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    authority=manifest["history16_original_authority"]
    assert authority["family"]=="history16" and authority["modules"]==names
    assert authority["root_admission"]==registry["original_admission"]==metadata["original_admission"]
    assert authority["metadata_review"]==metadata["independent_original_review"]
    assert authority["raw_seal"]==metadata["original_raw_authority"]
    assert authority["bounded_transport"]==metadata["original_encoded_transport"]
    assert authority["encoded_copy"]==metadata["original_encoded_copy"]
    assert authority["original_input_registry"]==baseline["registry"] and authority["original_input_metadata"]==baseline["module_map"]
    assert authority["original_input_restoration_manifest"]==baseline["manifest"]
    assert authority["original_input_pairs"]==192 and authority["original_input_members"]==384 and authority["original_input_raw_bytes"]==152912939
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["creation_time_pending_labels_are_historical"] is True
    assert authority["original_target_publication_flags_preserved"] is True and authority["canonical_object_publication_flag"] is False
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    raw_manifest=json.loads(get(authority["raw_member_manifest"]))
    assert authority["target_binding_mode"]=="packet_targets_by_module"
    document=json.loads(get(authority["target_bindings_packet"]))
    assert list(document["targets"])==names
    targets=[{"document":document,"target":document["targets"][name],
        "receipt":json.loads(get(document["targets"][name]["original_target_receipt"]))} for name in names]
    assert [document["targets"][name]["original_target_receipt"] for name in names]==authority["target_receipts"]
    final_review=json.loads(get(authority["final_metadata_raw_join"]))
    final_adoption=json.loads(get(authority["final_metadata_raw_join_Root_adoption"]))
    final_document=json.loads(get(authority["final_target_bindings"]))
    assert final_review["schema"]=="p196.R16.complete-independent-original-metadata-and-root-raw-join-review.v1"
    assert final_review["status"]=="COMPLETE_PASS594_DATA_PLUS8_SCOPE_ROOT_CANONICAL_ADMISSION_READY"
    assert final_review["reviewer"]=="/root/cap_analysis"
    assert final_review["prior_complete_metadata_review"]==authority["metadata_review"]
    assert final_review["full_final_admission_ready_target_bindings"]==authority["final_target_bindings"]
    assert final_review["counts"]==authority["final_join_counts"]
    assert final_review["counts"]["current_raw_join_DATA"]==594 and final_review["counts"]["current_raw_join_scope"]==8
    assert final_review["counts"]["combined_total"]==19147 and final_review["counts"]["failed"]==0
    assert final_review["completed_targets"]==names and final_review["original_failed_targets"]==admission["failed_modules"]
    assert final_review["candidate_findings"]==[] and final_review["candidate_changes"]==0
    assert all(final_review[key]==0 for key in ("current_review_raw_decodes","current_review_raw_object_reads",
        "current_review_proof_invocations","current_review_original_reruns","current_review_branch_or_ref_mutations"))
    assert final_review["canonical_admission"]=="ROOT_ONLY_PENDING" and final_review["accepted"] is False
    assert final_review["actual196_resolved"] is False
    assert final_adoption["schema"]=="p196.R16.root-final-metadata-raw-join-adoption.v1"
    assert final_adoption["status"]=="ADOPTED_ADDITIVE_FINAL_INDEPENDENT_CONFIRMATION_CANONICAL_UNCHANGED"
    assert final_adoption["canonical"]==authority["root_admission"]
    assert final_adoption["final_independent_join"]==authority["final_metadata_raw_join"]
    assert final_adoption["complete_final_bindings"]==authority["final_target_bindings"]
    assert final_adoption["closed_raw_seal"]==authority["raw_seal"]
    assert final_adoption["original_metadata_review"]==authority["metadata_review"]
    assert final_adoption["failed"]==final_adoption["canonical_records_changed"]==0
    assert final_adoption["proof_invocations"]==final_adoption["raw_redecodes"]==0
    assert final_adoption["actual196_resolved"] is False
    joined_fields=["source_blob","source_sha256","source_bytes","object_git_blob_sha1_computed",
        "object_sha256","object_bytes","complete_executed_source_contract","complete_original_target_receipt",
        "original_stages","full_mathematical_authority","inherited_mathematical_review"]
    assert final_adoption["checks"]==[{"module":name,"field":field,"pass":True}
        for name in names for field in joined_fields]
    assert union_review["original_authority"]["complete_independent_final_join"]==authority["final_metadata_raw_join"]
    assert union_review["original_authority"]["separate_Root_join_adoption"]==authority["final_metadata_raw_join_Root_adoption"]
    assert union_review["original_authority"]["canonical_admission"]==authority["root_admission"]
    assert union_review["original_authority"]["closed_six_member_raw_seal"]==authority["raw_seal"]
    assert union_review["original_authority"]["original_complete_metadata_review"]==authority["metadata_review"]
    assert union_review["original_authority"]["original_run"]==authority["original_run"]
    assert final_document["schema"]=="p196.actual196.history16.final-three-pair-admission-ready-bindings.v1"
    assert final_document["status"]=="ALL_ORIGINAL_METADATA_AND_ROOT_ONCE_ONLY_RAW_SEAL_JOINED_CANONICAL_ADMISSION_PENDING"
    assert final_document["prior_metadata_only_bindings"]==authority["target_bindings_packet"]
    assert final_document["metadata_review"]==authority["metadata_review"]
    assert final_document["accepted"] is False and final_document["canonical_admission"]=="ROOT_ONLY_PENDING"
    assert final_document["historical_metadata_qualification"]==document["qualification"]
    assert final_document["groups"]==document["groups"] and list(final_document["targets"])==names
    for key in ("reviewer","scope","source_commit","terminal_commit","run","attempt","event","original_whole_run_status",
            "counts","completed_targets","original_failed_targets","root_deployment_review","complete_inner_review",
            "raw_decodes","proof_invocations","original_reruns","branch_or_ref_mutations","actual196_resolved"):
        assert final_document[key]==document[key]
    for key in ("source_commit","terminal_commit","run","attempt","event","original_whole_run_status"):
        assert final_review[key]==document[key]
    final_raw=final_document["Root_raw_authority"]
    assert final_raw["owner"]=="/root" and final_raw["seal"]==authority["raw_seal"]
    assert final_raw["status"]=="CLOSED_COMPLETE_NO_FURTHER_DECODING" and final_raw["totals"]==raw["totals"]
    for key in ("intent","manifest","complete_helpers","unchanged_codec"):
        assert final_raw[key]==raw[key]
    assert {key:value for key,value in final_raw.items() if key!="members"}==final_review["Root_raw_authority"]
    assert len(final_raw["members"])==6
    for index,item in enumerate(final_raw["members"]):
        sealed=raw["members"][index];record=raw_manifest[index]
        for key in ("index","module","group","member","original_prefix","record_path",
                "original_record_lexeme_identity","original_compact_record_pin","base64_ascii_pin","expected_raw"):
            assert item[key]==record[key]
        assert item["verified_raw"]==sealed["actual"] and item["expected_raw"]==sealed["expected_raw"]
        assert item["Root_start"]==sealed["start"] and item["Root_result"]==sealed["result"]
        assert item["Root_once_only_seal"]==authority["raw_seal"]
        assert item["metadata_binding"]==authority["target_bindings_packet"] and item["reviewer_raw_decodes"]==0
    for index,name in enumerate(names):
        original_target=document["targets"][name];final_target=final_document["targets"][name]
        changed={"status","object_publication_qualification","raw_seal"}
        appended={"Root_raw_authority","historical_metadata_object_publication_qualification"}
        assert set(final_target)==set(original_target)|appended
        assert all(final_target[key]==value for key,value in original_target.items() if key not in changed)
        assert final_target["status"]=="ORIGINAL_COMPLETE_TRIPLE_AND_ROOT_RAW_VERIFIED_CANONICAL_ADMISSION_PENDING"
        assert final_target["raw_seal"]==authority["raw_seal"]
        assert final_target["historical_metadata_object_publication_qualification"]==original_target["object_publication_qualification"]
        assert final_target["Root_raw_authority"]=={"owner":"/root","seal":authority["raw_seal"],
            "members":final_raw["members"][2*index:2*index+2]}
        assert final_target["object_standalone_git_publication_claimed"] is True
        assert final_target["original_target_object_standalone_git_publication_claimed"] is True
    copy,transport=read_history16_original_copy(authority,manifest,get)
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous192_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==384 and len(original_verification)==56
    assert sum(map(len,bodies.values()))==152912939
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS==390 and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for position,binding in enumerate(added):
        assert binding["family"]=="history16" and binding["authority_index"]==position
        name=binding["module"];row=metadata["modules"][name];target=targets[position]
        assert binding["accepted_metadata_record"]==row
        accepted=validate_history16_original_authority(binding,row,admission,raw,raw_manifest,review,target,authority)
        assert binding["packet"]==authority["encoded_copy"] and binding["bounded_transport"]==authority["bounded_transport"]
        assert row["original_encoded_transport"]==authority["bounded_transport"]
        assert row["original_encoded_copy"]==authority["encoded_copy"]
        assert binding["preparation_raw_decode"] is False
        assert binding["original_input_scope"]=={"pairs":192,"members":384,"raw_bytes":152912939}
        assert binding["original_whole_run_conclusion"]=="failure"
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel and selected["original_path"]=="gate/payload/"+rel
            assert selected["raw"]==accepted[kind] and selected["raw_decodes_by_preparer"]==0
            encoded=copy["files"][selected["original_path"]]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_data_characters"]
            assert len(encoded["data"])<=manifest["limits"]["history16_maximum_base64_characters"]==1196464
            check_pin(encoded["data"].encode("ascii"),selected["encoded_string_identity"])
            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8"),selected["original_record"])
            assert sum(map(len,bodies.values()))+encoded["bytes"]<=MAX_DECODED_BYTES
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        accepted_imports=row["original_accepted_import_bindings"];same_run_imports=row["original_same_run_import_bindings"]
        assert same_run_imports==[] and all(dependency in previous_metadata["modules"] for dependency in imports)
        assert [item["module"] for item in accepted_imports]==imports
        for observed in accepted_imports:
            prior=previous_metadata["modules"][observed["module"]]
            assert observed["source_sha256"]==prior["source_sha256"] and observed["object_sha256"]==prior["object_sha256"]
        dependency=target["target"]["completed_dependency_scope"]
        assert dependency["topological_order"]==[item["module"] for item in dependency["full_current_input_identity_bindings"]]
        assert len(dependency["topological_order"])==dependency["used_accepted_count"]
        assert len(set(dependency["topological_order"]))==dependency["used_accepted_count"]
        for observed in dependency["full_current_input_identity_bindings"]:
            prior=previous_metadata["modules"][observed["module"]]
            assert observed["imports"]==prior["imports"] and observed["original_and_payload_identities_equal"] is True
            for kind in ("source","object"):
                assert observed[kind]["sha256"]==prior[kind+"_sha256"] and observed[kind]["bytes"]==prior[kind+"_bytes"]
                assert observed[kind]["original_mode"]==observed[kind]["payload_mode"]==292
        assert dependency["completed_predecessors"]==row["original_same_run_predecessors"]
        assert dependency["predecessor_objects"]==row["original_predecessor_objects"]
        assert dependency["same_group_prefix_object_map_is_preserved_without_claiming_all_are_direct_imports"] is True
        for predecessor,object_sha in row["original_predecessor_objects"].items():
            assert predecessor in names[:position]
            rel="lib/"+predecessor.replace(".","/")+".olean"
            assert rel in bodies and pins[rel]["sha256"]==digest(bodies[rel])==object_sha
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":binding["original_prefix"],"original_encoded_copy":binding["packet"],
            "original_bounded_transport":binding["bounded_transport"],"original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],"original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],"both_original_raw_identities_verified":True,
            "original_record_values_and_base64_strings_preserved":True,"original_overall_run_conclusion":"failure",
            "original_accepted_input_pairs":192,"same_run_imports":same_run_imports,
            "same_group_completed_predecessors":row["original_same_run_predecessors"],
            "same_group_prefix_object_map":row["original_predecessor_objects"],
            "full_inherited_mathematical_authority":row["full_mathematical_authority"],
            "final_metadata_raw_join":authority["final_metadata_raw_join"],
            "final_join_Root_adoption":authority["final_metadata_raw_join_Root_adoption"],
            "final_target_bindings":authority["final_target_bindings"],
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS==390
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==158234024
    assert len(original_verification)==59
    modules=metadata["modules"];order=manifest["topological_order"];position={name:i for i,name in enumerate(order)}
    assert len(modules)==len(position)==INPUT_PAIRS==195 and set(modules)==set(module_bindings)
    edges=[]
    for name in order:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel]) and row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==322 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2905960
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==155328064
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_history17_original_copy(authority,manifest,get):
    """Read and compare exact original encoded text; decoding is not performed here."""
    transport=json.loads(get(authority["bounded_transport"]))
    records=json.loads(get(authority["member_binding_table"]))
    assert {key:value for key,value in transport.items() if key!="record_bindings"}==authority["transport_header"]
    assert transport["schema"]=="P196_HISTORY17_ORIGINAL_FIVE_PAIR_OPAQUE_TRANSPORT_V1"
    assert transport["status"]=="EXACT_BOUNDED_UTF8_CONCATENATION_NO_RAW_DECODING"
    assert transport["author"]=="/root/construction"
    assert records["schema"]=="P196_HISTORY18_FIXED200_ORIGINAL_MEMBER_BINDINGS_V1"
    assert records["author"]=="/root/construction"
    assert transport["record_bindings"]==records["records"] and len(records["records"])==10
    assert records["logical_copy"]==transport["logical_copy"]==authority["encoded_copy"]
    assert records["transport"]==authority["bounded_transport"]
    assert records["original_admission"]==transport["original_admission"]==authority["root_admission"]
    assert records["original_metadata_review"]==authority["metadata_review"]
    assert records["raw_authority"]==transport["original_raw_authority"]==authority["raw_seal"]
    assert records["all_original_record_lexemes_unchanged"] is True
    assert records["all_original_encoded_ASCII_values_unchanged"] is True and records["no_binary_decode"] is True
    assert transport["raw_decode_operations"]==transport["accepted_rebuilds"]==transport["original_runs_repeated"]==0
    assert transport["maximum_runtime_fetch_bytes"]==MAX_FETCH_BYTES==2097152
    parts=transport["parts"]
    assert len(parts)==manifest["limits"]["history17_exact_copy_parts"]==1
    assert [pin_identity158(part) for part in parts]==authority["copy_parts"]
    assert [part["ordinal"] for part in parts]==list(range(len(parts)))
    assert parts[0]["start_utf16"]==0 and parts[-1]["end_utf16_exclusive"]==authority["encoded_copy"]["bytes"]
    assert all(0<part["bytes"]<=manifest["limits"]["history17_maximum_copy_part_bytes"]<=MAX_FETCH_BYTES for part in parts)
    copy_bytes=b"".join(get(part) for part in parts)
    check_pin(copy_bytes,authority["encoded_copy"])
    copy_text=copy_bytes.decode("ascii")
    assert len(copy_text)==manifest["limits"]["history17_encoded_copy_bytes"]==1390894
    copy=json.loads(copy_text)
    assert copy["schema"]=="P196_HISTORY17_ORIGINAL_FIVE_PAIR_OPAQUE_COPY_V1"
    assert copy["status"]=="OPAQUE_ORIGINAL_RECORDS_ONLY_RAW_AUTHORITY_ALREADY_CLOSED"
    assert copy["author"]=="/root/construction"
    assert copy["original_admission"]==authority["root_admission"]
    assert copy["original_raw_authority"]==authority["raw_seal"] and copy["original_run"]==authority["original_run"]
    assert copy["raw_decode_operations"]==copy["accepted_proof_rebuilds"]==0 and copy["actual196_resolved"] is False
    assert copy["counts"]==transport["counts"]==records["counts"]=={"pairs":5,"members":10,"raw_member_bytes":3335307,"encoded_ascii_bytes":1386544}
    added=manifest["added_original_pairs"][59:]
    assert len(added)==5 and [item["module"] for item in added]==authority["names"]
    assert [group["group"] for group in copy["groups"]]==list(authority["original_prefixes"])==["a0","b"]
    files={}
    for copied_group in copy["groups"]:
        group=copied_group["group"];pin=authority["original_prefixes"][group]
        assert pin["bytes"]<=manifest["limits"]["history17_maximum_original_prefix_bytes"]==1385244
        prefix_text=get(pin).decode("ascii");prefix=json.loads(prefix_text)
        assert copied_group["original_complete_prefix"]==pin
        assert prefix["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
        assert prefix["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
        assert prefix["group"]==group and prefix["source_commit"]==authority["source_commit"]
        assert prefix["run_id"]==str(authority["run"]) and prefix["run_attempt"]=="1"
        assert prefix["original_master_status"]=="failed" and prefix["original_process_returncode"]==1
        assert prefix["accepted_input_count"]==195 and prefix["accepted_dependency_payloads_embedded"] is False
        assert prefix["acceptance_claimed"] is False and prefix["original_master_was_not_rewritten"] is True
        assert prefix["terminal_or_missing_outcomes_were_not_synthesized"] is True
        assert prefix["unaccepted_object_inventory"]=={}
        selected=[item for item in added if item["original_group"]==group]
        names=[item["module"] for item in selected]
        assert names==copied_group["modules"]==prefix["captured_complete_targets"]==prefix["original_completed_targets"]
        assert names==authority["original_groups"][group]["completed"]
        assert [pair["module"] for pair in prefix["captured_complete_pairs"]]==names
        assert len(names)=={"a0":2,"b":3}[group]
        assert prefix["original_blocked_targets"]==authority["original_groups"][group]["blocked"]
        assert len(prefix["original_blocked_targets"])=={"a0":12,"b":26}[group]
        assert prefix["captured_endpoint_count"]=={"a0":2,"b":4}[group]
        expected_paths=[item["record_bindings"][kind]["record_path"] for item in selected for kind in ("source","object")]
        assert list(copied_group["files"])==expected_paths
        for binding,pair in zip(selected,prefix["captured_complete_pairs"]):
            row=binding["accepted_metadata_record"]
            assert pair["module"]==binding["module"] and pair["index"]==binding["original_group_index"]
            assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
            assert pair["receipt_sha256"]==binding["original_target_receipt"]["sha256"]
            assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
            assert pair["receipt_path"]=="gate/target-"+str(pair["index"])+".json"
            assert len(pair["stages"])==3
            for stage,key,role in zip(pair["stages"],
                    ("strict-build","official-same-object-replay","audit-imported-endpoints"),
                    ("strict_compile","official_same_object_kernel_replay","imported_endpoint_axiom_audit")):
                assert stage["name"]==key+"-"+str(pair["index"]) and stage["exit_code"]==0
                assert stage["receipt_sha256"]==row["original_stage_evidence"][role]["receipt"]["sha256"]
                assert stage["log_sha256"]==row["original_stage_evidence"][role]["log"]["sha256"]
            for kind in ("source","object"):
                item=binding["record_bindings"][kind];path=item["record_path"];loc=item["original_locator"]
                record=copied_group["files"][path]
                rec=records["records"][2*binding["authority_index"]+(0 if kind=="source" else 1)]
                assert all(item[key]==value for key,value in rec.items())
                assert item["module"]==binding["module"] and item["kind"]==kind
                assert record==prefix["files"][path] and pair[kind+"_path"]==path
                assert loc["original_prefix"]==pin and loc["record_path"]==path
                assert 0<=loc["original_record_lexeme_start_utf16"]<loc["original_record_lexeme_end_utf16_exclusive"]<=len(prefix_text)
                assert 0<=item["copied_lexeme_start_utf16"]<item["copied_lexeme_end_utf16_exclusive"]<=len(copy_text)
                original_text=prefix_text[loc["original_record_lexeme_start_utf16"]:loc["original_record_lexeme_end_utf16_exclusive"]]
                copied_text=copy_text[item["copied_lexeme_start_utf16"]:item["copied_lexeme_end_utf16_exclusive"]]
                assert copied_text==original_text and json.loads(original_text)==record
                assert len(original_text)<=manifest["limits"]["history17_maximum_original_record_text_bytes"]
                check_pin(original_text.encode("ascii"),item["original_record_lexeme_identity"])
                assert item["original_record_lexeme_identity"]==loc["original_record_lexeme_identity"]
                assert loc["original_encoded_value_unchanged"] is True and loc["raw_decoded_by_reviewer"] is False
                assert item["original_encoded_value_unchanged"] is True and item["raw_decoded_by_preparer"] is False
                assert set(record)=={"bytes","sha256","encoding","data"} and loc["record_schema"]==["bytes","sha256","encoding","data"]
                assert record["encoding"]==item["encoding"]==loc["encoding"]=="zlib+base64"
                assert type(record["bytes"]) is int and 0<record["bytes"]<=MAX_RECORD_BYTES
                assert record["bytes"]==item["raw"]["bytes"]==loc["raw_bytes"]
                assert record["sha256"]==item["raw"]["sha256"]==loc["raw_sha256"]
                assert type(record["data"]) is str and len(record["data"])==item["encoded_ascii_bytes"]==loc["encoded_ascii_bytes"]
                assert len(record["data"])<=manifest["limits"]["history17_maximum_base64_characters"]
                check_pin(record["data"].encode("ascii"),item["encoded_string_identity"])
                assert item["encoded_string_identity"]["sha256"]==loc["encoded_ascii_sha256"]==item["encoded_ascii_sha256"]
                check_pin(json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8"),item["original_record"])
                assert item["original_record"]==loc["record_JSON_stringify_identity"]==rec["record_JSON_stringify_identity"]
                assert path not in files
                files[path]=record
    assert len(files)==10 and sum(record["bytes"] for record in files.values())==3335307
    return files,transport,records


def validate_history17_original_authority(binding,row,admission,raw,raw_manifest,target,final_target,authority):
    """Bind one admitted pair to the unchanged original metadata and closed Root raw seal."""
    position=binding["authority_index"];name=binding["module"]
    assert type(position) is int and 0<=position<5 and authority["names"][position]==name
    canonical=admission["accepted_pairs"][position]
    assert canonical["module"]==row["module"]==target["module"]==final_target["module"]==name
    assert binding["accepted_metadata_record"]==row
    assert all(row[key]==value for key,value in canonical.items())
    assert set(row)==set(canonical)|set(authority["metadata_added_fields"])
    assert binding["metadata_added_fields"]==authority["metadata_added_fields"]
    assert binding["original_admission"]==row["original_admission"]==authority["root_admission"]
    assert binding["original_metadata_review"]==row["original_metadata_review"]==row["original_independent_metadata_review"]==authority["metadata_review"]
    assert binding["original_raw_authority"]==row["original_raw_authority"]==authority["raw_seal"]
    assert row["status"]=="ACCEPTED_ORIGINAL_R17_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["source_or_object_redecodes"]==0
    assert row["original_whole_run_conclusion"]=="failure"
    assert row["original_source_ref"]==target["original_source_commit"]==authority["source_commit"]
    assert row["original_terminal_report_ref"]==target["original_terminal_commit"]==authority["terminal_commit"]
    assert row["original_run"]==target["original_run_id"]==authority["run"]
    assert row["original_attempt"]==target["original_run_attempt"]==authority["attempt"]==1
    assert target["original_event"]==authority["event"]=="push"
    group=target["group"];index=target["index"]
    assert row["original_group"]==binding["original_group"]==group
    assert row["original_group_index"]==binding["original_group_index"]==index
    assert row["original_job_id"]==target["original_job_id"]==authority["original_jobs"][group]
    assert row["original_report_commit"]==target["original_report_commit"]==authority["original_report_commits"][group]
    assert row["original_target_metadata_binding"]==binding["original_target_binding"]==authority["original_target_bindings"]
    assert row["original_target_metadata_field"]=="targets" and row["original_target_metadata_key"]==name
    assert row["original_target_receipt"]==binding["original_target_receipt"]==target["original_target_receipt"]
    assert row["original_complete_prefix"]==binding["original_prefix"]==target["original_complete_prefix"]==authority["original_prefixes"][group]
    assert row["original_collector_manifest"]==binding["original_collector_manifest"]==target["original_receipt_manifest"]
    assert row["object_standalone_git_publication_claimed"] is False
    assert row["original_target_object_standalone_git_publication_claimed"] is True
    assert target["object_standalone_git_publication_claimed"] is True
    assert target["original_target_object_standalone_git_publication_claimed"] is True
    assert row["original_target_object_publication_qualification"]==target["original_target_object_publication_qualification"]==authority["original_publication_qualification"]
    assert target["accepted"] is False and target["canonical_admission"]=="ROOT_RESERVED"
    assert target["raw_decodes"]==target["proof_invocations"]==0
    assert target["original_target_unchanged"] is True and target["source_object_identity_unchanged_through_all_three_original_stages"] is True
    assert target["independent_metadata_reviewer"]=="/root/cap_analysis"
    assert target["complete_original_author_qualification_preserved"] is True
    same_fields=("source","object","source_blob","source_sha256","source_bytes",
        "object_git_blob_sha1_computed","object_sha256","object_bytes","imports","namespace",
        "namespace_declarations","resource_options","printed_endpoint_literals","axioms",
        "full_mathematical_authority","inherited_mathematical_review","strict_success_does_not_expand_mathematical_provenance")
    assert all(row[key]==target[key] for key in same_fields)
    assert row["printed_endpoints"]==target["endpoints"]
    assert row["source_reviews"]==target["exact_source_review_chain"]
    assert row["source_provenances"]==target["exact_source_provenances"]
    assert row["full_executed_source_contract"]==target["complete_executed_source_contract"]
    contract=target["complete_executed_source_contract"]
    for key in ("module","source","object","source_blob","source_sha256","source_bytes","imports","namespace",
            "namespace_declarations","resource_options","printed_endpoint_literals"):
        assert contract[key]==target[key]
    assert contract["group"]==group and contract["endpoints"]==target["endpoints"]
    assert contract["source_reviews"]==target["exact_source_review_chain"] and contract["source_provenances"]==target["exact_source_provenances"]
    assert contract["current_source_binding"]==row["current_source_binding"]
    assert contract["accepted"] is False and contract["new_strict_execution"]=="NOT_INVOKED"
    assert target["strict_success_does_not_expand_mathematical_provenance"] is True
    if group=="b":
        assert name in authority["unknown_full_mathematical_authorities"]
        assert target["full_mathematical_authority"]=="UNKNOWN_PRESERVED_NO_PROMOTION"
        assert target["inherited_mathematical_review"]=={"creation_time_status":"STRICT_PENDING_NO_OBJECT_OR_ACCEPTANCE_CLAIM",
            "creation_time_authority":None,"subsequent_exact_reviews":[],"unknown_authority_is_not_completion":True}
    else:
        assert name not in authority["unknown_full_mathematical_authorities"]
        assert target["full_mathematical_authority"]=="REUSE_EXACT_EXISTING_SOURCE_AUTHORITIES_WITHOUT_REVIEW_EXPANSION"
    assert set(target["axioms"])==set(target["endpoints"])
    assert all(isinstance(value,list) and all(isinstance(axiom,str) for axiom in value)
        and len(value)==len(set(value)) and set(value)<={"propext","Classical.choice","Quot.sound"}
        for value in target["axioms"].values())
    receipt=target["complete_original_target_receipt"]
    assert receipt["status"]=="passed" and receipt["stage"]=="complete" and receipt["module"]==name
    assert receipt["source_sha256"]==row["source_sha256"] and receipt["object_sha256"]==row["object_sha256"]
    assert receipt["endpoints"]==row["printed_endpoints"]
    assert receipt["axioms"]==receipt["build_axioms"]==row["axioms"]
    assert receipt["source"].endswith("/payload/"+row["source"])
    assert receipt["object"].endswith("/payload/"+row["object"])
    for key in ("object_unchanged_after_replay","source_unchanged","object_unchanged","strict_object_and_replayed_object_identical"):
        assert receipt[key] is True
    assert receipt["completed_predecessors"]==row["original_same_run_predecessors"]
    assert receipt["predecessor_objects"]==row["original_predecessor_objects"]
    assert len(target["original_stages"])==3
    limits=target["runtime_environment"]["strict_limits"]
    assert limits=={"cpu_seconds":1200,"wall_seconds":1210,"address_space_bytes":8589934592,"threads":1,"min_free_output_bytes":67108864}
    assert target["runtime_environment"]["hydrator_sha256"]==authority["original_hydrator"]["sha256"]
    assert target["exact_current195_registry"]==authority["original_input_registry"]
    assert target["exact_current195_metadata"]==authority["original_input_metadata"]
    for item,role,key in zip(target["original_stages"],
            ("strict_compile","official_same_object_kernel_replay","imported_endpoint_axiom_audit"),
            ("build","replay","endpoint_audit")):
        assert item["role"]==role and item["complete_original_receipt"]==receipt[key]
        stage=receipt[key]
        assert row["original_stage_evidence"][role]=={"receipt":item["receipt"],"log":item["log"]}
        assert stage["status"]=="passed" and stage["exit_code"]==0 and stage["wall_timeout"] is False
        assert stage["cpu_limit_seconds"]==limits["cpu_seconds"] and stage["wall_limit_seconds"]==limits["wall_seconds"]
        assert stage["address_space_limit_bytes"]==limits["address_space_bytes"] and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["cpu_affinity"]==[0] and stage["log_sha256"]==item["log"]["sha256"]
    assert row["same_group_predecessor_map_is_not_direct_import_set"] is True
    assert row["original_dependency_scope_binding"]=={"full_binding":authority["original_target_bindings"],
        "target":name,"field":"completed_dependency_scope"}
    assert row["original_encoded_locators"]==target["original_encoded_records"]
    assert final_target["status"]=="ORIGINAL_COMPLETE_TRIPLE_METADATA_AND_ROOT_RAW_VERIFIED_ROOT_CANONICAL_PENDING"
    assert final_target["raw_seal"]==authority["raw_seal"]
    additions={"original_metadata_status","original_metadata_raw_seal_field","Root_once_only_raw_members","raw_verification_scope_qualification"}
    assert set(final_target)==set(target)|additions
    assert all(final_target[key]==value for key,value in target.items() if key not in ("status","raw_seal"))
    assert final_target["original_metadata_status"]==target["status"]
    assert final_target["original_metadata_raw_seal_field"]==target["raw_seal"]
    assert set(final_target["Root_once_only_raw_members"])=={"source","object"}
    accepted={}
    for offset,kind in enumerate(("source","object")):
        member_index=2*position+offset
        record=raw_manifest[member_index];sealed=raw["members"][member_index]
        joined=row["joined_original_raw_members"][kind]
        selection=binding["record_bindings"][kind];loc=target["original_encoded_records"][kind]
        expected=row[kind+"_record"]
        assert expected=={"blob":row["source_blob"] if kind=="source" else row["object_git_blob_sha1_computed"],
            "sha256":row[kind+"_sha256"],"bytes":row[kind+"_bytes"]}
        assert record["index"]==sealed["index"]==member_index
        assert record["module"]==sealed["module"]==name and record["group"]==sealed["group"]==group
        assert record["member"]==sealed["member"]==kind
        assert record["expected_raw"]==sealed["actual"]==expected==selection["raw"]==selection["raw_identity"]
        assert record["original_prefix"]==sealed["original_prefix"]==loc["original_prefix"]==binding["original_prefix"]
        assert record["record_path"]==sealed["record_path"]==loc["record_path"]==selection["record_path"]
        assert record["original_record_lexeme_identity"]==loc["original_record_lexeme_identity"]==selection["original_record_lexeme_identity"]
        assert record["original_compact_record_pin"]==loc["record_JSON_stringify_identity"]==selection["original_record"]
        assert record["base64_ascii_pin"]==selection["encoded_string_identity"]
        assert record["base64_ascii_pin"]["sha256"]==loc["encoded_ascii_sha256"]
        assert record["base64_ascii_pin"]["bytes"]==loc["encoded_ascii_bytes"]
        assert joined["root_result"]==sealed["result"] and joined["root_start"]==sealed["start"]
        assert joined["raw_state"]=="ROOT_ONCE_ONLY_SEALED_NEVER_DECODE_AGAIN"
        assert joined["expected_raw"]==expected and joined["original_prefix"]==loc["original_prefix"]
        assert joined["original_path"]==loc["record_path"]
        assert final_target["Root_once_only_raw_members"][kind]=={
            "index":member_index,"owner":"/root","start":sealed["start"],"result":sealed["result"],
            "actual":expected,"original_prefix":loc["original_prefix"],"record_path":loc["record_path"]}
        assert row[kind+"_input_path"]=="accepted_inputs/"+row[kind]
        assert selection["destination"]==row[kind] and selection["record_path"]=="gate/payload/"+row[kind]
        accepted[kind]=expected
    assert row["original_encoded_transport"]==binding["bounded_transport"]==authority["bounded_transport"]
    assert row["original_encoded_copy"]==binding["packet"]==authority["encoded_copy"]
    assert row["restoration_preparation"]=={"new_compilation":False,"new_replay":False,"raw_redecoded_by_preparer":False,
        "old_source_reviews_repeated":False,"root_admission_only":True,"encoded_record_values_preserved":True}
    return accepted


def collect_previous200_members(manifest,registry,get):
    INPUT_PAIRS, INPUT_MEMBERS, TOTAL_RAW_MEMBER_BYTES, MAX_DECODED_BYTES = 200, 400, 161569331, 161569331
    """Restore the exact old195 union and append only the five canonical original R17 pairs."""
    baseline=manifest["baseline195"];authority=manifest["history17_original_authority"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    previous_review=json.loads(get(baseline["complete_restoration_review"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_review=json.loads(get(manifest["independent_input_union_review"]))
    root_union=json.loads(get(manifest["current_input_union_root_binding"]))
    union_author=json.loads(get(manifest["current_input_union_author_intake"]))
    sourcecut_review=json.loads(get(manifest["source_cut"]["independent_source_cut_review"]))
    assert previous_manifest["schema"]=="p196.actual196-a0-history195.restoration-manifest.v1"
    assert previous_manifest["input_pairs"]==195 and previous_manifest["input_members"]==390
    assert previous_manifest["input_raw_bytes"]==baseline["old_raw_bytes"]==158234024
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:555]
    assert previous_manifest["limits"]["exact_unique_fetch_blobs"]==baseline["old_fetches"]==555
    assert previous_manifest["limits"]["total_exact_fetch_bytes"]==baseline["old_fetch_bytes"]==115768143
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:59]
    assert baseline["old_original_pairs"]==59 and previous_manifest["topological_order"]==manifest["topological_order"][:195]
    assert previous_manifest["base136"]==manifest["base136"] and previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert all(baseline[key] is True for key in ("all195_registry_metadata_records_and_order_preserved",
        "all322_project_edges_and_order_preserved","all555_fetch_identities_and_order_preserved","all59_original_pair_bindings_preserved"))
    assert previous_review["schema"]=="p196.R17.Root-complete-independent-restoration195-review.v1"
    assert previous_review["reviewer"]=="/root" and previous_review["status"]=="COMPLETE_PASS3624_DATA_PLUS16_SOURCE_API_SCOPE"
    assert previous_review["current"]["helper"]==baseline["helper"] and previous_review["current"]["manifest"]==baseline["manifest"]
    assert previous_review["current"]["API"]==baseline["complete_restoration_API"]
    assert previous_review["counts"]["total"]==3640 and previous_review["counts"]["failed"]==0
    assert previous_review["findings"]==previous_review["candidate_changes"]==[]
    assert previous_registry["schema"]=="P196_ACCEPTED_195_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT195_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==195
    assert registry["base195_registry"]==metadata["original195_registry"]==baseline["registry"]
    assert metadata["original195_metadata"]==baseline["module_map"]
    assert metadata["original195_union_review"]==baseline["complete_independent_union_review"]
    assert metadata["original195_root_adoption"]==registry["original195_root_adoption"]==baseline["final_union_binding"]
    assert registry["pairs"][:195]==previous_registry["pairs"]
    assert registry["all195_original_records_and_order_unchanged"] is True
    assert metadata["all195_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all322_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:195]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:322]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_200_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT200_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":200,"members":400,"raw_member_bytes":161569331,
        "source_bytes":3013683,"object_bytes":158555648,"base_pairs":195,"base_members":390,
        "base_raw_bytes":158234024,"added_pairs":5,"added_members":10,"added_raw_bytes":3335307,"accepted_project_edges":331}
    names=authority["names"]
    assert len(names)==5 and names==metadata["only_added_modules"]==registry["only_added_modules"]
    assert names==[pair["module"] for pair in registry["pairs"][195:]]
    assert union_review["schema"]=="P196_HISTORY18_FIXED200_ORBIT_COMPLETE_INDEPENDENT_REVIEW_V1"
    assert union_review["status"]=="COMPLETE_INDEPENDENT_PASS_FIXED200_INPUT_UNION"
    assert union_review["reviewer"]=="/root/orbit_route" and union_review["author_of_candidate"]=="/root/construction"
    assert union_review["current_registry"]==pin_identity158(manifest["registry"])
    assert union_review["current_metadata"]==manifest["module_map"]
    assert union_review["counts"]["independent_DATA"]==7621 and union_review["counts"]["scope_dispositions"]==16
    assert union_review["counts"]["total_review"]==7637 and union_review["counts"]["standalone_failed"]==0
    assert union_review["candidate_findings"]==union_review["candidate_changes"]==0
    contract=union_review["complete_approved_union_contract"]
    assert contract["current_registry"]==pin_identity158(manifest["registry"]) and contract["current_metadata"]==manifest["module_map"]
    assert contract["exact_added_modules"]==names and all(value is True for value in contract["preservation"].values())
    assert contract["baseline195"]=={"registry":baseline["registry"],"metadata":baseline["module_map"],
        "complete_independent_review":baseline["complete_independent_union_review"],"Root_adoption":baseline["final_union_binding"]}
    assert contract["original_canonical_admission"]==authority["root_admission"]
    assert contract["original_metadata_review"]==authority["metadata_review"]
    assert contract["final_original_metadata_and_raw_join"]==authority["final_metadata_raw_join"]
    assert contract["final_joined_target_bindings"]==authority["final_target_bindings"]
    assert contract["closed_raw_seal"]==authority["raw_seal"]
    assert contract["original_opaque_copy"]==authority["encoded_copy"] and contract["original_opaque_transport"]==authority["bounded_transport"]
    assert contract["complete_original_member_bindings"]==authority["member_binding_table"]
    assert root_union["schema"]=="P196_HISTORY18_FIXED200_ROOT_ADOPTION_V1"
    assert root_union["status"]=="ADOPTED_FIXED200_ORIGINAL_CANONICAL_INPUT_UNION" and root_union["owner"]=="/root"
    assert root_union["registry"]==pin_identity158(manifest["registry"]) and root_union["metadata"]==manifest["module_map"]
    assert root_union["independent_union_review"]==manifest["independent_input_union_review"]==manifest["current_input_union_peer_binding"]
    assert root_union["previous195_registry"]==baseline["registry"] and root_union["previous195_metadata"]==baseline["module_map"]
    assert root_union["original_canonical_admission"]==authority["root_admission"] and root_union["original_raw_seal"]==authority["raw_seal"]
    assert root_union["counts"]=={"pairs":200,"members":400,"raw_bytes":161569331,"source_bytes":3013683,
        "object_bytes":158555648,"project_edges":331,"newly_materialized_original_pairs":5,"new_proof_admissions":0,
        "root_binding_checks":1450,"failed_checks":0}
    assert len(root_union["checks"])==1450 and all(check["pass"] is True for check in root_union["checks"])
    assert root_union["unknown_mathematics_preserved_modules"]==authority["unknown_full_mathematical_authorities"]
    assert all(root_union[key]==0 for key in ("proof_invocations","raw_decodes","accepted_proof_rebuilds","original_reruns","source_changes","ref_mutations"))
    assert root_union["activation"] is False and root_union["actual196_resolved"] is False
    assert union_author["schema"]=="P196_HISTORY18_FIXED200_AUTHOR_INTAKE_V1" and union_author["author"]=="/root/construction"
    assert union_author["status"]=="COMPLETE_AUTHOR_DATA_PACKAGE_ROOT_REVIEW_PENDING"
    assert union_author["current_registry"]==pin_identity158(manifest["registry"]) and union_author["current_metadata"]==manifest["module_map"]
    assert union_review["author_intake"]==manifest["current_input_union_author_intake"]
    assert union_author["current_author_audit"]==manifest["current_input_union_author_audit"]
    assert union_author["canonical_original_admission"]==authority["root_admission"]
    assert union_author["closed_original_raw_seal"]==authority["raw_seal"] and union_author["only_added_modules"]==names
    assert sourcecut_review["status"]=="PASS_COMPLETE_CURRENT_SOURCE_SELECTION_CUT_REVIEW" and sourcecut_review["reviewer"]=="/root"
    assert sourcecut_review["current_registry"]==pin_identity158(manifest["registry"]) and sourcecut_review["current_metadata"]==manifest["module_map"]
    assert sourcecut_review["current_fixed200_independent_review"]==manifest["independent_input_union_review"]
    assert sourcecut_review["separate_Root_adoption"]==manifest["current_input_union_root_binding"]
    assert sourcecut_review["current_cut"]==manifest["source_cut"]["current_source_cut"]
    assert sourcecut_review["current_selection"]==manifest["source_cut"]["current_selection"]
    assert sourcecut_review["counts"]["total"]==1923 and sourcecut_review["counts"]["targets"]==40
    assert sourcecut_review["counts"]["prints"]==99 and sourcecut_review["counts"]["source_bytes"]==1788810
    assert sourcecut_review["candidate_findings"]==[] and sourcecut_review["candidate_changes"]==0
    assert sourcecut_review["raw_decodes"]==sourcecut_review["proof_invocations"]==0 and sourcecut_review["activation"] is False
    assert len(manifest["added_original_pairs"])==64 and len(manifest["fetch_catalog"])==580
    assert TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==161569331
    assert MAX_FETCH_BYTES==2097152 and MAX_RECORD_BYTES==67108864
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    document=json.loads(get(authority["original_target_bindings"]))
    final_review=json.loads(get(authority["final_metadata_raw_join"]))
    final_document=json.loads(get(authority["final_target_bindings"]))
    raw=json.loads(get(authority["raw_seal"]));raw_manifest=json.loads(get(authority["raw_manifest"]))
    assert admission["schema"]=="p196.R17.root-original-five-pair-canonical-admission.v1"
    assert admission["status"]=="ACCEPTED_ORIGINAL_FIVE_PAIRS_NO_REBUILD" and admission["owner"]=="/root"
    assert admission["original_run"]==authority["original_run"] and admission["counts"]==authority["canonical_counts"]
    assert admission["metadata_review"]==authority["metadata_review"] and admission["complete_target_bindings"]==authority["original_target_bindings"]
    assert admission["final_independent_join"]==authority["final_metadata_raw_join"] and admission["final_joined_bindings"]==authority["final_target_bindings"]
    assert admission["raw_authority"]==authority["raw_seal"]
    assert admission["input195_registry"]==baseline["registry"] and admission["input195_metadata"]==baseline["module_map"]
    assert len(admission["checks"])==2114 and all(check["pass"] is True for check in admission["checks"])
    assert [row["module"] for row in admission["accepted_pairs"]]==names
    assert len(admission["failed_modules"])==2 and len(admission["blocked_modules"])==38
    assert admission["original_failure_unchanged"] is True and admission["unknown_inherited_full_math_authority_preserved"] is True
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==admission["original_run_repeated"]==0
    assert review["schema"]=="p196.actual196.history17.complete-independent-original-metadata-review.v1"
    assert review["status"]=="COMPLETE_PASS27297_ORIGINAL_METADATA_ROOT_RAW_AND_CANONICAL_PENDING"
    assert review["reviewer"]=="/root/cap_analysis" and review["counts"]==authority["metadata_review_counts"]
    assert review["counts"]["failed"]==0 and review["counts"]["total"]==27297
    assert review["full_metadata_ready_target_bindings"]==authority["original_target_bindings"]
    assert review["unknown_full_mathematical_authorities"]==authority["unknown_full_mathematical_authorities"]
    assert review["findings"]==review["candidate_changes"]==[]
    assert document["schema"]=="p196.actual196.history17.original-five-pair-independent-bindings.v1"
    assert document["reviewer"]=="/root/cap_analysis" and document["original_whole_run_status"]=="failure"
    assert document["completed_targets"]==list(document["targets"])==names
    assert document["original_failed_targets"]==admission["failed_modules"]
    assert document["groups"]==authority["original_groups"]
    assert document["final_canonical_admission_ready"] is False and document["Root_raw_authority"]["seal"] is None
    assert raw["schema"]=="p196.R17.root-once-only-raw-seal.v1"
    assert raw["status"]=="CLOSED_COMPLETE_ORIGINAL_RAW_IDENTITIES_MATCH" and raw["owner"]=="/root"
    assert raw["all_ten_members_complete"] is True and raw["further_original_decoding_forbidden"] is True
    assert raw["totals"]==authority["raw_counts"]=={"pairs":5,"members":10,"source_bytes":107723,"object_bytes":3227584,
        "raw_bytes":3335307,"base64_calls":10,"zlib_decodes":10,"raw_identity_checks":30,"failed_checks":0}
    assert raw["manifest"]==authority["raw_manifest"] and raw["metadata_review"]==authority["metadata_review"]
    assert raw["complete_target_bindings"]==authority["original_target_bindings"]
    assert len(raw["members"])==len(raw_manifest)==10
    assert raw["prior_raw_redecodes"]==raw["failed_or_blocked_raw_decodes"]==raw["proof_invocations"]==0
    assert final_review["schema"]=="p196.r17.final-independent-metadata-raw-join.v1"
    assert final_review["status"]=="COMPLETE_ORIGINAL_METADATA_ROOT_RAW_JOIN_ROOT_CANONICAL_PENDING"
    assert final_review["reviewer"]=="/root/cap_analysis" and final_review["counts"]==authority["final_join_counts"]
    assert final_review["counts"]["combined_total"]==28186 and final_review["counts"]["failed"]==0
    assert final_review["original_complete_metadata_review"]==authority["metadata_review"]
    assert final_review["original_complete_metadata_target_bindings"]==authority["original_target_bindings"]
    assert final_review["full_final_admission_ready_target_bindings"]==authority["final_target_bindings"]
    assert final_review["unknown_full_mathematical_authorities"]==authority["unknown_full_mathematical_authorities"]
    assert final_review["all_original_members_closed_no_further_decoding"] is True
    assert final_review["current_canonical_admission"] is False and final_review["full_binding_reversal_exact"] is True
    assert all(final_review[key]==0 for key in ("raw_decodes","encoded_member_reads","object_body_fetches",
        "proof_invocations","native_probes","inverse_queries","original_reruns","branch_or_ref_mutations"))
    assert final_document["schema"]=="p196.actual196.history17.final-five-pair-independent-bindings.v1"
    assert final_document["original_complete_metadata_review"]==authority["metadata_review"]
    assert final_document["original_complete_metadata_target_bindings"]==authority["original_target_bindings"]
    assert final_document["final_canonical_admission_ready"] is True and final_document["all_original_members_closed_no_further_decoding"] is True
    assert final_document["original_metadata_root_fields"]=={"schema":document["schema"],"Root_raw_authority":document["Root_raw_authority"],"final_canonical_admission_ready":False}
    assert all(final_document[key]==value for key,value in document.items() if key not in ("schema","Root_raw_authority","final_canonical_admission_ready","targets"))
    for current in (review,document,final_review,final_document,raw):
        assert current["source_commit"]==authority["source_commit"] and current["terminal_commit"]==authority["terminal_commit"]
        assert current["run"]==authority["run"] and current["attempt"]==1
    final_raw=final_document["Root_raw_authority"]
    assert final_raw==final_review["Root_raw_authority"] and final_raw["seal"]==authority["raw_seal"]
    assert final_raw["owner"]=="/root" and final_raw["status"]==raw["status"]
    assert final_raw["counts"]==raw["totals"] and final_raw["members"]==raw["members"]
    for key in ("intent","manifest","complete_helpers","unchanged_codec"):
        assert final_raw[key]==raw[key]
    files,transport,record_document=read_history17_original_copy(authority,manifest,get)
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous195_members(previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==390 and len(original_verification)==59
    assert sum(map(len,bodies.values()))==158234024
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS==400 and set(base_expected)<=set(expected)
    assert all(expected[path]==value for path,value in base_expected.items())
    for position,binding in enumerate(manifest["added_original_pairs"][59:]):
        assert binding["family"]=="history17" and binding["authority_index"]==position
        name=binding["module"];row=metadata["modules"][name];target=document["targets"][name];final_target=final_document["targets"][name]
        accepted=validate_history17_original_authority(binding,row,admission,raw,raw_manifest,target,final_target,authority)
        receipt_pin=authority["original_target_receipts"][position]
        assert receipt_pin["module"]==name and pin_identity158(receipt_pin)==binding["original_target_receipt"]
        assert json.loads(get(receipt_pin))==target["complete_original_target_receipt"]
        assert binding["registry_pair"]==module_bindings[name]
        assert binding["preparation_raw_decode"] is False and binding["original_whole_run_conclusion"]=="failure"
        assert binding["original_input_scope"]==authority["original_input_scope"]=={"pairs":195,"members":390,"raw_bytes":158234024}
        for kind in ("source","object"):
            selected=binding["record_bindings"][kind];rel=selected["destination"];safe(rel)
            encoded=files[selected["record_path"]]
            assert selected["raw"]==accepted[kind] and selected["raw_decodes_by_preparer"]==0
            assert sum(map(len,bodies.values()))+encoded["bytes"]<=MAX_DECODED_BYTES
            body=check_pin(bounded_decode(encoded,"zlib+base64"),accepted[kind])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            bodies[rel]=body;pins[rel]=accepted[kind]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        accepted_imports=row["original_accepted_import_bindings"];same_run_imports=row["original_same_run_import_bindings"]
        assert same_run_imports==row["original_same_run_dependency_bindings"]==[]
        assert all(dependency in previous_metadata["modules"] for dependency in imports)
        assert [item["module"] for item in accepted_imports]==imports
        for observed in accepted_imports:
            prior=previous_metadata["modules"][observed["module"]]
            assert observed["source_sha256"]==prior["source_sha256"] and observed["object_sha256"]==prior["object_sha256"]
        dependency=target["completed_dependency_scope"]
        assert dependency["accepted_input_count"]==195 and dependency["accepted_input_member_count"]==390
        assert dependency["accepted_input_raw_bytes"]==158234024 and dependency["direct_imports"]==imports
        assert dependency["topological_order"]==[item["module"] for item in dependency["full_current_input_identity_bindings"]]
        assert len(dependency["topological_order"])==len(set(dependency["topological_order"]))==dependency["used_accepted_count"]
        assert dependency["no_pending_predecessor_required"] is True
        for observed in dependency["full_current_input_identity_bindings"]:
            prior=previous_metadata["modules"][observed["module"]]
            assert observed["imports"]==prior["imports"] and observed["original_and_payload_identities_equal"] is True
            for kind in ("source","object"):
                assert observed[kind]["sha256"]==prior[kind+"_sha256"] and observed[kind]["bytes"]==prior[kind+"_bytes"]
                assert observed[kind]["original_mode"]==observed[kind]["payload_mode"]==292
        assert dependency["completed_predecessors"]==row["original_same_run_predecessors"]
        assert dependency["predecessor_objects"]==row["original_predecessor_objects"]
        assert dependency["same_group_prefix_object_map_is_preserved_without_claiming_all_are_direct_imports"] is True
        expected_predecessors=[earlier["module"] for earlier in manifest["added_original_pairs"][59:59+position]
            if earlier["original_group"]==binding["original_group"]]
        assert row["original_same_run_predecessors"]==expected_predecessors
        assert list(row["original_predecessor_objects"])==expected_predecessors
        for predecessor,object_sha in row["original_predecessor_objects"].items():
            rel="lib/"+predecessor.replace(".","/")+".olean"
            assert rel in bodies and pins[rel]["sha256"]==digest(bodies[rel])==object_sha
        original_verification.append({"module":name,"original_admission":authority["root_admission"],
            "original_complete_prefix":binding["original_prefix"],"original_encoded_copy":authority["encoded_copy"],
            "original_bounded_transport":authority["bounded_transport"],"original_raw_authority":authority["raw_seal"],
            "original_metadata_review":authority["metadata_review"],"original_target_binding":authority["original_target_bindings"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],"both_original_raw_identities_verified":True,
            "original_record_values_and_base64_strings_preserved":True,"original_overall_run_conclusion":"failure",
            "original_accepted_input_pairs":195,"same_run_imports":same_run_imports,
            "same_group_completed_predecessors":row["original_same_run_predecessors"],"same_group_prefix_object_map":row["original_predecessor_objects"],
            "full_inherited_mathematical_authority":row["full_mathematical_authority"],"inherited_mathematical_review":row["inherited_mathematical_review"],
            "canonical_object_standalone_git_publication_claimed":False,"original_target_object_standalone_git_publication_claimed":True,
            "final_metadata_raw_join":authority["final_metadata_raw_join"],"final_target_bindings":authority["final_target_bindings"],
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS==400
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==161569331
    assert len(original_verification)==64
    modules=metadata["modules"];order=manifest["topological_order"];position={name:i for i,name in enumerate(order)}
    assert len(modules)==len(position)==INPUT_PAIRS==200 and set(modules)==set(module_bindings)
    edges=[]
    for name in order:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel]) and row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==331 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==3013683
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==158555648
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_history19_original_copy(authority,manifest,get):
    """Compare exact bounded original encoded text without decoding any member."""
    transport=json.loads(get(authority["bounded_transport"]))
    records=json.loads(get(authority["member_binding_table"]))
    assert transport["schema"]=="P196_HISTORY19_ORIGINAL_FOUR_PAIR_OPAQUE_TRANSPORT_V1"
    assert transport["status"]=="BOUNDED_EXACT_UTF8_TEXT_NO_RAW_DECODE"
    assert transport["author"]=="/root/orbit_route"
    assert {key:value for key,value in transport.items() if key!="records"}==authority["transport_header"]
    assert records["schema"]=="P196_HISTORY20_FIXED204_COMPLETE_ORIGINAL_MEMBER_BINDINGS_V1"
    assert records["records"]==transport["records"] and len(records["records"])==8
    assert records["canonical_admission"]==transport["canonical_admission"]==authority["root_admission"]
    assert records["logical_copy"]==transport["logical_copy"]==authority["encoded_copy"]
    assert records["bounded_transport"]==authority["bounded_transport"]
    assert records["all_original_lexemes_and_encoded_ASCII_unchanged"] is True
    assert records["no_raw_decode"] is True
    assert transport["original_metadata_review"]==authority["metadata_review"]
    assert transport["original_raw_seal"]==authority["raw_seal"] and transport["original_raw_manifest"]==authority["raw_manifest"]
    assert transport["logical_copy_standalone_git_publication_claimed"] is False
    assert transport["logical_copy_not_a_fetch_target"] is True
    assert transport["raw_decodes"]==transport["accepted_rebuilds"]==transport["original_reruns"]==0
    assert transport["maximum_runtime_fetch_bytes"]==MAX_FETCH_BYTES==2097152
    parts=transport["parts"]
    assert len(parts)==manifest["limits"]["history19_exact_copy_parts"]==2
    assert [pin_identity158(part) for part in parts]==authority["copy_parts"]
    assert [part["ordinal"] for part in parts]==list(range(2))
    assert parts[0]["start_utf16"]==0
    assert parts[0]["end_utf16_exclusive"]==parts[1]["start_utf16"]
    assert parts[-1]["end_utf16_exclusive"]==authority["encoded_copy"]["bytes"]
    assert all(part["end_utf16_exclusive"]-part["start_utf16"]==part["bytes"] for part in parts)
    assert all(0<part["bytes"]<=manifest["limits"]["history19_maximum_copy_part_bytes"]<=MAX_FETCH_BYTES for part in parts)
    copy_bytes=b"".join(get(part) for part in parts)
    check_pin(copy_bytes,authority["encoded_copy"])
    copy_text=copy_bytes.decode("ascii")
    assert len(copy_text)==manifest["limits"]["history19_encoded_copy_bytes"]==1990380
    copy=json.loads(copy_text)
    assert copy["schema"]=="P196_HISTORY19_ORIGINAL_FOUR_PAIR_OPAQUE_COPY_V1"
    assert copy["status"]=="UNCHANGED_ORIGINAL_JSON_LEXEMES_CLOSED_RAW_AUTHORITY"
    assert copy["author"]=="/root/orbit_route" and copy["canonical_admission"]==authority["root_admission"]
    assert copy["closed_raw_seal"]==authority["raw_seal"]
    assert copy["original_run"]==authority["run"]==52227805398 and copy["original_attempt"]==1
    assert copy["raw_decodes"]==0 and copy["actual196_resolved"] is False
    assert copy["counts"]==transport["counts"]==records["counts"]==authority["opaque_counts"]
    assert copy["counts"]["pairs"]==4 and copy["counts"]["members"]==8 and copy["counts"]["raw_bytes"]==4552137
    added=manifest["added_original_pairs"][64:]
    assert len(added)==4 and [item["module"] for item in added]==authority["names"]
    assert [item["group"] for item in copy["groups"]]==list(authority["original_prefixes"])==["a0","b"]
    files={}
    for copied_group in copy["groups"]:
        group=copied_group["group"];pin=authority["original_prefixes"][group]
        assert pin["bytes"]<=manifest["limits"]["history19_maximum_original_prefix_bytes"]<=MAX_FETCH_BYTES
        prefix_text=get(pin).decode("ascii");prefix=json.loads(prefix_text)
        assert copied_group["original_packet"]==pin
        assert prefix["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
        assert prefix["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
        assert prefix["group"]==group and prefix["source_commit"]==authority["source_commit"]
        assert prefix["run_id"]==str(authority["run"]) and prefix["run_attempt"]=="1"
        assert prefix["original_master_status"]=="failed" and prefix["original_process_returncode"]==1
        assert prefix["accepted_input_count"]==200 and prefix["accepted_dependency_payloads_embedded"] is False
        assert prefix["acceptance_claimed"] is False and prefix["original_master_was_not_rewritten"] is True
        assert prefix["terminal_or_missing_outcomes_were_not_synthesized"] is True and prefix["unaccepted_object_inventory"]=={}
        selected=[item for item in added if item["original_group"]==group]
        names=[item["module"] for item in selected]
        assert names==prefix["captured_complete_targets"]==prefix["original_completed_targets"]
        assert names==authority["original_groups"][group]["completed"]
        assert len(names)=={"a0":1,"b":3}[group]
        assert [pair["module"] for pair in prefix["captured_complete_pairs"]]==names
        assert prefix["original_blocked_targets"]==authority["original_groups"][group]["blocked"]
        assert len(prefix["original_blocked_targets"])=={"a0":11,"b":23}[group]
        assert prefix["captured_endpoint_count"]=={"a0":3,"b":8}[group]
        paths=[item["record_bindings"][kind]["original_member_path"] for item in selected for kind in ("source","object")]
        assert list(copied_group["files"])==paths
        for binding,pair in zip(selected,prefix["captured_complete_pairs"]):
            row=binding["accepted_metadata_record"]
            assert pair["module"]==binding["module"] and pair["index"]==binding["original_group_index"]
            assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
            assert pair["receipt_sha256"]==binding["original_target_receipt"]["sha256"]
            assert pair["endpoints"]==row["endpoints"] and pair["axioms"]==row["axioms"]
            assert pair["receipt_path"]=="gate/target-"+str(pair["index"])+".json"
            assert len(pair["stages"])==3
            for stage,original in zip(pair["stages"],row["original_execution"]["stages"]):
                assert stage["name"]==original["name"] and stage["exit_code"]==original["exit_code"]==0
                assert stage["receipt_sha256"]==original["receipt"]["sha256"]
                assert stage["log_sha256"]==original["log"]["sha256"]
            for kind in ("source","object"):
                item=binding["record_bindings"][kind];path=item["original_member_path"]
                record=copied_group["files"][path]
                rec=records["records"][2*binding["authority_index"]+(0 if kind=="source" else 1)]
                assert item==rec and item["module"]==binding["module"] and item["kind"]==kind
                assert record==prefix["files"][path] and pair[kind+"_path"]==path
                assert item["original_packet"]==pin and item["original_group"]==group
                loc=item["original_record_range_utf16"]
                assert 0<=loc["start"]<loc["end_exclusive"]<=len(prefix_text)
                assert 0<=item["copied_lexeme_start_utf16"]<item["copied_lexeme_end_utf16_exclusive"]<=len(copy_text)
                original_text=prefix_text[loc["start"]:loc["end_exclusive"]]
                copied_text=copy_text[item["copied_lexeme_start_utf16"]:item["copied_lexeme_end_utf16_exclusive"]]
                assert copied_text==original_text and json.loads(original_text)==record
                assert len(original_text)<=manifest["limits"]["history19_maximum_original_record_text_bytes"]
                check_pin(original_text.encode("ascii"),item["original_record_lexeme_identity"])
                assert item["source_or_object_decoded"] is False and item["original_encoded_value_unchanged"] is True
                assert set(record)=={"bytes","sha256","encoding","data"} and record["encoding"]=="zlib+base64"
                assert type(record["bytes"]) is int and 0<record["bytes"]<=MAX_RECORD_BYTES
                assert record["bytes"]==item["raw_identity"]["bytes"] and record["sha256"]==item["raw_identity"]["sha256"]
                assert type(record["data"]) is str and len(record["data"])==item["encoded_ASCII_identity"]["bytes"]
                assert len(record["data"])<=manifest["limits"]["history19_maximum_base64_characters"]
                check_pin(record["data"].encode("ascii"),item["encoded_ASCII_identity"])
                check_pin(json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8"),item["original_compact_record_identity"])
                assert path not in files
                files[path]=record
    assert len(files)==8 and sum(record["bytes"] for record in files.values())==4552137
    return files,transport,records

def validate_history19_original_authority(binding,row,admission,raw,raw_manifest,eligible,observed,authority,previous_metadata,masters,get):
    """Join the complete immutable original contract, receipts, canonical row and closed raw seal."""
    name=binding["module"];position=binding["authority_index"]
    assert name==authority["names"][position] and row==admission["module_records"][name]==binding["accepted_metadata_record"]
    assert row["module"]==eligible["module"]==observed["module"]==name
    assert eligible["status"]==observed["status"]=="ORIGINAL_COMPLETE_METADATA_VERIFIED_RAW_PENDING"
    assert eligible["group"]==observed["group"]==binding["original_group"]
    assert eligible["index"]==observed["index"]==binding["original_group_index"]
    assert all(eligible[key]==value for key,value in observed.items())
    assert row["status"]=="ORIGINAL_STRICT_COMPILATION_KERNEL_REPLAY_AND_AXIOM_AUDIT_VERIFIED"
    assert row["new_compilation"] is False and row["canonical_at_this_stage"] is True and row["actual196_resolved"] is False
    assert row["object_standalone_git_publication_claimed"] is False
    assert row["original_source_contract"]==eligible["whole_original_contract"]
    assert row["original_source_contract_identity"]==eligible["whole_original_contract_identity"]
    contract=row["original_source_contract"]
    check_pin(json.dumps(contract,ensure_ascii=False,separators=(",",":")).encode("utf-8"),row["original_source_contract_identity"])
    assert row["current_source_binding"]==eligible["current_source_binding"]
    assert row["inherited_mathematical_review"]==eligible["inherited_mathematical_review"]
    assert eligible["whole_source_mathematical_authority_promoted"] is False
    assert row["inherited_whole_source_mathematical_authority_unknown"]==(name in authority["unknown_full_mathematical_authorities"])
    assert row["source_review_scope"]=="EXACT_ORIGINAL_SOURCE_CONTRACT_AND_INHERITED_MATHEMATICAL_REVIEW_PRESERVED"
    source={"blob":row["source_blob"],"sha256":row["source_sha256"],"bytes":row["source_bytes"]}
    obj={"blob":row["object_git_blob_sha1_computed"],"sha256":row["object_sha256"],"bytes":row["object_bytes"]}
    assert pin_identity158(eligible["source"])==source
    assert pin_identity158(row["current_source_binding"]["source"])==source
    assert eligible["object_expected"]=={"sha256":obj["sha256"],"bytes":obj["bytes"]}
    assert contract["module"]==name and contract["imports"]==row["imports"]
    assert contract["source_blob"]==source["blob"] and contract["source_sha256"]==source["sha256"] and contract["source_bytes"]==source["bytes"]
    assert contract["source"]==row["source"] and contract["object"]==row["object"]
    assert row["source"]=="sources/"+name.replace(".","/")+".lean"
    assert row["object"]=="lib/"+name.replace(".","/")+".olean"
    assert row["source_input_path"]=="accepted_inputs/"+row["source"]
    assert row["object_input_path"]=="accepted_inputs/"+row["object"]
    assert contract["endpoints"]==eligible["original_endpoints"]==row["endpoints"]
    assert eligible["original_axioms"]==row["axioms"]
    assert list(row["axioms"])==row["endpoints"] and len(row["endpoints"])==len(set(row["endpoints"]))
    assert all(isinstance(value,list) and all(isinstance(item,str) for item in value)
        and len(value)==len(set(value)) and set(value)<={"propext","Classical.choice","Quot.sound"}
        for value in row["axioms"].values())
    execution=row["original_execution"]
    assert execution["source_commit"]==authority["source_commit"] and execution["terminal_commit"]==authority["terminal_commit"]
    assert execution["run_id"]==authority["run"] and execution["run_attempt"]==1
    assert execution["group"]==binding["original_group"] and execution["index"]==binding["original_group_index"]
    assert execution["whole_run_conclusion"]==binding["original_whole_run_conclusion"]=="failure"
    assert eligible["original_target_receipt"]==binding["original_target_receipt"]==execution["target_receipt"]
    assert eligible["strict_original_report"]==authority["original_masters"][binding["original_group"]]
    receipt=json.loads(get(binding["original_target_receipt"]))
    master=masters[binding["original_group"]]
    assert receipt==master["targets"][name]
    assert receipt["module"]==name and receipt["status"]=="passed" and receipt["stage"]=="complete"
    assert receipt["source_sha256"]==source["sha256"] and receipt["object_sha256"]==obj["sha256"]
    assert receipt["source"].endswith("/payload/"+row["source"]) and receipt["object"].endswith("/payload/"+row["object"])
    assert receipt["endpoints"]==row["endpoints"] and receipt["axioms"]==receipt["build_axioms"]==row["axioms"]
    assert all(receipt[key] is True for key in ("object_unchanged_after_replay","source_unchanged",
        "object_unchanged","strict_object_and_replayed_object_identical"))
    assert eligible["stage_bindings"]==execution["stages"] and len(execution["stages"])==3
    for stage,key,prefix in zip(execution["stages"],("build","replay","endpoint_audit"),
            ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")):
        assert stage["name"]==prefix+str(binding["original_group_index"]) and stage["exit_code"]==0
        assert stage["original_runtime"] is True
        action=json.loads(get(stage["receipt"]))
        assert action==receipt[key] and action in master["actions"]
        assert action["status"]=="passed" and action["exit_code"]==0 and action["wall_timeout"] is False
        assert action["name"]==stage["name"] and action["command"]==stage["command"]
        assert action["log_sha256"]==stage["log"]["sha256"]
        assert action["cpu_affinity"]==[0] and action["LEAN_NUM_THREADS"]=="1"
        assert action["cpu_limit_seconds"]==1200 and action["wall_limit_seconds"]==1210
        assert action["address_space_limit_bytes"]==8589934592
        if key=="replay":
            assert action["command"][-1]==name and action["command"][0].endswith("/lean4checker")
        else:
            assert "-j1" in action["command"] and "-DwarningAsError=true" in action["command"]
            assert action["command"][0].endswith("/lean")
        if key=="build":
            assert action["command"][-1]==receipt["source"] and action["command"][-2]==receipt["object"]
    expected_predecessors=[prior for prior in authority["names"][:position]
        if admission["module_records"][prior]["original_execution"]["group"]==binding["original_group"]]
    assert receipt["completed_predecessors"]==expected_predecessors
    assert list(receipt["predecessor_objects"])==expected_predecessors
    assert all(receipt["predecessor_objects"][prior]==admission["module_records"][prior]["object_sha256"] for prior in expected_predecessors)
    assert row["direct_import_bindings"]==eligible["direct_import_bindings"]
    assert [item["module"] for item in row["direct_import_bindings"]]==row["imports"]
    for imported in row["direct_import_bindings"]:
        prior=previous_metadata["modules"][imported["module"]]
        assert imported["authority"]=="FIXED200_PREEXISTING_ACCEPTED_INPUT"
        assert imported["metadata"]==authority["original_input_metadata"]
        assert imported["source_sha256"]==prior["source_sha256"] and imported["object_sha256"]==prior["object_sha256"]
        check_pin(json.dumps(prior,ensure_ascii=False,separators=(",",":")).encode("utf-8"),imported["whole_record_identity"])
    raw_authority=row["raw_authority"]
    assert raw_authority["seal"]==authority["raw_seal"]
    assert eligible["raw_member_ids"]==[binding["record_bindings"][kind]["id"] for kind in ("source","object")]
    for kind,wanted in (("source",source),("object",obj)):
        selected=binding["record_bindings"][kind]
        member_index=2*position+(0 if kind=="source" else 1)
        sealed=raw["members"][member_index];original=raw_manifest["members"][member_index]
        assert sealed["index"]==original["index"]==member_index
        assert sealed["member_id"]==original["id"]==selected["id"]
        assert sealed["module"]==original["module"]==name and sealed["kind"]==original["kind"]==kind
        assert sealed["one_original_decode"] is True and sealed["unchanged_original_encoded_record"] is True
        assert sealed["actual"]==selected["raw_identity"]==wanted
        assert sealed["result"]==raw_authority[kind+"_result"]==selected["closed_raw_result"]
        assert sealed["start"]==selected["closed_raw_start"]
        assert raw_authority[kind+"_packet"]==original["packet_pin"]==selected["original_packet"]
        assert raw_authority[kind+"_member"]==original["member"]==selected["original_member_path"]
        assert original["expected_raw"]==selected["original_preverification_raw_expectation"]
        assert original["expected_raw"]["sha256"]==wanted["sha256"] and original["expected_raw"]["bytes"]==wanted["bytes"]
        assert original["expected_raw"]["blob"]==(wanted["blob"] if kind=="source" else None)
        assert original["base64_ascii_pin"]==selected["encoded_ASCII_identity"]
        assert original["original_compact_record_pin"]==selected["original_compact_record_identity"]
        assert selected["destination"]==row[kind] and selected["source_or_object_decoded"] is False
    return {"source":source,"object":obj,"receipt":receipt}

def collect_previous204_members(manifest,registry,get):
    INPUT_PAIRS, INPUT_MEMBERS, TOTAL_RAW_MEMBER_BYTES, MAX_DECODED_BYTES = 204, 408, 166121468, 166121468
    """Restore exact corrected200 and append only four canonical original History19 pairs."""
    baseline=manifest["baseline200"];authority=manifest["history19_original_authority"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    previous_review=json.loads(get(baseline["complete_restoration_review"]))
    repair_review=json.loads(get(baseline["current_allowed_axiom_subset_repair_review"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_author=json.loads(get(manifest["current_input_union_author_intake"]))
    union_audit=json.loads(get(manifest["current_input_union_author_audit"]))
    assert previous_manifest["schema"]=="p196.actual196-a0-history200.restoration-manifest.v1"
    assert previous_manifest["input_pairs"]==200 and previous_manifest["input_members"]==400
    assert previous_manifest["input_raw_bytes"]==baseline["old_raw_bytes"]==161569331
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:580]
    assert previous_manifest["limits"]["exact_unique_fetch_blobs"]==baseline["old_fetches"]==580
    assert previous_manifest["limits"]["total_exact_fetch_bytes"]==baseline["old_fetch_bytes"]==125308189
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:64]
    assert baseline["old_original_pairs"]==64 and previous_manifest["topological_order"]==manifest["topological_order"][:200]
    assert previous_manifest["base136"]==manifest["base136"] and previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert all(baseline[key] is True for key in ("all200_registry_metadata_records_and_order_preserved",
        "all331_project_edges_and_order_preserved","all580_fetch_identities_and_order_preserved","all64_original_pair_bindings_preserved"))
    assert previous_review["schema"]=="P196_HISTORY18_FIXED200_ORBIT_COMPLETE_INDEPENDENT_RESTORATION_REVIEW_V1"
    assert previous_review["status"]=="COMPLETE_PASS13023_SOURCE_API_MANIFEST_ORIGINAL_AUTHORITY"
    assert previous_review["reviewer"]=="/root/orbit_route" and previous_review["counts"]["total"]==13023
    assert previous_review["counts"]["failed"]==0 and previous_review["findings"]==[] and previous_review["candidate_changes"]==0
    assert previous_review["current"]["manifest"]==baseline["manifest"] and previous_review["current"]["registry"]==baseline["registry"]
    assert previous_review["current"]["metadata"]==baseline["module_map"]
    assert repair_review["schema"]=="p196.r19.cap-complete-independent-observed-axiom-subset-review.v1"
    assert repair_review["status"]=="COMPLETE_PASS564_ONE_ASSERTION_SOURCE_API_REPAIR_NO_CANDIDATE_CHANGES"
    assert repair_review["reviewer"]=="/root/cap_analysis" and repair_review["counts"]["total"]==564 and repair_review["counts"]["failed"]==0
    assert repair_review["current_helper"]==baseline["helper"] and repair_review["before_helper"]==previous_review["current"]["helper"]
    assert repair_review["current_complete_API"]==baseline["complete_restoration_API"]
    assert repair_review["closed_baseline_review_reused"]==baseline["complete_restoration_review"]
    assert repair_review["unchanged_manifest"]==baseline["manifest"] and repair_review["unchanged_registry"]==baseline["registry"]
    assert repair_review["unchanged_metadata"]==baseline["module_map"]
    assert repair_review["findings"]==repair_review["candidate_changes"]==[]
    assert previous_registry["schema"]=="P196_ACCEPTED_200_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT200_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==200
    assert registry["base200_registry"]==metadata["original200_registry"]==baseline["registry"]
    assert metadata["original200_metadata"]==baseline["module_map"]
    assert metadata["original200_union_review"]==registry["original200_union_review"]==baseline["complete_independent_union_review"]
    assert metadata["original200_root_adoption"]==registry["original200_root_adoption"]==baseline["final_union_binding"]
    assert registry["pairs"][:200]==previous_registry["pairs"]
    assert registry["all200_original_records_and_order_unchanged"] is True
    assert metadata["all200_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all331_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:200]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:331]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_204_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="EXACT_COMPLETE_ORIGINAL_RECORDS_RESTORATION_PREPARATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":204,"members":408,"raw_member_bytes":166121468,
        "source_bytes":3082428,"object_bytes":163039040,"base_pairs":200,"base_members":400,
        "base_raw_bytes":161569331,"added_pairs":4,"added_members":8,"added_raw_bytes":4552137,"accepted_project_edges":339}
    names=authority["names"]
    assert len(names)==4 and names==metadata["only_added_modules"]==registry["only_added_modules"]
    assert names==[pair["module"] for pair in registry["pairs"][200:]]
    union_review=json.loads(get(manifest["independent_input_union_review"]))
    root_union=json.loads(get(manifest["current_input_union_root_binding"]))
    assert union_review["schema"]=="P196_HISTORY20_ROOT_FIXED204_UNION_REVIEW_V1"
    assert union_review["status"]=="COMPLETE_INDEPENDENT_PASS2132_FIXED204_INPUT_UNION"
    assert union_review["reviewer"]=="/root" and union_review["author"]=="/root/orbit_route"
    assert union_review["current_registry"]==pin_identity158(manifest["registry"]) and union_review["current_metadata"]==manifest["module_map"]
    assert union_review["counts"]==metadata["counts"] and union_review["only_added_modules"]==names
    assert union_review["original_canonical_admission"]==authority["root_admission"] and union_review["original_closed_raw_authority"]==authority["raw_seal"]
    assert union_review["complete_opaque_transport"]==authority["bounded_transport"] and union_review["logical_copy"]==authority["encoded_copy"]
    assert union_review["logical_copy_standalone_fetch_forbidden"] is True
    assert union_review["source_parent"]==authority["terminal_commit"]
    assert union_review["findings"]==[] and union_review["candidate_changes"]==0
    assert union_review["new_proof_admissions"]==union_review["raw_decodes"]==union_review["proof_invocations"]==0
    assert union_review["activation"] is False and union_review["actual196_resolved"] is False
    assert manifest["current_input_union_peer_binding"]==manifest["independent_input_union_review"]
    assert manifest["current_input_union_role_binding"]["actual_independent_reviewer"]=="/root"
    assert root_union["schema"]=="P196_HISTORY20_ROOT_FIXED204_ADOPTION_V1"
    assert root_union["status"]=="ADOPTED_FIXED204_ORIGINAL_CANONICAL_INPUT_UNION" and root_union["owner"]=="/root"
    assert root_union["independent_union_review"]==manifest["independent_input_union_review"]
    assert root_union["current_registry"]==pin_identity158(manifest["registry"]) and root_union["current_metadata"]==manifest["module_map"]
    assert root_union["current_complete_API"]==union_review["complete_current_API"]
    assert root_union["original200_registry"]==baseline["registry"] and root_union["original200_metadata"]==baseline["module_map"]
    assert root_union["original_R19_four_pair_admission"]==authority["root_admission"] and root_union["original_R19_raw_seal"]==authority["raw_seal"]
    assert root_union["original_opaque_transport"]==authority["bounded_transport"] and root_union["original_member_binding_table"]==authority["member_binding_table"]
    assert root_union["logical_copy"]==authority["encoded_copy"] and root_union["logical_copy_standalone_fetch_forbidden"] is True
    assert root_union["counts"]==metadata["counts"]
    assert all(root_union[key] is True for key in ("all200_original_records_unchanged","all331_original_project_edges_unchanged",
        "all4_R19_canonical_records_copied_unchanged","inherited_source_review_scope_unchanged"))
    assert root_union["original_R19_conclusion"]=="failure" and root_union["next_source_sole_parent"]==authority["terminal_commit"]
    assert root_union["already_admitted_pairs_materialized"]==4
    assert root_union["new_proof_admissions"]==root_union["raw_decodes"]==root_union["proof_invocations"]==root_union["accepted_rebuilds"]==root_union["original_reruns"]==0
    assert root_union["activation"] is False and root_union["actual196_resolved"] is False
    assert union_author["schema"]=="P196_HISTORY20_FIXED204_COMPLETE_AUTHOR_INTAKE_V1"
    assert union_author["status"]=="AUTHOR_COMPLETE_INDEPENDENT_REVIEW_PENDING" and union_author["author"]=="/root/orbit_route"
    assert union_author["current_registry"]==pin_identity158(manifest["registry"]) and union_author["current_metadata"]==manifest["module_map"]
    assert union_author["all_current_artifacts"]["union_author_audit"]==manifest["current_input_union_author_audit"]
    assert union_author["all_current_artifacts"]["complete_API"]==union_review["complete_current_API"]
    assert union_author["all_current_artifacts"]["closure"]==root_union["current_complete_closure"]
    assert union_author["original_history19"]["canonical_admission"]==authority["root_admission"]
    assert union_author["original_history19"]["closed_raw_seal"]==authority["raw_seal"]
    assert union_author["current_union_independent_authority"] is None
    assert union_audit["schema"]=="P196_HISTORY20_FIXED204_COMPLETE_AUTHOR_DATA_AUDIT_V1"
    assert union_audit["current_registry"]==pin_identity158(manifest["registry"]) and union_audit["current_metadata"]==manifest["module_map"]
    assert union_audit["count"]==union_audit["passed"]==len(union_audit["checks"])==1986
    assert union_audit["failed"]==0 and union_audit["all_pass"] is True
    assert all(check["pass"] is True for check in union_audit["checks"])
    assert len(manifest["added_original_pairs"])==68
    assert TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==166121468 and MAX_FETCH_BYTES==2097152
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    document=json.loads(get(authority["original_target_bindings"]))
    eligibility=json.loads(get(authority["original_eligibility"]))
    raw=json.loads(get(authority["raw_seal"]));raw_manifest=json.loads(get(authority["raw_manifest"]))
    terminal=json.loads(get(authority["original_terminal_observation"]))
    assert terminal["sha"]==authority["terminal_commit"] and len(terminal["parents"])==1
    assert admission["schema"]=="p196.history19.root-original-four-pair-admission.v1"
    assert admission["status"]=="CLOSED_FOUR_ORIGINAL_SOURCE_OBJECT_PAIRS_ADMITTED" and admission["owner"]=="/root"
    assert admission["original_execution"]==authority["original_execution"]
    assert admission["original_execution"]["counts"]==authority["original_whole_outcome"]=={"complete":4,"failed":2,"blocked":34,"printed_endpoints":11}
    assert admission["inputs"]["fixed200"]==baseline["module_map"] and admission["inputs"]["metadata_review"]==authority["metadata_review"]
    assert admission["inputs"]["eligibility"]==authority["original_eligibility"] and admission["inputs"]["bindings"]==authority["original_target_bindings"]
    assert admission["inputs"]["raw_manifest"]==authority["raw_manifest"]
    assert admission["inputs"]["raw_seal"]==admission["closed_original_raw_window"]==authority["raw_seal"]
    assert list(admission["module_records"])==names and admission["registry"]["count"]==4
    assert admission["registry"]["pairs"]==registry["pairs"][200:]
    assert admission["inherited_unknown_whole_source_mathematical_authority"]==authority["unknown_full_mathematical_authorities"]
    assert admission["original_failures_and_blocked_targets_preserved"] is True
    assert admission["prior_accepted_rebuilds"]==admission["raw_redecodes"]==admission["proof_invocations"]==0
    assert admission["actual196_resolved"] is False
    assert review["schema"]=="p196.history19.root-original-metadata-review.v1"
    assert review["status"]=="CLOSED_ORIGINAL_METADATA_RAW_PENDING" and review["reviewer"]=="/root"
    assert review["bindings"]==authority["original_target_bindings"] and review["eligibility"]==authority["original_eligibility"]
    assert review["original_outcomes"]=={"a0":{"complete":1,"failed":1,"blocked":11,"endpoint_prints":3},
        "b":{"complete":3,"failed":1,"blocked":23,"endpoint_prints":8}}
    assert review["strict_complete_modules"]==4 and review["raw_verified_modules"]==review["canonical_new_admissions"]==0
    assert review["whole_run_conclusion"]=="failure" and review["whole_source_mathematical_review_authority_preserved"] is True
    assert document["schema"]=="p196.history19.root-original-metadata-bindings.v1"
    assert document["status"]=="CLOSED_ORIGINAL_METADATA_RAW_NOT_OPENED" and document["reviewer"]=="/root"
    assert document["original_conclusion"]=="failure" and document["target_count"]==len(document["targets"])==40
    assert document["inputs"]["fixed200_registry"]==baseline["registry"] and document["inputs"]["fixed200_metadata"]==baseline["module_map"]
    assert eligibility["schema"]=="p196.history19.root-original-raw-eligibility.v1"
    assert eligibility["status"]=="METADATA_COMPLETE_RAW_WINDOW_NOT_OPENED" and eligibility["reviewer"]=="/root"
    assert eligibility["strict_complete_modules"]==4 and eligibility["member_count"]==len(eligibility["members"])==8
    assert eligibility["raw_byte_count"]==4552137 and eligibility["endpoint_prints"]==11
    assert eligibility["raw_decodes"]==0 and eligibility["acceptance_claimed"] is False and eligibility["raw_window"]=="NOT_OPENED"
    assert eligibility["unknown_inherited_mathematical_authority_preserved"] is True
    assert [pair["module"] for pair in eligibility["pairs"]]==names
    assert [target["module"] for target in document["targets"] if target["status"]=="ORIGINAL_COMPLETE_METADATA_VERIFIED_RAW_PENDING"]==names
    assert raw["schema"]==authority["raw_seal_schema"] and raw["owner"]=="/root"
    assert raw["status"]=="CLOSED_ALL_EIGHT_ORIGINAL_MEMBERS_VERIFIED_NEVER_REOPEN"
    assert raw["manifest"]==authority["raw_manifest"] and raw["metadata_review"]==authority["metadata_review"]
    assert raw["member_count"]==len(raw["members"])==raw_manifest["member_count"]==len(raw_manifest["members"])==8
    assert raw["pair_count"]==4 and raw["total_raw_bytes"]==raw_manifest["total_raw_bytes"]==4552137
    assert raw["raw_member_decodes"]==raw["base64_calls"]==8
    assert raw["prior_accepted_redecodes"]==raw["failed_or_blocked_member_decodes"]==raw["original_attempt_reruns"]==raw["proof_invocations"]==raw["new_canonical_admissions"]==0
    for doc in (document,eligibility,raw):
        assert doc["source_commit"]==authority["source_commit"] and doc["terminal_commit"]==authority["terminal_commit"]
        assert doc["run_id"]==authority["run"]==52227805398 and doc["run_attempt"]==1
    masters={group:json.loads(get(pin)) for group,pin in authority["original_masters"].items()}
    for group,master in masters.items():
        assert master["status"]=="failed" and master["group"]==group and master["accepted_input_count"]==200
        assert all(master[key]==value for key,value in authority["original_runtime_contract"].items())
        assert master["source_plan_sha256"]==authority["original_plan_sha256"][group]
        assert master["registry_sha256"]==baseline["registry"]["sha256"]
        assert master["completed_targets"]==authority["original_groups"][group]["completed"]
        assert master["blocked_targets"]==authority["original_groups"][group]["blocked"]
        assert master["target_order"]==authority["original_groups"][group]["target_order"]
        assert [name for name,target in master["targets"].items() if target["status"]!="passed"]==authority["original_groups"][group]["failed"]
        assert master["existing_modules_recompiled"] is False and master["existing_modules_replayed"] is False
        assert master["census_or_solver_invocations"]==0 and master["p196_status"]=="UNRESOLVED"
        assert master["all_preflight_inputs_verified"] is True and master["all200_inputs_bound_to_root_registry"] is True
        assert master["all400_readonly_inputs_verified"] is True and master["accepted_input_hardlinks_claimed"] is False
        assert master["all_new_outputs_under_runner_temp"] is True and master["preflight_cpu_affinity"]==[0]
    files,transport,record_document=read_history19_original_copy(authority,manifest,get)
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous200_members(previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==400 and len(original_verification)==64
    assert sum(map(len,bodies.values()))==161569331
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS==408 and set(base_expected)<=set(expected)
    assert all(expected[path]==value for path,value in base_expected.items())
    original_targets={target["module"]:target for target in document["targets"]}
    for position,binding in enumerate(manifest["added_original_pairs"][64:]):
        assert binding["family"]=="history19" and binding["authority_index"]==position
        name=binding["module"];row=metadata["modules"][name]
        accepted=validate_history19_original_authority(binding,row,admission,raw,raw_manifest,eligibility["pairs"][position],original_targets[name],authority,previous_metadata,masters,get)
        assert binding["registry_pair"]==module_bindings[name]
        assert binding["preparation_raw_decode"] is False and binding["logical_packet_not_a_fetch_target"] is True
        assert binding["original_input_scope"]==authority["original_input_scope"]=={"pairs":200,"members":400,"raw_bytes":161569331}
        for kind in ("source","object"):
            selected=binding["record_bindings"][kind];rel=selected["destination"];safe(rel)
            encoded=files[selected["original_member_path"]]
            assert selected["raw_identity"]==accepted[kind]
            assert sum(map(len,bodies.values()))+encoded["bytes"]<=MAX_DECODED_BYTES
            body=check_pin(bounded_decode(encoded,"zlib+base64"),accepted[kind])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            bodies[rel]=body;pins[rel]=accepted[kind]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        assert all(dependency in previous_metadata["modules"] for dependency in imports)
        receipt=accepted["receipt"]
        for predecessor,object_sha in receipt["predecessor_objects"].items():
            rel="lib/"+predecessor.replace(".","/")+".olean"
            assert rel in bodies and pins[rel]["sha256"]==digest(bodies[rel])==object_sha
        original_verification.append({"module":name,"original_admission":authority["root_admission"],
            "original_complete_prefix":binding["original_prefix"],"original_encoded_copy":authority["encoded_copy"],
            "original_bounded_transport":authority["bounded_transport"],"original_raw_authority":authority["raw_seal"],
            "original_metadata_review":authority["metadata_review"],"original_target_binding":authority["original_target_bindings"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],"both_original_raw_identities_verified":True,
            "original_record_values_and_base64_strings_preserved":True,"original_overall_run_conclusion":"failure",
            "original_accepted_input_pairs":200,"direct_import_bindings":row["direct_import_bindings"],
            "same_group_completed_predecessors":receipt["completed_predecessors"],"same_group_prefix_object_map":receipt["predecessor_objects"],
            "inherited_whole_source_mathematical_authority_unknown":row["inherited_whole_source_mathematical_authority_unknown"],
            "inherited_mathematical_review":row["inherited_mathematical_review"],
            "canonical_object_standalone_git_publication_claimed":False,"original_target_publication_flag_not_invented":True,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS==408
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==166121468
    assert len(original_verification)==68
    modules=metadata["modules"];order=manifest["topological_order"];position={name:i for i,name in enumerate(order)}
    assert len(modules)==len(position)==INPUT_PAIRS==204 and set(modules)==set(module_bindings)
    edges=[]
    for name in order:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel]) and row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==339 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==3082428
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==163039040
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def read_history20_original_copy(authority,manifest,get):
    """Compare exact bounded original encoded text without decoding any member."""
    transport=json.loads(get(authority["bounded_transport"]))
    records=json.loads(get(authority["member_binding_table"]))
    assert transport["schema"]=="P196_HISTORY20_ORIGINAL_FOUR_PAIR_OPAQUE_TRANSPORT_V1"
    assert transport["status"]=="BOUNDED_EXACT_UTF8_TEXT_NO_RAW_DECODE"
    assert transport["author"]=="/root/orbit_route"
    assert {key:value for key,value in transport.items() if key!="records"}==authority["transport_header"]
    assert records["schema"]=="P196_HISTORY21_FIXED208_COMPLETE_ORIGINAL_MEMBER_BINDINGS_V1"
    assert records["records"]==transport["records"] and len(records["records"])==8
    assert records["canonical_admission"]==transport["canonical_admission"]==authority["root_admission"]
    assert records["logical_copy"]==transport["logical_copy"]==authority["encoded_copy"]
    assert records["bounded_transport"]==authority["bounded_transport"]
    assert records["all_original_lexemes_and_encoded_ASCII_unchanged"] is True
    assert records["no_raw_decode"] is True
    assert transport["original_metadata_review"]==authority["metadata_review"]
    assert transport["original_raw_seal"]==authority["raw_seal"] and transport["original_raw_manifest"]==authority["raw_manifest"]
    assert transport["logical_copy_standalone_git_publication_claimed"] is False
    assert transport["logical_copy_not_a_fetch_target"] is True
    assert transport["raw_decodes"]==transport["accepted_rebuilds"]==transport["original_reruns"]==0
    assert transport["maximum_runtime_fetch_bytes"]==MAX_FETCH_BYTES==2097152
    parts=transport["parts"]
    assert len(parts)==manifest["limits"]["history20_exact_copy_parts"]==2
    assert [pin_identity158(part) for part in parts]==authority["copy_parts"]
    assert [part["ordinal"] for part in parts]==list(range(2))
    assert parts[0]["start_utf16"]==0
    assert parts[0]["end_utf16_exclusive"]==parts[1]["start_utf16"]
    assert parts[-1]["end_utf16_exclusive"]==authority["encoded_copy"]["bytes"]
    assert all(part["end_utf16_exclusive"]-part["start_utf16"]==part["bytes"] for part in parts)
    assert all(0<part["bytes"]<=manifest["limits"]["history20_maximum_copy_part_bytes"]<=MAX_FETCH_BYTES for part in parts)
    copy_bytes=b"".join(get(part) for part in parts)
    check_pin(copy_bytes,authority["encoded_copy"])
    copy_text=copy_bytes.decode("ascii")
    assert len(copy_text)==manifest["limits"]["history20_encoded_copy_bytes"]==1947622
    copy=json.loads(copy_text)
    assert copy["schema"]=="P196_HISTORY20_ORIGINAL_FOUR_PAIR_OPAQUE_COPY_V1"
    assert copy["status"]=="UNCHANGED_ORIGINAL_JSON_LEXEMES_CLOSED_RAW_AUTHORITY"
    assert copy["author"]=="/root/orbit_route" and copy["canonical_admission"]==authority["root_admission"]
    assert copy["closed_raw_seal"]==authority["raw_seal"]
    assert copy["original_run"]==authority["run"]==52249081016 and copy["original_attempt"]==1
    assert copy["raw_decodes"]==0 and copy["actual196_resolved"] is False
    assert copy["counts"]==transport["counts"]==records["counts"]==authority["opaque_counts"]
    assert copy["counts"]["pairs"]==4 and copy["counts"]["members"]==8 and copy["counts"]["raw_bytes"]==4462426
    added=manifest["added_original_pairs"][68:]
    assert len(added)==4 and [item["module"] for item in added]==authority["names"]
    assert [item["group"] for item in copy["groups"]]==list(authority["original_prefixes"])==["a0","b"]
    files={}
    for copied_group in copy["groups"]:
        group=copied_group["group"];pin=authority["original_prefixes"][group]
        assert pin["bytes"]<=manifest["limits"]["history20_maximum_original_prefix_bytes"]<=MAX_FETCH_BYTES
        prefix_text=get(pin).decode("ascii");prefix=json.loads(prefix_text)
        assert copied_group["original_packet"]==pin
        assert prefix["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
        assert prefix["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
        assert prefix["group"]==group and prefix["source_commit"]==authority["source_commit"]
        assert prefix["run_id"]==str(authority["run"]) and prefix["run_attempt"]=="1"
        assert prefix["original_master_status"]=="failed" and prefix["original_process_returncode"]==1
        assert prefix["accepted_input_count"]==204 and prefix["accepted_dependency_payloads_embedded"] is False
        assert prefix["acceptance_claimed"] is False and prefix["original_master_was_not_rewritten"] is True
        assert prefix["terminal_or_missing_outcomes_were_not_synthesized"] is True and prefix["unaccepted_object_inventory"]=={}
        selected=[item for item in added if item["original_group"]==group]
        names=[item["module"] for item in selected]
        assert names==prefix["captured_complete_targets"]==prefix["original_completed_targets"]
        assert names==authority["original_groups"][group]["completed"]
        assert len(names)=={"a0":1,"b":3}[group]
        assert [pair["module"] for pair in prefix["captured_complete_pairs"]]==names
        assert prefix["original_blocked_targets"]==authority["original_groups"][group]["blocked"]
        assert len(prefix["original_blocked_targets"])=={"a0":10,"b":20}[group]
        assert prefix["captured_endpoint_count"]=={"a0":2,"b":8}[group]
        paths=[item["record_bindings"][kind]["original_member_path"] for item in selected for kind in ("source","object")]
        assert list(copied_group["files"])==paths
        for binding,pair in zip(selected,prefix["captured_complete_pairs"]):
            row=binding["accepted_metadata_record"]
            assert pair["module"]==binding["module"] and pair["index"]==binding["original_group_index"]
            assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
            assert pair["receipt_sha256"]==binding["original_target_receipt"]["sha256"]
            assert pair["endpoints"]==row["endpoints"] and pair["axioms"]==row["axioms"]
            assert pair["receipt_path"]=="gate/target-"+str(pair["index"])+".json"
            assert len(pair["stages"])==3
            for stage,original in zip(pair["stages"],row["original_execution"]["stages"]):
                assert stage["name"]==original["name"] and stage["exit_code"]==original["exit_code"]==0
                assert stage["receipt_sha256"]==original["receipt"]["sha256"]
                assert stage["log_sha256"]==original["log"]["sha256"]
            for kind in ("source","object"):
                item=binding["record_bindings"][kind];path=item["original_member_path"]
                record=copied_group["files"][path]
                rec=records["records"][2*binding["authority_index"]+(0 if kind=="source" else 1)]
                assert item==rec and item["module"]==binding["module"] and item["kind"]==kind
                assert record==prefix["files"][path] and pair[kind+"_path"]==path
                assert item["original_packet"]==pin and item["original_group"]==group
                loc=item["original_record_range_utf16"]
                assert 0<=loc["start"]<loc["end_exclusive"]<=len(prefix_text)
                assert 0<=item["copied_lexeme_start_utf16"]<item["copied_lexeme_end_utf16_exclusive"]<=len(copy_text)
                original_text=prefix_text[loc["start"]:loc["end_exclusive"]]
                copied_text=copy_text[item["copied_lexeme_start_utf16"]:item["copied_lexeme_end_utf16_exclusive"]]
                assert copied_text==original_text and json.loads(original_text)==record
                assert len(original_text)<=manifest["limits"]["history20_maximum_original_record_text_bytes"]
                check_pin(original_text.encode("ascii"),item["original_record_lexeme_identity"])
                assert item["source_or_object_decoded"] is False and item["original_encoded_value_unchanged"] is True
                assert set(record)=={"bytes","sha256","encoding","data"} and record["encoding"]=="zlib+base64"
                assert type(record["bytes"]) is int and 0<record["bytes"]<=MAX_RECORD_BYTES
                assert record["bytes"]==item["raw_identity"]["bytes"] and record["sha256"]==item["raw_identity"]["sha256"]
                assert type(record["data"]) is str and len(record["data"])==item["encoded_ASCII_identity"]["bytes"]
                assert len(record["data"])<=manifest["limits"]["history20_maximum_base64_characters"]
                check_pin(record["data"].encode("ascii"),item["encoded_ASCII_identity"])
                check_pin(json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8"),item["original_compact_record_identity"])
                assert path not in files
                files[path]=record
    assert len(files)==8 and sum(record["bytes"] for record in files.values())==4462426
    return files,transport,records

def validate_history20_original_authority(binding,row,admission,raw,raw_manifest,eligible,observed,authority,previous_metadata,masters,get):
    """Join the complete immutable original contract, receipts, canonical row and closed raw seal."""
    name=binding["module"];position=binding["authority_index"]
    assert name==authority["names"][position] and row==admission["module_records"][name]==binding["accepted_metadata_record"]
    assert row["module"]==eligible["module"]==observed["module"]==name
    assert eligible["status"]==observed["status"]=="ORIGINAL_COMPLETE_METADATA_VERIFIED_RAW_PENDING"
    assert eligible["group"]==observed["group"]==binding["original_group"]
    assert eligible["index"]==observed["index"]==binding["original_group_index"]
    assert all(eligible[key]==value for key,value in observed.items())
    assert row["status"]=="ORIGINAL_STRICT_COMPILATION_KERNEL_REPLAY_AND_AXIOM_AUDIT_VERIFIED"
    assert row["new_compilation"] is False and row["canonical_at_this_stage"] is True and row["actual196_resolved"] is False
    assert row["object_standalone_git_publication_claimed"] is False
    assert row["original_source_contract"]==eligible["whole_original_contract"]
    assert row["original_source_contract_identity"]==eligible["whole_original_contract_identity"]
    contract=row["original_source_contract"]
    check_pin(json.dumps(contract,ensure_ascii=False,separators=(",",":")).encode("utf-8"),row["original_source_contract_identity"])
    assert row["current_source_binding"]==eligible["current_source_binding"]
    assert row["inherited_mathematical_review"]==eligible["inherited_mathematical_review"]
    assert eligible["whole_source_mathematical_authority_promoted"] is False
    assert row["inherited_whole_source_mathematical_authority_unknown"]==(name in authority["unknown_full_mathematical_authorities"])
    assert row["source_review_scope"]=="EXACT_ORIGINAL_SOURCE_CONTRACT_AND_INHERITED_MATHEMATICAL_REVIEW_PRESERVED"
    source={"blob":row["source_blob"],"sha256":row["source_sha256"],"bytes":row["source_bytes"]}
    obj={"blob":row["object_git_blob_sha1_computed"],"sha256":row["object_sha256"],"bytes":row["object_bytes"]}
    assert pin_identity158(eligible["source"])==source
    assert pin_identity158(row["current_source_binding"]["source"])==source
    assert eligible["object_expected"]=={"sha256":obj["sha256"],"bytes":obj["bytes"]}
    assert contract["module"]==name and contract["imports"]==row["imports"]
    assert contract["source_blob"]==source["blob"] and contract["source_sha256"]==source["sha256"] and contract["source_bytes"]==source["bytes"]
    assert contract["source"]==row["source"] and contract["object"]==row["object"]
    assert row["source"]=="sources/"+name.replace(".","/")+".lean"
    assert row["object"]=="lib/"+name.replace(".","/")+".olean"
    assert row["source_input_path"]=="accepted_inputs/"+row["source"]
    assert row["object_input_path"]=="accepted_inputs/"+row["object"]
    assert contract["endpoints"]==eligible["original_endpoints"]==row["endpoints"]
    assert eligible["original_axioms"]==row["axioms"]
    assert list(row["axioms"])==row["endpoints"] and len(row["endpoints"])==len(set(row["endpoints"]))
    assert all(isinstance(value,list) and all(isinstance(item,str) for item in value)
        and len(value)==len(set(value)) and set(value)<={"propext","Classical.choice","Quot.sound"}
        for value in row["axioms"].values())
    execution=row["original_execution"]
    assert execution["source_commit"]==authority["source_commit"] and execution["terminal_commit"]==authority["terminal_commit"]
    assert execution["run_id"]==authority["run"] and execution["run_attempt"]==1
    assert execution["group"]==binding["original_group"] and execution["index"]==binding["original_group_index"]
    assert execution["whole_run_conclusion"]==binding["original_whole_run_conclusion"]=="failure"
    assert eligible["original_target_receipt"]==binding["original_target_receipt"]==execution["target_receipt"]
    assert eligible["strict_original_report"]==authority["original_masters"][binding["original_group"]]
    receipt=json.loads(get(binding["original_target_receipt"]))
    master=masters[binding["original_group"]]
    assert receipt==master["targets"][name]
    assert receipt["module"]==name and receipt["status"]=="passed" and receipt["stage"]=="complete"
    assert receipt["source_sha256"]==source["sha256"] and receipt["object_sha256"]==obj["sha256"]
    assert receipt["source"].endswith("/payload/"+row["source"]) and receipt["object"].endswith("/payload/"+row["object"])
    assert receipt["endpoints"]==row["endpoints"] and receipt["axioms"]==receipt["build_axioms"]==row["axioms"]
    assert all(receipt[key] is True for key in ("object_unchanged_after_replay","source_unchanged",
        "object_unchanged","strict_object_and_replayed_object_identical"))
    assert eligible["stage_bindings"]==execution["stages"] and len(execution["stages"])==3
    for stage,key,prefix in zip(execution["stages"],("build","replay","endpoint_audit"),
            ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")):
        assert stage["name"]==prefix+str(binding["original_group_index"]) and stage["exit_code"]==0
        assert stage["original_runtime"] is True
        action=json.loads(get(stage["receipt"]))
        assert action==receipt[key] and action in master["actions"]
        assert action["status"]=="passed" and action["exit_code"]==0 and action["wall_timeout"] is False
        assert action["name"]==stage["name"] and action["command"]==stage["command"]
        assert action["log_sha256"]==stage["log"]["sha256"]
        assert action["cpu_affinity"]==[0] and action["LEAN_NUM_THREADS"]=="1"
        assert action["cpu_limit_seconds"]==1200 and action["wall_limit_seconds"]==1210
        assert action["address_space_limit_bytes"]==8589934592
        if key=="replay":
            assert action["command"][-1]==name and action["command"][0].endswith("/lean4checker")
        else:
            assert "-j1" in action["command"] and "-DwarningAsError=true" in action["command"]
            assert action["command"][0].endswith("/lean")
        if key=="build":
            assert action["command"][-1]==receipt["source"] and action["command"][-2]==receipt["object"]
    expected_predecessors=[prior for prior in authority["names"][:position]
        if admission["module_records"][prior]["original_execution"]["group"]==binding["original_group"]]
    assert receipt["completed_predecessors"]==expected_predecessors
    assert list(receipt["predecessor_objects"])==expected_predecessors
    assert all(receipt["predecessor_objects"][prior]==admission["module_records"][prior]["object_sha256"] for prior in expected_predecessors)
    assert row["direct_import_bindings"]==eligible["direct_import_bindings"]
    assert [item["module"] for item in row["direct_import_bindings"]]==row["imports"]
    for imported in row["direct_import_bindings"]:
        prior=previous_metadata["modules"][imported["module"]]
        assert imported["authority"]=="FIXED204_PREEXISTING_ACCEPTED_INPUT"
        assert imported["metadata"]==authority["original_input_metadata"]
        assert imported["source_sha256"]==prior["source_sha256"] and imported["object_sha256"]==prior["object_sha256"]
        check_pin(json.dumps(prior,ensure_ascii=False,separators=(",",":")).encode("utf-8"),imported["whole_record_identity"])
    raw_authority=row["raw_authority"]
    assert raw_authority["seal"]==authority["raw_seal"]
    assert eligible["raw_member_ids"]==[binding["record_bindings"][kind]["id"] for kind in ("source","object")]
    for kind,wanted in (("source",source),("object",obj)):
        selected=binding["record_bindings"][kind]
        member_index=2*position+(0 if kind=="source" else 1)
        sealed=raw["members"][member_index];original=raw_manifest["members"][member_index]
        assert sealed["index"]==original["index"]==member_index
        assert sealed["member"]==original["id"]==selected["id"]
        assert original["module"]==name and original["kind"]==kind
        assert sealed["base64_calls"]==sealed["zlib_decodes"]==1
        assert sealed["original_report_payload_leaf"]==original["original_report_payload_leaf"]
        assert original["original_report_payload_leaf"]["type"]=="blob" and original["original_report_payload_leaf"]["mode"]=="100644"
        assert original["original_report_payload_leaf"]["sha"]==wanted["blob"] and original["original_report_payload_leaf"]["size"]==wanted["bytes"]
        assert original["original_report_payload_leaf"]["path"]==selected["destination"]
        assert sealed["actual"]==selected["raw_identity"]==wanted
        assert sealed["result"]==raw_authority[kind+"_result"]==selected["closed_raw_result"]
        assert sealed["start"]==selected["closed_raw_start"]
        assert raw_authority[kind+"_packet"]==original["packet_pin"]==selected["original_packet"]
        assert raw_authority[kind+"_member"]==original["member"]==selected["original_member_path"]
        assert original["expected_raw"]==selected["original_preverification_raw_expectation"]
        assert original["expected_raw"]["sha256"]==wanted["sha256"] and original["expected_raw"]["bytes"]==wanted["bytes"]
        assert original["expected_raw"]["blob"]==wanted["blob"]
        assert original["expected_git_blob"]==(wanted["blob"] if kind=="source" else None)
        assert original["base64_ascii_pin"]==selected["encoded_ASCII_identity"]
        assert original["original_compact_record_pin"]==selected["original_compact_record_identity"]
        assert selected["destination"]==row[kind] and selected["source_or_object_decoded"] is False
    return {"source":source,"object":obj,"receipt":receipt}

def collect_historical_members(manifest,registry,get):
    """Restore exact reviewed204 and append only four canonical original History20 pairs."""
    baseline=manifest["baseline204"];authority=manifest["history20_original_authority"]
    prior_manifest_transport=json.loads(get(baseline["manifest_transport"]))
    assert prior_manifest_transport==baseline["complete_manifest_transport_contract"]
    assert prior_manifest_transport["schema"]=="P196_HISTORY20_FIXED204_RESTORATION_MANIFEST_TEXT_TRANSPORT_V1"
    assert prior_manifest_transport["status"]=="EXACT_BOUNDED_UTF8_LITERAL_CONCATENATION_FOR_LOCAL_MANIFEST"
    assert prior_manifest_transport["logical_manifest"]==baseline["manifest"]
    assert prior_manifest_transport["logical_manifest_standalone_git_publication_claimed"] is False
    assert prior_manifest_transport["logical_manifest_not_a_fetch_target"] is True
    assert baseline["manifest_transport_only"] is True
    assert len(prior_manifest_transport["parts"])==2
    assert [pin_identity158(part) for part in prior_manifest_transport["parts"]]==baseline["manifest_parts"]
    assert [part["ordinal"] for part in prior_manifest_transport["parts"]]==[0,1]
    assert all(0<part["bytes"]<=prior_manifest_transport["maximum_part_bytes"]==1200000 for part in prior_manifest_transport["parts"])
    assert prior_manifest_transport["original_runtime_fetch_bound_unchanged"]==MAX_FETCH_BYTES==2097152
    previous_manifest_bytes=b"".join(get(part) for part in prior_manifest_transport["parts"])
    check_pin(previous_manifest_bytes,baseline["manifest"])
    previous_manifest=json.loads(previous_manifest_bytes)
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    previous_review=json.loads(get(baseline["complete_restoration_review"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_author=json.loads(get(manifest["current_input_union_author_intake"]))
    union_audit=json.loads(get(manifest["current_input_union_author_audit"]))
    assert previous_manifest["schema"]=="p196.actual196-a0-history204.restoration-manifest.v1"
    assert previous_manifest["input_pairs"]==204 and previous_manifest["input_members"]==408
    assert previous_manifest["input_raw_bytes"]==baseline["old_raw_bytes"]==166121468
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:620]
    assert previous_manifest["limits"]["exact_unique_fetch_blobs"]==baseline["old_fetches"]==620
    assert previous_manifest["limits"]["total_exact_fetch_bytes"]==baseline["old_fetch_bytes"]==134635745
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:68]
    assert baseline["old_original_pairs"]==68 and previous_manifest["topological_order"]==manifest["topological_order"][:204]
    assert previous_manifest["base136"]==manifest["base136"] and previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert all(baseline[key] is True for key in ("all204_registry_metadata_records_and_order_preserved",
        "all339_project_edges_and_order_preserved","all620_fetch_identities_and_order_preserved","all68_original_pair_bindings_preserved"))
    assert previous_review["schema"]=="p196.history20.fixed204.cap.complete-independent-restoration-review.v1"
    assert previous_review["status"]=="COMPLETE_PASS5979_SOURCE_API_MANIFEST_ORIGINAL_AUTHORITY"
    assert previous_review["actual_independent_reviewer"]=="/root/cap_analysis" and previous_review["candidate_author"]=="/root/orbit_route"
    assert previous_review["counts"]["total"]==previous_review["counts"]["passed"]==5979 and previous_review["counts"]["failed"]==0
    assert previous_review["outcome"]["findings"]==previous_review["outcome"]["requested_candidate_changes"]==[]
    assert previous_review["outcome"]["exact_current_candidate_unchanged"] is True and previous_review["outcome"]["restoration_peer_complete"] is True
    assert previous_review["current_helper"]==baseline["helper"] and previous_review["current_API"]==baseline["complete_restoration_API"]
    assert previous_review["current_logical_manifest"]==baseline["manifest"] and previous_review["current_registry"]==baseline["registry"]
    assert previous_review["current_metadata"]==baseline["module_map"]
    assert previous_review["closed_current_authorities"]["union_peer"]==baseline["complete_independent_union_review"]
    assert previous_review["closed_current_authorities"]["Root_adoption"]==baseline["final_union_binding"]
    assert previous_registry["schema"]=="P196_ACCEPTED_204_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="EXACT_ALREADY_ADMITTED_ORIGINAL_INPUT_UNION_AUTHOR_COMPLETE_PEER_PENDING"
    assert previous_registry["count"]==len(previous_registry["pairs"])==204
    assert registry["base204_registry"]==metadata["original204_registry"]==baseline["registry"]
    assert metadata["original204_metadata"]==baseline["module_map"]
    assert metadata["original204_union_review"]==registry["original204_union_review"]==baseline["complete_independent_union_review"]
    assert metadata["original204_root_adoption"]==registry["original204_root_adoption"]==baseline["final_union_binding"]
    assert registry["pairs"][:204]==previous_registry["pairs"]
    assert registry["all204_original_records_and_order_unchanged"] is True
    assert metadata["all204_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all339_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:204]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:339]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_208_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="EXACT_COMPLETE_ORIGINAL_RECORDS_RESTORATION_PREPARATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":208,"members":416,"raw_member_bytes":170583894,
        "source_bytes":3162294,"object_bytes":167421600,"base_pairs":204,"base_members":408,
        "base_raw_bytes":166121468,"added_pairs":4,"added_members":8,"added_raw_bytes":4462426,"accepted_project_edges":348}
    names=authority["names"]
    assert len(names)==4 and names==metadata["only_added_modules"]==registry["only_added_modules"]
    assert names==[pair["module"] for pair in registry["pairs"][204:]]
    union_review=json.loads(get(manifest["independent_input_union_review"]))
    root_union=json.loads(get(manifest["current_input_union_root_binding"]))
    assert union_review["schema"]=="p196.history21.fixed208.complete-independent-review.v1"
    assert union_review["status"]=="COMPLETE_INDEPENDENT_PASS6721_FIXED208_UNION_ROOT_ADOPTION_SEPARATE"
    assert union_review["reviewer"]=="/root/cap_analysis" and union_review["author"]=="/root/orbit_route"
    assert union_review["counts"]["DATA"]==6703 and union_review["counts"]["scope"]==18
    assert union_review["counts"]["total"]==6721 and union_review["counts"]["failed"]==0
    assert union_review["findings"]==[] and union_review["candidate_changes"]==0
    assert union_review["current_registry"]==pin_identity158(manifest["registry"])
    assert union_review["current_metadata"]==manifest["module_map"]
    assert union_review["author_intake"]==manifest["current_input_union_author_intake"]
    assert union_review["source_parent"]==authority["terminal_commit"]
    assert union_review["only_added_modules"]==names
    assert union_review["original_canonical_admission"]==authority["root_admission"]
    assert union_review["original_complete_metadata_review"]==authority["metadata_review"]
    assert union_review["original_complete_target_bindings"]==authority["original_target_bindings"]
    assert union_review["original_complete_eligibility"]==authority["original_eligibility"]
    assert union_review["Root_raw_authority"]["seal"]==authority["raw_seal"]
    assert union_review["Root_raw_authority"]["manifest"]==authority["raw_manifest"]
    assert union_review["Root_raw_authority"]["closed"] is True and union_review["Root_raw_authority"]["no_further_decoding"] is True
    assert union_review["original_execution"]==authority["original_execution"]
    assert union_review["all204_whole_records_lexemes_field_order_and_array_order_unchanged"] is True
    assert union_review["all339_prior_project_edges_order_unchanged"] is True
    assert union_review["original_opaque_transport"]==authority["bounded_transport"]
    assert union_review["original_opaque_member_bindings"]==authority["member_binding_table"]
    assert union_review["original_opaque_logical_copy"]==authority["encoded_copy"]
    assert union_review["original_opaque_logical_copy_standalone_fetch_forbidden"] is True
    assert union_review["opaque_literal_parts"]==authority["copy_parts"]
    assert union_review["all8_original_lexemes_and_encoded_ascii_unchanged"] is True
    assert union_review["inherited_whole_source_mathematical_authority_UNKNOWN"]==authority["unknown_full_mathematical_authorities"]
    assert union_review["inherited_mathematical_authority_promoted"] is False
    assert union_review["raw_decodes"]==union_review["proof_invocations"]==union_review["accepted_rebuilds"]==union_review["accepted_replays"]==union_review["original_attempt_reruns"]==0
    assert union_review["activation"] is False and union_review["actual196_resolved"] is False
    assert root_union["schema"]=="P196_HISTORY21_ROOT_FIXED208_ADOPTION_V1"
    assert root_union["status"]=="ADOPTED_FIXED208_ORIGINAL_CANONICAL_INPUT_UNION" and root_union["owner"]=="/root"
    assert root_union["independent_union_review"]==manifest["independent_input_union_review"]==manifest["current_input_union_peer_binding"]
    assert root_union["previous_Root_adoption"]==baseline["final_union_binding"]
    assert root_union["current_registry"]==union_review["current_registry"] and root_union["current_metadata"]==union_review["current_metadata"]
    assert root_union["current_complete_API"]==union_review["complete_current_API"]
    assert root_union["current_complete_closure"]==union_review["complete_current_closure"]
    assert root_union["whole_forward_reverse_delta"]==union_review["complete_whole_forward_reverse_delta"]
    assert root_union["original204_registry"]==baseline["registry"] and root_union["original204_metadata"]==baseline["module_map"]
    assert root_union["original_History20_four_pair_admission"]==authority["root_admission"]
    assert root_union["original_History20_raw_seal"]==authority["raw_seal"]
    assert root_union["original_opaque_transport"]==authority["bounded_transport"]
    assert root_union["original_member_binding_table"]==authority["member_binding_table"]
    assert root_union["logical_copy"]==authority["encoded_copy"] and root_union["logical_copy_standalone_fetch_forbidden"] is True
    assert root_union["counts"]==metadata["counts"] and root_union["independent_peer_counts"]==union_review["counts"]
    assert root_union["Root_adoption_checks"]=={"total":622,"passed":622,"failed":0}
    assert root_union["only_added_modules"]==names
    assert all(root_union[key] is True for key in ("all204_original_records_unchanged","all339_original_project_edges_unchanged",
        "all4_History20_canonical_records_copied_unchanged","inherited_source_review_scope_unchanged"))
    assert root_union["inherited_whole_source_mathematical_authority_UNKNOWN"]==authority["unknown_full_mathematical_authorities"]
    assert root_union["inherited_mathematical_authority_promoted"] is False
    assert root_union["original_History20_execution"]==authority["original_execution"] and root_union["next_source_sole_parent"]==authority["terminal_commit"]
    assert root_union["new_proof_admissions"]==root_union["raw_decodes"]==root_union["proof_invocations"]==root_union["accepted_rebuilds"]==root_union["accepted_replays"]==root_union["original_reruns"]==0
    assert root_union["already_admitted_pairs_materialized"]==4 and root_union["activation"] is False and root_union["actual196_resolved"] is False
    assert manifest["current_input_union_role_binding"]["candidate_author"]=="/root/orbit_route"
    assert manifest["current_input_union_role_binding"]["actual_independent_reviewer"]=="/root/cap_analysis"
    assert manifest["current_input_union_role_binding"]["independent_union_review"]==manifest["independent_input_union_review"]
    assert manifest["current_input_union_role_binding"]["current_Root_adoption"]==manifest["current_input_union_root_binding"]
    assert manifest["current_input_union_role_binding"]["new_original_Root_canonical_admission"]==authority["root_admission"]
    assert manifest["current_input_union_role_binding"]["final_activation_owner"]=="/root"
    assert manifest["current_input_union_role_binding"]["status"]=="CURRENT_INDEPENDENT_UNION_REVIEW_BOUND"
    assert union_author["schema"]=="P196_HISTORY21_FIXED208_COMPLETE_INPUT_UNION_AUTHOR_INTAKE_V1"
    assert union_author["status"]=="COMPLETE_AUTHOR_DATA_REPRODUCED_INDEPENDENT_UNION_REVIEW_PENDING" and union_author["author"]=="/root/orbit_route"
    assert union_author["current_registry"]==pin_identity158(manifest["registry"]) and union_author["current_metadata"]==manifest["module_map"]
    assert union_author["all_current_artifacts"]["author_audit"]==manifest["current_input_union_author_audit"]
    assert union_author["all_current_artifacts"]["api"]==union_review["complete_current_API"]
    assert union_author["all_current_artifacts"]["closure"]==root_union["current_complete_closure"]
    assert union_author["original_history20"]["canonical_admission"]==authority["root_admission"]
    assert union_author["original_history20"]["closed_raw_seal"]==authority["raw_seal"]
    assert union_author["current_union_independent_authority"] is None
    assert union_audit["schema"]=="P196_HISTORY21_FIXED208_COMPLETE_AUTHOR_DATA_AUDIT_V1"
    assert union_audit["current_registry"]==pin_identity158(manifest["registry"]) and union_audit["current_metadata"]==manifest["module_map"]
    assert union_audit["count"]==union_audit["passed"]==len(union_audit["checks"])==2027
    assert union_audit["failed"]==0 and union_audit["all_pass"] is True
    assert all(check["pass"] is True for check in union_audit["checks"])
    assert len(manifest["added_original_pairs"])==72
    assert TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==170583894 and MAX_FETCH_BYTES==2097152
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    document=json.loads(get(authority["original_target_bindings"]))
    eligibility=json.loads(get(authority["original_eligibility"]))
    raw=json.loads(get(authority["raw_seal"]));raw_manifest=json.loads(get(authority["raw_manifest"]))
    terminal=json.loads(get(authority["original_terminal_observation"]))
    assert terminal["sha"]==authority["terminal_commit"] and len(terminal["parents"])==1
    assert admission["schema"]=="p196.history20.root-original-four-pair-admission.v1"
    assert admission["status"]=="CLOSED_FOUR_ORIGINAL_SOURCE_OBJECT_PAIRS_ADMITTED" and admission["owner"]=="/root"
    assert admission["original_execution"]==authority["original_execution"]
    assert admission["original_execution"]["counts"]==authority["original_whole_outcome"]=={"complete":4,"failed":2,"blocked":30,"printed_endpoints":10}
    assert admission["inputs"]["fixed204"]==baseline["module_map"] and admission["inputs"]["metadata_review"]==authority["metadata_review"]
    assert admission["inputs"]["eligibility"]==authority["original_eligibility"] and admission["inputs"]["bindings"]==authority["original_target_bindings"]
    assert admission["inputs"]["raw_manifest"]==authority["raw_manifest"]
    assert admission["inputs"]["raw_seal"]==admission["closed_original_raw_window"]==authority["raw_seal"]
    assert list(admission["module_records"])==names and admission["registry"]["count"]==4
    assert admission["registry"]["pairs"]==registry["pairs"][204:]
    assert admission["inherited_unknown_whole_source_mathematical_authority"]==authority["unknown_full_mathematical_authorities"]
    assert admission["original_failures_and_blocked_targets_preserved"] is True
    assert admission["prior_accepted_rebuilds"]==admission["raw_redecodes"]==admission["proof_invocations"]==0
    assert admission["actual196_resolved"] is False
    assert review["schema"]=="p196.history20.root-original-metadata-review.v1"
    assert review["status"]=="CLOSED_ORIGINAL_METADATA_RAW_NOT_OPENED" and review["reviewer"]=="/root"
    assert review["complete_bindings"]==authority["original_target_bindings"] and review["complete_eligibility"]==authority["original_eligibility"]
    assert review["counts"]=={"data":3771,"scope":9,"total":3780,"failed":0,"targets":36,"complete":4,"failed_original":2,
        "blocked_original":30,"printed_endpoints":10,"eligible_members":8,"eligible_raw_bytes":4462426}
    assert review["eligible_modules"]==names and review["raw_member_count"]==8 and review["raw_byte_count"]==4462426
    assert review["raw_member_decodes"]==0 and review["raw_window"]=="NOT_OPENED"
    assert review["source_commit"]==authority["source_commit"] and review["terminal_commit"]==authority["terminal_commit"]
    assert review["run"]==authority["run"] and review["attempt"]==1 and review["original_conclusion"]=="failure"
    assert review["candidate_changes"]==[] and review["actual196_resolved"] is False
    assert document["schema"]=="p196.history20.root-original-metadata-bindings.v1"
    assert document["status"]=="CLOSED_ORIGINAL_METADATA_RAW_NOT_OPENED" and document["reviewer"]=="/root"
    assert document["original_conclusion"]=="failure" and document["target_count"]==len(document["targets"])==36
    assert document["inputs"]["fixed204_registry"]==baseline["registry"] and document["inputs"]["fixed204_metadata"]==baseline["module_map"]
    assert eligibility["schema"]=="p196.history20.root-original-raw-eligibility.v1"
    assert eligibility["status"]=="METADATA_COMPLETE_RAW_WINDOW_NOT_OPENED" and eligibility["reviewer"]=="/root"
    assert eligibility["strict_complete_modules"]==4 and eligibility["member_count"]==len(eligibility["members"])==8
    assert eligibility["raw_byte_count"]==4462426 and eligibility["endpoint_prints"]==10
    assert eligibility["raw_decodes"]==0 and eligibility["acceptance_claimed"] is False and eligibility["raw_window"]=="NOT_OPENED"
    assert eligibility["unknown_inherited_mathematical_authority_preserved"] is True
    assert [pair["module"] for pair in eligibility["pairs"]]==names
    assert [target["module"] for target in document["targets"] if target["status"]=="ORIGINAL_COMPLETE_METADATA_VERIFIED_RAW_PENDING"]==names
    assert raw["schema"]==authority["raw_seal_schema"] and raw["owner"]=="/root"
    assert raw["status"]=="CLOSED_ALL_EIGHT_ORIGINAL_MEMBERS_VERIFIED_NEVER_REOPEN"
    assert raw["manifest"]==authority["raw_manifest"] and raw["metadata_review"]==authority["metadata_review"]
    assert raw["member_count"]==len(raw["members"])==raw_manifest["member_count"]==len(raw_manifest["members"])==8
    assert raw["pair_count"]==4 and raw["total_raw_bytes"]==raw_manifest["total_raw_bytes"]==4462426
    assert raw["raw_member_decodes"]==raw["base64_calls"]==8
    assert raw["prior_accepted_redecodes"]==raw["failed_or_blocked_member_decodes"]==raw["original_attempt_reruns"]==raw["proof_invocations"]==raw["new_canonical_admissions"]==0
    for doc in (document,eligibility,raw):
        assert doc["source_commit"]==authority["source_commit"] and doc["terminal_commit"]==authority["terminal_commit"]
        assert doc["run_id"]==authority["run"]==52249081016 and doc["run_attempt"]==1
    masters={group:json.loads(get(pin)) for group,pin in authority["original_masters"].items()}
    for group,master in masters.items():
        assert master["status"]=="failed" and master["group"]==group and master["accepted_input_count"]==204
        assert all(master[key]==value for key,value in authority["original_runtime_contract"].items())
        assert master["source_plan_sha256"]==authority["original_plan_sha256"][group]
        assert master["registry_sha256"]==baseline["registry"]["sha256"]
        assert master["completed_targets"]==authority["original_groups"][group]["completed"]
        assert master["blocked_targets"]==authority["original_groups"][group]["blocked"]
        assert master["target_order"]==authority["original_groups"][group]["target_order"]
        assert [name for name,target in master["targets"].items() if target["status"]!="passed"]==authority["original_groups"][group]["failed"]
        assert master["existing_modules_recompiled"] is False and master["existing_modules_replayed"] is False
        assert master["census_or_solver_invocations"]==0 and master["p196_status"]=="UNRESOLVED"
        assert master["all_preflight_inputs_verified"] is True and master["all204_inputs_bound_to_root_registry"] is True
        assert master["all408_readonly_inputs_verified"] is True and master["accepted_input_hardlinks_claimed"] is False
        assert master["all_new_outputs_under_runner_temp"] is True and master["preflight_cpu_affinity"]==[0]
    files,transport,record_document=read_history20_original_copy(authority,manifest,get)
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous204_members(previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==408 and len(original_verification)==68
    assert sum(map(len,bodies.values()))==166121468
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS==416 and set(base_expected)<=set(expected)
    assert all(expected[path]==value for path,value in base_expected.items())
    original_targets={target["module"]:target for target in document["targets"]}
    for position,binding in enumerate(manifest["added_original_pairs"][68:]):
        assert binding["family"]=="history20" and binding["authority_index"]==position
        name=binding["module"];row=metadata["modules"][name]
        accepted=validate_history20_original_authority(binding,row,admission,raw,raw_manifest,eligibility["pairs"][position],original_targets[name],authority,previous_metadata,masters,get)
        assert binding["registry_pair"]==module_bindings[name]
        assert binding["preparation_raw_decode"] is False and binding["logical_packet_not_a_fetch_target"] is True
        assert binding["original_input_scope"]==authority["original_input_scope"]=={"pairs":204,"members":408,"raw_bytes":166121468}
        for kind in ("source","object"):
            selected=binding["record_bindings"][kind];rel=selected["destination"];safe(rel)
            encoded=files[selected["original_member_path"]]
            assert selected["raw_identity"]==accepted[kind]
            assert sum(map(len,bodies.values()))+encoded["bytes"]<=MAX_DECODED_BYTES
            body=check_pin(bounded_decode(encoded,"zlib+base64"),accepted[kind])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            bodies[rel]=body;pins[rel]=accepted[kind]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        assert all(dependency in previous_metadata["modules"] for dependency in imports)
        receipt=accepted["receipt"]
        for predecessor,object_sha in receipt["predecessor_objects"].items():
            rel="lib/"+predecessor.replace(".","/")+".olean"
            assert rel in bodies and pins[rel]["sha256"]==digest(bodies[rel])==object_sha
        original_verification.append({"module":name,"original_admission":authority["root_admission"],
            "original_complete_prefix":binding["original_prefix"],"original_encoded_copy":authority["encoded_copy"],
            "original_bounded_transport":authority["bounded_transport"],"original_raw_authority":authority["raw_seal"],
            "original_metadata_review":authority["metadata_review"],"original_target_binding":authority["original_target_bindings"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],"both_original_raw_identities_verified":True,
            "original_record_values_and_base64_strings_preserved":True,"original_overall_run_conclusion":"failure",
            "original_accepted_input_pairs":204,"direct_import_bindings":row["direct_import_bindings"],
            "same_group_completed_predecessors":receipt["completed_predecessors"],"same_group_prefix_object_map":receipt["predecessor_objects"],
            "inherited_whole_source_mathematical_authority_unknown":row["inherited_whole_source_mathematical_authority_unknown"],
            "inherited_mathematical_review":row["inherited_mathematical_review"],
            "canonical_object_standalone_git_publication_claimed":False,"original_target_publication_flag_not_invented":True,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS==416
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES==MAX_DECODED_BYTES==170583894
    assert len(original_verification)==72
    modules=metadata["modules"];order=manifest["topological_order"];position={name:i for i,name in enumerate(order)}
    assert len(modules)==len(position)==INPUT_PAIRS==208 and set(modules)==set(module_bindings)
    edges=[]
    for name in order:
        row=modules[name];pair=module_bindings[name]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+suffix
            assert row[kind]==rel and row[kind+"_input_path"]=="accepted_inputs/"+rel
            assert row[kind+"_sha256"]==pair[kind+"_sha256"]==digest(bodies[rel]) and row[kind+"_bytes"]==len(bodies[rel])
        assert row["new_compilation"] is False
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==row["imports"]
        for dependency in imports:
            assert dependency=="Std" or dependency in position
            if dependency!="Std":
                assert position[dependency]<position[name]
                edges.append({"from":name,"to":dependency})
    assert len(edges)==manifest["accepted_project_edges"]==348 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==3162294
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==167421600
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification

def hydrate(manifest_path,registry_path,destination,receipt_path):
    """Validate the fixed208 accepted union before creating416 fresh readonly files."""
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
    assert manifest["schema"]=="p196.actual196-a0-history208.restoration-manifest.v1"
    assert manifest["status"]=="DATA_ONLY_EXACT_EXISTING_ACCEPTED_UNION_NO_REBUILD"
    assert registry["schema"]=="P196_ACCEPTED_208_ORIGINAL_PAIR_REGISTRY_V1"
    assert registry["status"]=="EXACT_ALREADY_ADMITTED_ORIGINAL_INPUT_UNION_AUTHOR_COMPLETE_PEER_PENDING"
    assert manifest["repository"]==REPOSITORY and manifest["toolchain"]==TOOLCHAIN
    assert manifest["input_pairs"]==INPUT_PAIRS and manifest["input_members"]==INPUT_MEMBERS
    assert manifest["input_raw_bytes"]==TOTAL_RAW_MEMBER_BYTES
    assert manifest["hydration_invoked"] is False
    assert all(value is True for value in manifest["requirements"].values())
    assert manifest["data_scope"]["historical_keys_replayed"] is False
    assert all(value is True for key,value in manifest["data_scope"].items()
               if key!="historical_keys_replayed")
    assert manifest["transport_partition"]=={"existing_exporter04":6,"original_recovery01":61,"original_recovery02":69,"root_admitted_actual196_originals":72}
    assert manifest["registry"]["mode"]==0o444
    check_pin(rb,manifest["registry"])
    catalog=manifest["fetch_catalog"]
    allowed={git_identity(pin):pin for pin in catalog}
    assert len(allowed)==len(catalog)==manifest["limits"]["exact_unique_fetch_blobs"]==661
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
    bodies,pins,expected,fingerprints,archive_evidence,added_originals=collect_historical_members(manifest,registry,get)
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
    result={"schema":"p196.actual196-a0-history208.data-hydration-result.v1",
        "status":"EXACT_EXISTING_ACCEPTED_UNION_RESTORED_NO_NEW_ADMISSION",
        "manifest_sha256":MANIFEST_SHA,"registry_sha256":REGISTRY_SHA,
        "dependency_pairs":INPUT_PAIRS,"members":bindings,"member_count":INPUT_MEMBERS,
        "raw_member_bytes":total,"proof_invocations":0,"accepted_proof_rebuilds":0,
        "acceptance_delta":0,"new_mathematical_verification":False,"project_code_invoked":False,
        "historical_project_edges":226,"accepted_project_edges":348,"restoration_partition":manifest["transport_partition"],
        "historical_source_null_size_and_trace_metadata_unchanged":True,
        "exporter04_original_fingerprint_checks":fingerprints,
        "archive_original_verification":archive_evidence,
        "added_original_verification":added_originals,"added_original_pairs":72,"added_original_members":144,
        "original136_records_and_transport_unchanged":True,
        "archive_source_object_parts_validated":261,"archive_source_object_members_validated":260,
        "trace_validation_scope":"Six exporter04 traces validated in memory; archive traces remain original receipt metadata and are not restored.",
        "original39_authority":manifest["base136"]["original39_restoration_map"],
        "original39_root_terminal_binding":manifest["base136"]["original39_root_terminal_binding"],
        "fetched_blobs":fetched,"fetched_raw_bytes":fetched_bytes,
        "input_controls_unchanged_before_after":True,
        "final_exact_inventory_and_readonly_modes_checked":True,
        "materialization":"416_fresh_distinct_readonly_files_from_immutable_original_bytes",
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
