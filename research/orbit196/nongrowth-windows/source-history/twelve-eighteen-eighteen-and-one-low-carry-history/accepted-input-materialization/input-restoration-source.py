#!/usr/bin/env python3
"""Restore historical136 plus fifty-three admitted actual196 pairs without proof execution."""
from pathlib import Path, PurePosixPath
import base64, email.utils, hashlib, json, os, re, stat, sys, time, urllib.error, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
MANIFEST_SHA="34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805"
REGISTRY_SHA="3fa757243145a3f8a50a4c951320270af8d2ca1f84998a61261a0ba474589a76"
MANIFEST_BLOB="0c291ef3c3870d3f772a2a4b198b15b29e36b1be"
REGISTRY_BLOB="1dd5d1a0990e5843ee896f7f3817b4762c66815b"
MANIFEST_BYTES=3288581
REGISTRY_BYTES=75518
INPUT_PAIRS=189
INPUT_MEMBERS=378
TOTAL_RAW_MEMBER_BYTES=143888946
BASE_INPUT_PAIRS=136
BASE_INPUT_MEMBERS=272
BASE_TOTAL_RAW_MEMBER_BYTES=66087263
PACKET_BYTES=14777717
MAX_FETCH_BYTES=2*1024**2
MAX_TOTAL_FETCH_BYTES=130996640
MAX_RECORD_BYTES=64*1024**2
MAX_DECODED_BYTES=143888946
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
    malformed_success_retries=0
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
                raw_lengths=response.headers.get_all("Content-Length",[])
                content_length=None
                content_length_status="absent"
                if raw_lengths:
                    content_length_status="invalid_or_multiple"
                    if (len(raw_lengths)==1 and
                            re.fullmatch(r"[0-9]{1,12}",raw_lengths[0].strip())):
                        content_length=int(raw_lengths[0].strip())
                        content_length_status="single_decimal"
                wire_buffer=bytearray()
                reached_eof=False
                while len(wire_buffer)<=limit:
                    if retrying and time.monotonic()>=transport["retry_deadline"]:
                        transport_failure(transport,"rate_limit_elapsed_budget_exhausted_during_response")
                    piece=response.read(min(65536,limit+1-len(wire_buffer)))
                    if not piece:
                        reached_eof=True
                        break
                    wire_buffer.extend(piece)
                wire=bytes(wire_buffer)
            if retrying and time.monotonic()>transport["retry_deadline"]:
                transport_failure(transport,"rate_limit_elapsed_budget_exhausted_after_response")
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
            continue
        diagnostic={"blob":blob,"part_index":pin.get("index"),"http_status":200,
            "expected_blob_bytes":pin["bytes"],"wire_bytes":len(wire),
            "wire_byte_limit":limit,"content_length":content_length,
            "content_length_status":content_length_status,"read_to_eof":reached_eof,
            "parse_character_offset":None,"parse_byte_offset":None,
            "parse_line":None,"parse_column":None,
            "retries_already_started":transport["retry_count"],
            "malformed_success_retries_for_blob":malformed_success_retries}
        if len(wire)>limit:
            diagnostic.update({"classification":"successful_envelope_size_limit_exceeded",
                "retry_eligible":False,"decision":"stop_wire_size_limit"})
            transport["diagnostics"].append(diagnostic)
            transport_failure(transport,"successful_envelope_size_limit_exceeded")
        try:
            value=json.loads(wire)
        except (json.JSONDecodeError,UnicodeDecodeError) as error:
            observed=time.monotonic()
            diagnostic.update({
                "classification":("short_successful_json_envelope"
                    if content_length is not None and len(wire)<content_length
                    else "malformed_successful_json_envelope"),
                "parse_error_type":type(error).__name__,
                "parse_character_offset":getattr(error,"pos",None),
                "parse_byte_offset":error.start if isinstance(error,UnicodeDecodeError) else None,
                "parse_line":getattr(error,"lineno",None),
                "parse_column":getattr(error,"colno",None),
                "retry_eligible":True})
            transport["diagnostics"].append(diagnostic)
            if malformed_success_retries>=1:
                diagnostic["decision"]="stop_malformed_success_retry_count"
                transport_failure(transport,"malformed_success_retry_count_exhausted")
            if transport["retry_count"]>=3:
                diagnostic["decision"]="stop_shared_retry_count_budget"
                transport_failure(transport,"shared_transport_retry_count_exhausted")
            if transport["retry_deadline"] is None:
                transport["retry_deadline"]=observed+300.0
            delay=1.0
            diagnostic["required_delay_seconds"]=delay
            remaining=transport["retry_deadline"]-time.monotonic()
            if delay>=remaining:
                diagnostic["decision"]="stop_shared_elapsed_budget"
                transport_failure(transport,"malformed_success_elapsed_budget_exhausted")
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
                transport_failure(transport,"malformed_success_elapsed_budget_exhausted_before_retry")
            transport["retry_count"]+=1
            malformed_success_retries+=1
            retrying=True
            continue
        break
    assert len(wire)<=limit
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


def read_core11_original_packets(authority,get):
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport["schema"]=="P196_CORE11_ORIGINAL_GROWING_PAIR_ENCODED_TRANSPORT_V1"
    assert transport["status"]=="EXACT_UNCHANGED_ORIGINAL_RECORDS_BOUNDED_TEXT_PACKET"
    assert transport["packet"]==authority["encoded_copy"]
    assert transport["encoding"]=="raw_utf8_json" and transport["files_field"]=="files"
    assert transport["records"]==2 and transport["raw_member_bytes"]==1239678
    assert transport["maximum_text_fetch_bytes"]==MAX_FETCH_BYTES==2097152
    assert transport["root_once_only_raw_authority"]==authority["raw_seal"]
    assert transport["records_modified"] is False and transport["raw_decodes"]==transport["proof_invocations"]==0
    copy_bytes=get(authority["encoded_copy"]);original_bytes=get(authority["original_prefix"])
    assert 0<len(copy_bytes)<=authority["encoded_copy"]["bytes"]==557715
    assert 0<len(original_bytes)<=authority["original_prefix"]["bytes"]==790964
    copied=json.loads(copy_bytes.decode("ascii"));original=json.loads(original_bytes.decode("ascii"))
    assert copied["schema"]=="P196_CORE11_ORIGINAL_GROWING_PAIR_OPAQUE_ENCODED_COPY_V1"
    assert copied["source_commit"]==authority["source_commit"]
    assert copied["terminal_commit"]==authority["terminal_report"]
    assert copied["run"]==52089737556 and copied["attempt"]==1
    assert copied["original_prefix"]==authority["original_prefix"]
    assert copied["records_unchanged"] is True and copied["raw_decode_count"]==0
    assert original["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert original["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert original["group"]=="core" and original["source_commit"]==authority["source_commit"]
    assert str(original["run_id"])=="52089737556" and str(original["run_attempt"])=="1"
    assert original["source_plan_sha256"]==authority["original_plan_sha256"]
    assert original["original_master_status"]=="failed" and original["original_process_returncode"]==1
    assert original["original_completed_targets"]==original["captured_complete_targets"]==authority["modules"]
    assert original["original_blocked_targets"]==authority["blocked_modules"]
    assert len(original["captured_complete_pairs"])==original["captured_endpoint_count"]==1
    assert original["accepted_input_count"]==173 and original["accepted_dependency_payloads_embedded"] is False
    assert original["acceptance_claimed"] is False and original["original_master_was_not_rewritten"] is True
    assert original["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert original["unaccepted_object_inventory"]=={}
    return copied,original


def validate_core11_original_authority(binding,row,admission,raw,review,target,
        raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):
    name=binding["module"]
    assert name=="P196.Actual196BSecondNongrowingRootOneGrowingRestriction"
    assert binding["original_group"]=="core" and binding["original_group_index"]==0
    assert authority["source_commit"]=="2e8a5d1adb64b22f9eb5cc342c91f9b1cb29d4cf"
    assert authority["terminal_report"]=="00f2f05ad17ba24ed2b2370589fde03d05e3d956"
    assert authority["run"]==52089737556 and authority["attempt"]==1 and authority["job"]==161065450349
    assert admission["schema"]=="P196_ROOT_CORE11_ORIGINAL_GROWING_PAIR_ADMISSION_V1"
    assert admission["status"]=="ACCEPTED_ORIGINAL_ONE_PAIR_NO_REBUILD" and admission["owner"]=="/root"
    assert admission["source_commit"]==authority["source_commit"]
    assert admission["terminal_commit"]==authority["terminal_report"]
    assert admission["original_run"]==52089737556 and admission["original_attempt"]==1
    assert admission["event"]=="push" and admission["whole_run_conclusion"]=="failure"
    assert admission["metadata_review"]==binding["original_metadata_review"]==row["original_metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==binding["original_target_binding"]==row["original_target_metadata_binding"]==authority["target_binding"]
    assert admission["raw_authority"]==binding["original_raw_authority"]==row["original_raw_authority"]==authority["raw_seal"]
    assert admission["encoded_copy"]==authority["encoded_copy"]
    assert admission["bounded_transport"]==authority["bounded_transport"]
    assert admission["input173_registry"]==authority["original_input_registry"]
    assert admission["input173_metadata"]==authority["original_input_metadata"]
    assert admission["counts"]=={"pairs":1,"members":2,"raw_bytes":1239678,"source_bytes":10454,
        "object_bytes":1229224,"printed_endpoints":1,"root_binding_checks":57,"failed_targets":1,"blocked_targets":3}
    assert len(admission["accepted_pairs"])==1
    pair=admission["accepted_pairs"][0]
    assert pair["module"]==name
    assert all(row[key]==value for key,value in pair.items() if key!="module")
    assert admission["failed_modules"]==authority["failed_modules"]
    assert admission["blocked_modules"]==authority["blocked_modules"]
    assert admission["original_failure_unchanged"] is True
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["actual196_resolved"] is False
    assert row["original_admission"]==binding["original_admission"]==authority["root_admission"]
    assert row["status"]=="ACCEPTED_ORIGINAL_CORE11_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["object_standalone_git_publication_claimed"] is True
    assert row["original_group"]=="core" and row["original_group_index"]==0
    assert row["original_whole_run_conclusion"]=="failure"
    assert target["schema"]=="p196.core11.original-completed-target-independent-binding.v1"
    assert target["status"]=="ONE_ORIGINAL_COMPLETE_TRIPLE_METADATA_VERIFIED_ROOT_ADMISSION_SEPARATE"
    assert target["reviewer"]=="/root/construction"
    assert target["original_source_commit"]==authority["source_commit"]
    assert target["original_terminal_commit"]==authority["terminal_report"]
    assert target["original_run"]==52089737556 and target["original_attempt"]==1 and target["original_job"]==161065450349
    assert target["original_group"]=="core" and target["original_index"]==0 and target["module"]==name
    assert target["object_standalone_git_publication_claimed"] is True
    assert target["complete_prefix"]==authority["original_prefix"]==row["original_complete_prefix"]
    assert target["original_target_receipt"]==authority["target_receipt"]==row["original_target_receipt"]
    assert target["raw_authority"]==authority["raw_seal"]
    assert target["raw_member_manifest"]==authority["raw_manifest"]
    assert target["raw_results"]==authority["raw_results"]
    assert pin_identity158(target["fixed_input_registry"])==authority["original_input_registry"]
    assert target["fixed_input_metadata"]==authority["original_input_metadata"]
    assert target["raw_decodes_by_reviewer"]==target["proof_invocations_by_reviewer"]==0
    assert target["original_run_repeated"] is False and target["canonical_admission"] is False
    assert target["registry_mutated"] is False and target["actual196_resolved"] is False
    assert target["imports"]==row["imports"]==["P196.Actual196BSecondNongrowingElevenAncestryCore"]
    assert target["namespace"]==row["namespace"] and target["resource_options"]==row["resource_options"]
    assert target["printed_endpoints"]==row["printed_endpoints"] and len(target["printed_endpoints"])==1
    assert target["printed_endpoint_literals"]==row["printed_endpoint_literals"]
    assert target["axioms"]==row["axioms"]
    assert target["source_mathematical_reviews"]==row["source_reviews"]
    assert target["source_provenances"]==row["source_provenances"]
    assert target["current_source_binding"]==row["current_source_binding"]
    assert len(target["direct_accepted_import_records"])==1
    for imported in target["direct_accepted_import_records"]:
        assert imported["module"] in previous_metadata["modules"]
        assert imported["record"]==previous_metadata["modules"][imported["module"]]
    assert target_receipt==target["full_original_target_record"]
    assert target_receipt["status"]=="passed" and target_receipt["stage"]=="complete"
    assert target_receipt["module"]==name and target_receipt["endpoints"]==row["printed_endpoints"]
    assert target_receipt["completed_predecessors"]==[] and target_receipt["predecessor_objects"]=={}
    assert target_receipt["source_sha256"]==row["source_sha256"]
    assert target_receipt["object_sha256"]==row["object_sha256"]
    assert target_receipt["build_axioms"]==target_receipt["axioms"]==row["axioms"]
    assert target_receipt["audit_source_sha256"]==target["imported_audit_source"]["sha256"]
    assert all(target_receipt[field] is True for field in (
        "source_unchanged","object_unchanged","object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    assert len(target["stages"])==len(stage_receipts)==3
    roles=("build","replay","endpoint_audit")
    names=("strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0")
    for role,wanted,stage,receipt in zip(roles,names,target["stages"],stage_receipts):
        assert stage["name"]==wanted and stage["receipt"]==row["original_stage_receipts"][role]
        assert stage["log"]==row["original_stage_logs"][role]
        assert receipt==stage["complete_original_record"]==target_receipt[role]
        assert receipt["name"]==wanted and receipt["status"]=="passed" and receipt["exit_code"]==0
        assert receipt["wall_timeout"] is False
        assert receipt["cpu_limit_seconds"]==1200 and receipt["wall_limit_seconds"]==1210
        assert receipt["address_space_limit_bytes"]==8589934592 and receipt["LEAN_NUM_THREADS"]=="1"
        assert len(receipt["cpu_affinity"])==1 and 0<=receipt["seconds"]<=1210
        assert 0<=receipt["cpu_user_seconds"]+receipt["cpu_system_seconds"]<=1200
        assert 0<=receipt["max_child_rss_so_far_kib"]<=8388608
        assert receipt["log_sha256"]==stage["log"]["sha256"]
    for endpoint in target["printed_endpoints"]:
        assert target["axioms"][endpoint]==["propext","Classical.choice","Quot.sound"]
    assert review["schema"]=="p196.core11.complete-independent-original-metadata-review.v1"
    assert review["status"]=="COMPLETE_INDEPENDENT_METADATA_PASS_ROOT_RAW_SEAL_REUSED"
    assert review["reviewer"]=="/root/construction"
    assert review["result"]["data_failed"]==0 and review["result"]["total_passed"]==2883
    assert review["result"]["findings"]==[] and review["result"]["candidate_changes"]==0
    assert review["original"]["source_commit"]==authority["source_commit"]
    assert review["original"]["terminal_commit"]==authority["terminal_report"]
    assert review["original"]["run"]==52089737556 and review["original"]["attempt"]==1
    assert review["original"]["job"]==161065450349
    assert review["outcome"]["whole_group"]=="failed"
    assert review["outcome"]["completed_targets"]==authority["modules"]
    assert review["outcome"]["failed_targets"]==authority["failed_modules"]
    assert review["outcome"]["blocked_targets"]==authority["blocked_modules"]
    assert review["outcome"]["new_verified_raw_members"]==2 and review["outcome"]["new_verified_raw_bytes"]==1239678
    assert review["completed_pair"]["complete_target_binding"]==authority["target_binding"]
    assert review["root_raw_authority"]==authority["raw_seal"] and review["original_prefix"]==authority["original_prefix"]
    assert raw["schema"]=="P196_CORE11_ROOT_COMPLETE_ONCE_ONLY_RAW_SEAL_V1"
    assert raw["status"]=="COMPLETE_TWO_NEW_ORIGINAL_MEMBERS"
    assert raw["source"]==authority["source_commit"] and raw["terminal"]==authority["terminal_report"]
    assert raw["run"]==52089737556 and raw["attempt"]==1 and raw["manifest"]==authority["raw_manifest"]
    assert raw["raw_members"]==raw["base64_calls"]==raw["zlib_decodes"]==2
    assert raw["raw_bytes"]==1239678 and raw["prior_accepted_redecodes"]==0
    assert raw["prior_seals"]=="COMPLETE_NEVER_REDECODE"
    assert len(raw["member_results"])==len(raw_manifest)==len(raw_results)==2
    for index,kind in enumerate(("source","object")):
        selected=binding["record_bindings"][kind];member=raw_manifest[index]
        sealed=raw["member_results"][index];result=raw_results[index]
        assert sealed["index"]==member["index"]==index
        assert sealed["module"]==member["module"]==name and sealed["role"]==member["role"]==kind
        assert sealed["raw"]==member["raw"]==selected["raw"]==target[kind]==pin_identity158(row[kind+"_record"])
        assert sealed["result"]==authority["raw_results"][index]
        assert member["group"]=="core" and member["prefix"]==authority["original_prefix"]
        assert member["path"]==selected["original_path"]
        assert member["original_encoded_record"]==selected["compact_record"]
        assert member["encoded_chars"]==selected["encoded_characters"]
        assert result["schema"]=="P196_CORE11_ONCE_ONLY_RAW_MEMBER_V1" and result["status"]=="PASS_RAW_IDENTITIES"
        assert result["intent"]==raw["intent"] and result["start"]==sealed["start"]
        assert result["member"]==member and result["actual"]==selected["raw"]
        assert result["base64_calls"]==result["zlib_decodes"]==1 and result["prior_accepted_redecodes"]==0
        assert result["original_encoded_record_unchanged"] is True and result["acceptance_claimed"] is False
        assert selected["raw"]["sha256"]==row[kind+"_sha256"] and selected["raw"]["bytes"]==row[kind+"_bytes"]
        assert member==selected["original_raw_manifest_member"]
    return {kind:binding["record_bindings"][kind]["raw"] for kind in ("source","object")}


def collect_previous174_members(manifest,registry,get):
    INPUT_PAIRS=174
    INPUT_MEMBERS=348
    TOTAL_RAW_MEMBER_BYTES=129713829
    MAX_DECODED_BYTES=134217728
    baseline=manifest["baseline173"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["core11_original_authority"]
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    target=json.loads(get(authority["target_binding"]))
    raw_manifest=json.loads(get(authority["raw_manifest"]))
    raw_results=[json.loads(get(pin)) for pin in authority["raw_results"]]
    target_receipt=json.loads(get(authority["target_receipt"]))
    stage_receipts=[json.loads(get(pin)) for pin in authority["stage_receipts"]]
    copied,original=read_core11_original_packets(authority,get)
    assert all(baseline[key] is True for key in (
        "all173_registry_module_records_and_order_preserved",
        "all445_fetch_identities_and_order_preserved","all_thirty_seven_original_pair_bindings_preserved"))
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
    assert previous_registry["schema"]=="P196_ACCEPTED_173_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT173_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==173
    assert pin_identity158(registry["base173_registry"])==pin_identity158(metadata["original173_registry"])==baseline["registry"]
    assert pin_identity158(metadata["original173_metadata"])==baseline["module_map"]
    assert registry["pairs"][:173]==previous_registry["pairs"]
    assert registry["all173_original_records_and_order_unchanged"] is True
    assert metadata["all173_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all279_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:173]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:279]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_174_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT174_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":174,"members":348,"raw_member_bytes":129713829,
        "source_bytes":2159077,"object_bytes":127554752,"base_pairs":173,"base_members":346,
        "base_raw_bytes":128474151,"added_pairs":1,"added_members":2,"added_raw_bytes":1239678,
        "accepted_project_edges":280}
    assert authority["original_input_registry"]==baseline["registry"]
    assert authority["original_input_metadata"]==baseline["module_map"]
    assert pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])==authority["root_admission"]
    assert pin_identity158(registry["independent_original_review"])==pin_identity158(metadata["independent_original_review"])==authority["metadata_review"]
    assert pin_identity158(metadata["original_raw_authority"])==authority["raw_seal"]
    assert pin_identity158(metadata["original_encoded_copy_authority"])==authority["encoded_copy"]
    assert pin_identity158(metadata["original_encoded_bounded_transport"])==authority["bounded_transport"]
    assert registry["frozen_Core11_inputs_changed"] is False and metadata["frozen_Core11_inputs_changed"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    assert registry["new_proof_admissions"]==metadata["new_proof_admissions"]==0
    assert registry["root_prior_admissions_materialized"]==metadata["root_prior_admissions_materialized"]==1
    added=manifest["added_original_pairs"][37:]
    assert len(manifest["added_original_pairs"])==38 and len(added)==1
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==["P196.Actual196BSecondNongrowingRootOneGrowingRestriction"]
    assert registry["pairs"][173:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[173:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert authority["complete_pairs"]==authority["printed_endpoints"]==1
    assert authority["creation_time_pending_labels_are_historical"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["original173_execution_scope_unchanged"] is True
    assert authority["whole_conclusion"]=="failure"
    paths={binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")}
    assert len(paths)==2 and set(copied["files"])==paths
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous173_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==346 and len(original_verification)==37
    assert sum(map(len,bodies.values()))==128474151
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    binding=added[0];name=binding["module"];row=metadata["modules"][name]
    assert binding["accepted_metadata_record"]==row
    accepted=validate_core11_original_authority(binding,row,admission,raw,review,target,
        raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority)
    pair=original["captured_complete_pairs"][0]
    assert binding["original_complete_pair"]==target["full_original_prefix_pair"]==pair
    assert pair["module"]==name and pair["index"]==0
    assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
    assert pair["receipt_sha256"]==row["original_target_receipt"]["sha256"]
    assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
    receipt_record=original["files"][pair["receipt_path"]]
    assert receipt_record["sha256"]==pair["receipt_sha256"] and receipt_record["bytes"]==row["original_target_receipt"]["bytes"]
    assert len(pair["stages"])==3
    for stage,record in zip(pair["stages"],target["stages"]):
        assert stage["name"]==record["name"] and stage["exit_code"]==0
        assert stage["receipt_sha256"]==record["receipt"]["sha256"] and stage["log_sha256"]==record["log"]["sha256"]
        for extension,key in (("json","receipt"),("log","log")):
            saved=original["files"]["gate/"+stage["name"]+"."+extension]
            assert saved["sha256"]==record[key]["sha256"] and saved["bytes"]==record[key]["bytes"]
    for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
        selected=binding["record_bindings"][kind]
        rel=prefix+name.replace(".","/")+suffix;safe(rel)
        assert selected["destination"]==row[kind]==rel
        assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
        assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
        assert selected["raw"]==accepted[kind]
        path=selected["original_path"];encoded=copied["files"][path]
        assert encoded==original["files"][path]
        assert set(encoded)=={"bytes","sha256","encoding","data"}
        assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
        assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
        assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_characters"]
        check_pin(encoded["data"].encode("ascii"),selected["encoded_data_identity"])
        canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
        check_pin(canonical,selected["compact_record"])
        assert selected["compact_record"]==row["original_encoded_locator"][kind+"_record"]
        matched=[item for item in target["encoded_original_records"] if item["role"]==kind]
        assert len(matched)==1 and matched[0]["path"]==path
        assert matched[0]["record"]==selected["compact_record"] and matched[0]["encoded_chars"]==selected["encoded_characters"]
        body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
        assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
        assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
        bodies[rel]=body;pins[rel]=selected["raw"]
    assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]==1239678
    imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
    assert imports==binding["imports"]==row["imports"]
    original_verification.append({"module":name,"original_admission":binding["original_admission"],
        "original_complete_prefix":authority["original_prefix"],"original_complete_pair":pair,
        "original_raw_authority":binding["original_raw_authority"],
        "original_metadata_review":binding["original_metadata_review"],
        "original_target_binding":binding["original_target_binding"],
        "raw_source_object_bytes":binding["raw_source_object_bytes"],
        "both_original_raw_identities_verified":True,"encoded_record_streams_preserved":True,
        "original_overall_run_conclusion":"failure","original_accepted_input_pairs":173,
        "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==38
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
    assert len(edges)==manifest["accepted_project_edges"]==280 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2159077
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==127554752
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_core12_original_packets(authority,get):
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport["schema"]=="p196.core12.unchanged-original-raw-transport.v1"
    assert transport["packet"]==authority["encoded_copy"] and transport["raw_seal"]==authority["raw_seal"]
    assert transport["encoding"]=="raw_utf8_json" and transport["files_field"]=="files"
    assert transport["records"]==4 and transport["raw_decodes"]==0
    copied=json.loads(get(authority["encoded_copy"]))
    original=json.loads(get(authority["original_prefix"]))
    assert copied["schema"]=="p196.core12.unchanged-original-record-copy.v1"
    assert copied["source"]==authority["source_commit"] and copied["terminal"]==authority["terminal_report"]
    assert copied["run"]==52101143265 and copied["attempt"]==1
    assert copied["original_complete_prefix"]==authority["original_prefix"]
    assert copied["original_raw_seal"]==authority["raw_seal"]
    assert copied["original_independent_metadata_review"]==authority["metadata_review"]
    assert copied["records"]==copied["raw_members"]==4 and copied["raw_member_bytes"]==1307593
    assert copied["raw_decodes"]==0 and copied["encoded_streams_changed"] is False
    assert copied["record_fingerprints_are_computed_subrecord_identities"] is True
    assert original["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert original["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert original["group"]=="core" and original["source_commit"]==authority["source_commit"]
    assert str(original["run_id"])=="52101143265" and str(original["run_attempt"])=="1"
    assert original["source_plan_sha256"]==authority["original_plan_sha256"]
    assert original["original_master_status"]=="failed" and original["original_process_returncode"]==1
    assert original["original_completed_targets"]==original["captured_complete_targets"]==authority["modules"]
    assert original["original_blocked_targets"]==authority["blocked_modules"]
    assert len(original["captured_complete_pairs"])==2 and original["captured_endpoint_count"]==4
    assert original["accepted_input_count"]==174 and original["accepted_dependency_payloads_embedded"] is False
    assert original["acceptance_claimed"] is False and original["original_master_was_not_rewritten"] is True
    assert original["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert original["unaccepted_object_inventory"]=={}
    return copied,original


def validate_core12_original_authority(binding,row,admission,raw,review,target_bindings,
        raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):
    name=binding["module"];index=binding["original_group_index"]
    assert index in (0,1) and name==authority["modules"][index]
    assert binding["original_group"]=="core" and binding["original_target_binding_index"]==index
    assert authority["source_commit"]=="40c63317b411de3da0276fff0c5e7f61d9ae5975"
    assert authority["terminal_report"]=="c53c0f26c8b6e5becb8c75ee8d29d09f8e6f21e7"
    assert authority["run"]==52101143265 and authority["attempt"]==1 and authority["job"]==161102101711
    assert admission["schema"]=="p196.core12.root-original-success-prefix-admission.v1"
    assert admission["status"]=="COMPLETE_TWO_ORIGINAL_CORE12_PAIRS_ACCEPTED" and admission["owner"]=="/root"
    assert admission["source_commit"]==authority["source_commit"]
    assert admission["terminal_commit"]==authority["terminal_report"]
    assert admission["original_run"]==52101143265 and admission["original_attempt"]==1
    assert admission["event"]=="push" and admission["whole_run_conclusion"]=="failure"
    assert admission["metadata_review"]==binding["original_metadata_review"]==row["original_metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==binding["original_target_binding"]==row["original_target_metadata_binding"]==authority["target_bindings"]
    assert admission["raw_authority"]==binding["original_raw_authority"]==row["original_raw_authority"]==authority["raw_seal"]
    assert admission["encoded_copy"]==authority["encoded_copy"] and admission["bounded_transport"]==authority["bounded_transport"]
    assert admission["input174_registry"]==authority["original_input_registry"]
    assert admission["input174_metadata"]==authority["original_input_metadata"]
    assert admission["counts"]=={"pairs":2,"members":4,"raw_bytes":1307593,"source_bytes":9761,
        "object_bytes":1297832,"printed_endpoints":4,"root_binding_checks":110,"failed_targets":1,"blocked_targets":8}
    assert len(admission["checks"])==110 and all(x["passed"] is True for x in admission["checks"])
    assert len(admission["accepted_pairs"])==2
    canonical=admission["accepted_pairs"][index]
    assert canonical["module"]==name and all(row[k]==v for k,v in canonical.items() if k!="module")
    assert admission["original_run_repeated"] is False
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["failed_and_blocked_admissions"]==0 and admission["actual196_resolved"] is False
    assert row["original_admission"]==binding["original_admission"]==authority["root_admission"]
    assert row["status"]=="ACCEPTED_ORIGINAL_CORE12_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["object_standalone_git_publication_claimed"] is False
    assert row["original_group"]=="core" and row["original_group_index"]==index
    assert row["original_whole_run_conclusion"]=="failure"
    assert target_bindings["schema"]=="P196_CORE12_ORIGINAL_COMPLETE_TARGET_BINDINGS_V1"
    assert target_bindings["status"]=="COMPLETE_INDEPENDENT_ORIGINAL_METADATA_BINDING_ROOT_ADMISSION_PENDING"
    assert target_bindings["reviewer"]=="/root/construction"
    scope=target_bindings["scope"]
    assert scope["source"]==authority["source_commit"] and scope["terminal"]==authority["terminal_report"]
    assert scope["run"]==52101143265 and scope["attempt"]==1 and scope["job"]==161102101711
    assert scope["input_pairs"]==174 and scope["input_members"]==348 and scope["input_raw_bytes"]==129713829
    assert target_bindings["complete_prefix"]==authority["original_prefix"]
    assert target_bindings["original_raw_seal"]==authority["raw_seal"]
    assert target_bindings["current_accepted_registry"]==authority["original_input_registry"]
    assert target_bindings["current_accepted_metadata"]==authority["original_input_metadata"]
    assert target_bindings["completed_counts"]=={"pairs":2,"source_bytes":9761,"object_bytes":1297832,
        "endpoint_count":4,"members":4,"raw_bytes":1307593}
    assert target_bindings["failed"]["module"]==authority["failed_modules"][0]
    assert [x["module"] for x in target_bindings["blocked"]]==authority["blocked_modules"]
    assert target_bindings["new_metadata_admissions"]==target_bindings["new_raw_decodes"]==target_bindings["accepted_proof_rebuilds"]==0
    assert target_bindings["actual196_resolved"] is False
    target=target_bindings["completed_pairs"][index]
    assert target["index"]==index and target["module"]==name
    assert target["status"]=="COMPLETE_ORIGINAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_ENDPOINTS"
    assert target["accepted"] is False and target["canonical_admission_owner"]=="/root"
    assert target["complete_prefix"]==row["original_complete_prefix"]==authority["original_prefix"]
    assert target["original_target_receipt"]==row["original_target_receipt"]==authority["target_receipts"][index]
    assert target["original_raw_seal"]==authority["raw_seal"]
    assert target["raw_decode_performed_by_this_reviewer"] is False
    for field in ("imports","namespace","resource_options","printed_endpoints","printed_endpoint_literals","axioms"):
        assert target[field]==row[field]
    assert target["object_standalone_git_publication_claimed"] is True
    assert target["dependency_edges"]==[{"from":name,"to":dep} for dep in row["imports"] if dep!="Std"]
    for dep in row["imports"]:
        assert dep=="Std" or dep in previous_metadata["modules"]
    assert target_receipt==target["original_target_full"]
    assert target_receipt["status"]=="passed" and target_receipt["stage"]=="complete"
    assert target_receipt["module"]==name and target_receipt["endpoints"]==row["printed_endpoints"]
    assert target_receipt["source_sha256"]==row["source_sha256"]
    assert target_receipt["object_sha256"]==row["object_sha256"]
    assert target_receipt["build_axioms"]==target_receipt["axioms"]==row["axioms"]
    assert target_receipt["completed_predecessors"]==authority["modules"][:index]
    assert target_receipt["predecessor_objects"]=={
        p["module"]:p["object_sha256"] for p in admission["accepted_pairs"][:index]}
    assert all(target_receipt[field] is True for field in (
        "source_unchanged","object_unchanged","object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    assert len(target["stage_bindings"])==len(stage_receipts)==3
    roles=("build","replay","endpoint_audit")
    stage_names=("strict-build-"+str(index),"official-same-object-replay-"+str(index),"audit-imported-endpoints-"+str(index))
    for role,wanted,stage,receipt in zip(roles,stage_names,target["stage_bindings"],stage_receipts):
        assert stage["name"]==wanted and stage["receipt"]==row["original_stage_receipts"][role]
        assert stage["log"]==row["original_stage_logs"][role]
        assert receipt==stage["full"]==target_receipt[role]
        assert receipt["name"]==wanted and receipt["status"]=="passed" and receipt["exit_code"]==0
        assert receipt["wall_timeout"] is False
        assert receipt["cpu_limit_seconds"]==1200 and receipt["wall_limit_seconds"]==1210
        assert receipt["address_space_limit_bytes"]==8589934592 and receipt["LEAN_NUM_THREADS"]=="1"
        assert len(receipt["cpu_affinity"])==1 and 0<=receipt["seconds"]<=1210
        assert 0<=receipt["cpu_user_seconds"]+receipt["cpu_system_seconds"]<=1200
        assert 0<=receipt["max_child_rss_so_far_kib"]<=8388608
        assert receipt["log_sha256"]==stage["log"]["sha256"]
    for endpoint in target["printed_endpoints"]:
        assert set(target["axioms"][endpoint])<=set(("propext","Classical.choice","Quot.sound"))
    assert review["schema"]=="P196_CORE12_ORIGINAL_COMPLETE_METADATA_INDEPENDENT_REVIEW_V1"
    assert review["status"]=="COMPLETE_INDEPENDENT_PASS9651_ROOT_CANONICAL_ADMISSION_PENDING"
    assert review["reviewer"]=="/root/construction" and review["scope"]==scope
    assert review["summary"]["data_fail"]==0 and review["summary"]["complete_pass_count"]==9651
    assert review["summary"]["metadata_findings"]==[]
    assert review["summary"]["complete_targets"]==2 and review["summary"]["failed_targets"]==1
    assert review["summary"]["blocked_targets"]==8 and review["summary"]["new_original_raw_bytes"]==1307593
    assert review["complete_target_bindings"]==authority["target_bindings"]
    assert review["candidate_changed"] is False and review["canonical_admission_claimed"] is False
    assert raw["schema"]=="P196_CORE12_ONCE_ONLY_RAW_SEAL_V1" and raw["status"]=="COMPLETE_FOUR_NEW_ORIGINAL_MEMBERS"
    assert raw["source"]==authority["source_commit"] and raw["terminal"]==authority["terminal_report"]
    assert raw["run"]==52101143265 and raw["attempt"]==1 and raw["manifest"]==authority["raw_manifest"]
    assert raw["counts"]=={"pairs":2,"members":4,"raw_bytes":1307593,"base64_calls":4,"zlib_decodes":4}
    assert raw["prior_accepted_redecodes"]==raw["replay_or_proof_invocations"]==0
    assert raw["acceptance_claimed"] is False and raw["actual196_resolved"] is False
    assert len(raw["members"])==len(raw_manifest)==len(raw_results)==4
    assert target["original_raw_members"]==raw["members"][2*index:2*index+2]
    for offset,kind in enumerate(("source","object")):
        j=2*index+offset;selected=binding["record_bindings"][kind]
        sealed=raw["members"][j];member=raw_manifest[j];result=raw_results[j]
        assert sealed["index"]==member["index"]==j
        assert sealed["member"]==member==selected["original_raw_manifest_member"]
        assert member["module"]==name and member["kind"]==kind
        assert member["path"]==selected["original_path"] and member["original_prefix"]==authority["original_prefix"]
        assert member["raw"]==sealed["actual"]==selected["raw"]==target[kind]
        assert member["original_encoded_record"]==selected["compact_record"]
        assert sealed["result"]==authority["raw_results"][j]==selected["raw_seal_result"]
        assert result["schema"]=="P196_CORE12_ONCE_ONLY_RAW_MEMBER_V1" and result["status"]=="PASS_RAW_IDENTITIES"
        assert result["intent"]==raw["intent"] and result["start"]==sealed["start"]
        assert result["member"]==member and result["actual"]==selected["raw"]
        assert result["base64_calls"]==result["zlib_decodes"]==1 and result["prior_accepted_redecodes"]==0
        assert result["original_encoded_record_unchanged"] is True and result["acceptance_claimed"] is False
        assert selected["raw"]["sha256"]==row[kind+"_sha256"] and selected["raw"]["bytes"]==row[kind+"_bytes"]
    return target


def collect_previous176_members(manifest,registry,get):
    INPUT_PAIRS,INPUT_MEMBERS,TOTAL_RAW_MEMBER_BYTES,MAX_DECODED_BYTES=176,352,131021422,134217728
    baseline=manifest["baseline174"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["core12_original_authority"]
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    target_bindings=json.loads(get(authority["target_bindings"]))
    raw_manifest=json.loads(get(authority["raw_manifest"]))
    raw_results=[json.loads(get(pin)) for pin in authority["raw_results"]]
    target_receipts=[json.loads(get(pin)) for pin in authority["target_receipts"]]
    stage_receipts=[[json.loads(get(pin)) for pin in group] for group in authority["stage_receipts"]]
    copied,original=read_core12_original_packets(authority,get)
    assert all(baseline[k] is True for k in (
        "all174_registry_module_records_and_order_preserved",
        "all462_fetch_identities_and_order_preserved","all_thirty_eight_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-eleven-core174.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==174 and previous_manifest["input_members"]==348
    assert previous_manifest["input_raw_bytes"]==129713829
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:462]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:38]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:174]
    assert previous_registry["schema"]=="P196_ACCEPTED_174_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT174_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==174
    assert pin_identity158(registry["base174_registry"])==pin_identity158(metadata["original174_registry"])==baseline["registry"]
    assert pin_identity158(metadata["original174_metadata"])==baseline["module_map"]
    assert registry["pairs"][:174]==previous_registry["pairs"]
    assert registry["all174_original_records_and_order_unchanged"] is True
    assert metadata["all174_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all280_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:174]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:280]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_176_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT176_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":176,"members":352,"raw_member_bytes":131021422,
        "source_bytes":2168838,"object_bytes":128852584,"base_pairs":174,"base_members":348,
        "base_raw_bytes":129713829,"added_pairs":2,"added_members":4,"added_raw_bytes":1307593,
        "accepted_project_edges":282}
    assert authority["original_input_registry"]==baseline["registry"]
    assert authority["original_input_metadata"]==baseline["module_map"]
    assert pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])==authority["root_admission"]
    assert pin_identity158(registry["independent_original_review"])==pin_identity158(metadata["independent_original_review"])==authority["metadata_review"]
    assert pin_identity158(metadata["original_raw_authority"])==authority["raw_seal"]
    assert pin_identity158(metadata["original_encoded_copy_authority"])==authority["encoded_copy"]
    assert pin_identity158(metadata["original_encoded_bounded_transport"])==authority["bounded_transport"]
    assert registry["frozen_Core12_inputs_changed"] is False and metadata["frozen_Core12_inputs_changed"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    assert registry["new_proof_admissions"]==metadata["new_proof_admissions"]==0
    assert registry["root_prior_admissions_materialized"]==metadata["root_prior_admissions_materialized"]==2
    added=manifest["added_original_pairs"][38:]
    assert len(manifest["added_original_pairs"])==40 and len(added)==2
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==["P196.LowZeroForwardCounterexample","P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness"]
    assert registry["pairs"][174:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[174:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert authority["complete_pairs"]==2 and authority["printed_endpoints"]==4
    assert authority["creation_time_pending_labels_are_historical"] is True
    assert authority["canonical_record_body_join_complete"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["original174_execution_scope_unchanged"] is True
    assert authority["whole_conclusion"]=="failure"
    paths={binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")}
    assert len(paths)==4 and set(copied["files"])==paths
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous174_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==348 and len(original_verification)==38
    assert sum(map(len,bodies.values()))==129713829
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for index,binding in enumerate(added):
        name=binding["module"];row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        target=validate_core12_original_authority(binding,row,admission,raw,review,target_bindings,
            raw_manifest,raw_results,target_receipts[index],stage_receipts[index],previous_metadata,authority)
        pair=original["captured_complete_pairs"][index]
        assert binding["original_complete_pair"]==row["original_complete_pair"]==pair
        assert pair["module"]==name and pair["index"]==index
        assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==row["original_target_receipt"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        receipt_record=original["files"][pair["receipt_path"]]
        assert receipt_record["sha256"]==pair["receipt_sha256"] and receipt_record["bytes"]==row["original_target_receipt"]["bytes"]
        assert len(pair["stages"])==3
        for stage,record in zip(pair["stages"],target["stage_bindings"]):
            assert stage["name"]==record["name"] and stage["exit_code"]==0
            assert stage["receipt_sha256"]==record["receipt"]["sha256"] and stage["log_sha256"]==record["log"]["sha256"]
            for extension,key in (("json","receipt"),("log","log")):
                saved=original["files"]["gate/"+stage["name"]+"."+extension]
                assert saved["sha256"]==record[key]["sha256"] and saved["bytes"]==record[key]["bytes"]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            path=selected["original_path"];encoded=copied["files"][path]
            assert encoded==original["files"][path]
            assert set(encoded)=={"bytes","sha256","encoding","data"}
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_characters"]
            check_pin(encoded["data"].encode("ascii"),selected["encoded_data_identity"])
            canonical=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            check_pin(canonical,selected["compact_record"])
            assert selected["compact_record"]==row["original_encoded_locator"][kind+"_record"]
            target_record=target[kind+"_record"]
            assert target_record["record_identity"]==selected["compact_record"]
            assert target_record["encoded_text_identity"]==selected["encoded_data_identity"]
            assert target_record["raw_bytes"]==selected["raw"]["bytes"]
            assert target_record["raw_sha256"]==selected["raw"]["sha256"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":authority["original_prefix"],"original_complete_pair":pair,
            "original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],
            "original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"encoded_record_streams_preserved":True,
            "original_overall_run_conclusion":"failure","original_accepted_input_pairs":174,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==40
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
    assert len(edges)==manifest["accepted_project_edges"]==282 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2168838
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==128852584
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_core15_original_packets(authority,get):
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport["schema"]=="p196.core15.original-three-pair-bounded-opaque-transport.v1"
    assert transport["status"]=="EXACT_UTF8_TEXT_CHUNKS_NO_MEMBER_DECODING"
    assert transport["whole"]==authority["encoded_copy"]
    assert transport["encoding"]=="utf8-concatenation" and transport["maximum_chunk_bytes"]==950000
    assert transport["expected_member_records"]==6 and transport["author_raw_member_decodes"]==0
    assert transport["original_complete_prefix"]==authority["original_prefix"]
    assert transport["root_once_only_raw_seal"]==authority["raw_seal"]
    assert transport["chunks"]==authority["encoded_chunks"] and len(transport["chunks"])==1
    parts=[];offset=0
    for index,chunk in enumerate(transport["chunks"]):
        assert chunk["index"]==index and chunk["utf8_offset"]==offset
        assert 0<chunk["bytes"]<=950000
        body=get(chunk);parts.append(body);offset+=len(body)
    copied_raw=check_pin(b"".join(parts),authority["encoded_copy"])
    copied=json.loads(copied_raw)
    original_raw=get(authority["original_prefix"])
    original_text=original_raw.decode("utf-8")
    assert original_text.isascii()
    original=json.loads(original_raw)
    assert copied["schema"]=="p196.core15.original-three-pair-opaque-member-copy.v1"
    assert copied["status"]=="EXACT_ORIGINAL_ENCODED_RECORD_COPY_ROOT_RAW_ALREADY_SEALED"
    assert copied["original_complete_prefix"]==authority["original_prefix"]
    assert copied["canonical_admission"]==authority["root_admission"]
    assert copied["independent_original_metadata_review"]==authority["metadata_review"]
    assert copied["root_once_only_raw_seal"]==authority["raw_seal"]
    assert copied["counts"]=={"pairs":3,"members":6,"raw_bytes":1865700}
    assert copied["author_raw_member_decodes"]==0
    assert copied["record_order"]==sorted(copied["files"]) and len(copied["files"])==6
    assert original["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert original["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert original["group"]=="core" and original["source_commit"]==authority["source_commit"]
    assert str(original["run_id"])=="52137873394" and str(original["run_attempt"])=="1"
    assert original["source_plan_sha256"]==authority["original_plan_sha256"]
    assert original["original_master_status"]=="failed" and original["original_process_returncode"]==1
    assert original["original_completed_targets"]==original["captured_complete_targets"]==authority["modules"]
    assert original["original_blocked_targets"]==authority["blocked_modules"]
    assert len(original["captured_complete_pairs"])==3 and original["captured_endpoint_count"]==6
    assert original["accepted_input_count"]==176 and original["accepted_dependency_payloads_embedded"] is False
    assert original["acceptance_claimed"] is False and original["original_master_was_not_rewritten"] is True
    assert original["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert original["unaccepted_object_inventory"]=={}
    for path,record in copied["files"].items():
        safe(path)
        assert record==original["files"][path]
        assert set(record)=={"bytes","sha256","encoding","data"}
        assert record["encoding"]=="zlib+base64" and type(record["data"]) is str
    return copied,original,original_text


def validate_core15_original_authority(binding,row,admission,raw,review,target_bindings,
        raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):
    name=binding["module"];index=binding["original_target_index"]
    assert type(index) is int and 0<=index<3
    assert admission["schema"]=="p196.core15.root-original-three-pair-canonical-admission.v1"
    assert admission["owner"]=="/root" and admission["status"]=="ACCEPTED_ORIGINAL_THREE_PAIRS_NO_REBUILD"
    assert admission["source_commit"]==authority["source_commit"]
    assert admission["terminal_commit"]==authority["terminal_report"]
    assert admission["original_run"]==52137873394 and admission["original_attempt"]==1
    assert admission["event"]=="push" and admission["whole_run_conclusion"]=="failure"
    assert admission["metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==authority["target_bindings"]
    assert admission["raw_authority"]==authority["raw_seal"]
    assert admission["input176_registry"]==authority["original_input_registry"]
    assert admission["input176_metadata"]==authority["original_input_metadata"]
    assert admission["counts"]["pairs"]==3 and admission["counts"]["members"]==6
    assert admission["counts"]["raw_bytes"]==1865700 and admission["counts"]["printed_endpoints"]==6
    assert admission["counts"]["source_bytes"]==29244 and admission["counts"]["object_bytes"]==1836456
    assert admission["counts"]["root_binding_checks"]==288 and admission["counts"]["failed_checks"]==0
    assert admission["failed_modules"]==authority["failed_modules"]
    assert admission["blocked_modules"]==authority["blocked_modules"]
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==0
    assert admission["raw_redecodes"]==0 and admission["original_run_repeated"] is False
    assert admission["actual196_resolved"] is False
    canonical=admission["accepted_pairs"][index]
    assert canonical["module"]==name and all(row[key]==value for key,value in canonical.items())
    assert binding["canonical_record"]==canonical and binding["accepted_metadata_record"]==row
    assert row["status"]=="ACCEPTED_ORIGINAL_CORE15_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["original_target_metadata_binding"]==authority["target_bindings"]
    assert row["original_target_metadata_field"]=="target_bindings"
    assert row["original_target_metadata_index"]==index
    assert row["original_metadata_review"]==authority["metadata_review"]
    assert row["original_raw_authority"]==authority["raw_seal"]
    assert row["original_source_ref"]==authority["source_commit"]
    assert row["original_terminal_report_ref"]==authority["terminal_report"]
    assert row["original_run"]==52137873394 and row["original_attempt"]==1
    assert row["original_group"]=="core" and row["original_group_index"]==index
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["source_or_object_redecodes"]==0 and row["original_whole_run_conclusion"]=="failure"
    assert row["object_standalone_git_publication_claimed"] is False
    assert all(dependency=="Std" or dependency in previous_metadata["modules"] for dependency in row["imports"])
    assert review["schema"]=="p196.core15.complete-original-metadata-and-root-raw-independent-review.v1"
    assert review["reviewer"]=="/root/cap_analysis"
    assert review["status"]=="PASS_COMPLETE_ORIGINAL_METADATA_AND_ROOT_RAW_JOIN_ADMISSION_READY"
    assert review["source"]==authority["source_commit"] and review["terminal"]==authority["terminal_report"]
    assert review["run"]==52137873394 and review["attempt"]==1 and review["original_conclusion"]=="failure"
    assert review["root_once_only_raw_seal"]==authority["raw_seal"]
    assert review["root_raw_manifest"]==authority["raw_manifest"]
    assert review["final_complete_target_bindings"]==authority["target_bindings"]
    assert review["counts"]["completed_pairs"]==3 and review["counts"]["raw_members"]==6
    assert review["counts"]["raw_bytes"]==1865700 and review["counts"]["endpoints"]==6
    assert review["counts"]["total"]==6297 and review["counts"]["failed_checks"]==0
    assert review["raw_object_reads"]==review["raw_decodes"]==review["proof_invocations"]==review["original_reruns"]==0
    assert review["candidate_findings"]==[] and review["candidate_changes"]==0
    assert raw["schema"]=="p196.core15.root-original-once-only-raw-seal.v1"
    assert raw["owner"]=="/root" and raw["status"]=="PASS_ALL_SIX_ORIGINAL_RAW_IDENTITIES_NO_REDECODE_PERMITTED"
    assert raw["source"]==authority["source_commit"] and raw["terminal"]==authority["terminal_report"]
    assert raw["run"]==52137873394 and raw["attempt"]==1 and raw["manifest"]==authority["raw_manifest"]
    assert raw["counts"]=={"pairs":3,"members":6,"raw_bytes":1865700,"source_bytes":29244,
        "object_bytes":1836456,"base64_calls":6,"zlib_decodes":6,"raw_identity_checks":18,"failures":0}
    assert raw["all_original_encoded_records_unchanged"] is True
    assert raw["prior_accepted_redecodes"]==raw["failed_or_blocked_member_decodes"]==0
    assert raw["proof_invocations"]==raw["original_attempt_reruns"]==0
    assert len(raw_manifest)==len(raw_results)==len(raw["members"])==6
    assert target_bindings["schema"]=="p196.core15.final-original-complete-target-bindings.v1"
    assert target_bindings["status"]=="COMPLETE_ORIGINAL_METADATA_AND_ROOT_RAW_JOIN_ADMISSION_READY"
    assert target_bindings["root_once_only_raw_seal"]==authority["raw_seal"]
    assert len(target_bindings["target_bindings"])==3
    target=target_bindings["target_bindings"][index]
    check_pin(json.dumps(target,ensure_ascii=False,separators=(",",":")).encode("utf-8"),
              binding["target_binding_record"])
    assert target["module"]==name and target["group"]=="core" and target["index"]==index
    assert target["original"]["source_commit"]==authority["source_commit"]
    assert target["original"]["terminal_commit"]==authority["terminal_report"]
    assert target["original"]["run"]==52137873394 and target["original"]["attempt"]==1
    assert target["original"]["prefix"]==authority["original_prefix"]
    assert target["original"]["plan"]["sha256"]==authority["original_plan_sha256"]
    assert target["original_target_receipt"]==row["original_target_receipt"]==authority["target_receipts"][index]
    assert target["imports"]==row["imports"] and target["resource_options"]==row["resource_options"]
    assert target["endpoints"]==row["printed_endpoints"] and target["axioms"]==row["axioms"]
    assert target["current_metadata_eligibility"]=="COMPLETE_ORIGINAL_STRICT_REPLAY_IMPORTED_AUDIT_WITH_ROOT_RAW_IDENTITIES_SEALED"
    assert target["root_once_only_raw_seal"]==authority["raw_seal"]
    assert target_receipt["module"]==name and target_receipt["status"]=="passed"
    assert target_receipt["stage"]=="complete" and target_receipt["endpoints"]==row["printed_endpoints"]
    assert target_receipt["source_sha256"]==row["source_sha256"]
    assert target_receipt["object_sha256"]==row["object_sha256"]
    assert target_receipt["axioms"]==target_receipt["build_axioms"]==row["axioms"]
    assert all(set(value)<={"propext","Classical.choice","Quot.sound"} for value in row["axioms"].values())
    assert target_receipt["completed_predecessors"]==target["completed_predecessors"]==authority["modules"][:index]
    assert target_receipt["predecessor_objects"]==target["predecessor_objects"]
    assert target_receipt["predecessor_objects"]=={
        item["module"]:item["object_sha256"] for item in admission["accepted_pairs"][:index]}
    assert all(target_receipt[key] is True for key in ("source_unchanged","object_unchanged",
        "object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    base="/home/runner/work/_temp/p196-hosted-actual196-eleven-core15/"
    gate=base+"outputs/hosted_actual196_eleven_core15_core_attempt01/"
    assert target_receipt["source"]==gate+"payload/"+row["source"]
    assert target_receipt["object"]==gate+"payload/"+row["object"]
    expected_commands=[
        [base+"runtime/lean-4.19.0-linux/bin/lean","-j1","-DwarningAsError=true","-o",
         gate+"payload/"+row["object"],gate+"payload/"+row["source"]],
        [base+"runtime/lean4checker/.lake/build/bin/lean4checker",name],
        [base+"runtime/lean-4.19.0-linux/bin/lean","-j1","-DwarningAsError=true",gate+"AuditTarget"+str(index)+".lean"]]
    stage_names=("strict-build","official-same-object-replay","audit-imported-endpoints")
    target_fields=("build","replay","endpoint_audit")
    assert len(stage_receipts)==len(target["stages"])==3
    for j,(stem,field,action,evidence,command) in enumerate(zip(
            stage_names,target_fields,stage_receipts,target["stages"],expected_commands)):
        assert action==target_receipt[field]
        assert action["name"]==stem+"-"+str(index) and action["command"]==evidence["command"]==command
        assert evidence["stage"]==stem and evidence["status"]=="passed" and evidence["exit_code"]==0
        assert evidence["receipt"]==authority["stage_receipts"][index][j]
        assert row["original_stage_evidence"][stem]["receipt"]==evidence["receipt"]
        assert row["original_stage_evidence"][stem]["log"]==evidence["log"]
        assert action["status"]=="passed" and action["exit_code"]==0 and action["wall_timeout"] is False
        assert action["cpu_limit_seconds"]==1200 and action["wall_limit_seconds"]==1210
        assert action["address_space_limit_bytes"]==8589934592 and action["LEAN_NUM_THREADS"]=="1"
        assert len(action["cpu_affinity"])==1 and action["cpu_affinity"]==stage_receipts[0]["cpu_affinity"]
        assert action["cwd"]==gate+"payload/sources" and action["LEAN_PATH"]==gate+"payload/lib"
        assert action["log"]==gate+stem+"-"+str(index)+".log"
        assert action["log_sha256"]==evidence["log"]["sha256"]
    for j,kind in enumerate(("source","object")):
        member_index=2*index+j
        member=raw_manifest[member_index];sealed=raw["members"][member_index];result=raw_results[member_index]
        selected=binding["record_bindings"][kind];opaque=target["opaque_members"][kind]
        assert member["index"]==member_index and member["target_index"]==index
        assert member["module"]==name and member["kind"]==kind and member["group"]=="core"
        assert member["prefix"]==authority["original_prefix"] and member["record_path"]==selected["original_path"]
        assert member["expected_raw"]==target[kind]==selected["raw"]
        assert member["original_exact_record_pin"]==opaque["exact_original_record_text_pin"]==selected["exact_original_record"]
        assert member["original_compact_record_pin"]==selected["compact_record"]
        assert member["base64_ascii_pin"]==opaque["base64_ascii_pin"]==selected["encoded_data_identity"]
        assert opaque==row["original_encoded_locators"][kind]
        assert opaque["expected_raw"]==selected["raw"] and opaque["record_path"]==selected["original_path"]
        assert opaque["exact_original_data_json_lexeme_pin"]==selected["exact_original_data_json_lexeme"]
        assert sealed["index"]==member_index and sealed["module"]==name and sealed["kind"]==kind
        assert sealed["raw"]==selected["raw"] and sealed["result"]==authority["raw_results"][member_index]
        assert sealed["base64_calls"]==sealed["zlib_decodes"]==1
        assert result["schema"]=="p196.core15.root-once-only-member-result.v1"
        assert result["status"]=="PASS_EXACT_ORIGINAL_RAW_IDENTITIES" and result["owner"]=="/root"
        assert result["member_index"]==member_index and result["member"]==member
        assert result["actual"]==selected["raw"] and result["start"]==sealed["start"]
        assert result["base64_calls"]==result["zlib_decodes"]==1
        assert result["original_encoded_record_unchanged"] is True
        assert result["prior_accepted_redecodes"]==result["proof_invocations"]==0
        assert row[kind+"_sha256"]==selected["raw"]["sha256"] and row[kind+"_bytes"]==selected["raw"]["bytes"]
        expected_git=row["source_blob"] if kind=="source" else row["object_git_blob_sha1_computed"]
        assert expected_git==selected["raw"]["blob"]
    return target


def collect_previous179_members(manifest,registry,get):
    INPUT_PAIRS,INPUT_MEMBERS,TOTAL_RAW_MEMBER_BYTES,MAX_DECODED_BYTES=179,358,132887122,134217728
    baseline=manifest["baseline176"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["core15_original_authority"]
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    target_bindings=json.loads(get(authority["target_bindings"]))
    raw_manifest=json.loads(get(authority["raw_manifest"]))
    raw_results=[json.loads(get(pin)) for pin in authority["raw_results"]]
    target_receipts=[json.loads(get(pin)) for pin in authority["target_receipts"]]
    stage_receipts=[[json.loads(get(pin)) for pin in group] for group in authority["stage_receipts"]]
    copied,original,original_text=read_core15_original_packets(authority,get)
    assert all(baseline[k] is True for k in (
        "all176_registry_module_records_and_order_preserved",
        "all485_fetch_identities_and_order_preserved","all_forty_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-eleven-core176.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==176 and previous_manifest["input_members"]==352
    assert previous_manifest["input_raw_bytes"]==131021422
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:485]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:40]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["requirements"]==manifest["requirements"]
    assert previous_manifest["data_scope"]==manifest["data_scope"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:176]
    assert previous_registry["schema"]=="P196_ACCEPTED_176_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT176_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==176
    assert pin_identity158(registry["base176_registry"])==pin_identity158(metadata["original176_registry"])==baseline["registry"]
    assert pin_identity158(registry["base176_metadata"])==pin_identity158(metadata["original176_metadata"])==baseline["module_map"]
    assert registry["pairs"][:176]==previous_registry["pairs"]
    assert registry["all176_original_records_and_order_unchanged"] is True
    assert metadata["all176_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all282_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:176]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:282]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_179_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="ROOT_ADMITTED_ROWS_MATERIALIZED_INDEPENDENT_UNION_REVIEW_PENDING"
    assert registry["status"]==metadata["status"]
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":179,"members":358,"raw_member_bytes":132887122,
        "source_bytes":2198082,"object_bytes":130689040,"base_pairs":176,"base_members":352,
        "base_raw_bytes":131021422,"added_pairs":3,"added_members":6,"added_raw_bytes":1865700,
        "accepted_project_edges":287}
    assert authority["original_input_registry"]==baseline["registry"]
    assert authority["original_input_metadata"]==baseline["module_map"]
    assert pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])==authority["root_admission"]
    assert pin_identity158(registry["independent_original_review"])==pin_identity158(metadata["independent_original_review"])==authority["metadata_review"]
    assert pin_identity158(metadata["original_raw_authority"])==authority["raw_seal"]
    assert pin_identity158(metadata["original_encoded_copy_authority"])==authority["encoded_copy"]
    assert pin_identity158(metadata["original_encoded_bounded_transport"])==authority["bounded_transport"]
    assert registry["frozen_Core15_inputs_changed"] is False and metadata["frozen_Core15_inputs_changed"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    assert registry["new_proof_admissions"]==metadata["new_proof_admissions"]==0
    assert registry["root_prior_admissions_materialized"]==metadata["root_prior_admissions_materialized"]==3
    assert registry["raw_objects_decoded"]==metadata["raw_objects_decoded"]==0
    assert registry["accepted_rebuilds"]==metadata["accepted_proofs_rebuilt"]==0
    added=manifest["added_original_pairs"][40:]
    assert len(manifest["added_original_pairs"])==43 and len(added)==3
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==["P196.Actual196BSecondNongrowingRootOneLowReturnObstruction",
        "P196.Actual196BSecondNongrowingRootOneLowBranchBoundary",
        "P196.Actual196BSecondNongrowingRootOneDeadTen"]
    assert registry["pairs"][176:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[176:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert authority["complete_pairs"]==3 and authority["printed_endpoints"]==6
    assert authority["creation_time_pending_labels_are_historical"] is True
    assert authority["canonical_record_body_join_complete"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["original176_execution_scope_unchanged"] is True
    assert authority["whole_conclusion"]=="failure"
    paths={binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")}
    assert len(paths)==6 and set(copied["files"])==paths
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous176_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==352 and len(original_verification)==40
    assert sum(map(len,bodies.values()))==131021422
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for index,binding in enumerate(added):
        name=binding["module"];row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        target=validate_core15_original_authority(binding,row,admission,raw,review,target_bindings,
            raw_manifest,raw_results,target_receipts[index],stage_receipts[index],previous_metadata,authority)
        pair=original["captured_complete_pairs"][index]
        assert binding["original_complete_pair"]==row["original_complete_pair"]==pair
        assert pair["module"]==name and pair["index"]==index
        assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==row["original_target_receipt"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        receipt_record=original["files"][pair["receipt_path"]]
        assert receipt_record["sha256"]==pair["receipt_sha256"] and receipt_record["bytes"]==row["original_target_receipt"]["bytes"]
        assert len(pair["stages"])==3
        for stage,evidence in zip(pair["stages"],target["stages"]):
            assert stage["name"]==evidence["stage"]+"-"+str(index) and stage["exit_code"]==0
            assert stage["receipt_sha256"]==evidence["receipt"]["sha256"]
            assert stage["log_sha256"]==evidence["log"]["sha256"]
            for extension,key in (("json","receipt"),("log","log")):
                saved=original["files"]["gate/"+stage["name"]+"."+extension]
                assert saved["sha256"]==evidence[key]["sha256"] and saved["bytes"]==evidence[key]["bytes"]
        assert row["original_encoded_locator"]["packet"]==authority["encoded_copy"]
        assert row["original_encoded_locator"]["bounded_transport"]==authority["bounded_transport"]
        assert row["original_encoded_locator"]["encoded_streams_changed"] is False
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            path=selected["original_path"];encoded=copied["files"][path]
            assert encoded==original["files"][path]
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_characters"]
            check_pin(encoded["data"].encode("ascii"),selected["encoded_data_identity"])
            compact=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            check_pin(compact,selected["compact_record"])
            opaque=target["opaque_members"][kind]
            exact_record=original_text[opaque["record_utf16_start"]:opaque["record_utf16_end"]]
            check_pin(exact_record.encode("utf-8"),selected["exact_original_record"])
            assert json.loads(exact_record)==encoded
            exact_data=json.dumps(encoded["data"],ensure_ascii=False,separators=(",",":")).encode("ascii")
            check_pin(exact_data,selected["exact_original_data_json_lexeme"])
            assert selected["exact_original_record"]==row["original_encoded_locator"][kind+"_record"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":authority["original_prefix"],"original_complete_pair":pair,
            "original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],
            "original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"encoded_record_streams_preserved":True,
            "original_overall_run_conclusion":"failure","original_accepted_input_pairs":176,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==43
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
    assert len(edges)==manifest["accepted_project_edges"]==287 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2198082
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==130689040
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_core17_original_packets(authority,get):
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport["schema"]=="P196_CORE17_TWO_ORIGINAL_PAIRS_OPAQUE_TRANSPORT_V1"
    assert transport["status"]=="COMPLETE_EXACT_OPAQUE_LEXEMES_NO_DECODER"
    assert transport["whole"]==authority["encoded_copy"]
    assert transport["fetches"]==[authority["encoded_copy"]] and transport["fetch_count"]==1
    assert transport["total_fetch_bytes"]==authority["encoded_copy"]["bytes"]
    assert transport["per_fetch_limit"]==MAX_FETCH_BYTES
    assert transport["reassemble"]=="single exact UTF-8 JSON blob"
    assert transport["original_admission"]==authority["root_admission"]
    assert transport["closed_Root_raw_seal"]==authority["raw_seal"]
    assert transport["original_independent_metadata_review"]==authority["metadata_review"]
    assert transport["raw_decodes"]==transport["proof_invocations"]==0
    copied_raw=get(authority["encoded_copy"])
    copied_text=copied_raw.decode("utf-8")
    assert copied_text.isascii()
    copied=json.loads(copied_raw)
    original_raw=get(authority["original_prefix"])
    original_text=original_raw.decode("utf-8")
    assert original_text.isascii()
    original=json.loads(original_raw)
    assert copied["schema"]=="P196_CORE17_TWO_ORIGINAL_PAIRS_OPAQUE_COPY_V1"
    assert copied["status"]=="EXACT_ORIGINAL_RECORD_LEXEMES_ROOT_RAW_SEAL_REUSED"
    assert copied["original_admission"]==authority["root_admission"]
    assert copied["original_raw_seal"]==authority["raw_seal"]
    assert copied["original_metadata_review"]==authority["metadata_review"]
    assert copied["original_target_bindings"]==authority["target_bindings"]
    assert copied["original_complete_prefix"]==authority["original_prefix"]
    assert copied["original_run"]==authority["original_run"]
    assert copied["record_count"]==4 and copied["raw_bytes"]==2349022
    assert copied["failed_or_blocked_members_included"] is False
    assert copied["new_or_prior_raw_decodes"]==copied["proof_invocations"]==copied["original_run_reruns"]==0
    assert copied["actual196_resolved"] is False
    assert original["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert original["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert original["group"]=="core" and original["source_commit"]==authority["source_commit"]
    assert str(original["run_id"])=="52159639839" and str(original["run_attempt"])=="1"
    assert original["source_plan_sha256"]==authority["original_plan_sha256"]
    assert original["original_master_status"]=="failed" and original["original_process_returncode"]==1
    assert original["original_completed_targets"]==original["captured_complete_targets"]==authority["modules"]
    assert original["original_blocked_targets"]==authority["blocked_modules"]
    assert len(original["captured_complete_pairs"])==2 and original["captured_endpoint_count"]==8
    assert original["accepted_input_count"]==179 and original["accepted_dependency_payloads_embedded"] is False
    assert original["acceptance_claimed"] is False and original["original_master_was_not_rewritten"] is True
    assert original["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert original["unaccepted_object_inventory"]=={}
    assert len(copied["files"])==len(transport["records"])==4
    paths=[]
    for selected in transport["records"]:
        path=selected["path"];safe(path);paths.append(path)
        assert selected["module"] in authority["modules"] and selected["kind"] in ("source","object")
        record=copied["files"][path]
        assert record==original["files"][path]
        assert set(record)=={"bytes","sha256","encoding","data"}
        assert record["encoding"]=="zlib+base64" and type(record["data"]) is str
        lo=selected["copy_record_utf16_start"];hi=selected["copy_record_utf16_end"]
        assert type(lo) is type(hi) is int and 0<=lo<hi<=len(copied_text)
        exact=copied_text[lo:hi]
        check_pin(exact.encode("ascii"),selected["original_record_lexeme_identity"])
        assert json.loads(exact)==record
        locator=selected["original_locator"]
        assert locator["original_prefix"]==authority["original_prefix"] and locator["record_path"]==path
        start=locator["original_record_lexeme_start_utf16"];end=locator["original_record_lexeme_end_utf16_exclusive"]
        assert type(start) is type(end) is int and 0<=start<end<=len(original_text)
        assert exact==original_text[start:end]
        check_pin(json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8"),
                  selected["original_compact_record_identity"])
        check_pin(record["data"].encode("ascii"),selected["original_opaque_ASCII_identity"])
    assert len(set(paths))==4 and set(paths)==set(copied["files"])
    return copied,original,original_text,transport


def validate_core17_original_authority(binding,row,admission,raw,review,target_bindings,
        raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):
    name=binding["module"];index=binding["original_target_index"]
    assert type(index) is int and 0<=index<2
    assert admission["schema"]=="p196.core17.root-original-two-pair-canonical-admission.v1"
    assert admission["owner"]=="/root" and admission["status"]=="ACCEPTED_ORIGINAL_TWO_PAIRS_NO_REBUILD"
    assert admission["original_run"]==authority["original_run"]
    assert admission["original_run"]["source_commit"]==authority["source_commit"]
    assert admission["original_run"]["terminal"]==authority["terminal_report"]
    assert admission["original_run"]["run"]==52159639839 and admission["original_run"]["attempt"]==1
    assert admission["original_run"]["event"]=="push" and admission["original_run"]["whole_run_status"]=="failure"
    assert admission["metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==authority["target_bindings"]
    assert admission["raw_authority"]==authority["raw_seal"]
    assert admission["input179_registry"]==authority["original_input_registry"]
    assert admission["input179_metadata"]==authority["original_input_metadata"]
    assert admission["counts"]["pairs"]==2 and admission["counts"]["members"]==4
    assert admission["counts"]["raw_bytes"]==2349022 and admission["counts"]["printed_endpoints"]==8
    assert admission["counts"]["source_bytes"]==26942 and admission["counts"]["object_bytes"]==2322080
    assert admission["counts"]["root_binding_checks"]==1053 and admission["counts"]["failed_checks"]==0
    assert admission["failed_modules"]==authority["failed_modules"]
    assert admission["blocked_modules"]==authority["blocked_modules"]
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==0
    assert admission["raw_redecodes"]==0 and admission["original_run_repeated"] is False
    assert admission["original_failure_unchanged"] is True and admission["actual196_resolved"] is False
    canonical=admission["accepted_pairs"][index]
    assert canonical["module"]==name and all(row[key]==value for key,value in canonical.items())
    assert binding["canonical_record"]==canonical and binding["accepted_metadata_record"]==row
    assert row["status"]=="ACCEPTED_ORIGINAL_CORE17_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["original_target_metadata_binding"]==authority["target_bindings"]
    assert row["original_target_metadata_field"]=="targets" and row["original_target_metadata_key"]==name
    assert row["original_metadata_review"]==authority["metadata_review"]
    assert row["original_raw_authority"]==authority["raw_seal"]
    assert row["original_source_ref"]==authority["source_commit"]
    assert row["original_terminal_report_ref"]==authority["terminal_report"]
    assert row["original_run"]==52159639839 and row["original_attempt"]==1
    assert row["original_group"]=="core" and row["original_group_index"]==index
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["source_or_object_redecodes"]==0 and row["original_whole_run_conclusion"]=="failure"
    assert row["object_standalone_git_publication_claimed"] is False
    assert row["original_target_object_standalone_git_publication_claimed"] is True
    earlier={p["module"]:p for p in admission["accepted_pairs"][:index]}
    assert all(d=="Std" or d in previous_metadata["modules"] or d in earlier for d in row["imports"])
    assert review["schema"]=="p196.Core17.complete-independent-original-metadata-review.v1"
    assert review["reviewer"]=="/root/orbit_route"
    assert review["status"]=="PASS_COMPLETE_ORIGINAL_TWO_PAIR_METADATA_ROOT_RAW_AND_CANONICAL_ADMISSION_PENDING"
    assert review["original"]==authority["original_run"]
    assert review["full_target_bindings"]==authority["target_bindings"]
    assert review["complete_input_registry"]==authority["original_input_registry"]
    assert review["complete_input_metadata"]==authority["original_input_metadata"]
    assert review["counts"]["completed_targets"]==2 and review["counts"]["new_raw_members"]==4
    assert review["counts"]["new_raw_bytes"]==2349022 and review["counts"]["successful_endpoint_prints"]==8
    assert review["counts"]["total"]==9697 and review["counts"]["candidate_findings"]==0
    assert review["counts"]["candidate_changes"]==0
    assert review["raw_member_decodes"]==review["proof_invocations"]==review["original_run_reruns"]==0
    assert review["hydration_invocations"]==review["branch_or_ref_mutations"]==0
    assert review["all_original_evidence_bytes_unchanged"] is True
    assert raw["schema"]=="p196.core17.root-four-original-member-raw-seal.v1"
    assert raw["owner"]=="/root" and raw["status"]=="CLOSED_COMPLETE_ORIGINAL_RAW_IDENTITIES_MATCH"
    assert raw["original_source"]==authority["source_commit"] and raw["original_terminal"]==authority["terminal_report"]
    assert raw["original_run"]==52159639839 and raw["original_attempt"]==1
    assert raw["original_job"]==161289312992 and raw["original_whole_status"]=="failure"
    assert raw["original_completed"]==2 and raw["original_failed"]==1 and raw["original_blocked"]==9
    assert raw["metadata_review"]==authority["metadata_review"] and raw["complete_target_bindings"]==authority["target_bindings"]
    assert raw["manifest"]==authority["raw_manifest"] and raw["original_prefix"]==authority["original_prefix"]
    assert raw["totals"]=={"members":4,"raw_bytes":2349022,"source_bytes":26942,
        "object_bytes":2322080,"base64_calls":4,"zlib_decodes":4,"identity_checks":12,"failed_checks":0}
    assert raw["all_four_members_complete"] is True and raw["further_original_decoding_forbidden"] is True
    assert raw["prior_raw_redecodes"]==raw["failed_or_blocked_raw_decodes"]==raw["proof_invocations"]==0
    assert len(raw_manifest)==len(raw_results)==len(raw["members"])==4
    assert target_bindings["schema"]=="p196.Core17.original-two-pair-independent-bindings.v1"
    assert target_bindings["reviewer"]=="/root/orbit_route"
    assert target_bindings["original_source"]==authority["source_commit"]
    assert target_bindings["original_terminal"]==authority["terminal_report"]
    assert target_bindings["original_run_id"]==52159639839 and target_bindings["original_attempt"]==1
    assert target_bindings["original_event"]=="push" and target_bindings["original_whole_run_status"]=="failure"
    assert len(target_bindings["targets"])==2 and set(target_bindings["targets"])==set(authority["modules"])
    assert target_bindings["raw_decodes"]==target_bindings["proof_invocations"]==target_bindings["original_reruns"]==0
    target=target_bindings["targets"][name]
    check_pin(json.dumps(target,ensure_ascii=False,separators=(",",":")).encode("utf-8"),
              binding["target_binding_record"])
    assert target["module"]==name and target["group"]=="core" and target["index"]==index
    assert target["original_source_commit"]==authority["source_commit"]
    assert target["original_terminal_commit"]==authority["terminal_report"]
    assert target["original_run_id"]==52159639839 and target["original_run_attempt"]==1
    assert target["original_event"]=="push" and target["original_job_id"]==161289312992
    assert target["original_complete_prefix"]==authority["original_prefix"]
    assert target["exact_executed_plan"]["sha256"]==authority["original_plan_sha256"]
    assert target["original_target_receipt"]==row["original_target_receipt"]==authority["target_receipts"][index]
    assert target["imports"]==row["imports"] and target["resource_options"]==row["resource_options"]
    assert target["endpoints"]==row["printed_endpoints"] and target["axioms"]==row["axioms"]
    assert target["printed_endpoint_literals"]==row["printed_endpoint_literals"]
    assert target["object_standalone_git_publication_claimed"] is True
    assert row["original_target_object_publication_qualification"]==target["object_publication_qualification"]
    assert target["complete_executed_source_contract"]==row["full_executed_source_contract"]
    assert target["exact_source_review_chain"]==row["source_reviews"]
    assert target["exact_source_provenances"]==row["source_provenances"]
    assert target["original_target_unchanged"] is True
    assert target["source_object_identity_unchanged_through_all_three_original_stages"] is True
    assert target["exact_current179_registry"]==authority["original_input_registry"]
    assert target["exact_current179_metadata"]==authority["original_input_metadata"]
    scope=target["completed_dependency_scope"]
    assert scope==row["original_complete_dependency_scope"]
    assert scope["accepted_input_count"]==179 and scope["accepted_input_member_count"]==358
    assert scope["accepted_input_raw_bytes"]==132887122 and scope["direct_imports"]==row["imports"]
    assert scope["same_run_completed_count"]==index and len(scope["same_run_completed_bindings"])==index
    assert scope["same_run_completed_bindings"]==row["original_same_run_import_bindings"]
    assert scope["same_run_inputs_are_not_claimed_as_prior179"] is True
    assert scope["no_unresolved_predecessor_required"] is True
    assert scope["completed_predecessors"]==row["original_same_run_predecessors"]==authority["modules"][:index]
    assert scope["predecessor_objects"]==row["original_predecessor_objects"]=={
        p["module"]:p["object_sha256"] for p in admission["accepted_pairs"][:index]}
    used=scope["full_current_input_identity_bindings"]
    assert scope["used_accepted_count"]==len(used) and len({x["module"] for x in used})==len(used)
    for item in used:
        old=previous_metadata["modules"][item["module"]]
        check_pin(json.dumps(old,ensure_ascii=False,separators=(",",":")).encode("utf-8"),
                  item["complete_accepted_metadata_record_identity"])
        assert item["imports"]==old["imports"] and item["original_and_payload_identities_equal"] is True
        assert item["source"]["blob"]==old["source_blob"]
        assert item["object"]["git_blob_sha1_from_prior_metadata"]==old["object_git_blob_sha1_computed"]
        for kind in ("source","object"):
            assert item[kind]["sha256"]==old[kind+"_sha256"] and item[kind]["bytes"]==old[kind+"_bytes"]
            assert item[kind]["original_mode"]==item[kind]["payload_mode"]==0o444
    for prior in scope["same_run_completed_bindings"]:
        p=earlier[prior["module"]]
        assert prior["index"]<index and prior["completed_before_consumer_started"] is True
        assert prior["prior179_member"] is False
        assert prior["source"]=={"blob":p["source_blob"],"sha256":p["source_sha256"],"bytes":p["source_bytes"]}
        assert prior["object"]=={"blob":p["object_git_blob_sha1_computed"],"sha256":p["object_sha256"],"bytes":p["object_bytes"]}
        assert prior["consumer_predecessor_object_sha256"]==p["object_sha256"]
        assert prior["complete_target_receipt"]==p["original_target_receipt"]
    assert target_receipt["module"]==name and target_receipt["status"]=="passed"
    assert target_receipt["stage"]=="complete" and target_receipt["endpoints"]==row["printed_endpoints"]
    assert target_receipt["source_sha256"]==row["source_sha256"]
    assert target_receipt["object_sha256"]==row["object_sha256"]
    assert target_receipt["axioms"]==target_receipt["build_axioms"]==row["axioms"]
    assert all(set(value)<={"propext","Classical.choice","Quot.sound"} for value in row["axioms"].values())
    assert target_receipt["completed_predecessors"]==scope["completed_predecessors"]
    assert target_receipt["predecessor_objects"]==scope["predecessor_objects"]
    assert all(target_receipt[key] is True for key in ("source_unchanged","object_unchanged",
        "object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    base="/home/runner/work/_temp/p196-hosted-actual196-eleven-core17/"
    gate=base+"outputs/hosted_actual196_eleven_core17_core_attempt01/"
    assert target_receipt["source"]==gate+"payload/"+row["source"]
    assert target_receipt["object"]==gate+"payload/"+row["object"]
    expected_commands=[
        [base+"runtime/lean-4.19.0-linux/bin/lean","-j1","-DwarningAsError=true","-o",
         gate+"payload/"+row["object"],gate+"payload/"+row["source"]],
        [base+"runtime/lean4checker/.lake/build/bin/lean4checker",name],
        [base+"runtime/lean-4.19.0-linux/bin/lean","-j1","-DwarningAsError=true",gate+"AuditTarget"+str(index)+".lean"]]
    stage_names=("strict-build","official-same-object-replay","audit-imported-endpoints")
    target_fields=("build","replay","endpoint_audit")
    roles=("strict_compile","official_same_object_kernel_replay","imported_endpoint_axiom_audit")
    assert len(stage_receipts)==len(target["original_stages"])==3
    for j,(stem,field,role,action,evidence,command) in enumerate(zip(
            stage_names,target_fields,roles,stage_receipts,target["original_stages"],expected_commands)):
        assert action==target_receipt[field]==evidence["complete_original_receipt"]
        assert action["name"]==stem+"-"+str(index) and action["command"]==command
        assert evidence["role"]==role and evidence["receipt"]==authority["stage_receipts"][index][j]
        assert row["original_stage_evidence"][role]["receipt"]==evidence["receipt"]
        assert row["original_stage_evidence"][role]["log"]==evidence["log"]
        assert action["status"]=="passed" and action["exit_code"]==0 and action["wall_timeout"] is False
        assert action["cpu_limit_seconds"]==1200 and action["wall_limit_seconds"]==1210
        assert action["address_space_limit_bytes"]==8589934592 and action["LEAN_NUM_THREADS"]=="1"
        assert len(action["cpu_affinity"])==1 and action["cpu_affinity"]==stage_receipts[0]["cpu_affinity"]
        assert action["cwd"]==gate+"payload/sources" and action["LEAN_PATH"]==gate+"payload/lib"
        assert action["log"]==gate+stem+"-"+str(index)+".log"
        assert action["log_sha256"]==evidence["log"]["sha256"]
    for j,kind in enumerate(("source","object")):
        member_index=2*index+j
        member=raw_manifest[member_index];sealed=raw["members"][member_index];result=raw_results[member_index]
        selected=binding["record_bindings"][kind];opaque=target["original_encoded_records"][kind]
        assert member["index"]==member_index and member["module"]==name and member["kind"]==kind
        assert member["group"]=="core" and member["prefix"]==authority["original_prefix"]
        assert member["record_path"]==selected["original_path"] and member["codec"]=="zlib+base64"
        assert member["expected_raw"]==selected["raw"]
        assert member["original_exact_record_pin"]==opaque["original_record_lexeme_identity"]==selected["exact_original_record"]
        assert member["original_compact_record_pin"]==opaque["record_JSON_stringify_identity"]==selected["compact_record"]
        assert member["base64_ascii_pin"]==selected["encoded_data_identity"]
        assert opaque==row["original_encoded_locators"][kind]
        assert opaque["raw_sha256"]==selected["raw"]["sha256"] and opaque["raw_bytes"]==selected["raw"]["bytes"]
        assert opaque["original_report_git_blob"]==selected["raw"]["blob"]
        assert opaque["record_path"]==selected["original_path"] and opaque["original_prefix"]==authority["original_prefix"]
        assert opaque["encoded_ascii_sha256"]==selected["encoded_data_identity"]["sha256"]
        assert opaque["encoded_ascii_bytes"]==selected["encoded_characters"]
        assert member["record_utf16_start"]==opaque["original_record_lexeme_start_utf16"]
        assert member["record_utf16_end"]==opaque["original_record_lexeme_end_utf16_exclusive"]
        assert sealed["index"]==member_index and sealed["module"]==name and sealed["kind"]==kind
        assert sealed["actual"]==selected["raw"] and sealed["result"]==authority["raw_results"][member_index]
        assert sealed["original_record"]==selected["compact_record"] and sealed["original_exact_record"]==selected["exact_original_record"]
        assert sealed["raw_decode_calls"]==1
        assert result["schema"]=="p196.core17.root-once-only-member-result.v1"
        assert result["status"]=="PASS_EXACT_ORIGINAL_RAW_IDENTITIES" and result["owner"]=="/root"
        assert result["member_index"]==member_index and result["member"]==member
        assert result["actual"]==selected["raw"] and result["start"]==sealed["start"]
        assert result["base64_calls"]==result["zlib_decodes"]==1
        assert result["original_encoded_record_unchanged"] is True
        assert result["prior_accepted_redecodes"]==result["proof_invocations"]==0
        assert row[kind+"_sha256"]==selected["raw"]["sha256"] and row[kind+"_bytes"]==selected["raw"]["bytes"]
        expected_git=row["source_blob"] if kind=="source" else row["object_git_blob_sha1_computed"]
        assert expected_git==selected["raw"]["blob"]
        joined=row["joined_original_raw_members"][kind]
        assert joined["root_result"]==sealed["result"] and joined["root_start"]==sealed["start"]
        assert joined["expected_raw"]==selected["raw"] and joined["original_path"]==selected["original_path"]
    return target


def collect_previous181_members(manifest,registry,get):
    INPUT_PAIRS=181
    INPUT_MEMBERS=362
    TOTAL_RAW_MEMBER_BYTES=135236144
    MAX_DECODED_BYTES=135236144
    baseline=manifest["baseline179"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    authority=manifest["core17_original_authority"]
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    raw=json.loads(get(authority["raw_seal"]))
    target_bindings=json.loads(get(authority["target_bindings"]))
    raw_manifest=json.loads(get(authority["raw_manifest"]))
    raw_results=[json.loads(get(pin)) for pin in authority["raw_results"]]
    target_receipts=[json.loads(get(pin)) for pin in authority["target_receipts"]]
    stage_receipts=[[json.loads(get(pin)) for pin in group] for group in authority["stage_receipts"]]
    copied,original,original_text,transport=read_core17_original_packets(authority,get)
    assert all(baseline[k] is True for k in (
        "all179_registry_module_records_and_order_preserved",
        "all514_fetch_identities_and_order_preserved","all_forty_three_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-eleven-core179.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==179 and previous_manifest["input_members"]==358
    assert previous_manifest["input_raw_bytes"]==132887122
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:514]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:43]
    assert previous_manifest["base136"]==manifest["base136"]
    assert previous_manifest["actual6_catalog"]==manifest["actual6_catalog"]
    assert previous_manifest["transport_policy"]==manifest["transport_policy"]
    assert previous_manifest["requirements"]==manifest["requirements"]
    assert previous_manifest["data_scope"]==manifest["data_scope"]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:179]
    assert previous_registry["schema"]=="P196_ACCEPTED_179_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="ROOT_ADMITTED_ROWS_MATERIALIZED_INDEPENDENT_UNION_REVIEW_PENDING"
    assert previous_registry["count"]==len(previous_registry["pairs"])==179
    assert pin_identity158(registry["base179_registry"])==pin_identity158(metadata["original179_registry"])==baseline["registry"]
    assert pin_identity158(registry["base179_metadata"])==pin_identity158(metadata["original179_metadata"])==baseline["module_map"]
    assert registry["pairs"][:179]==previous_registry["pairs"]
    assert registry["all179_original_records_and_order_unchanged"] is True
    assert metadata["all179_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all287_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:179]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:287]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_181_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT181_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert registry["status"]=="CURRENT181_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":181,"members":362,"raw_member_bytes":135236144,
        "source_bytes":2225024,"object_bytes":133011120,"base_pairs":179,"base_members":358,
        "base_raw_bytes":132887122,"added_pairs":2,"added_members":4,"added_raw_bytes":2349022,
        "accepted_project_edges":289}
    assert authority["original_input_registry"]==baseline["registry"]
    assert authority["original_input_metadata"]==baseline["module_map"]
    assert pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])==authority["root_admission"]
    assert pin_identity158(registry["independent_original_review"])==pin_identity158(metadata["independent_original_review"])==authority["metadata_review"]
    assert pin_identity158(metadata["original_raw_authority"])==authority["raw_seal"]
    assert pin_identity158(metadata["original_encoded_copy_authority"])==authority["encoded_copy"]
    assert pin_identity158(metadata["original_encoded_bounded_transport"])==authority["bounded_transport"]
    assert registry["frozen_Core17_inputs_changed"] is False and metadata["frozen_Core17_inputs_changed"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    assert registry["new_proof_admissions"]==metadata["new_proof_admissions"]==0
    assert registry["root_prior_admissions_materialized"]==metadata["root_prior_admissions_materialized"]==2
    assert registry["raw_objects_decoded"]==metadata["raw_objects_decoded"]==0
    assert registry["accepted_rebuilds"]==metadata["accepted_proofs_rebuilt"]==0
    added=manifest["added_original_pairs"][43:]
    assert len(manifest["added_original_pairs"])==45 and len(added)==2
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==["P196.Actual196BSecondNongrowingRootOneThreeStepMode",
        "P196.Actual196BSecondNongrowingRootOneLowFourStepMode"]
    assert registry["pairs"][179:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[179:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert authority["complete_pairs"]==2 and authority["printed_endpoints"]==8
    assert authority["creation_time_pending_labels_are_historical"] is True
    assert authority["canonical_record_body_join_complete"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["original179_execution_scope_unchanged"] is True
    assert authority["whole_conclusion"]=="failure"
    paths={binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")}
    assert len(paths)==4 and set(copied["files"])==paths
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous179_members(
        previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==358 and len(original_verification)==43
    assert sum(map(len,bodies.values()))==132887122
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for index,binding in enumerate(added):
        name=binding["module"];row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        target=validate_core17_original_authority(binding,row,admission,raw,review,target_bindings,
            raw_manifest,raw_results,target_receipts[index],stage_receipts[index],previous_metadata,authority)
        pair=original["captured_complete_pairs"][index]
        assert binding["original_complete_pair"]==target["original_pair_descriptor"]==pair
        assert pair["module"]==name and pair["index"]==index
        assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==row["original_target_receipt"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        receipt_record=original["files"][pair["receipt_path"]]
        assert receipt_record["sha256"]==pair["receipt_sha256"] and receipt_record["bytes"]==row["original_target_receipt"]["bytes"]
        assert len(pair["stages"])==3
        for stage,evidence in zip(pair["stages"],target["original_stages"]):
            assert stage["name"]==evidence["complete_original_receipt"]["name"] and stage["exit_code"]==0
            assert stage["receipt_sha256"]==evidence["receipt"]["sha256"]
            assert stage["log_sha256"]==evidence["log"]["sha256"]
            for extension,key in (("json","receipt"),("log","log")):
                saved=original["files"]["gate/"+stage["name"]+"."+extension]
                assert saved["sha256"]==evidence[key]["sha256"] and saved["bytes"]==evidence[key]["bytes"]
        assert row["original_encoded_copy"]==authority["encoded_copy"]
        assert row["original_encoded_transport"]==authority["bounded_transport"]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            path=selected["original_path"];encoded=copied["files"][path]
            assert encoded==original["files"][path]
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_characters"]
            check_pin(encoded["data"].encode("ascii"),selected["encoded_data_identity"])
            compact=json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8")
            check_pin(compact,selected["compact_record"])
            opaque=target["original_encoded_records"][kind]
            exact_record=original_text[opaque["original_record_lexeme_start_utf16"]:opaque["original_record_lexeme_end_utf16_exclusive"]]
            check_pin(exact_record.encode("utf-8"),selected["exact_original_record"])
            assert json.loads(exact_record)==encoded
            assert selected["exact_original_record"]==row["original_encoded_locators"][kind]["original_record_lexeme_identity"]
            selected_transport=next(x for x in transport["records"] if x["module"]==name and x["kind"]==kind)
            assert selected_transport["original_locator"]==opaque
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":authority["original_prefix"],"original_complete_pair":pair,
            "original_raw_authority":binding["original_raw_authority"],
            "original_metadata_review":binding["original_metadata_review"],
            "original_target_binding":binding["original_target_binding"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],
            "both_original_raw_identities_verified":True,"encoded_record_streams_preserved":True,
            "original_overall_run_conclusion":"failure","original_accepted_input_pairs":179,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==45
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
    assert len(edges)==manifest["accepted_project_edges"]==289 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2225024
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==133011120
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_core18_original_packets(authority,get):
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport["schema"]=="p196.fixed185.original-Core18-bounded-opaque-transport.v1"
    assert transport["logical_encoded_copy"]==authority["encoded_copy"]
    assert transport["copy_chunks"]==authority["copy_chunks"]
    assert transport["original_prefix"]["logical_identity"]==authority["original_prefix"]
    assert transport["original_prefix"]["chunks"]==authority["original_prefix_chunks"]
    assert transport["original_prefix"]["direct_runtime_fetch_permitted"] is False
    assert transport["limits"]=={"max_runtime_fetch_bytes":2097152,"chunk_text_bytes":1500000,
        "max_inherited_record_raw_bytes":67108864}
    assert transport["canonical_admission"]==authority["root_admission"]
    assert transport["closed_Root_raw_seal"]==authority["raw_seal"]
    assert transport["original_complete_metadata_review"]==authority["metadata_review"]
    assert transport["final_join_review"]==authority["final_join"]
    assert transport["counts"]=={"pairs":4,"members":8,"source_bytes":45614,
        "object_bytes":3804040,"raw_bytes":3849654,"successful_endpoint_prints":18}
    preservation=transport["preservation"]
    assert all(value is True for key,value in preservation.items()
               if key not in ("raw_redecodes","proof_invocations"))
    assert preservation["raw_redecodes"]==preservation["proof_invocations"]==0
    def read_parts(parts,whole):
        assert len(parts)==2
        chunks=[];offset=0
        for index,pin in enumerate(parts):
            assert pin["index"]==index and pin["start_utf16"]==offset
            assert 0<pin["bytes"]<=1500000<=MAX_FETCH_BYTES
            body=get(pin)
            text=body.decode("ascii")
            assert len(text)==len(body)==pin["bytes"]
            offset+=len(text)
            assert pin["end_utf16_exclusive"]==offset
            chunks.append(body)
        joined=b"".join(chunks)
        assert len(joined)==offset==whole["bytes"]
        return check_pin(joined,whole)
    copied_raw=read_parts(authority["copy_chunks"],authority["encoded_copy"])
    original_raw=read_parts(authority["original_prefix_chunks"],authority["original_prefix"])
    copied_text=copied_raw.decode("ascii");original_text=original_raw.decode("ascii")
    copied=json.loads(copied_raw);original=json.loads(original_raw)
    assert copied["schema"]=="p196.fixed185.original-Core18-opaque-eight-copy.v1"
    assert copied["owner"]=="/root/construction"
    assert copied["original_prefix"]==authority["original_prefix"]
    assert copied["canonical_admission"]==authority["root_admission"]
    assert copied["original_complete_metadata_review"]==authority["metadata_review"]
    assert copied["original_complete_target_bindings"]==authority["target_bindings"]
    assert copied["final_join_review"]==authority["final_join"]
    assert copied["final_joined_target_bindings"]==authority["final_target_bindings"]
    assert copied["closed_Root_raw_seal"]==authority["raw_seal"]
    assert copied["closed_Root_raw_manifest"]==authority["raw_manifest"]
    assert copied["original_run"]==authority["original_run"]
    assert copied["counts"]==transport["counts"]
    assert copied["original_failed_and_blocked_outputs_excluded"] is True
    assert copied["raw_members_decoded_by_preparer"]==copied["new_proof_invocations"]==0
    assert copied["new_acceptance_claim"] is False and copied["Root_existing_admission_materialized"] is True
    assert copied["actual196_resolved"] is False
    assert original["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert original["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert original["group"]=="core" and original["source_commit"]==authority["source_commit"]
    assert str(original["run_id"])=="52174406465" and str(original["run_attempt"])=="1"
    assert original["source_plan_sha256"]==authority["original_plan_sha256"]
    assert original["original_master_status"]=="failed" and original["original_process_returncode"]==1
    assert original["original_completed_targets"]==original["captured_complete_targets"]==authority["modules"]
    assert original["original_blocked_targets"]==authority["blocked_modules"]
    assert len(original["captured_complete_pairs"])==4 and original["captured_endpoint_count"]==18
    assert original["accepted_input_count"]==181 and original["accepted_dependency_payloads_embedded"] is False
    assert original["acceptance_claimed"] is False and original["original_master_was_not_rewritten"] is True
    assert original["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert original["unaccepted_object_inventory"]=={}
    assert len(copied["files"])==len(transport["records"])==8
    paths=[]
    for selected in transport["records"]:
        path=selected["record_path"];safe(path);paths.append(path)
        assert selected["module"] in authority["modules"] and selected["member"] in ("source","object")
        assert authority["modules"][selected["target_index"]]==selected["module"]
        record=copied["files"][path]
        assert record==original["files"][path]
        assert set(record)=={"bytes","sha256","encoding","data"}
        assert record["encoding"]=="zlib+base64" and type(record["data"]) is str
        assert record["bytes"]==selected["expected_raw"]["bytes"]
        assert record["sha256"]==selected["expected_raw"]["sha256"]
        lo=selected["copy_record_lexeme_start_utf16"];hi=selected["copy_record_lexeme_end_utf16_exclusive"]
        assert type(lo) is type(hi) is int and 0<=lo<hi<=len(copied_text)
        exact=copied_text[lo:hi]
        check_pin(exact.encode("ascii"),selected["copy_record_lexeme_identity"])
        assert json.loads(exact)==record
        locator=selected["original_locator"]
        assert locator["original_prefix"]==authority["original_prefix"] and locator["record_path"]==path
        start=locator["original_record_lexeme_start_utf16"];end=locator["original_record_lexeme_end_utf16_exclusive"]
        assert type(start) is type(end) is int and 0<=start<end<=len(original_text)
        assert exact==original_text[start:end]
        assert selected["copy_record_lexeme_identity"]==locator["original_record_lexeme_identity"]
        check_pin(json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8"),
                  selected["compact_record_identity"])
        check_pin(record["data"].encode("ascii"),selected["encoded_ASCII_identity"])
    assert len(set(paths))==8 and set(paths)==set(copied["files"])
    return copied,original,original_text,transport


def validate_core18_original_authority(binding,row,admission,review,final_join,target_bindings,
        final_bindings,raw,raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):
    name=binding["module"];index=binding["original_target_index"]
    assert type(index) is int and 0<=index<4
    assert admission["schema"]=="p196.Core18.root-original-four-pair-canonical-admission.v1"
    assert admission["owner"]=="/root" and admission["status"]=="ACCEPTED_ORIGINAL_FOUR_PAIRS_NO_REBUILD"
    assert admission["original_run"]==authority["original_run"]
    assert admission["original_run"]=={"source_commit":authority["source_commit"],
        "terminal_commit":authority["terminal_report"],"run":52174406465,"attempt":1,
        "event":"push","whole_run_status":"failure"}
    assert admission["metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==authority["target_bindings"]
    assert admission["final_independent_join"]==authority["final_join"]
    assert admission["final_joined_bindings"]==authority["final_target_bindings"]
    assert admission["raw_authority"]==authority["raw_seal"]
    assert admission["input181_registry"]==authority["original_input_registry"]
    assert admission["input181_metadata"]==authority["original_input_metadata"]
    assert admission["counts"]["pairs"]==4 and admission["counts"]["members"]==8
    assert admission["counts"]["raw_bytes"]==3849654 and admission["counts"]["printed_endpoints"]==18
    assert admission["counts"]["source_bytes"]==45614 and admission["counts"]["object_bytes"]==3804040
    assert admission["counts"]["root_binding_checks"]==2124 and admission["counts"]["failed_checks"]==0
    assert admission["failed_modules"]==authority["failed_modules"] and admission["blocked_modules"]==authority["blocked_modules"]
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["original_run_repeated"] is False and admission["original_failure_unchanged"] is True
    assert admission["actual196_resolved"] is False
    canonical=admission["accepted_pairs"][index]
    assert canonical["module"]==name and all(row[key]==value for key,value in canonical.items())
    assert binding["canonical_record"]==canonical and binding["accepted_metadata_record"]==row
    assert row["status"]=="ACCEPTED_ORIGINAL_Core18_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["original_target_metadata_binding"]==authority["target_bindings"]
    assert row["original_target_metadata_field"]=="targets" and row["original_target_metadata_key"]==name
    assert row["original_metadata_review"]==authority["metadata_review"] and row["original_raw_authority"]==authority["raw_seal"]
    assert row["original_source_ref"]==authority["source_commit"] and row["original_terminal_report_ref"]==authority["terminal_report"]
    assert row["original_run"]==52174406465 and row["original_attempt"]==1
    assert row["original_group"]=="core" and row["original_group_index"]==index
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["source_or_object_redecodes"]==0 and row["original_whole_run_conclusion"]=="failure"
    assert row["object_standalone_git_publication_claimed"] is False
    assert row["original_target_object_standalone_git_publication_claimed"] is True
    earlier={p["module"]:p for p in admission["accepted_pairs"][:index]}
    assert all(d=="Std" or d in previous_metadata["modules"] or d in earlier for d in row["imports"])
    assert review["schema"]=="p196.core18.complete-original-independent-metadata-review.v1"
    assert review["reviewer"]=="/root/cap_analysis"
    assert review["status"]=="COMPLETE_PASS13315_ORIGINAL_METADATA_ROOT_RAW_VERIFICATION_AND_CANONICAL_ADMISSION_PENDING"
    assert review["source_commit"]==authority["source_commit"] and review["terminal_commit"]==authority["terminal_report"]
    assert review["run"]==52174406465 and review["attempt"]==1 and review["event"]=="push"
    assert review["original_whole_run_status"]=="failure"
    assert review["complete_target_bindings"]==authority["target_bindings"]
    assert review["counts"]["completed_pairs"]==4 and review["counts"]["new_source_object_members"]==8
    assert review["counts"]["new_raw_bytes"]==3849654 and review["counts"]["successful_endpoint_prints"]==18
    assert review["counts"]["total"]==13315 and review["counts"]["failed"]==0
    assert final_join["schema"]=="p196.core18.complete-original-metadata-and-closed-raw-join-review.v1"
    assert final_join["reviewer"]=="/root/cap_analysis"
    assert final_join["status"]=="COMPLETE_ADMISSION_READY_ROOT_CANONICAL_ADMISSION_PENDING"
    assert final_join["original_complete_metadata_review"]==authority["metadata_review"]
    assert final_join["original_complete_metadata_target_bindings"]==authority["target_bindings"]
    assert final_join["full_final_admission_ready_target_bindings"]==authority["final_target_bindings"]
    assert final_join["Root_raw_authority"]["seal"]==authority["raw_seal"]
    assert final_join["counts"]["failed"]==0 and final_join["counts"]["combined_total"]==14074
    assert final_join["counts"]["completed_pairs"]==4 and final_join["counts"]["source_object_members"]==8
    assert final_join["counts"]["raw_bytes"]==3849654 and final_join["counts"]["successful_endpoints"]==18
    for evidence in (review,final_join):
        assert evidence["source_commit"]==authority["source_commit"] and evidence["terminal_commit"]==authority["terminal_report"]
        assert evidence["run"]==52174406465 and evidence["attempt"]==1 and evidence["original_whole_run_status"]=="failure"
        assert evidence["accepted"] is False and evidence["canonical_admission_owner"]=="/root"
    assert raw["schema"]=="p196.Core18.root-original-once-only-raw-seal.v1"
    assert raw["owner"]=="/root" and raw["status"]=="CLOSED_COMPLETE_ORIGINAL_RAW_IDENTITIES_MATCH"
    assert raw["source_commit"]==authority["source_commit"] and raw["terminal_commit"]==authority["terminal_report"]
    assert raw["run"]==52174406465 and raw["attempt"]==1 and raw["job"]==161336853978
    assert raw["metadata_review"]==authority["metadata_review"] and raw["complete_target_bindings"]==authority["target_bindings"]
    assert raw["manifest"]==authority["raw_manifest"]
    assert raw["totals"]=={"pairs":4,"members":8,"source_bytes":45614,"object_bytes":3804040,
        "raw_bytes":3849654,"base64_calls":8,"zlib_decodes":8,"raw_identity_checks":24,"failed_checks":0}
    assert raw["all_eight_members_complete"] is True and raw["further_original_decoding_forbidden"] is True
    assert raw["prior_raw_redecodes"]==raw["failed_or_blocked_raw_decodes"]==raw["proof_invocations"]==0
    assert len(raw_manifest)==len(raw_results)==len(raw["members"])==8
    assert target_bindings["schema"]=="p196.actual196.core18.original-four-pair-independent-bindings.v1"
    assert final_bindings["schema"]=="p196.core18.final-admission-ready-original-four-pair-bindings.v1"
    for document in (target_bindings,final_bindings):
        assert document["reviewer"]=="/root/cap_analysis"
        assert document["source_commit"]==authority["source_commit"] and document["terminal_commit"]==authority["terminal_report"]
        assert document["run"]==52174406465 and document["attempt"]==1 and document["event"]=="push"
        assert document["original_whole_run_status"]=="failure"
        assert len(document["targets"])==4 and set(document["targets"])==set(authority["modules"])
        assert document["raw_decodes"]==document["object_body_reads"]==document["proof_invocations"]==document["original_reruns"]==0
    target=target_bindings["targets"][name];joined_target=final_bindings["targets"][name]
    check_pin(json.dumps(target,ensure_ascii=False,separators=(",",":")).encode("utf-8"),binding["target_binding_record"])
    check_pin(json.dumps(joined_target,ensure_ascii=False,separators=(",",":")).encode("utf-8"),binding["final_target_binding_record"])
    changed={"status","raw_seal"}
    assert all(joined_target[key]==value for key,value in target.items() if key not in changed)
    assert joined_target["original_metadata_status"]==target["status"]
    assert joined_target["original_metadata_raw_seal_field"]==target["raw_seal"]
    assert target["module"]==name and target["group"]=="core" and target["index"]==index
    assert target["original_source_commit"]==authority["source_commit"] and target["original_terminal_commit"]==authority["terminal_report"]
    assert target["original_run_id"]==52174406465 and target["original_run_attempt"]==1
    assert target["original_event"]=="push" and target["original_job_id"]==161336853978
    assert target["original_complete_prefix"]==authority["original_prefix"]
    assert target["exact_executed_plan"]["sha256"]==authority["original_plan_sha256"]
    assert target["original_target_receipt"]==row["original_target_receipt"]==authority["target_receipts"][index]
    assert target["imports"]==row["imports"] and target["resource_options"]==row["resource_options"]
    assert target["endpoints"]==row["printed_endpoints"] and target["axioms"]==row["axioms"]
    assert target["printed_endpoint_literals"]==row["printed_endpoint_literals"]
    assert target["object_standalone_git_publication_claimed"] is True
    assert row["original_target_object_publication_qualification"]==target["original_target_object_publication_qualification"]
    assert target["complete_executed_source_contract"]==row["full_executed_source_contract"]
    assert target["exact_source_review_chain"]==row["source_reviews"] and target["exact_source_provenances"]==row["source_provenances"]
    assert target["original_target_unchanged"] is True and target["source_object_identity_unchanged_through_all_three_original_stages"] is True
    assert target["exact_current181_registry"]==authority["original_input_registry"]
    assert target["exact_current181_metadata"]==authority["original_input_metadata"]
    scope=target["completed_dependency_scope"]
    assert joined_target["completed_dependency_scope"]==scope
    assert row["original_dependency_scope_binding"]=={"full_binding":authority["target_bindings"],"target":name,"field":"completed_dependency_scope"}
    current_scope=row["original_complete_dependency_scope_binding"]
    assert current_scope["artifact"]==authority["final_target_bindings"] and current_scope["target"]==name
    assert current_scope["field"]=="completed_dependency_scope"
    check_pin(json.dumps(scope,ensure_ascii=False,separators=(",",":")).encode("utf-8"),current_scope["compact_field_identity"])
    assert scope["accepted_input_count"]==181 and scope["accepted_input_member_count"]==362
    assert scope["accepted_input_raw_bytes"]==135236144 and scope["direct_imports"]==row["imports"]
    assert scope["complete_same_run_dependency_bindings"]==row["original_same_run_dependency_bindings"]==row["original_same_run_import_bindings"]
    assert scope["no_failed_or_blocked_predecessor_required"] is True
    assert scope["same_group_prefix_object_map_is_preserved_without_claiming_all_are_direct_imports"] is True
    assert scope["completed_predecessors"]==row["original_same_run_predecessors"]==authority["modules"][:index]
    assert scope["predecessor_objects"]==row["original_predecessor_objects"]=={p["module"]:p["object_sha256"] for p in admission["accepted_pairs"][:index]}
    used=scope["full_current_input_identity_bindings"]
    assert scope["used_accepted_count"]==len(used) and len({x["module"] for x in used})==len(used)
    for item in used:
        old=previous_metadata["modules"][item["module"]]
        check_pin(json.dumps(old,ensure_ascii=False,separators=(",",":")).encode("utf-8"),item["complete_accepted_metadata_record_identity"])
        assert item["imports"]==old["imports"] and item["original_and_payload_identities_equal"] is True
        assert item["source"]["blob"]==old["source_blob"]
        assert item["object"]["git_blob_sha1_from_prior_metadata"]==old["object_git_blob_sha1_computed"]
        for kind in ("source","object"):
            assert item[kind]["sha256"]==old[kind+"_sha256"] and item[kind]["bytes"]==old[kind+"_bytes"]
            assert item[kind]["original_mode"]==item[kind]["payload_mode"]==0o444
    direct_same=[d for d in row["imports"] if d in earlier]
    assert scope["completed_same_run_modules"]==direct_same
    assert [x["module"] for x in scope["complete_same_run_dependency_bindings"]]==direct_same
    for prior in scope["complete_same_run_dependency_bindings"]:
        p=earlier[prior["module"]]
        assert prior["original_completed_target_index"]<index and prior["same_original_run"] is True
        assert prior["accepted_before_this_run"] is False
        assert prior["source"]=={"blob":p["source_blob"],"sha256":p["source_sha256"],"bytes":p["source_bytes"]}
        assert prior["object"]=={"blob":p["object_git_blob_sha1_computed"],"sha256":p["object_sha256"],"bytes":p["object_bytes"]}
        assert prior["current_predecessor_object_sha256"]==p["object_sha256"] and prior["target_receipt"]==p["original_target_receipt"]
    assert target_receipt==target["complete_original_target_receipt"]
    assert target_receipt["module"]==name and target_receipt["status"]=="passed" and target_receipt["stage"]=="complete"
    assert target_receipt["endpoints"]==row["printed_endpoints"] and target_receipt["source_sha256"]==row["source_sha256"]
    assert target_receipt["object_sha256"]==row["object_sha256"] and target_receipt["axioms"]==target_receipt["build_axioms"]==row["axioms"]
    assert all(set(value)<={"propext","Classical.choice","Quot.sound"} for value in row["axioms"].values())
    assert target_receipt["completed_predecessors"]==scope["completed_predecessors"]
    assert target_receipt["predecessor_objects"]==scope["predecessor_objects"]
    assert all(target_receipt[key] is True for key in ("source_unchanged","object_unchanged","object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    base="/home/runner/work/_temp/p196-hosted-actual196-eleven-core18/"
    gate=base+"outputs/hosted_actual196_eleven_core18_core_attempt01/"
    assert target_receipt["source"]==gate+"payload/"+row["source"] and target_receipt["object"]==gate+"payload/"+row["object"]
    commands=[[base+"runtime/lean-4.19.0-linux/bin/lean","-j1","-DwarningAsError=true","-o",gate+"payload/"+row["object"],gate+"payload/"+row["source"]],
        [base+"runtime/lean4checker/.lake/build/bin/lean4checker",name],
        [base+"runtime/lean-4.19.0-linux/bin/lean","-j1","-DwarningAsError=true",gate+"AuditTarget"+str(index)+".lean"]]
    stems=("strict-build","official-same-object-replay","audit-imported-endpoints")
    fields=("build","replay","endpoint_audit")
    roles=("strict_compile","official_same_object_kernel_replay","imported_endpoint_axiom_audit")
    assert len(stage_receipts)==len(target["original_stages"])==3
    for j,(stem,field,role,action,evidence,command) in enumerate(zip(stems,fields,roles,stage_receipts,target["original_stages"],commands)):
        assert action==target_receipt[field]==evidence["complete_original_receipt"]
        assert action["name"]==stem+"-"+str(index) and action["command"]==command
        assert evidence["role"]==role and evidence["receipt"]==authority["stage_receipts"][index][j]
        assert row["original_stage_evidence"][role]=={"receipt":evidence["receipt"],"log":evidence["log"]}
        assert action["status"]=="passed" and action["exit_code"]==0 and action["wall_timeout"] is False
        assert action["cpu_limit_seconds"]==1200 and action["wall_limit_seconds"]==1210
        assert action["address_space_limit_bytes"]==8589934592 and action["LEAN_NUM_THREADS"]=="1"
        assert len(action["cpu_affinity"])==1 and action["cpu_affinity"]==stage_receipts[0]["cpu_affinity"]
        assert action["cwd"]==gate+"payload/sources" and action["LEAN_PATH"]==gate+"payload/lib"
        assert action["log"]==gate+stem+"-"+str(index)+".log" and action["log_sha256"]==evidence["log"]["sha256"]
    for j,kind in enumerate(("source","object")):
        mi=2*index+j;member=raw_manifest[mi];sealed=raw["members"][mi];result=raw_results[mi]
        selected=binding["record_bindings"][kind];opaque=target["original_encoded_records"][kind]
        assert member["index"]==mi and member["module"]==name and member["member"]==kind and member["group"]=="core"
        assert member["original_prefix"]==authority["original_prefix"] and member["record_path"]==selected["original_path"]
        assert member["expected_raw"]==selected["raw"]
        assert member["original_record_lexeme_identity"]==opaque["original_record_lexeme_identity"]==selected["exact_original_record"]
        assert member["original_compact_record_pin"]==opaque["record_JSON_stringify_identity"]==selected["compact_record"]
        assert member["base64_ascii_pin"]==selected["encoded_data_identity"]
        assert opaque==row["original_encoded_locators"][kind]
        assert opaque["raw_sha256"]==selected["raw"]["sha256"] and opaque["raw_bytes"]==selected["raw"]["bytes"]
        assert opaque["original_report_git_blob"]==selected["raw"]["blob"] and opaque["record_path"]==selected["original_path"]
        assert opaque["encoded_ascii_sha256"]==selected["encoded_data_identity"]["sha256"]
        assert opaque["encoded_ascii_bytes"]==selected["encoded_characters"] and opaque["encoding"]=="zlib+base64"
        assert sealed["index"]==mi and sealed["module"]==name and sealed["member"]==kind and sealed["group"]=="core"
        assert sealed["actual"]==sealed["expected_raw"]==selected["raw"] and sealed["result"]==authority["raw_results"][mi]
        assert sealed["base64_calls"]==sealed["zlib_decodes"]==1 and sealed["original_encoded_record_unchanged"] is True
        assert result["schema"]=="p196.core18.root-once-only-member-result.v1"
        assert result["status"]=="PASS_EXACT_ORIGINAL_RAW_IDENTITIES" and result["owner"]=="/root"
        assert result["member_index"]==mi and result["member"]==member and result["actual"]==selected["raw"]
        assert result["start"]==sealed["start"] and result["base64_calls"]==result["zlib_decodes"]==1
        assert result["original_encoded_record_unchanged"] is True and result["prior_accepted_redecodes"]==result["proof_invocations"]==0
        joined=row["joined_original_raw_members"][kind]
        assert joined["root_result"]==sealed["result"] and joined["root_start"]==sealed["start"]
        assert joined["expected_raw"]==selected["raw"] and joined["original_path"]==selected["original_path"]
        assert joined["raw_state"]=="ROOT_ONCE_ONLY_SEALED_NEVER_DECODE_AGAIN"
        final_member=joined_target["Root_once_only_raw_members"][j]
        assert final_member["module"]==name and final_member["member"]==kind and final_member["target_index"]==index
        assert final_member["verified_raw"]==final_member["expected_raw"]==selected["raw"]
        assert final_member["Root_result"]==sealed["result"] and final_member["Root_seal"]==authority["raw_seal"]
        assert final_member["reviewer_raw_decodes"]==0
    return target


def collect_previous185_members(manifest,registry,get):
    INPUT_PAIRS=185
    INPUT_MEMBERS=370
    TOTAL_RAW_MEMBER_BYTES=139085798
    MAX_DECODED_BYTES=139085798
    baseline=manifest["baseline181"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_peer=json.loads(get(manifest["independent_input_union_review"]))
    union_Root=json.loads(get(manifest["current_input_union_root_binding"]))
    authority=manifest["core18_original_authority"]
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    target_bindings=json.loads(get(authority["target_bindings"]))
    final_join=json.loads(get(authority["final_join"]))
    final_bindings=json.loads(get(authority["final_target_bindings"]))
    raw=json.loads(get(authority["raw_seal"]))
    raw_manifest=json.loads(get(authority["raw_manifest"]))
    raw_results=[json.loads(get(pin)) for pin in authority["raw_results"]]
    target_receipts=[json.loads(get(pin)) for pin in authority["target_receipts"]]
    stage_receipts=[[json.loads(get(pin)) for pin in group] for group in authority["stage_receipts"]]
    copied,original,original_text,transport=read_core18_original_packets(authority,get)
    assert all(baseline[k] is True for k in ("all181_registry_module_records_and_order_preserved",
        "all537_fetch_identities_and_order_preserved","all_forty_five_original_pair_bindings_preserved"))
    assert previous_manifest["schema"]=="p196.actual196-eleven-core181.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==181 and previous_manifest["input_members"]==362
    assert previous_manifest["input_raw_bytes"]==135236144
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:537]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:45]
    for field in ("base136","actual6_catalog","transport_policy","requirements","data_scope"):
        assert previous_manifest[field]==manifest[field]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:181]
    assert previous_registry["schema"]=="P196_ACCEPTED_181_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT181_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==181
    assert pin_identity158(registry["base181_registry"])==pin_identity158(metadata["original181_registry"])==baseline["registry"]
    assert pin_identity158(registry["base181_metadata"])==pin_identity158(metadata["original181_metadata"])==baseline["module_map"]
    assert registry["pairs"][:181]==previous_registry["pairs"]
    assert registry["all181_original_records_and_order_unchanged"] is True
    assert metadata["all181_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all289_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:181]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:289]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_185_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT185_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert registry["status"]=="CURRENT185_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":185,"members":370,"raw_member_bytes":139085798,
        "source_bytes":2270638,"object_bytes":136815160,"base_pairs":181,"base_members":362,
        "base_raw_bytes":135236144,"added_pairs":4,"added_members":8,"added_raw_bytes":3849654,
        "accepted_project_edges":293}
    assert authority["original_input_registry"]==baseline["registry"]
    assert authority["original_input_metadata"]==baseline["module_map"]
    assert pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])==authority["root_admission"]
    assert pin_identity158(registry["independent_original_review"])==pin_identity158(metadata["independent_original_review"])==authority["metadata_review"]
    assert pin_identity158(metadata["original_raw_authority"])==authority["raw_seal"]
    assert pin_identity158(metadata["original_encoded_copy_authority"])==authority["encoded_copy"]
    assert pin_identity158(metadata["original_encoded_bounded_transport"])==authority["bounded_transport"]
    assert registry["frozen_Core18_inputs_changed"] is False and metadata["frozen_Core18_inputs_changed"] is False
    assert registry["separate_fixed195_inputs_changed"] is False and metadata["separate_fixed195_inputs_changed"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    assert registry["new_proof_admissions"]==metadata["new_proof_admissions"]==0
    assert registry["root_prior_admissions_materialized"]==metadata["root_prior_admissions_materialized"]==4
    assert registry["raw_objects_decoded"]==metadata["raw_objects_decoded"]==0
    assert registry["accepted_rebuilds"]==metadata["accepted_proofs_rebuilt"]==0
    assert pin_identity158(union_peer["current_registry"])==pin_identity158(manifest["registry"])
    assert pin_identity158(union_peer["current_metadata"])==manifest["module_map"]
    assert union_peer["reviewer"]=="/root/cap_analysis"
    assert union_peer["counts"]["total"]==7160 and union_peer["counts"]["failed"]==0
    assert union_peer["original_Core18_canonical_admission"]==authority["root_admission"]
    assert union_Root["owner"]=="/root" and union_Root["actual_independent_reviewer"]=="/root/cap_analysis"
    assert pin_identity158(union_Root["current_registry"])==pin_identity158(manifest["registry"])
    assert pin_identity158(union_Root["current_metadata"])==manifest["module_map"]
    assert union_Root["complete_independent_review"]==manifest["independent_input_union_review"]
    assert union_Root["canonical_original_admission"]==authority["root_admission"]
    assert union_Root["counts"]["pairs"]==185 and union_Root["counts"]["members"]==370
    assert union_Root["counts"]["raw_bytes"]==139085798 and union_Root["counts"]["failed"]==0
    added=manifest["added_original_pairs"][45:]
    assert len(manifest["added_original_pairs"])==49 and len(added)==4
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==[row["module"] for row in admission["accepted_pairs"]]
    assert registry["pairs"][181:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[181:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert authority["complete_pairs"]==4 and authority["printed_endpoints"]==18
    assert authority["creation_time_pending_labels_are_historical"] is True and authority["canonical_record_body_join_complete"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["original181_execution_scope_unchanged"] is True
    assert authority["whole_conclusion"]=="failure" and authority["original_prefix_direct_runtime_fetch"] is False
    paths={binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")}
    assert len(paths)==8 and set(copied["files"])==paths
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous181_members(previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==362 and len(original_verification)==45
    assert sum(map(len,bodies.values()))==135236144
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for index,binding in enumerate(added):
        name=binding["module"];row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        target=validate_core18_original_authority(binding,row,admission,review,final_join,target_bindings,
            final_bindings,raw,raw_manifest,raw_results,target_receipts[index],stage_receipts[index],previous_metadata,authority)
        pair=original["captured_complete_pairs"][index]
        assert binding["original_complete_pair"]==target["original_pair_descriptor"]==pair
        assert pair["module"]==name and pair["index"]==index
        assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==row["original_target_receipt"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        receipt_record=original["files"][pair["receipt_path"]]
        assert receipt_record["sha256"]==pair["receipt_sha256"] and receipt_record["bytes"]==row["original_target_receipt"]["bytes"]
        assert len(pair["stages"])==3
        for stage,evidence in zip(pair["stages"],target["original_stages"]):
            assert stage["name"]==evidence["complete_original_receipt"]["name"] and stage["exit_code"]==0
            assert stage["receipt_sha256"]==evidence["receipt"]["sha256"] and stage["log_sha256"]==evidence["log"]["sha256"]
            for extension,key in (("json","receipt"),("log","log")):
                saved=original["files"]["gate/"+stage["name"]+"."+extension]
                assert saved["sha256"]==evidence[key]["sha256"] and saved["bytes"]==evidence[key]["bytes"]
        assert row["original_encoded_copy"]==authority["encoded_copy"] and row["original_encoded_transport"]==authority["bounded_transport"]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            path=selected["original_path"];encoded=copied["files"][path]
            assert encoded==original["files"][path]
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_characters"]
            check_pin(encoded["data"].encode("ascii"),selected["encoded_data_identity"])
            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8"),selected["compact_record"])
            opaque=target["original_encoded_records"][kind]
            exact=original_text[opaque["original_record_lexeme_start_utf16"]:opaque["original_record_lexeme_end_utf16_exclusive"]]
            check_pin(exact.encode("ascii"),selected["exact_original_record"])
            assert json.loads(exact)==encoded
            assert selected["exact_original_record"]==row["original_encoded_locators"][kind]["original_record_lexeme_identity"]
            selected_transport=next(x for x in transport["records"] if x["module"]==name and x["member"]==kind)
            assert selected_transport["original_locator"]==opaque
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":authority["original_prefix"],"original_complete_pair":pair,
            "original_raw_authority":binding["original_raw_authority"],"original_metadata_review":binding["original_metadata_review"],
            "original_target_binding":binding["original_target_binding"],"original_final_metadata_raw_join":binding["original_final_metadata_raw_join"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],"both_original_raw_identities_verified":True,
            "encoded_record_streams_preserved":True,"original_overall_run_conclusion":"failure","original_accepted_input_pairs":181,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==49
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
    assert len(edges)==manifest["accepted_project_edges"]==293 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2270638
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==136815160
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_core20_original_packets(authority,get):
    descriptor=authority["target_bindings"]
    assert descriptor["storage"]=="TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB"
    binding_transport=json.loads(get(descriptor["transport"]))
    assert binding_transport["schema"]=="p196.core20.cap-complete-UTF8-output-transport.v1"
    assert binding_transport["logical_output"]=="complete_target_bindings"
    assert binding_transport["logical"]==descriptor["logical"] and binding_transport["parts"]==descriptor["parts"]
    assert binding_transport["storage"]==descriptor["storage"] and binding_transport["encoding"]=="UTF8_LITERAL_TEXT"
    assert binding_transport["no_encoded_member_decoding"] is True and len(descriptor["parts"])==4
    chunks=[]
    for i,pin in enumerate(descriptor["parts"]):
        assert pin["index"]==i and 0<pin["bytes"]<=1200000<=MAX_FETCH_BYTES
        chunks.append(get(pin))
    target_bindings=json.loads(check_pin(b"".join(chunks),descriptor["logical"]))
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport["schema"]=="P196_ACCEPTED_187_CORE20_EXACT_OPAQUE_FOUR_MEMBER_TRANSPORT_V1"
    assert transport["status"]=="EXACT_ORIGINAL_ENCODED_TEXT_ONLY_ROOT_RAW_WINDOW_CLOSED"
    assert transport["logical"]==authority["encoded_copy"] and transport["parts"]==authority["copy_parts"]
    assert transport["original_complete_prefix"]==authority["original_prefix"]
    assert transport["Root_canonical_admission"]==authority["root_admission"]
    assert transport["Root_closed_raw_seal"]==authority["raw_seal"]
    assert transport["complete_original_metadata_review"]==authority["metadata_review"]
    assert transport["complete_final_metadata_join"]==authority["final_join"]
    assert transport["original_source_commit"]==authority["source_commit"]
    assert transport["original_terminal_commit"]==authority["terminal_report"]
    assert transport["original_run"]==52207630251 and transport["original_attempt"]==1
    assert transport["original_whole_run_status"]=="failure"
    assert transport["counts"]=={"pairs":2,"members":4,"declared_raw_bytes":1967282,
        "encoded_record_paths":4,"UTF8_parts":1,"copy_bytes":883283}
    assert transport["raw_decodes"]==transport["base64_calls"]==transport["zlib_calls"]==transport["accepted_rebuilds"]==0
    assert type(transport["encoded_lexemes_modified"]) is int and transport["encoded_lexemes_modified"]==0
    assert transport["all_original_raw_windows_remain_closed"] is True
    assert len(authority["copy_parts"])==1
    chunks=[];offset=0
    for i,part in enumerate(authority["copy_parts"]):
        assert part["index"]==i and part["start_utf16"]==offset
        body=get(part["pin"]);text=body.decode("ascii")
        assert len(text)==len(body)==part["pin"]["bytes"]<=MAX_FETCH_BYTES
        offset+=len(text);assert part["end_utf16"]==offset
        chunks.append(body)
    copied_raw=check_pin(b"".join(chunks),authority["encoded_copy"])
    original_raw=get(authority["original_prefix"])
    copied_text=copied_raw.decode("ascii");original_text=original_raw.decode("ascii")
    copied=json.loads(copied_raw);original=json.loads(original_raw)
    assert copied["schema"]=="p196.core20.original-four-member-exact-opaque-copy.v1"
    assert copied["source_commit"]==authority["source_commit"] and copied["terminal_commit"]==authority["terminal_report"]
    assert copied["run"]==52207630251 and copied["attempt"]==1
    assert copied["original_prefix"]==authority["original_prefix"]
    assert original["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert original["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE" and original["group"]=="core"
    assert original["source_commit"]==authority["source_commit"]
    assert str(original["run_id"])=="52207630251" and str(original["run_attempt"])=="1"
    assert original["source_plan_sha256"]==authority["original_plan_sha256"]
    assert original["original_master_status"]=="failed" and original["original_process_returncode"]==1
    assert original["original_completed_targets"]==original["captured_complete_targets"]==authority["modules"]
    assert original["original_blocked_targets"]==authority["blocked_modules"]
    assert len(original["captured_complete_pairs"])==2 and original["captured_endpoint_count"]==12
    assert original["accepted_input_count"]==185 and original["accepted_dependency_payloads_embedded"] is False
    assert original["acceptance_claimed"] is False and original["original_master_was_not_rewritten"] is True
    assert original["terminal_or_missing_outcomes_were_not_synthesized"] is True and original["unaccepted_object_inventory"]=={}
    assert len(copied["files"])==len(transport["exact_original_record_locators"])==4
    paths=[]
    for locator in transport["exact_original_record_locators"]:
        path=locator["path"];safe(path);paths.append(path)
        assert locator["module"] in authority["modules"] and locator["kind"] in ("source","object")
        assert authority["modules"][locator["index"]]==locator["module"]
        assert locator["original_complete_prefix"]==authority["original_prefix"]
        opaque=locator["opaque_record"];record=copied["files"][path]
        assert record==original["files"][path] and set(record)=={"bytes","sha256","encoding","data"}
        assert opaque["path"]==path and opaque["original_prefix"]==authority["original_prefix"]
        assert opaque["original_raw_counterpart"]==locator["raw"] and opaque["decoded"] is False
        assert record["bytes"]==opaque["declared_raw_bytes"]==locator["raw"]["bytes"]
        assert record["sha256"]==opaque["declared_raw_sha256"]==locator["raw"]["sha256"]
        assert record["encoding"]=="zlib+base64" and type(record["data"]) is str
        assert len(record["data"])==opaque["encoded_characters"]
        check_pin(record["data"].encode("ascii"),opaque["encoded_lexeme"])
        lo=opaque["start_utf16"];hi=opaque["end_utf16"]
        assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_text)
        exact=original_text[lo:hi]
        check_pin(exact.encode("ascii"),opaque["record_lexeme"])
        assert json.loads(exact)==record and copied_text.count(exact)==1
    assert len(set(paths))==4 and set(paths)==set(copied["files"])
    assert sorted(paths)==transport["exact_original_record_paths"]
    return target_bindings,copied,original,original_text,transport


def validate_core20_original_authority(binding,row,admission,review,final_join,target_bindings,
        final_bindings,raw,raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):
    name=binding["module"];index=binding["original_target_index"]
    assert type(index) is int and 0<=index<2 and authority["modules"][index]==name
    assert admission["schema"]=="p196.core20.root-original-two-pair-canonical-admission.v1"
    assert admission["owner"]=="/root" and admission["status"]=="ACCEPTED_ORIGINAL_TWO_PAIRS_NO_REBUILD"
    assert admission["original_run"]==authority["original_run"]=={
        "source_commit":authority["source_commit"],"terminal_commit":authority["terminal_report"],
        "run":52207630251,"attempt":1,"event":"push","whole_run_status":"failure"}
    assert admission["metadata_review"]==authority["metadata_review"]
    assert admission["complete_target_bindings"]==authority["target_bindings"]
    assert admission["final_independent_join"]==authority["final_join"]
    assert admission["final_joined_bindings"]==authority["final_target_bindings"]
    assert admission["raw_authority"]==authority["raw_seal"]
    assert admission["input185_registry"]==authority["original_input_registry"]
    assert admission["input185_metadata"]==authority["original_input_metadata"]
    assert admission["counts"]["pairs"]==2 and admission["counts"]["members"]==4
    assert admission["counts"]["raw_bytes"]==1967282 and admission["counts"]["printed_endpoints"]==12
    assert admission["counts"]["source_bytes"]==26178 and admission["counts"]["object_bytes"]==1941104
    assert admission["counts"]["root_binding_checks"]==679 and admission["counts"]["failed_checks"]==0
    assert admission["failed_modules"]==authority["failed_modules"] and admission["blocked_modules"]==authority["blocked_modules"]
    assert admission["source_or_proof_changes"]==admission["accepted_proof_rebuilds"]==admission["raw_redecodes"]==0
    assert admission["original_run_repeated"] is False and admission["original_failure_unchanged"] is True
    assert admission["actual196_resolved"] is False
    canonical=admission["accepted_pairs"][index]
    assert canonical["module"]==name and all(row[key]==value for key,value in canonical.items())
    assert binding["canonical_record"]==canonical and binding["accepted_metadata_record"]==row
    assert row["status"]=="ACCEPTED_ORIGINAL_CORE20_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR"
    assert row["original_target_metadata_binding"]==authority["target_bindings"]["logical"]
    assert row["original_target_metadata_transport"]==authority["target_bindings"]
    assert row["original_target_metadata_field"]=="full_metadata_eligible_target_bindings"
    assert row["original_target_metadata_key"]==name
    assert row["original_metadata_review"]==authority["metadata_review"] and row["original_raw_authority"]==authority["raw_seal"]
    assert row["original_source_ref"]==authority["source_commit"] and row["original_terminal_report_ref"]==authority["terminal_report"]
    assert row["original_run"]==52207630251 and row["original_attempt"]==1 and row["original_job_id"]==161443727373
    assert row["original_group"]=="core" and row["original_group_index"]==index
    assert row["new_compilation"] is False and row["accepted_rebuild_required"] is False
    assert row["source_or_object_redecodes"]==0 and row["original_whole_run_conclusion"]=="failure"
    assert row["object_standalone_git_publication_claimed"] is False
    assert row["original_target_object_standalone_git_publication_claimed"] is True
    assert review["schema"]=="p196.core20.cap-complete-independent-original-metadata-review.v1"
    assert review["reviewer"]=="/root/cap_analysis"
    assert review["status"]=="COMPLETE_PASS18360_ORIGINAL_METADATA_TWO_ELIGIBLE_PAIRS_PENDING_ROOT_RAW_SEAL"
    assert review["full_original_metadata_target_bindings"]==authority["target_bindings"]
    assert review["counts"]["total"]==18360 and review["counts"]["failed"]==0
    assert review["counts"]["completed"]==2 and review["counts"]["new_raw_members"]==4
    assert review["counts"]["new_raw_bytes"]==1967282 and review["counts"]["completed_endpoint_prints"]==12
    assert review["original_whole_run_conclusion"]=="failure" and review["event"]=="push"
    assert final_join["schema"]=="p196.core20.cap-complete-final-metadata-raw-join-review.v1"
    assert final_join["reviewer"]=="/root/cap_analysis"
    assert final_join["status"]=="COMPLETE_PASS279_FINAL_JOIN_COMBINED18639_ADMISSION_READY_ROOT_CANONICAL_SEPARATE"
    assert final_join["original_complete_metadata_review"]==authority["metadata_review"]
    assert final_join["original_complete_metadata_target_bindings"]==authority["target_bindings"]
    assert final_join["full_final_admission_ready_target_bindings"]==authority["final_target_bindings"]
    assert final_join["Root_raw_authority"]["seal"]==authority["raw_seal"]
    assert final_join["counts"]["prior_metadata_total"]==18360 and final_join["counts"]["new_join_total"]==279
    assert final_join["counts"]["combined_total"]==18639 and final_join["counts"]["failed"]==0
    assert final_join["counts"]["completed_pairs"]==2 and final_join["counts"]["raw_members"]==4
    assert final_join["counts"]["raw_bytes"]==1967282 and final_join["counts"]["completed_endpoint_prints"]==12
    assert final_join["all_original_members_closed_no_further_decoding"] is True
    for evidence in (review,final_join):
        assert evidence["source_commit"]==authority["source_commit"] and evidence["terminal_commit"]==authority["terminal_report"]
        assert evidence["run"]==52207630251 and evidence["attempt"]==1
        assert evidence["completed_targets"]==authority["modules"]
        assert evidence["original_failed_targets"]==authority["failed_modules"]
        assert evidence["original_blocked_targets"]==authority["blocked_modules"]
        assert evidence["canonical_admission_performed"] is False
        assert all(value==0 and type(value) is int for value in evidence["operations"].values())
    assert raw["schema"]=="p196.core20.root-once-only-raw-seal.v1"
    assert raw["owner"]=="/root" and raw["status"]=="CLOSED_ALL_FOUR_ORIGINAL_MEMBERS_EXACT_NO_FURTHER_DECODING"
    assert raw["source_commit"]==authority["source_commit"] and raw["terminal_commit"]==authority["terminal_report"]
    assert raw["run"]==52207630251 and raw["attempt"]==1 and raw["job"]==authority["job"]==161443727373
    assert raw["metadata_review"]==authority["metadata_review"] and raw["complete_target_bindings"]==authority["target_bindings"]
    assert raw["manifest"]==authority["raw_manifest"]
    assert raw["totals"]=={"members":4,"pairs":2,"raw_bytes":1967282,"source_bytes":26178,
        "object_bytes":1941104,"successful_endpoint_prints":12,"base64_calls":4,"zlib_decodes":4}
    assert raw["all_four_members_complete"] is True and raw["further_original_decoding_forbidden"] is True
    assert raw["prior_raw_redecodes"]==raw["failed_or_blocked_raw_decodes"]==raw["proof_invocations"]==0
    assert len(raw_manifest)==len(raw_results)==len(raw["members"])==4
    assert target_bindings["schema"]=="p196.core20.cap-complete-original-target-bindings.v1"
    assert final_bindings["schema"]=="p196.core20.cap-full-final-admission-ready-target-bindings.v1"
    assert target_bindings["original_whole_run_conclusion"]=="failure" and target_bindings["group"]=="core"
    assert target_bindings["counts"]["input_pairs"]==185 and target_bindings["counts"]["targets"]==20
    assert target_bindings["counts"]["failed"]==1 and target_bindings["counts"]["blocked"]==17
    assert final_bindings["all_original_members_closed_no_further_decoding"] is True
    assert final_bindings["Root_raw_authority"]["seal"]==authority["raw_seal"]
    assert final_bindings["original_complete_metadata_review"]==authority["metadata_review"]
    assert final_bindings["original_complete_metadata_target_bindings"]==authority["target_bindings"]
    for document in (target_bindings,final_bindings):
        assert document["reviewer"]=="/root/cap_analysis"
        assert document["source_commit"]==authority["source_commit"] and document["terminal_commit"]==authority["terminal_report"]
        assert document["run"]==52207630251 and document["attempt"]==1
        assert document["completed_targets"]==authority["modules"]
        assert document["original_failed_targets"]==authority["failed_modules"]
        assert document["original_blocked_targets"]==authority["blocked_modules"]
        assert document["canonical_admission_performed"] is False
    targets=target_bindings["full_metadata_eligible_target_bindings"]
    joined_targets=final_bindings["full_final_admission_ready_target_bindings"]
    assert list(targets)==list(joined_targets)==authority["modules"]
    target=targets[name];joined_target=joined_targets[name]
    check_pin(json.dumps(target,ensure_ascii=False,separators=(",",":")).encode("utf-8"),binding["target_binding_record"])
    check_pin(json.dumps(joined_target,ensure_ascii=False,separators=(",",":")).encode("utf-8"),binding["final_target_binding_record"])
    changed={"actual_status","raw_verification_scope_qualification","Root_raw_authority"}
    assert all(joined_target[key]==value for key,value in target.items() if key not in changed)
    assert joined_target["original_metadata_status"]==target["actual_status"]
    assert joined_target["original_metadata_raw_seal_field"]==target["Root_raw_authority"]
    assert joined_target["original_metadata_raw_scope_qualification"]==target["raw_verification_scope_qualification"]
    assert target["actual_status"]=="COMPLETE_ORIGINAL_TRIPLE_PENDING_ROOT_RAW_SEAL"
    assert joined_target["actual_status"]=="COMPLETE_ORIGINAL_TRIPLE_AND_ROOT_ONCE_ONLY_RAW_SEAL_ADMISSION_READY"
    assert joined_target["Root_raw_authority"]["seal"]==authority["raw_seal"]
    assert joined_target["Root_raw_authority"]["status"]==raw["status"]
    assert joined_target["all_original_members_closed_no_further_decoding"] is True
    assert joined_target["canonical_admission_owner"]=="/root"
    assert joined_target["canonical_admission_performed_by_metadata_reviewer"] is False
    assert target["module"]==name and target["index"]==index
    assert all(target[key] is True for key in ("completed_triple","same_object_replay_performed",
        "imported_axiom_audit_performed","strict_success_does_not_expand_mathematical_provenance"))
    assert target["accepted_by_this_review"] is False
    assert target["original_target_receipt_pin"]==row["original_target_receipt"]==authority["target_receipts"][index]
    assert target["object_standalone_git_publication_claimed"] is True
    assert target["original_target_object_standalone_git_publication_claimed"] is True
    assert row["original_target_object_publication_qualification"]==target["original_target_object_publication_qualification"]
    contract=target["complete_frozen_target_contract"]
    assert contract==row["full_executed_source_contract"]
    assert contract["module"]==name and contract["imports"]==row["imports"]
    assert contract["source_reviews"]==target["source_review_authorities"]==row["source_reviews"]
    assert target["source_provenances"]==row["source_provenances"]
    assert row["current_source_binding"]==contract.get("current_source_binding")
    assert target["full_mathematical_authority"]==row["full_mathematical_authority"]
    assert target["mathematical_scope_qualification"]==row["mathematical_scope_qualification"]
    assert row["strict_success_does_not_expand_mathematical_provenance"] is True
    assert contract["resource_options"]==row["resource_options"]
    assert contract["endpoints"]==target["printed_endpoints"]==row["printed_endpoints"]
    assert contract["printed_endpoint_literals"]==row["printed_endpoint_literals"]
    assert contract["namespace"]==row["namespace"] and contract["namespace_declarations"]==row["namespace_declarations"]
    for kind in ("source","object"):
        expected={"blob":row["source_blob"] if kind=="source" else row["object_git_blob_sha1_computed"],
            "sha256":row[kind+"_sha256"],"bytes":row[kind+"_bytes"]}
        assert target[kind+"_pin"]==binding["record_bindings"][kind]["raw"]==expected
        assert contract[kind]==row[kind]
    assert contract["source_blob"]==row["source_blob"]
    assert contract["source_sha256"]==row["source_sha256"] and contract["source_bytes"]==row["source_bytes"]
    earlier={p["module"]:p for p in admission["accepted_pairs"][:index]}
    assert all(d=="Std" or d in previous_metadata["modules"] or d in earlier for d in row["imports"])
    scope=target["completed_dependency_scope"]
    assert joined_target["completed_dependency_scope"]==scope
    assert row["original_dependency_scope_binding"]=={"full_binding":authority["target_bindings"]["logical"],
        "transport":authority["target_bindings"],"target":name,"field":"completed_dependency_scope"}
    assert scope["direct_imports_are_distinct_from_complete_prior_prefix"] is True
    assert row["same_group_predecessor_map_is_not_direct_import_set"] is True
    assert scope["all_prior_original_targets"]==row["original_same_run_predecessors"]==authority["modules"][:index]
    assert scope["all_prior_original_object_map"]==row["original_predecessor_objects"]=={
        p["module"]:p["object_sha256"] for p in admission["accepted_pairs"][:index]}
    assert scope["same_run_transitive_predecessors"]==authority["modules"][:index]
    used=scope["full_accepted_records"]
    assert scope["accepted_module_order"]==list(used)
    assert all(used[module]==previous_metadata["modules"][module] for module in used)
    direct=scope["direct_import_bindings"]
    assert [x["module"] for x in direct]==row["imports"]
    direct_same=[x for x in direct if x["module"] in earlier]
    assert direct_same==row["original_same_run_dependency_bindings"]
    for item in direct:
        dependency=item["module"]
        if dependency in earlier:
            old=earlier[dependency]
            assert item["kind"]=="EARLIER_COMPLETED_ORIGINAL_TARGET_SAME_RUN"
            assert item["target_index"]<index and authority["modules"][item["target_index"]]==dependency
            assert item["original_target_receipt"]==old["original_target_receipt"]
        else:
            old=previous_metadata["modules"][dependency]
            assert item["kind"]=="RESTORED_ORIGINAL_ACCEPTED_INPUT" and dependency in used
            assert item["full_record_reference"]=={"input_binding_field":"whole_current_records","module":dependency}
        assert item["source"]=={"blob":old["source_blob"],"sha256":old["source_sha256"],"bytes":old["source_bytes"]}
        assert item["object"]=={"blob":old["object_git_blob_sha1_computed"],"sha256":old["object_sha256"],"bytes":old["object_bytes"]}
    complete=dict(used);complete.update(earlier);complete[name]=canonical
    edges=[];standard=[]
    for module,item in complete.items():
        for dependency in item["imports"]:
            assert dependency=="Std" or dependency in complete
            (standard if dependency=="Std" else edges).append({"from":module,"to":dependency})
    sort_edges=lambda entries: sorted((edge["from"],edge["to"]) for edge in entries)
    assert sort_edges(edges)==sort_edges(scope["complete_project_edges"])
    assert sort_edges(standard)==sort_edges(scope["complete_Std_edges"])
    assert target_receipt==target["original_target_receipt"]
    assert target_receipt["module"]==name and target_receipt["status"]=="passed" and target_receipt["stage"]=="complete"
    assert target_receipt["endpoints"]==row["printed_endpoints"] and target_receipt["source_sha256"]==row["source_sha256"]
    assert target_receipt["object_sha256"]==row["object_sha256"]
    assert target_receipt["axioms"]==target_receipt["build_axioms"]==target["original_axioms"]==row["axioms"]
    assert list(row["axioms"])==row["printed_endpoints"]
    assert all(type(value) is list and all(type(a) is str for a in value)
        and len(value)==len(set(value)) and set(value)<={"propext","Classical.choice","Quot.sound"}
        for value in row["axioms"].values())
    assert target_receipt["completed_predecessors"]==scope["all_prior_original_targets"]
    assert target_receipt["predecessor_objects"]==scope["all_prior_original_object_map"]
    assert all(target_receipt[key] is True for key in ("source_unchanged","object_unchanged",
        "object_unchanged_after_replay","strict_object_and_replayed_object_identical"))
    base="/home/runner/work/_temp/p196-hosted-actual196-eleven-core20/"
    gate=base+"outputs/hosted_actual196_eleven_core20_core_attempt01/"
    assert target_receipt["source"]==gate+"payload/"+row["source"] and target_receipt["object"]==gate+"payload/"+row["object"]
    commands=[[base+"runtime/lean-4.19.0-linux/bin/lean","-j1","-DwarningAsError=true","-o",gate+"payload/"+row["object"],gate+"payload/"+row["source"]],
        [base+"runtime/lean4checker/.lake/build/bin/lean4checker",name],
        [base+"runtime/lean-4.19.0-linux/bin/lean","-j1","-DwarningAsError=true",gate+"AuditTarget"+str(index)+".lean"]]
    stems=("strict-build","official-same-object-replay","audit-imported-endpoints")
    fields=("build","replay","endpoint_audit")
    roles=("strict_compile","official_same_object_kernel_replay","imported_endpoint_axiom_audit")
    assert len(stage_receipts)==len(target["original_stage_evidence"])==3
    assert row["original_stage_evidence"]==target["original_stage_evidence"]
    for j,(stem,field,role,action,command) in enumerate(zip(stems,fields,roles,stage_receipts,commands)):
        evidence=target["original_stage_evidence"][role]
        assert action==target_receipt[field]==evidence["complete_original_receipt"]
        assert evidence["receipt"]==authority["stage_receipts"][index][j]
        assert action["name"]==stem+"-"+str(index) and action["command"]==command
        assert action["status"]=="passed" and action["exit_code"]==0 and action["wall_timeout"] is False
        assert action["cpu_limit_seconds"]==1200 and action["wall_limit_seconds"]==1210
        assert action["address_space_limit_bytes"]==8589934592 and action["LEAN_NUM_THREADS"]=="1"
        assert len(action["cpu_affinity"])==1 and action["cpu_affinity"]==stage_receipts[0]["cpu_affinity"]
        assert action["cwd"]==gate+"payload/sources" and action["LEAN_PATH"]==gate+"payload/lib"
        assert action["log"]==gate+stem+"-"+str(index)+".log" and action["log_sha256"]==evidence["log"]["sha256"]
    for kind in ("source","object"):
        selected=binding["record_bindings"][kind];mi=selected["raw_manifest_index"]
        assert type(mi) is int and 0<=mi<4
        member=raw_manifest[mi];sealed=raw["members"][mi];result=raw_results[mi]
        locator=selected["complete_original_locator"];opaque=locator["opaque_record"]
        assert member["index"]==mi and member["module"]==name and member["member"]==kind and member["group"]=="core"
        assert member["original_prefix"]==authority["original_prefix"] and member["record_path"]==selected["original_path"]
        assert member["expected_raw"]==selected["raw"]==locator["raw"]
        assert member["original_record_lexeme_identity"]==opaque["record_lexeme"]==selected["exact_original_record"]
        assert member["original_compact_record_pin"]==selected["compact_record"]
        assert member["base64_ascii_pin"]==opaque["encoded_lexeme"]==selected["encoded_data_identity"]
        assert locator in row["original_encoded_locators"] and locator["module"]==name and locator["kind"]==kind
        assert locator["index"]==index and locator["target_receipt"]==row["original_target_receipt"]
        assert opaque["declared_raw_sha256"]==selected["raw"]["sha256"] and opaque["declared_raw_bytes"]==selected["raw"]["bytes"]
        assert opaque["encoded_characters"]==selected["encoded_characters"]
        assert sealed["index"]==mi and sealed["module"]==name and sealed["member"]==kind
        assert sealed["actual"]==selected["raw"] and sealed["result"]==authority["raw_results"][mi]
        assert result["schema"]=="p196.core20.root-once-only-member-result.v1"
        assert result["status"]=="PASS_EXACT_ORIGINAL_RAW_IDENTITIES" and result["owner"]=="/root"
        assert result["member_index"]==mi and result["member"]==member and result["actual"]==selected["raw"]
        assert result["start"]==sealed["start"] and result["intent"]==raw["intent"]
        assert result["base64_calls"]==result["zlib_decodes"]==1
        assert result["original_encoded_record_unchanged"] is True
        assert result["prior_accepted_redecodes"]==result["proof_invocations"]==0 and result["acceptance_claimed"] is False
        joined=row["joined_original_raw_members"][kind]
        assert joined["root_result"]==sealed["result"] and joined["root_start"]==sealed["start"]
        assert joined["expected_raw"]==selected["raw"] and joined["original_path"]==selected["original_path"]
        assert joined["original_prefix"]==authority["original_prefix"]
        assert joined["raw_state"]=="ROOT_ONCE_ONLY_SEALED_NEVER_DECODE_AGAIN"
        final_member=joined_target["Root_once_only_raw_members"][kind]
        assert final_member["original_locator"]==locator and final_member["Root_manifest_row"]==member
        assert final_member["Root_result"]==sealed["result"] and final_member["complete_result"]==result
        assert final_member["durable_start"]==sealed["start"] and final_member["Root_closed_seal"]==authority["raw_seal"]
        start=final_member["complete_start"]
        check_pin((json.dumps(start,ensure_ascii=False,indent=2)+"\n").encode("utf-8"),sealed["start"])
        assert start["schema"]=="p196.core20.root-once-only-member-start.v1" and start["owner"]=="/root"
        assert start["intent"]==raw["intent"] and start["member_index"]==mi and start["member"]==member
        assert start["raw_decode_attempts_intended"]==1 and start["prior_accepted_redecodes"]==0
    return target


def collect_previous187_members(manifest,registry,get):
    INPUT_PAIRS=187
    INPUT_MEMBERS=374
    TOTAL_RAW_MEMBER_BYTES=141053080
    MAX_DECODED_BYTES=141053080
    baseline=manifest["baseline185"]
    previous_manifest=json.loads(get(baseline["manifest"]))
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    previous_review=json.loads(get(baseline["complete_independent_hydration_review"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_peer=json.loads(get(manifest["independent_input_union_review"]))
    union_Root=json.loads(get(manifest["current_input_union_root_binding"]))
    authority=manifest["core20_original_authority"]
    admission=json.loads(get(authority["root_admission"]))
    review=json.loads(get(authority["metadata_review"]))
    final_join=json.loads(get(authority["final_join"]))
    final_bindings=json.loads(get(authority["final_target_bindings"]))
    raw=json.loads(get(authority["raw_seal"]))
    raw_manifest=json.loads(get(authority["raw_manifest"]))
    raw_results=[json.loads(get(pin)) for pin in authority["raw_results"]]
    target_receipts=[json.loads(get(pin)) for pin in authority["target_receipts"]]
    stage_receipts=[[json.loads(get(pin)) for pin in group] for group in authority["stage_receipts"]]
    target_bindings,copied,original,original_text,transport=read_core20_original_packets(authority,get)
    assert all(baseline[k] is True for k in ("all185_registry_module_records_and_order_preserved",
        "all578_fetch_identities_and_order_preserved","all_forty_nine_original_pair_bindings_preserved"))
    assert previous_review["reviewer"]=="/root/cap_analysis"
    assert previous_review["status"]=="PASS_COMPLETE_SOURCE_API_MANIFEST_GUARDS_REPRODUCTION_NO_EXECUTION"
    assert previous_review["counts"]=={"DATA":13048,"source_API_scope":24,"total":13072,"failed":0}
    assert previous_review["current_helper"]==baseline["helper"]
    assert previous_review["current_manifest"]==baseline["manifest"]
    assert previous_manifest["schema"]=="p196.actual196-eleven-core185.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==185 and previous_manifest["input_members"]==370
    assert previous_manifest["input_raw_bytes"]==139085798
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:578]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:49]
    for field in ("base136","actual6_catalog","transport_policy","requirements","data_scope"):
        assert previous_manifest[field]==manifest[field]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:185]
    assert previous_registry["schema"]=="P196_ACCEPTED_185_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT185_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==185
    assert pin_identity158(registry["base185_registry"])==pin_identity158(metadata["original185_registry"])==baseline["registry"]
    assert pin_identity158(registry["base185_metadata"])==pin_identity158(metadata["original185_metadata"])==baseline["module_map"]
    assert registry["pairs"][:185]==previous_registry["pairs"]
    assert registry["all185_original_records_and_order_unchanged"] is True
    assert metadata["all185_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all293_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:185]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:293]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_187_COMPLETE_MODULE_METADATA_V1"
    assert metadata["status"]=="CURRENT187_ROOT_ADMITTED_METADATA_RESTORATION_ONLY"
    assert registry["status"]=="CURRENT187_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":187,"members":374,"raw_member_bytes":141053080,
        "source_bytes":2296816,"object_bytes":138756264,"base_pairs":185,"base_members":370,
        "base_raw_bytes":139085798,"added_pairs":2,"added_members":4,"added_raw_bytes":1967282,
        "accepted_project_edges":295}
    assert authority["original_input_registry"]==baseline["registry"] and authority["original_input_metadata"]==baseline["module_map"]
    assert pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])==authority["root_admission"]
    assert pin_identity158(registry["independent_original_review"])==pin_identity158(metadata["independent_original_review"])==authority["metadata_review"]
    assert metadata["complete_original_target_bindings"]==authority["target_bindings"]
    assert metadata["final_original_join"]==authority["final_join"] and metadata["final_joined_bindings"]==authority["final_target_bindings"]
    assert pin_identity158(metadata["original_raw_authority"])==authority["raw_seal"]
    assert pin_identity158(metadata["original_encoded_copy_authority"])==authority["encoded_copy"]
    assert pin_identity158(metadata["original_encoded_bounded_transport"])==authority["bounded_transport"]
    assert registry["frozen_Core20_inputs_changed"] is False and metadata["frozen_Core20_inputs_changed"] is False
    assert registry["original_Core20_rerun"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    assert registry["new_proof_admissions"]==metadata["new_proof_admissions"]==0
    assert registry["root_prior_admissions_materialized"]==metadata["root_prior_admissions_materialized"]==2
    assert registry["raw_objects_decoded"]==metadata["raw_objects_decoded"]==0
    assert registry["accepted_rebuilds"]==metadata["accepted_proofs_rebuilt"]==0
    assert union_peer["schema"]=="p196.fixed187.root-complete-independent-review.v1"
    assert union_peer["reviewer"]=="/root" and union_peer["status"]=="PASS_COMPLETE_2737_NO_CANDIDATE_CHANGES"
    assert pin_identity158(union_peer["current_registry"])==pin_identity158(manifest["registry"])
    assert pin_identity158(union_peer["current_metadata"])==manifest["module_map"]
    assert union_peer["counts"]["total"]==2737 and union_peer["counts"]["failed"]==0
    assert union_Root["schema"]=="p196.fixed187.root-adoption.v1"
    assert union_Root["owner"]=="/root" and union_Root["status"]=="ROOT_ADOPTED_EXACT_FIXED187_RESTORATION_INPUT_UNION"
    assert pin_identity158(union_Root["registry"])==pin_identity158(manifest["registry"])
    assert pin_identity158(union_Root["metadata"])==manifest["module_map"]
    assert union_Root["independent_review"]==manifest["independent_input_union_review"]
    assert union_Root["canonical_original_Core20_admission"]==authority["root_admission"]
    assert union_Root["original_closed_raw_seal"]==authority["raw_seal"]
    assert union_Root["original_metadata_review"]==authority["metadata_review"]
    assert union_Root["original_final_join"]==authority["final_join"]
    assert union_Root["counts"]==union_peer["counts"]
    assert union_Root["counts"]["pairs"]==187 and union_Root["counts"]["members"]==374
    assert union_Root["counts"]["raw_member_bytes"]==141053080
    added=manifest["added_original_pairs"][49:]
    assert len(manifest["added_original_pairs"])==51 and len(added)==2
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==union_Root["only_appended_modules"]==[row["module"] for row in admission["accepted_pairs"]]
    assert registry["pairs"][185:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[185:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert authority["complete_pairs"]==2 and authority["printed_endpoints"]==12
    assert authority["creation_time_pending_labels_are_historical"] is True and authority["canonical_record_body_join_complete"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["original185_execution_scope_unchanged"] is True
    assert authority["whole_conclusion"]=="failure" and authority["original_prefix_direct_runtime_fetch"] is True
    assert authority["original_target_bindings_direct_runtime_fetch"] is False
    paths={binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")}
    assert len(paths)==4 and set(copied["files"])==paths
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous185_members(previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==370 and len(original_verification)==49
    assert sum(map(len,bodies.values()))==139085798
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    roles=("strict_compile","official_same_object_kernel_replay","imported_endpoint_axiom_audit")
    for index,binding in enumerate(added):
        name=binding["module"];row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        target=validate_core20_original_authority(binding,row,admission,review,final_join,target_bindings,
            final_bindings,raw,raw_manifest,raw_results,target_receipts[index],stage_receipts[index],previous_metadata,authority)
        pair=original["captured_complete_pairs"][index]
        assert binding["original_complete_pair"]==pair and pair["module"]==name and pair["index"]==index
        assert pair["endpoints"]==row["printed_endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==row["original_target_receipt"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        receipt_record=original["files"][pair["receipt_path"]]
        assert receipt_record["sha256"]==pair["receipt_sha256"] and receipt_record["bytes"]==row["original_target_receipt"]["bytes"]
        assert len(pair["stages"])==3
        for stage,role in zip(pair["stages"],roles):
            evidence=target["original_stage_evidence"][role]
            assert stage["name"]==evidence["complete_original_receipt"]["name"] and stage["exit_code"]==0
            assert stage["receipt_sha256"]==evidence["receipt"]["sha256"] and stage["log_sha256"]==evidence["log"]["sha256"]
            for extension,key in (("json","receipt"),("log","log")):
                saved=original["files"]["gate/"+stage["name"]+"."+extension]
                assert saved["sha256"]==evidence[key]["sha256"] and saved["bytes"]==evidence[key]["bytes"]
        assert row["original_encoded_copy_authority"]==authority["encoded_copy"]
        assert row["original_encoded_bounded_transport"]==authority["bounded_transport"]
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            path=selected["original_path"];encoded=copied["files"][path]
            assert encoded==original["files"][path]
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_characters"]
            check_pin(encoded["data"].encode("ascii"),selected["encoded_data_identity"])
            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8"),selected["compact_record"])
            lo=selected["original_record_start_utf16"];hi=selected["original_record_end_utf16"]
            assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_text)
            exact=original_text[lo:hi]
            check_pin(exact.encode("ascii"),selected["exact_original_record"])
            assert json.loads(exact)==encoded
            selected_transport=next(x for x in transport["exact_original_record_locators"] if x["module"]==name and x["kind"]==kind)
            assert selected_transport==selected["complete_original_locator"]
            assert selected_transport in row["original_encoded_locators"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==binding["raw_source_object_bytes"]
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":binding["original_admission"],
            "original_complete_prefix":authority["original_prefix"],"original_complete_pair":pair,
            "original_raw_authority":binding["original_raw_authority"],"original_metadata_review":binding["original_metadata_review"],
            "original_target_binding":binding["original_target_binding"],"original_final_metadata_raw_join":binding["original_final_metadata_raw_join"],
            "raw_source_object_bytes":binding["raw_source_object_bytes"],"both_original_raw_identities_verified":True,
            "encoded_record_streams_preserved":True,"original_overall_run_conclusion":"failure","original_accepted_input_pairs":185,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==51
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
    assert len(edges)==manifest["accepted_project_edges"]==295 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2296816
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==138756264
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_core24_previous_manifest(baseline,get):
    descriptor=baseline["manifest_transport"]
    transport=json.loads(get(descriptor["transport"]))
    assert transport==descriptor["complete_transport"]
    assert transport["schema"]=="p196.fixed187.bounded-complete-UTF8-control-transport.v1"
    assert transport["storage"]=="TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB"
    assert transport["encoding"]=="UTF8_LITERAL_TEXT"
    assert transport["logical"]==baseline["manifest"]==descriptor["logical"]
    assert transport["parts"]==descriptor["parts"] and len(transport["parts"])==2
    chunks=[];offset=0
    for index,part in enumerate(transport["parts"]):
        assert part["index"]==index and part["start_utf16"]==offset
        body=get(part["pin"]);text=body.decode("utf-8")
        assert 0<len(body)<=1200000<=MAX_FETCH_BYTES
        offset+=len(text.encode("utf-16-le"))//2
        assert part["end_utf16"]==offset
        chunks.append(body)
    return json.loads(check_pin(b"".join(chunks),baseline["manifest"]))


def read_core24_original_packets(authority,get):
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport["schema"]=="P196_ACCEPTED_188_ORIGINAL_CORE24_TWO_MEMBER_OPAQUE_TRANSPORT_V1"
    assert transport["status"]=="EXACT_ORIGINAL_ENCODED_RECORDS_ONLY_ROOT_RAW_SEAL_CLOSED"
    assert transport["logical"]==authority["encoded_copy"] and transport["parts"]==authority["copy_parts"]
    assert transport["original_complete_prefix"]==authority["original_prefix"]
    assert transport["original_metadata_review"]==authority["metadata_review"]
    assert transport["Root_closed_raw_seal"]==authority["raw_seal"]
    assert transport["Root_canonical_admission"]==authority["root_admission"]
    assert transport["Root_canonical_intake"]==authority["canonical_intake"]
    assert transport["original_identity"]==authority["original_identity"]
    assert transport["counts"]=={"pairs":1,"members":2,"declared_raw_bytes":1199899,
        "parts":1,"copy_bytes":542274}
    assert transport["raw_decodes"]==transport["object_reads"]==transport["base64_calls"]==transport["zlib_calls"]==0
    assert transport["accepted_rebuilds"]==0 and transport["original_raw_window_remains_closed"] is True
    assert len(authority["copy_parts"])==1
    chunks=[];offset=0
    for index,part in enumerate(authority["copy_parts"]):
        assert part["index"]==index and part["start_utf16"]==offset
        body=get(part["pin"]);text=body.decode("utf-8")
        assert 0<len(body)<=MAX_FETCH_BYTES
        offset+=len(text.encode("utf-16-le"))//2
        assert part["end_utf16"]==offset
        chunks.append(body)
    copied_raw=check_pin(b"".join(chunks),authority["encoded_copy"])
    original_raw=get(authority["original_prefix"])
    copied_text=copied_raw.decode("utf-8");original_text=original_raw.decode("utf-8")
    copied=json.loads(copied_raw);original=json.loads(original_raw)
    assert copied["schema"]=="P196_CORE24_ORIGINAL_TWO_MEMBER_OPAQUE_COPY_V1"
    assert copied["status"]=="EXACT_ORIGINAL_JSON_RECORD_LEXEMES_ONLY_NO_RAW_DECODE"
    assert copied["author"]=="/root/cap_analysis"
    assert copied["original_complete_prefix"]==authority["original_prefix"]
    assert copied["original_metadata_review"]==authority["metadata_review"]
    assert copied["original_identity"]==authority["original_identity"]
    assert copied["source_module"]=="P196.Actual196TenNineSixIncomingModes"
    assert copied["raw_decodes"]==copied["raw_object_reads"]==0
    assert original["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert original["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE" and original["group"]=="core"
    assert original["source_commit"]==authority["source_commit"]
    assert str(original["run_id"])=="52294454491" and str(original["run_attempt"])=="1"
    assert original["source_plan_sha256"]==authority["original_plan_sha256"]
    assert original["original_master_status"]=="failed" and original["original_process_returncode"]==1
    assert original["original_completed_targets"]==original["captured_complete_targets"]==authority["modules"]
    assert original["original_blocked_targets"]==authority["blocked_modules"]
    assert len(original["captured_complete_pairs"])==1 and original["captured_endpoint_count"]==12
    assert original["accepted_input_count"]==187 and original["accepted_dependency_payloads_embedded"] is False
    assert original["acceptance_claimed"] is False and original["original_master_was_not_rewritten"] is True
    assert original["terminal_or_missing_outcomes_were_not_synthesized"] is True and original["unaccepted_object_inventory"]=={}
    assert len(copied["files"])==len(transport["exact_original_member_locators"])==2
    paths=[]
    original_utf16=original_text.encode("utf-16-le")
    for locator in transport["exact_original_member_locators"]:
        path=locator["path"];safe(path);paths.append(path)
        assert locator["module"]=="P196.Actual196TenNineSixIncomingModes"
        assert locator["member_kind"] in ("source","object")
        assert locator["original_prefix"]==authority["original_prefix"]
        assert locator["original_source_commit"]==authority["source_commit"]
        assert locator["original_terminal_commit"]==authority["terminal_report"]
        assert locator["original_run_id"]==52294454491 and locator["original_run_attempt"]==1
        assert locator["raw_member_decodes"]==locator["object_bytes_read"]==locator["raw_verification_invocations_by_reviewer"]==0
        record=copied["files"][path]
        assert record==original["files"][path] and set(record)=={"bytes","sha256","encoding","data"}
        expected=locator["declared_clear_identity"]
        assert record["bytes"]==expected["bytes"] and record["sha256"]==expected["sha256"]
        assert record["encoding"]==locator["encoding"]=="zlib+base64" and type(record["data"]) is str
        check_pin(record["data"].encode("ascii"),locator["opaque_encoded_text_identity"])
        lo=locator["value_start_utf16"];hi=locator["value_end_utf16"]
        assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_utf16)//2
        exact=original_utf16[2*lo:2*hi].decode("utf-16-le")
        check_pin(exact.encode("utf-8"),locator["whole_original_JSON_record_identity"])
        assert json.loads(exact)==record and copied_text.count(exact)==1
    assert len(set(paths))==2 and set(paths)==set(copied["files"])
    assert paths==transport["exact_record_paths"]
    return copied,original,original_text,copied_text,transport


def validate_core24_original_authority(binding,row,admission,canonical_intake,review,source_peer,
        raw,raw_intent,raw_manifest,raw_starts,raw_results,target_receipt,stage_receipts,previous_metadata,authority):
    name=binding["module"]
    assert name=="P196.Actual196TenNineSixIncomingModes" and binding["original_target_index"]==0
    assert admission["schema"]=="p196.core24.root-original-one-pair-admission.v1"
    assert admission["owner"]=="/root" and admission["status"]=="CLOSED_ONE_ORIGINAL_SOURCE_OBJECT_PAIR_ADMITTED"
    assert admission["original_execution"]==dict(authority["original_identity"],conclusion="failure",
        counts={"complete":1,"failed":1,"blocked":20,"printed_endpoints":12})
    assert set(admission["module_records"])=={name}
    canonical=admission["module_records"][name]
    assert binding["canonical_record"]==canonical and binding["accepted_metadata_record"]==row
    assert all(row[key]==value for key,value in canonical.items())
    assert admission["registry"]["schema"]=="p196.core24.original-one-pair-registry.v1"
    assert admission["registry"]["count"]==1 and admission["registry"]["pairs"]==[binding["registry_pair"]]
    assert admission["inputs"]["metadata_review"]==authority["metadata_review"]
    assert admission["inputs"]["current_source_peer"]==authority["current_source_peer"]
    assert admission["inputs"]["fixed187"]==authority["original_input_metadata"]
    assert admission["inputs"]["raw_seal"]==admission["closed_original_raw_window"]==authority["raw_seal"]
    assert admission["inputs"]["raw_intent"]==authority["raw_intent"]
    assert admission["inputs"]["raw_manifest"]==authority["raw_manifest"]
    assert admission["metadata_actual_reviewer"]=="/root/orbit_route"
    assert admission["original_failures_and_blocked_targets_preserved"] is True
    assert admission["prior_accepted_rebuilds"]==admission["raw_redecodes"]==admission["proof_invocations"]==0
    assert admission["actual196_resolved"] is False
    assert canonical_intake["schema"]=="p196.core24.root-original-canonical-admission-intake.v1"
    assert canonical_intake["owner"]=="/root" and canonical_intake["status"]=="CLOSED_ONE_ORIGINAL_PAIR_ADMITTED"
    assert canonical_intake["admission"]==authority["root_admission"]
    assert canonical_intake["closed_raw_seal"]==authority["raw_seal"]
    assert canonical_intake["new_pair"]==name and canonical_intake["original_whole_run_conclusion"]=="failure"
    assert (canonical_intake["completed"],canonical_intake["failed"],canonical_intake["blocked"],
        canonical_intake["successful_endpoints"])==(1,1,20,12)
    assert canonical_intake["raw_decodes"]==canonical_intake["proof_invocations"]==0
    assert row["status"]=="ORIGINAL_STRICT_COMPILATION_KERNEL_REPLAY_AND_AXIOM_AUDIT_VERIFIED"
    assert row["object_standalone_git_publication_claimed"] is False
    assert row["new_compilation"] is False and row["canonical_at_this_stage"] is True
    assert row["actual196_resolved"] is False and row["inherited_whole_source_mathematical_authority_unknown"] is False
    assert row["inherited_mathematical_review"] is None
    assert row["source_review_scope"]=="COMPLETE_CURRENT_SOURCE_API_MATHEMATICS_PEER2247_PRESERVED"
    assert row["Root_canonical_original_authority"]==authority["root_admission"]
    assert row["current_input_union_scope"]=="RESTORATION_ONLY_ROOT_CANONICAL_ORIGINAL_CORE24"
    assert row["transport_route"]=="original_Core24_complete_prefix_opaque2"
    assert row["original_encoded_copy_authority"]==authority["encoded_copy"]
    assert row["original_encoded_bounded_transport"]==authority["bounded_transport"]
    assert review["reviewer"]=="/root/orbit_route"
    assert review["status"]=="COMPLETE_INDEPENDENT_ORIGINAL_METADATA_PASS11129_ROOT_RAW_AND_CANONICAL_PENDING"
    assert review["counts"]["total"]==11129 and review["counts"]["failed"]==0
    assert review["original_identity"]==authority["original_identity"]
    assert review["original_outcome"]["completed_modules"]==authority["modules"]==[name]
    assert review["original_outcome"]["failed_modules"]==authority["failed_modules"]
    assert review["original_outcome"]["blocked_modules"]==authority["blocked_modules"]
    assert review["eligible_counts"]=={"eligible_pairs":1,"eligible_members":2,"successful_endpoints":12,
        "new_raw_member_bytes":1199899,"completed":1,"failed":1,"blocked":20}
    assert review["raw_window_opened_by_reviewer"] is False and review["canonical_admission_claimed"] is False
    assert len(review["eligible_original_completed_pairs"])==1 and len(review["eligible_original_members"])==2
    target=review["eligible_original_completed_pairs"][0]
    assert target["module"]==name and target["receipt"]==authority["target_receipt"]
    assert target["full_original_target_receipt"]==target_receipt==row["original_execution"]["full_target_receipt"]
    assert row["original_execution"]["target_receipt"]==authority["target_receipt"]
    assert row["original_execution"]["stages"]==target["complete_original_stage_bindings"]
    assert row["original_execution"]["group"]=="core" and row["original_execution"]["index"]==0
    assert row["original_execution"]["whole_run_conclusion"]=="failure"
    assert all(row["original_execution"][key]==value for key,value in authority["original_identity"].items())
    contract=row["original_source_contract"]
    check_pin(json.dumps(contract,ensure_ascii=False,separators=(",",":")).encode("utf-8"),
        row["original_source_contract_identity"])
    assert contract["module"]==name and contract["imports"]==row["imports"]
    assert contract["endpoints"]==row["endpoints"] and contract["source_reviews"]==row["source_reviews"]
    assert contract["current_source_binding"]==row["current_source_binding"]
    assert target["complete_source_reviews"]==row["source_reviews"]
    assert source_peer["module"]==name and source_peer["reviewer"]=="/root/cap_analysis"
    assert source_peer["status"]=="COMPLETE_INDEPENDENT_PASS2247_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING"
    assert source_peer["counts"]["total"]==2247 and source_peer["counts"]["failed"]==0
    assert row["current_source_binding"]["actual_independent_peer"]==authority["current_source_peer"]
    assert row["current_source_binding"]["actual_independent_reviewer"]=="/root/cap_analysis"
    assert row["current_source_binding"]["strict_acceptance"] is False
    for field,peer_field in (("complete_API","complete_API"),("complete_closure","complete_current187_closure"),
            ("complete_contract","complete_contract")):
        assert row["current_source_binding"][field]==source_peer[peer_field]
    assert target_receipt["module"]==name and target_receipt["status"]=="passed" and target_receipt["stage"]=="complete"
    assert target_receipt["completed_predecessors"]==[] and target_receipt["predecessor_objects"]=={}
    assert all(target_receipt[key] is True for key in ("object_unchanged_after_replay","source_unchanged",
        "object_unchanged","strict_object_and_replayed_object_identical"))
    endpoints=row["endpoints"]
    assert type(endpoints) is list and len(endpoints)==len(set(endpoints))==12
    assert endpoints==target_receipt["endpoints"]==target["complete_original_prefix_pair"]["endpoints"]
    assert list(row["axioms"])==endpoints
    assert row["axioms"]==target_receipt["axioms"]==target_receipt["build_axioms"]==target["complete_original_prefix_pair"]["axioms"]
    allowed={"propext","Classical.choice","Quot.sound"}
    for endpoint in endpoints:
        axioms=row["axioms"][endpoint]
        assert type(axioms) is list and all(type(item) is str for item in axioms)
        assert len(axioms)==len(set(axioms)) and set(axioms)<=allowed
    endpoint_bindings=target["complete_original_endpoint_bindings"]
    assert [entry["endpoint"] for entry in endpoint_bindings]==endpoints
    for entry in endpoint_bindings:
        assert entry["original_build_axioms"]==entry["original_imported_axioms"]==entry["original_prefix_axioms"]==row["axioms"][entry["endpoint"]]
        assert entry["eligible_metadata"] is True and entry["raw_object_verification_pending"] is True
    base="/home/runner/work/_temp/p196-hosted-actual196-eleven-core24/"
    gate=base+"outputs/hosted_actual196_eleven_core24_core_attempt01/"
    lean=base+"runtime/lean-4.19.0-linux/bin/lean"
    checker=base+"runtime/lean4checker/.lake/build/bin/lean4checker"
    stage_names=["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0"]
    commands=[[lean,"-j1","-DwarningAsError=true","-o",target_receipt["object"],target_receipt["source"]],
        [checker,name],[lean,"-j1","-DwarningAsError=true",gate+"AuditTarget0.lean"]]
    assert len(stage_receipts)==len(target["complete_original_stage_bindings"])==3
    for i,(field,receipt) in enumerate(zip(("build","replay","endpoint_audit"),stage_receipts)):
        evidence=target["complete_original_stage_bindings"][i]
        assert receipt==target_receipt[field]==evidence["original_receipt"]
        assert evidence["receipt_pin"]==authority["stage_receipts"][i]
        assert receipt["name"]==evidence["name"]==stage_names[i]
        assert evidence["original_execution"] is True and evidence["reexecuted_by_reviewer"] is False
        assert receipt["command"]==commands[i] and receipt["status"]=="passed"
        assert receipt["exit_code"]==0 and receipt["wall_timeout"] is False
        assert receipt["cpu_affinity"]==[0] and receipt["LEAN_NUM_THREADS"]=="1"
        assert receipt["cpu_limit_seconds"]==1200 and receipt["wall_limit_seconds"]==1210
        assert receipt["address_space_limit_bytes"]==8589934592
        assert receipt["cwd"]==gate+"payload/sources" and receipt["LEAN_PATH"]==gate+"payload/lib"
        assert receipt["log"]==gate+stage_names[i]+".log"
        assert receipt["log_sha256"]==evidence["log_pin"]["sha256"]==evidence["prefix_stage_record"]["log_sha256"]
        assert evidence["prefix_stage_record"]["receipt_sha256"]==evidence["receipt_pin"]["sha256"]
        assert evidence["prefix_stage_record"]["name"]==stage_names[i] and evidence["prefix_stage_record"]["exit_code"]==0
    assert raw["schema"]=="P196_CORE24_ROOT_NEW_ORIGINAL_RAW_WINDOW_SEAL_V1"
    assert raw["owner"]=="/root" and raw["status"]=="CLOSED_TWO_NEW_ORIGINAL_MEMBERS_VERIFIED_ONCE"
    assert raw["metadata_review"]==authority["metadata_review"]
    assert raw["intent"]==authority["raw_intent"] and raw["manifest"]==authority["raw_manifest"]
    assert raw["counts"]=={"members":2,"source_members":1,"object_members":1,"raw_bytes":1199899,
        "base64_calls":2,"zlib_decodes":2,"old_member_redecodes":0,"failed_or_blocked_member_decodes":0,"full_log_recaptures":0}
    assert raw["all_original_member_identities_exact"] is True and raw["all_previous_raw_windows_remain_closed"] is True
    assert raw["canonical_admission_complete"] is False
    assert raw["proof_invocations"]==raw["source_commits"]==raw["ref_changes"]==0
    assert raw_manifest["owner"]==raw_intent["owner"]=="/root"
    assert raw_manifest["metadata_review"]==raw_intent["metadata_review"]==authority["metadata_review"]
    assert raw_manifest["complete_original_prefix"]==authority["original_prefix"]
    assert raw_manifest["member_count"]==raw_intent["members"]==2
    assert raw_manifest["raw_bytes_total"]==raw_intent["total_raw_bytes"]==1199899
    assert raw_intent["member_manifest"]==authority["raw_manifest"]
    assert raw_intent["original_source_commit"]==authority["source_commit"]
    assert raw_intent["original_terminal_commit"]==authority["terminal_report"]
    assert raw_intent["original_run_id"]==52294454491 and raw_intent["original_run_attempt"]==1
    assert raw_intent["once_only_start_markers_required"] is True
    assert raw_intent["old_raw_redecodes"]==raw_intent["failed_or_blocked_member_decodes"]==raw_intent["proof_invocations"]==0
    assert len(raw["members"])==len(raw_manifest["members"])==len(raw_results)==len(raw_starts)==2
    assert [member["kind"] for member in raw["members"]]==["object","source"]
    for i,kind in enumerate(("object","source")):
        expected=binding["record_bindings"][kind]["raw"]
        member=raw_manifest["members"][i];sealed=raw["members"][i]
        result=raw_results[i];start=raw_starts[i]
        assert member["index"]==result["member_index"]==start["member_index"]==i
        assert member==result["member"]==start["member"]
        assert member["module"]==sealed["module"]==name and member["kind"]==sealed["kind"]==kind
        assert member["member"]==sealed["path"]==binding["record_bindings"][kind]["original_path"]
        assert member["expected_raw"]==sealed["actual"]==result["actual"]==target[kind]==expected
        assert sealed["result"]==authority["raw_results"][i] and sealed["start"]==authority["raw_starts"][i]
        assert admission["inputs"]["raw_result_"+str(i)]==authority["raw_results"][i]
        assert admission["inputs"]["raw_start_"+str(i)]==authority["raw_starts"][i]
        assert result["owner"]==start["owner"]=="/root"
        assert result["intent"]==start["intent"]==authority["raw_intent"]
        assert result["manifest"]==start["manifest"]==authority["raw_manifest"]
        assert result["start"]==authority["raw_starts"][i] and result["status"]=="PASS_EXACT_ORIGINAL_RAW_IDENTITIES"
        assert result["base64_calls"]==result["zlib_decodes"]==sealed["base64_calls"]==sealed["zlib_decodes"]==1
        assert start["raw_decode_attempts_intended"]==1
        assert result["original_record_unchanged"] is True and result["acceptance_claimed"] is False
        assert result["complete_source_text_equal"]==(True if kind=="source" else None)
        assert result["object_git_blob_computed_without_standalone_publication_claim"]==(kind=="object")
        assert result["prior_accepted_redecodes"]==result["failed_or_blocked_member_decodes"]==result["original_full_log_recaptures"]==result["proof_invocations"]==0
        assert start["prior_accepted_redecodes"]==start["failed_or_blocked_member_decodes"]==start["original_full_log_recaptures"]==0
        assert row["raw_authority"][kind+"_result"]==authority["raw_results"][i]
        assert row["raw_authority"][kind+"_member"]==member["member"]
        assert member["whole_original_record"]==binding["record_bindings"][kind]["exact_original_record"]
        assert member["original_compact_record"]==binding["record_bindings"][kind]["compact_record"]
        assert member["base64_ascii"]==binding["record_bindings"][kind]["encoded_data_identity"]
        assert member["original_prefix"]==authority["original_prefix"]
        assert member["original_receipt"]==authority["target_receipt"]
        assert member["original_run_id"]==52294454491 and member["original_run_attempt"]==1
        assert member["original_source_commit"]==authority["source_commit"] and member["original_terminal_commit"]==authority["terminal_report"]
        assert row[kind+"_sha256"]==target_receipt[kind+"_sha256"]==expected["sha256"]
        assert row[kind+"_bytes"]==expected["bytes"] and target_receipt[kind]==gate+"payload/"+row[kind]
        assert row[kind+"_input_path"]=="accepted_inputs/"+row[kind]
        assert contract[kind]==row[kind]
    assert row["raw_authority"]["seal"]==authority["raw_seal"]
    assert row["raw_authority"]["original_encoded_prefix"]==authority["original_prefix"]
    assert source_peer["source"]==row["current_source_binding"]["source"]==binding["record_bindings"]["source"]["raw"]
    assert contract["source_blob"]==row["source_blob"]==binding["record_bindings"]["source"]["raw"]["blob"]
    assert contract["source_sha256"]==row["source_sha256"] and contract["source_bytes"]==row["source_bytes"]
    assert row["object_git_blob_sha1_computed"]==binding["record_bindings"]["object"]["raw"]["blob"]
    assert row["source_bytes"]+row["object_bytes"]==binding["raw_source_object_bytes"]==1199899
    assert row["imports"]==target["accepted_direct_parent_modules"]==["P196.Actual196BSecondNongrowingRootOneLowFourStepMode"]
    assert len(row["direct_import_bindings"])==1
    for direct in row["direct_import_bindings"]:
        dependency=direct["module"];prior=previous_metadata["modules"][dependency]
        assert direct["complete_accepted_record"]==prior and direct["accepted_rebuild"] is False
        for kind in ("source","object"):
            observed=direct["full_original_observation"][kind]
            assert observed["expected_sha256"]==prior[kind+"_sha256"]
            assert observed["input_path"]==base+prior[kind+"_input_path"]
            assert observed["payload_path"]==gate+"payload/"+prior[kind]
            for snapshot in ("original","payload"):
                assert observed[snapshot]["sha256"]==prior[kind+"_sha256"]
                assert observed[snapshot]["bytes"]==prior[kind+"_bytes"] and observed[snapshot]["mode"]==292
        gate_object=direct["object_gate_observation"]
        assert gate_object["sha256"]==prior["object_sha256"] and gate_object["bytes"]==prior["object_bytes"]
        assert gate_object["mode"]==292 and gate_object["role"]=="ACCEPTED_INPUT" and gate_object["type"]=="regular"
        assert gate_object["report_bytes_exported"] is False and gate_object["preserved_in_original_artifact"] is True
    return target


def collect_previous188_members(manifest,registry,get):
    INPUT_PAIRS=188
    INPUT_MEMBERS=376
    TOTAL_RAW_MEMBER_BYTES=142252979
    MAX_DECODED_BYTES=142252979
    baseline=manifest["baseline187"]
    previous_manifest=read_core24_previous_manifest(baseline,get)
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    previous_review=json.loads(get(baseline["complete_independent_hydration_review"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_peer=json.loads(get(manifest["independent_input_union_review"]))
    union_Root=json.loads(get(manifest["current_input_union_root_binding"]))
    authority=manifest["core24_original_authority"]
    admission=json.loads(get(authority["root_admission"]))
    canonical_intake=json.loads(get(authority["canonical_intake"]))
    review=json.loads(get(authority["metadata_review"]))
    source_peer=json.loads(get(authority["current_source_peer"]))
    raw=json.loads(get(authority["raw_seal"]))
    raw_intent=json.loads(get(authority["raw_intent"]))
    raw_manifest=json.loads(get(authority["raw_manifest"]))
    raw_starts=[json.loads(get(pin)) for pin in authority["raw_starts"]]
    raw_results=[json.loads(get(pin)) for pin in authority["raw_results"]]
    target_receipt=json.loads(get(authority["target_receipt"]))
    stage_receipts=[json.loads(get(pin)) for pin in authority["stage_receipts"]]
    copied,original,original_text,copied_text,transport=read_core24_original_packets(authority,get)
    assert all(baseline[k] is True for k in ("all187_registry_module_records_and_order_preserved",
        "all610_fetch_identities_and_order_preserved","all_fifty_one_original_pair_bindings_preserved"))
    assert previous_review["reviewer"]=="/root/orbit_route"
    assert previous_review["status"]=="COMPLETE_PASS5499_SOURCE_API_MANIFEST_ORIGINAL_AUTHORITY_NO_EXECUTION"
    assert previous_review["counts"]=={"DATA":5475,"source_API_scope":24,"total":5499,"failed":0}
    assert previous_review["current_helper"]==baseline["helper"]
    assert previous_review["current_manifest"]["logical"]==baseline["manifest"]
    assert previous_review["current_manifest"]["transport"]==baseline["manifest_transport"]["transport"]
    assert previous_review["current_manifest"]["parts"]==baseline["manifest_transport"]["parts"]
    assert previous_manifest["schema"]=="p196.actual196-eleven-core187.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==187 and previous_manifest["input_members"]==374
    assert previous_manifest["input_raw_bytes"]==141053080
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:610]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:51]
    for field in ("base136","actual6_catalog","transport_policy","requirements","data_scope"):
        assert previous_manifest[field]==manifest[field]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:187]
    assert previous_registry["schema"]=="P196_ACCEPTED_187_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="CURRENT187_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY"
    assert previous_registry["count"]==len(previous_registry["pairs"])==187
    assert pin_identity158(registry["base187_registry"])==pin_identity158(metadata["original187_registry"])==baseline["registry"]
    assert pin_identity158(registry["base187_metadata"])==pin_identity158(metadata["original187_metadata"])==baseline["module_map"]
    assert registry["pairs"][:187]==previous_registry["pairs"]
    assert registry["all187_original_records_and_order_unchanged"] is True
    assert metadata["all187_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all295_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:187]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:295]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_188_COMPLETE_MODULE_METADATA_V1"
    assert registry["schema"]=="P196_ACCEPTED_188_ORIGINAL_PAIR_REGISTRY_V1"
    assert metadata["status"]=="ROOT_CANONICAL_ORIGINAL_METADATA_RESTORATION_ONLY_UNION_PEER_PENDING"
    assert registry["status"]=="ROOT_CANONICAL_PAIRS_UNION_AUTHOR_COMPLETE_PENDING_UNION_PEER"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":188,"members":376,"raw_member_bytes":142252979,
        "source_bytes":2317235,"object_bytes":139935744,"base_pairs":187,"base_members":374,
        "base_raw_bytes":141053080,"added_pairs":1,"added_members":2,"added_raw_bytes":1199899,
        "accepted_project_edges":296}
    assert authority["original_input_registry"]==baseline["registry"]
    assert authority["original_input_metadata"]==baseline["module_map"]
    assert pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])==authority["root_admission"]
    assert pin_identity158(registry["original_admission_intake"])==pin_identity158(metadata["original_admission_intake"])==authority["canonical_intake"]
    assert pin_identity158(registry["independent_original_review"])==pin_identity158(metadata["independent_original_review"])==authority["metadata_review"]
    assert pin_identity158(registry["original_raw_authority"])==pin_identity158(metadata["original_raw_authority"])==authority["raw_seal"]
    assert pin_identity158(metadata["original_encoded_prefix"])==authority["original_prefix"]
    assert pin_identity158(metadata["original_encoded_copy_authority"])==authority["encoded_copy"]
    assert pin_identity158(metadata["original_encoded_bounded_transport"])==authority["bounded_transport"]
    assert registry["frozen_Core24_inputs_changed"] is False and metadata["frozen_Core24_inputs_changed"] is False
    assert registry["original_Core24_rerun"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    assert registry["new_proof_admissions"]==metadata["new_proof_admissions"]==0
    assert registry["root_prior_admissions_materialized"]==metadata["root_prior_admissions_materialized"]==1
    assert registry["raw_objects_decoded"]==metadata["raw_objects_decoded"]==0
    assert registry["accepted_rebuilds"]==metadata["accepted_proofs_rebuilt"]==0
    assert registry["activation"] is False and metadata["activation"] is False
    assert union_peer["reviewer"]=="/root/orbit_route" and union_peer["counts"]["failed"]==0
    assert union_Root["owner"]=="/root"
    union_assertions=manifest["current188_closed_union_authority_assertions"]
    assert union_assertions["actual_independent_reviewer"]=="/root/orbit_route"
    assert union_assertions["separate_final_adoption_owner"]=="/root"
    assert union_assertions["review"]==manifest["independent_input_union_review"]
    assert union_assertions["Root_adoption"]==manifest["current_input_union_root_binding"]
    assert union_assertions["current_registry"]==pin_identity158(manifest["registry"])
    assert union_assertions["current_metadata"]==manifest["module_map"]
    assert union_assertions["counts"]=={"pairs":188,"members":376,"raw_member_bytes":142252979}
    for label,document in (("review",union_peer),("Root_adoption",union_Root)):
        assertions=union_assertions[label+"_complete_required_field_assertions"]
        assert type(assertions) is list and len(assertions)>=8
        for assertion in assertions:
            value=document
            assert type(assertion["path"]) is list and len(assertion["path"])>0
            for key in assertion["path"]:
                value=value[key]
            assert value==assertion["expected"]
    added=manifest["added_original_pairs"][51:]
    assert len(manifest["added_original_pairs"])==52 and len(added)==1
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==list(admission["module_records"])==["P196.Actual196TenNineSixIncomingModes"]
    assert registry["pairs"][187:]==[binding["registry_pair"] for binding in added]==admission["registry"]["pairs"]
    assert list(metadata["modules"])[187:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert authority["complete_pairs"]==1 and authority["printed_endpoints"]==12 and authority["raw_member_bytes"]==1199899
    assert authority["creation_time_pending_labels_are_historical"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["original187_execution_scope_unchanged"] is True
    assert authority["whole_conclusion"]=="failure" and authority["original_prefix_direct_runtime_fetch"] is True
    paths={binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")}
    assert len(paths)==2 and set(copied["files"])==paths
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous187_members(previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==374 and len(original_verification)==51
    assert sum(map(len,bodies.values()))==141053080
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for binding in added:
        name=binding["module"];row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        target=validate_core24_original_authority(binding,row,admission,canonical_intake,review,source_peer,
            raw,raw_intent,raw_manifest,raw_starts,raw_results,target_receipt,stage_receipts,previous_metadata,authority)
        pair=original["captured_complete_pairs"][0]
        assert binding["original_complete_pair"]==target["complete_original_prefix_pair"]==pair
        assert pair["module"]==name and pair["index"]==0
        assert pair["endpoints"]==row["endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==authority["target_receipt"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        receipt_record=original["files"][pair["receipt_path"]]
        assert receipt_record["sha256"]==pair["receipt_sha256"] and receipt_record["bytes"]==authority["target_receipt"]["bytes"]
        assert len(pair["stages"])==3
        for stage,evidence in zip(pair["stages"],target["complete_original_stage_bindings"]):
            assert stage==evidence["prefix_stage_record"] and stage["exit_code"]==0
            for extension,key in (("json","receipt_pin"),("log","log_pin")):
                saved=original["files"]["gate/"+stage["name"]+"."+extension]
                assert saved["sha256"]==evidence[key]["sha256"] and saved["bytes"]==evidence[key]["bytes"]
        original_utf16=original_text.encode("utf-16-le")
        copied_utf16=copied_text.encode("utf-16-le")
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            path=selected["original_path"];encoded=copied["files"][path]
            assert encoded==original["files"][path]
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_characters"]
            check_pin(encoded["data"].encode("ascii"),selected["encoded_data_identity"])
            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8"),selected["compact_record"])
            lo=selected["original_record_start_utf16"];hi=selected["original_record_end_utf16"]
            assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_utf16)//2
            exact=original_utf16[2*lo:2*hi].decode("utf-16-le")
            check_pin(exact.encode("utf-8"),selected["exact_original_record"])
            assert json.loads(exact)==encoded
            clo=selected["copy_record_start_utf16"];chi=selected["copy_record_end_utf16"]
            assert type(clo) is type(chi) is int and 0<=clo<chi<=len(copied_utf16)//2
            assert copied_utf16[2*clo:2*chi].decode("utf-16-le")==exact
            locator=next(x for x in transport["exact_original_member_locators"] if x["member_kind"]==kind)
            assert locator==selected["complete_original_locator"] and locator in review["eligible_original_members"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==1199899
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":authority["root_admission"],
            "original_canonical_intake":authority["canonical_intake"],"original_complete_prefix":authority["original_prefix"],
            "original_complete_pair":pair,"original_raw_authority":authority["raw_seal"],
            "original_metadata_review":authority["metadata_review"],"original_target_receipt":authority["target_receipt"],
            "raw_source_object_bytes":1199899,"both_original_raw_identities_verified":True,
            "encoded_record_streams_preserved":True,"original_overall_run_conclusion":"failure","original_accepted_input_pairs":187,
            "historical_current_source_peer_strict_pending_label_preserved":True,
            "canonical_object_standalone_publication_claimed":False,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==52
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
    assert len(edges)==manifest["accepted_project_edges"]==296 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2317235
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==139935744
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def read_core26_previous_manifest(baseline,get):
    descriptor=baseline["manifest_transport"]
    transport=json.loads(get(descriptor["transport"]))
    assert transport==descriptor["complete_transport"]
    assert transport["schema"]=="p196.fixed188.bounded-complete-UTF8-control-transport.v1"
    assert transport["storage"]=="TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB"
    assert transport["encoding"]=="UTF8_LITERAL_TEXT"
    assert transport["logical"]==baseline["manifest"]==descriptor["logical"]
    assert transport["parts"]==descriptor["parts"] and len(transport["parts"])==3
    chunks=[];offset=0
    for index,part in enumerate(transport["parts"]):
        assert part["index"]==index and part["start_utf16"]==offset
        body=get(part["pin"]);text=body.decode("utf-8")
        assert 0<len(body)<=1200000<=MAX_FETCH_BYTES
        offset+=len(text.encode("utf-16-le"))//2
        assert part["end_utf16"]==offset
        chunks.append(body)
    return json.loads(check_pin(b"".join(chunks),baseline["manifest"]))


def read_core26_original_packets(authority,get):
    transport=json.loads(get(authority["bounded_transport"]))
    assert transport["schema"]=="P196_ACCEPTED_189_ORIGINAL_CORE26_TWO_MEMBER_OPAQUE_TRANSPORT_V1"
    assert transport["status"]=="EXACT_ORIGINAL_ENCODED_RECORDS_ONLY_ROOT_RAW_SEAL_CLOSED"
    assert transport["storage"]=="TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB"
    assert transport["encoding"]=="UTF8_LITERAL_TEXT"
    assert transport["logical"]==authority["encoded_copy"] and transport["parts"]==authority["copy_parts"]
    assert transport["original_complete_prefix"]==authority["original_prefix"]
    assert transport["original_metadata_review"]==authority["metadata_review"]
    assert transport["Root_closed_raw_seal"]==authority["raw_seal"]
    assert transport["Root_canonical_admission"]==authority["root_admission"]
    assert transport["Root_canonical_index"]==authority["canonical_index"]
    assert transport["Root_current_owned_registry"]==authority["owned_registry"]
    assert transport["original_identity"]==authority["original_identity"]
    assert transport["counts"]=={"pairs":1,"members":2,"declared_raw_bytes":1635967,
        "parts":2,"copy_bytes":741388}
    assert transport["raw_decodes"]==transport["object_reads"]==transport["base64_calls"]==transport["zlib_calls"]==0
    assert transport["accepted_rebuilds"]==0 and transport["original_raw_window_remains_closed"] is True
    assert transport["whole_standalone_git_blob_publication_claimed"] is False
    assert transport["maximum_part_bytes"]==400000 and len(authority["copy_parts"])==2
    chunks=[];offset=0
    for index,part in enumerate(authority["copy_parts"]):
        assert part["index"]==index and part["start_utf16"]==offset
        body=get(part["pin"]);text=body.decode("utf-8")
        assert 0<len(body)<=400000<=MAX_FETCH_BYTES
        offset+=len(text.encode("utf-16-le"))//2
        assert part["end_utf16"]==offset
        chunks.append(body)
    copied_raw=check_pin(b"".join(chunks),authority["encoded_copy"])
    original_raw=get(authority["original_prefix"])
    copied_text=copied_raw.decode("utf-8");original_text=original_raw.decode("utf-8")
    copied=json.loads(copied_raw);original=json.loads(original_raw)
    assert copied["schema"]=="P196_CORE26_ORIGINAL_TWO_MEMBER_OPAQUE_COPY_V1"
    assert copied["status"]=="EXACT_ORIGINAL_JSON_RECORD_LEXEMES_ONLY_NO_RAW_DECODE"
    assert copied["author"]=="/root/orbit_route"
    assert copied["original_complete_prefix"]==authority["original_prefix"]
    assert copied["original_metadata_review"]==authority["metadata_review"]
    assert copied["original_identity"]==authority["original_identity"]
    assert copied["source_module"]=="P196.Actual196TenNineSixGrowingMode"
    assert copied["raw_decodes"]==copied["raw_object_reads"]==0
    assert original["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert original["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE" and original["group"]=="core"
    assert original["source_commit"]==authority["source_commit"]
    assert str(original["run_id"])=="52349234531" and str(original["run_attempt"])=="1"
    assert original["source_plan_sha256"]==authority["original_plan_sha256"]
    assert original["original_master_status"]=="failed" and original["original_process_returncode"]==1
    assert original["original_completed_targets"]==original["captured_complete_targets"]==authority["modules"]
    assert original["original_blocked_targets"]==authority["blocked_modules"]
    assert len(original["captured_complete_pairs"])==1 and original["captured_endpoint_count"]==20
    assert original["accepted_input_count"]==188 and original["accepted_dependency_payloads_embedded"] is False
    assert original["acceptance_claimed"] is False and original["original_master_was_not_rewritten"] is True
    assert original["terminal_or_missing_outcomes_were_not_synthesized"] is True and original["unaccepted_object_inventory"]=={}
    assert len(copied["files"])==len(transport["exact_original_member_locators"])==2
    paths=[];original_utf16=original_text.encode("utf-16-le")
    for locator in transport["exact_original_member_locators"]:
        path=locator["path"];safe(path);paths.append(path)
        assert locator["module"]=="P196.Actual196TenNineSixGrowingMode"
        assert locator["member_kind"] in ("source","object")
        assert locator["original_prefix"]==authority["original_prefix"]
        assert locator["original_source_commit"]==authority["source_commit"]
        assert locator["original_terminal_commit"]==authority["terminal_report"]
        assert locator["original_run_id"]==52349234531 and locator["original_run_attempt"]==1
        assert locator["raw_member_decodes"]==locator["raw_verification_invocations_by_reviewer"]==0
        assert locator["object_bytes_read"] is False
        record=copied["files"][path]
        assert record==original["files"][path] and set(record)=={"bytes","sha256","encoding","data"}
        expected=locator["declared_clear_identity"]
        assert record["bytes"]==expected["bytes"] and record["sha256"]==expected["sha256"]
        assert record["encoding"]==locator["encoding"]=="zlib+base64" and type(record["data"]) is str
        check_pin(record["data"].encode("ascii"),locator["opaque_encoded_text_identity"])
        lo=locator["value_start_utf16"];hi=locator["value_end_utf16"]
        assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_utf16)//2
        exact=original_utf16[2*lo:2*hi].decode("utf-16-le")
        check_pin(exact.encode("utf-8"),locator["whole_original_JSON_record_identity"])
        assert json.loads(exact)==record and copied_text.count(exact)==1
    assert len(set(paths))==2 and set(paths)==set(copied["files"])
    assert paths==transport["exact_record_paths"]
    return copied,original,original_text,copied_text,transport


def validate_core26_original_authority(binding,row,admission,canonical_index,owned,review,eligibility,
        target_bindings,source_peer,raw,raw_intent,raw_manifest,raw_starts,raw_results,target_receipt,
        previous_metadata,authority):
    name=binding["module"]
    assert name=="P196.Actual196TenNineSixGrowingMode" and binding["original_target_index"]==0
    assert admission["schema"]=="p196.core26.one-original-pair-canonical-admission.v1"
    assert admission["owner"]=="/root" and admission["status"]=="CLOSED_ONE_ORIGINAL_PAIR_ADMITTED"
    assert admission["module"]==name and admission["prior_count"]==237 and admission["new_count"]==238
    assert admission["original_run"]=={"id":52349234531,"attempt":1,"source_commit":authority["source_commit"],
        "terminal_commit":authority["terminal_report"],"status":"failure","completed":1,"failed":1,"blocked":19}
    assert binding["canonical_record"]==row["Root_canonical_record"]==admission
    assert binding["accepted_metadata_record"]==row
    assert admission["metadata_peer"]=={"review":authority["metadata_review"],"intake":authority["metadata_intake"],
        "eligibility":authority["eligibility"]}
    assert admission["complete_target_bindings"]==authority["complete_target_bindings"]
    assert admission["raw_seal"]==authority["raw_seal"]
    assert admission["original_receipt"]==authority["target_receipt"]
    assert admission["original_prefix"]==authority["original_prefix"]
    assert admission["original_plan"]==authority["original_plan"]
    assert admission["prior237_records_changed"] is False and admission["new_raw_decodes_in_admission"]==0
    assert admission["original_rerun"] is False and admission["whole_run_accepted"] is False
    assert admission["failed_and_blocked_modules_accepted"] is False
    assert admission["historical_peer_status_labels_preserved"] is True
    assert admission["inherited_unknown_authority_not_upgraded"] is True and admission["actual196_resolved"] is False
    assert canonical_index["owner"]=="/root" and canonical_index["status"]=="CLOSED_OWNED238_ONE_NEW_ORIGINAL_PAIR"
    assert canonical_index["admission"]==authority["root_admission"]
    assert canonical_index["registry"]==authority["owned_registry"]
    assert canonical_index["raw_seal"]==authority["raw_seal"] and canonical_index["raw_manifest"]==authority["raw_manifest"]
    assert canonical_index["raw_intent"]==authority["raw_intent"] and canonical_index["raw_results"]==authority["raw_results"]
    assert canonical_index["counts"]=={"prior_owned":237,"current_owned":238,"new_pairs":1,"new_members":2,
        "new_raw_bytes":1635967,"runtime_prior_inputs":188,"runtime_next_inputs":189,"endpoints":20}
    assert canonical_index["no_other_module_promoted"] is True and canonical_index["original_rerun"] is False
    assert owned["count"]==len(owned["rows"])==238
    owned_rows=[entry for entry in owned["rows"] if entry["module"]==name]
    assert len(owned_rows)==1 and owned_rows[0]==row["Root_owned_registry_row"]==binding["owned_registry_row"]
    assert row["inherited_mathematical_review"]==owned_rows[0]["inherited_mathematical_review"]
    assert row["inherited_whole_source_mathematical_authority_unknown"]==owned_rows[0]["inherited_whole_source_mathematical_authority_unknown"]
    assert row["status"]=="ROOT_CANONICAL_ORIGINAL_CORE26_RESTORATION_INPUT_ONLY"
    assert row["new_compilation"] is False and row["canonical_at_this_stage"] is True
    assert row["object_standalone_git_publication_claimed"] is False and row["actual196_resolved"] is False
    assert row["Root_canonical_original_authority"]==authority["root_admission"]
    assert row["current_input_union_scope"]=="RESTORATION_ONLY_ROOT_CANONICAL_ORIGINAL_CORE26"
    assert row["transport_route"]=="original_Core26_complete_prefix_opaque2"
    assert row["original_encoded_copy_authority"]==authority["encoded_copy"]
    assert row["original_encoded_bounded_transport"]==authority["bounded_transport"]
    assert row["source_reviews"]==admission["source_reviews"]
    assert row["current_source_binding"]==admission["current_source_binding"]
    assert review["reviewer"]=="/root/cap_analysis"
    assert review["status"]=="CLOSED_COMPLETE_INDEPENDENT_PASS12084_ORIGINAL_PARTIAL_SUCCESS_ROOT_RAW_AND_CANONICAL_PENDING"
    assert review["counts"]["total"]==12084 and review["counts"]["failed"]==0
    assert review["original_identity"]==authority["original_identity"]
    assert review["observed_original_outcome"]["completed"]==authority["modules"]==[name]
    assert review["observed_original_outcome"]["failed"]==authority["failed_modules"]
    assert review["observed_original_outcome"]["blocked"]==authority["blocked_modules"]
    assert review["complete_original_metadata_target_bindings"]==authority["complete_target_bindings"]
    assert review["complete_original_raw_eligibility"]==authority["eligibility"]
    assert review["raw_verification_complete"] is False and review["canonical_admission_complete"] is False
    assert review["whole_run_accepted"] is False and review["actual196_resolved"] is False
    assert eligibility["counts"]=={"eligible_pairs":1,"eligible_members":2,"successful_endpoints":20,
        "new_raw_member_bytes":1635967,"completed":1,"failed":1,"blocked":19}
    assert eligibility["raw_verification_complete"] is False and eligibility["canonical_admission_complete"] is False
    assert eligibility["raw_member_decodes"]==eligibility["proof_object_body_reads"]==0
    assert len(eligibility["eligible_pairs"])==1 and len(eligibility["eligible_members"])==2
    eligible=eligibility["eligible_pairs"][0]
    target=target_bindings["full_completed_pair"]
    assert eligible["module"]==name and eligible["receipt"]==authority["target_receipt"]
    assert target["full_original_completed_target"]==target_receipt==eligible["original_full_target_receipt"]
    assert row["original_execution"]["full_target_receipt"]==target_receipt
    assert row["original_execution"]["identity"]==authority["original_identity"]
    assert row["original_execution"]["whole_run_accepted"] is False
    assert row["original_execution"]["full_prefix_pair"]==target["full_original_prefix_pair"]==eligible["full_original_prefix_pair"]
    contract=row["original_source_contract"]
    assert contract==target["complete_source_contract"]
    check_pin(json.dumps(contract,ensure_ascii=False,separators=(",",":")).encode("utf-8"),
        row["original_source_contract_identity"])
    assert row["original_source_contract_identity"]==admission["whole_target_JSON_identity"]
    assert contract["module"]==name and contract["imports"]==row["imports"]
    assert contract["endpoints"]==row["endpoints"] and contract["source_reviews"]==row["source_reviews"]
    assert contract["current_source_binding"]==row["current_source_binding"]
    assert source_peer["module"]==name and source_peer["reviewer"]=="/root"
    assert source_peer["status"]=="COMPLETE_INDEPENDENT_PASS632_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING"
    assert source_peer["counts"]["total"]==632 and source_peer["counts"]["failed"]==0
    assert row["current_source_binding"]["actual_independent_peer"]==authority["current_source_peer"]
    assert row["current_source_binding"]["actual_independent_reviewer"]=="/root"
    assert row["current_source_binding"]["strict_acceptance"] is False
    for field,peer_field in (("complete_API","complete_API"),("complete_closure","complete_current187_closure"),
            ("complete_contract","complete_contract")):
        assert row["current_source_binding"][field]==source_peer[peer_field]
    assert target_receipt["module"]==name and target_receipt["status"]=="passed" and target_receipt["stage"]=="complete"
    assert target_receipt["completed_predecessors"]==[] and target_receipt["predecessor_objects"]=={}
    assert row["original_execution"]["original_completed_predecessors"]==[]
    assert row["original_execution"]["original_predecessor_objects"]=={}
    assert all(target_receipt[key] is True for key in ("object_unchanged_after_replay","source_unchanged",
        "object_unchanged","strict_object_and_replayed_object_identical"))
    assert admission["same_object"] is True
    endpoints=row["endpoints"]
    assert type(endpoints) is list and len(endpoints)==len(set(endpoints))==20
    assert endpoints==target_receipt["endpoints"]==target["full_original_prefix_pair"]["endpoints"]==admission["verified_endpoints"]
    assert list(row["axioms"])==endpoints
    assert row["axioms"]==target_receipt["axioms"]==target_receipt["build_axioms"]==admission["verified_axioms"]
    assert row["axioms"]==target["full_original_prefix_pair"]["axioms"]
    allowed={"propext","Classical.choice","Quot.sound"}
    for endpoint in endpoints:
        axioms=row["axioms"][endpoint]
        assert type(axioms) is list and all(type(item) is str for item in axioms)
        assert len(axioms)==len(set(axioms)) and set(axioms)<=allowed
    endpoint_bindings=target["complete_original_endpoint_bindings"]
    assert endpoint_bindings==eligible["full_original_endpoint_bindings"]
    assert [entry["endpoint"] for entry in endpoint_bindings]==endpoints
    stages=target["complete_original_stage_bindings"]
    assert stages==eligible["full_original_successful_stages"] and len(stages)==3
    for entry in endpoint_bindings:
        assert entry["original_build_axioms"]==entry["original_imported_axioms"]==entry["original_prefix_axioms"]==row["axioms"][entry["endpoint"]]
        assert entry["eligible_metadata"] is True and entry["raw_object_verification_pending"] is True
        assert entry["strict_stage"]==stages[0]["receipt_pin"]
        assert entry["replay_stage"]==stages[1]["receipt_pin"]
        assert entry["imported_audit_stage"]==stages[2]["receipt_pin"]
    base="/home/runner/work/_temp/p196-hosted-actual196-eleven-core26/"
    gate=base+"outputs/hosted_actual196_eleven_core26_core_attempt01/"
    lean=base+"runtime/lean-4.19.0-linux/bin/lean"
    checker=base+"runtime/lean4checker/.lake/build/bin/lean4checker"
    stage_names=["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0"]
    commands=[[lean,"-j1","-DwarningAsError=true","-o",target_receipt["object"],target_receipt["source"]],
        [checker,name],[lean,"-j1","-DwarningAsError=true",gate+"AuditTarget0.lean"]]
    for i,(field,canonical_field) in enumerate((("build","strict_compile"),("replay","official_same_object_replay"),
            ("endpoint_audit","imported_endpoint_audit"))):
        evidence=stages[i];receipt=evidence["original_receipt"]
        assert receipt==target_receipt[field]==admission["stages"][canonical_field]
        assert receipt["name"]==evidence["name"]==stage_names[i]
        assert evidence["original_execution"] is True and evidence["reexecuted_by_reviewer"] is False
        assert receipt["command"]==commands[i] and receipt["status"]=="passed"
        assert receipt["exit_code"]==0 and receipt["wall_timeout"] is False
        assert receipt["cpu_affinity"]==[0] and receipt["LEAN_NUM_THREADS"]=="1"
        assert receipt["cpu_limit_seconds"]==1200 and receipt["wall_limit_seconds"]==1210
        assert receipt["address_space_limit_bytes"]==8589934592
        assert receipt["cwd"]==gate+"payload/sources" and receipt["LEAN_PATH"]==gate+"payload/lib"
        assert receipt["log"]==gate+stage_names[i]+".log"
        assert receipt["log_sha256"]==evidence["log_pin"]["sha256"]==evidence["prefix_stage_record"]["log_sha256"]
        assert evidence["prefix_stage_record"]["receipt_sha256"]==evidence["receipt_pin"]["sha256"]
        assert evidence["prefix_stage_record"]["name"]==stage_names[i] and evidence["prefix_stage_record"]["exit_code"]==0
    assert raw["schema"]=="p196.core26.original-raw2-seal.v1"
    assert raw["owner"]=="/root" and raw["status"]=="CLOSED_PASS_EXACT_TWO_ORIGINAL_MEMBERS"
    assert raw["metadata_review"]==admission["metadata_peer"]
    assert raw["intent"]==authority["raw_intent"] and raw["manifest"]==authority["raw_manifest"]
    assert raw["counts"]=={"pairs":1,"members":2,"bytes":1635967,"base64_calls":2,"zlib_decodes":2,
        "prior_decodes":0,"failed_or_blocked_decodes":0,"full_job_log_requests":0}
    assert raw["all_original_identities_exact"] is True and raw["source_complete_text_equal"] is True
    assert raw["all_previous_windows_remain_closed"] is True and raw["canonical_admission_complete"] is False
    assert raw["proof_invocations"]==0 and raw["actual196_resolved"] is False
    assert raw_manifest["owner"]==raw_intent["owner"]=="/root"
    assert raw_manifest["complete_original_prefix"]==authority["original_prefix"]
    assert raw_manifest["member_count"]==2 and raw_manifest["raw_bytes_total"]==1635967
    assert raw_intent["manifest"]==authority["raw_manifest"] and raw_intent["members"]==raw_manifest["members"]
    assert raw_intent["metadata_peer"]==admission["metadata_peer"]
    assert raw_intent["source_commit"]==raw_manifest["source_commit"]==authority["source_commit"]
    assert raw_intent["terminal_commit"]==raw_manifest["terminal_commit"]==authority["terminal_report"]
    assert raw_intent["run_id"]==raw_manifest["original_run_id"]==52349234531
    assert raw_intent["attempt"]==raw_manifest["original_run_attempt"]==1
    assert raw_intent["status"]=="OPEN_EXACTLY_TWO_NEW_ORIGINAL_MEMBERS"
    assert raw_intent["prior_raw_windows"]=="ALL_CLOSED_NO_REDECODES"
    assert raw_intent["failed_or_blocked_members"]=="EXCLUDED" and raw_intent["full_job_logs"]=="NOT_REQUESTED"
    assert len(raw["members"])==len(raw_manifest["members"])==len(raw_results)==len(raw_starts)==2
    for i,kind in enumerate(("object","source")):
        expected=binding["record_bindings"][kind]["raw"]
        member=raw_manifest["members"][i];sealed=raw["members"][i]
        result=raw_results[i];start=raw_starts[i]
        assert member["index"]==start["index"]==sealed["index"]==i
        assert member==result["member"]==start["member"] and member["module"]==name and member["kind"]==kind
        assert member["path"]==binding["record_bindings"][kind]["original_path"]
        assert member["expected_raw"]==sealed["actual"]==result["actual"]==admission[kind]==target[kind]==expected
        assert sealed["result"]==authority["raw_results"][i] and sealed["start"]==authority["raw_starts"][i]
        assert result["owner"]==start["owner"]=="/root"
        assert result["intent"]==start["intent"]==authority["raw_intent"]
        assert result["manifest"]==start["manifest"]==authority["raw_manifest"]
        assert result["start"]==authority["raw_starts"][i] and result["status"]=="PASS_EXACT_ORIGINAL_RAW_IDENTITIES"
        assert result["base64_calls"]==result["zlib_decodes"]==sealed["base64_calls"]==sealed["zlib_decodes"]==1
        assert start["decode_attempts"]==1 and result["acceptance_claimed"] is False
        assert result["complete_source_text_equal"]==(True if kind=="source" else None)
        assert result["prior_member_decodes"]==result["failed_or_blocked_decodes"]==result["full_log_reads"]==result["proof_invocations"]==0
        assert start["prior_member_decodes"]==start["failed_or_blocked_decodes"]==start["full_log_reads"]==0
        assert member["original_compact_record"]==binding["record_bindings"][kind]["compact_record"]
        assert member["base64_ascii"]==binding["record_bindings"][kind]["encoded_data_identity"]
        assert row[kind+"_sha256"]==target_receipt[kind+"_sha256"]==expected["sha256"]
        assert row[kind+"_bytes"]==expected["bytes"] and target_receipt[kind]==gate+"payload/"+row[kind]
        assert row[kind+"_input_path"]=="accepted_inputs/"+row[kind] and contract[kind]==row[kind]
    assert row["raw_authority"]["seal"]==authority["raw_seal"]
    assert row["raw_authority"]["canonical_admission"]==authority["root_admission"]
    assert row["raw_authority"]["canonical_index"]==authority["canonical_index"]
    assert row["raw_authority"]["original_raw_manifest"]==authority["raw_manifest"]
    assert row["raw_authority"]["raw_decodes_by_preparer"]==0
    assert source_peer["source"]==row["current_source_binding"]["source"]==binding["record_bindings"]["source"]["raw"]
    assert contract["source_blob"]==row["source_blob"]==binding["record_bindings"]["source"]["raw"]["blob"]
    assert contract["source_sha256"]==row["source_sha256"] and contract["source_bytes"]==row["source_bytes"]
    assert row["object_git_blob_sha1_computed"]==binding["record_bindings"]["object"]["raw"]["blob"]
    assert row["source_bytes"]+row["object_bytes"]==binding["raw_source_object_bytes"]==1635967
    assert row["imports"]==admission["imports"]==["P196.Actual196TenNineSixIncomingModes"]
    direct_bindings=target["complete_accepted_direct_parent_bindings"]
    assert direct_bindings==eligible["full_original_accepted_direct_parents"] and len(direct_bindings)==1
    assert row["direct_import_bindings"]==binding["direct_import_bindings"] and len(row["direct_import_bindings"])==1
    for direct,locator in zip(direct_bindings,row["direct_import_bindings"]):
        dependency=direct["module"];prior=previous_metadata["modules"][dependency]
        assert locator["module"]==dependency and direct["complete_accepted_record"]==prior
        assert direct["accepted_rebuild"] is False and locator["accepted_rebuild"] is False
        assert locator["same_run_predecessor"] is False
        assert locator["complete_metadata_record_location"]=={"document":authority["original_input_metadata"],"path":["modules",dependency]}
        assert locator["complete_original_binding_location"]=={"document":authority["complete_target_bindings"],
            "path":["full_completed_pair","complete_accepted_direct_parent_bindings",0]}
        for kind in ("source","object"):
            observed=direct["full_original_observation"][kind]
            assert observed["expected_sha256"]==prior[kind+"_sha256"]
            assert observed["input_path"]==base+prior[kind+"_input_path"]
            assert observed["payload_path"]==gate+"payload/"+prior[kind]
            for snapshot in ("original","payload"):
                assert observed[snapshot]["sha256"]==prior[kind+"_sha256"]
                assert observed[snapshot]["bytes"]==prior[kind+"_bytes"] and observed[snapshot]["mode"]==292
        gate_object=direct["object_gate_observation"]
        assert gate_object["sha256"]==prior["object_sha256"] and gate_object["bytes"]==prior["object_bytes"]
        assert gate_object["mode"]==292 and gate_object["role"]=="ACCEPTED_INPUT" and gate_object["type"]=="regular"
        assert gate_object["report_bytes_exported"] is False and gate_object["preserved_in_original_artifact"] is True
    return target


def collect_historical_members(manifest,registry,get):
    baseline=manifest["baseline188"]
    previous_manifest=read_core26_previous_manifest(baseline,get)
    previous_registry=json.loads(get(baseline["registry"]))
    previous_metadata=json.loads(get(baseline["module_map"]))
    previous_review=json.loads(get(baseline["complete_independent_hydration_review"]))
    previous_transport_peer=json.loads(get(baseline["current_transport_review"]))
    metadata=json.loads(get(manifest["module_map"]))
    union_peer=json.loads(get(manifest["independent_input_union_review"]))
    union_Root=json.loads(get(manifest["current_input_union_root_binding"]))
    authority=manifest["core26_original_authority"]
    admission=json.loads(get(authority["root_admission"]))
    canonical_index=json.loads(get(authority["canonical_index"]))
    owned=json.loads(get(authority["owned_registry"]))
    review=json.loads(get(authority["metadata_review"]))
    eligibility=json.loads(get(authority["eligibility"]))
    target_bindings=json.loads(get(authority["complete_target_bindings"]))
    source_peer=json.loads(get(authority["current_source_peer"]))
    raw=json.loads(get(authority["raw_seal"]))
    raw_intent=json.loads(get(authority["raw_intent"]))
    raw_manifest=json.loads(get(authority["raw_manifest"]))
    raw_starts=[json.loads(get(pin)) for pin in authority["raw_starts"]]
    raw_results=[json.loads(get(pin)) for pin in authority["raw_results"]]
    target_receipt=json.loads(get(authority["target_receipt"]))
    copied,original,original_text,copied_text,transport=read_core26_original_packets(authority,get)
    assert all(baseline[k] is True for k in ("all188_registry_module_records_and_order_preserved",
        "all636_fetch_identities_and_order_preserved","all_fifty_two_original_pair_bindings_preserved"))
    assert previous_review["reviewer"]=="/root"
    assert previous_review["status"]=="COMPLETE_PASS297_SOURCE_API_MANIFEST_ORIGINAL_AUTHORITY_NO_EXECUTION"
    assert previous_review["counts"]=={"DATA":285,"source_API_scope":12,"total":297,"failed":0}
    assert previous_review["current_helper"]==baseline["source_before_transport_repair"]
    assert previous_review["current_manifest"]["logical"]==baseline["manifest"]
    assert previous_review["current_manifest"]["transport"]==baseline["manifest_transport"]["transport"]
    assert previous_review["current_manifest"]["parts"]==baseline["manifest_transport"]["parts"]
    assert previous_transport_peer["reviewer"]=="/root"
    assert previous_transport_peer["status"]=="COMPLETE_INDEPENDENT_TRANSPORT_PASS339_FRESH_INTEGRATION_AND_PYTHON_EXECUTION_PENDING"
    assert previous_transport_peer["counts"]["total"]==339 and previous_transport_peer["counts"]["failed"]==0
    assert previous_transport_peer["source"]==baseline["helper"]
    assert previous_transport_peer["original_source"]==baseline["source_before_transport_repair"]
    assert previous_transport_peer["complete_current_API"]==baseline["complete_current_API"]
    assert previous_transport_peer["complete_current_caller"]==baseline["complete_current_caller"]
    assert previous_manifest["schema"]=="p196.actual196-eleven-core188.restoration-manifest.v1"
    assert pin_identity158(previous_manifest["registry"])==baseline["registry"]
    assert previous_manifest["module_map"]==baseline["module_map"]
    assert previous_manifest["input_pairs"]==188 and previous_manifest["input_members"]==376
    assert previous_manifest["input_raw_bytes"]==142252979
    assert previous_manifest["fetch_catalog"]==manifest["fetch_catalog"][:636]
    assert previous_manifest["added_original_pairs"]==manifest["added_original_pairs"][:52]
    for field in ("base136","actual6_catalog","transport_policy","requirements","data_scope"):
        assert previous_manifest[field]==manifest[field]
    assert previous_manifest["topological_order"]==manifest["topological_order"][:188]
    assert previous_registry["schema"]=="P196_ACCEPTED_188_ORIGINAL_PAIR_REGISTRY_V1"
    assert previous_registry["status"]=="ROOT_CANONICAL_PAIRS_UNION_AUTHOR_COMPLETE_PENDING_UNION_PEER"
    assert previous_registry["count"]==len(previous_registry["pairs"])==188
    assert pin_identity158(registry["base188_registry"])==pin_identity158(metadata["original188_registry"])==baseline["registry"]
    assert pin_identity158(registry["base188_metadata"])==pin_identity158(metadata["original188_metadata"])==baseline["module_map"]
    assert registry["pairs"][:188]==previous_registry["pairs"]
    assert registry["all188_original_records_and_order_unchanged"] is True
    assert metadata["all188_original_metadata_records_and_order_unchanged"] is True
    assert metadata["all296_prior_edges_and_order_unchanged"] is True
    assert list(metadata["modules"])[:188]==list(previous_metadata["modules"])
    assert all(metadata["modules"][name]==row for name,row in previous_metadata["modules"].items())
    assert metadata["accepted_project_edges"][:296]==previous_metadata["accepted_project_edges"]
    assert metadata["schema"]=="P196_ACCEPTED_189_COMPLETE_MODULE_METADATA_V1"
    assert registry["schema"]=="P196_ACCEPTED_189_ORIGINAL_PAIR_REGISTRY_V1"
    assert metadata["status"]=="ROOT_CANONICAL_ORIGINAL_METADATA_RESTORATION_ONLY_UNION_PEER_PENDING"
    assert registry["status"]=="ROOT_CANONICAL_PAIRS_UNION_AUTHOR_COMPLETE_PENDING_UNION_PEER"
    assert metadata["registry"]==pin_identity158(manifest["registry"])
    assert metadata["counts"]=={"pairs":189,"members":378,"raw_member_bytes":143888946,
        "source_bytes":2346922,"object_bytes":141542024,"base_pairs":188,"base_members":376,
        "base_raw_bytes":142252979,"added_pairs":1,"added_members":2,"added_raw_bytes":1635967,
        "accepted_project_edges":297}
    assert authority["original_input_registry"]==baseline["registry"]
    assert authority["original_input_metadata"]==baseline["module_map"]
    assert pin_identity158(registry["original_admission"])==pin_identity158(metadata["original_admission"])==authority["root_admission"]
    assert pin_identity158(registry["original_canonical_index"])==pin_identity158(metadata["original_canonical_index"])==authority["canonical_index"]
    assert pin_identity158(registry["original_owned_registry"])==pin_identity158(metadata["original_owned_registry"])==authority["owned_registry"]
    assert pin_identity158(registry["independent_original_review"])==pin_identity158(metadata["independent_original_review"])==authority["metadata_review"]
    assert pin_identity158(registry["original_raw_authority"])==pin_identity158(metadata["original_raw_authority"])==authority["raw_seal"]
    assert pin_identity158(metadata["original_encoded_prefix"])==authority["original_prefix"]
    assert pin_identity158(metadata["original_encoded_copy_authority"])==authority["encoded_copy"]
    assert pin_identity158(metadata["original_encoded_bounded_transport"])==authority["bounded_transport"]
    assert registry["frozen_Core26_inputs_changed"] is False and metadata["frozen_Core26_inputs_changed"] is False
    assert registry["original_Core26_rerun"] is False
    assert registry["source_batch_parent"]==metadata["source_batch_parent"]==authority["terminal_report"]
    assert registry["new_proof_admissions"]==metadata["new_proof_admissions"]==0
    assert registry["root_prior_admissions_materialized"]==metadata["root_prior_admissions_materialized"]==1
    assert registry["raw_objects_decoded"]==metadata["raw_objects_decoded"]==0
    assert registry["accepted_rebuilds"]==metadata["accepted_proofs_rebuilt"]==0
    assert registry["activation"] is False and metadata["activation"] is False
    union_assertions=manifest["current189_closed_union_authority_assertions"]
    assert union_peer["reviewer"]==union_assertions["actual_independent_reviewer"]
    assert union_peer["counts"]["failed"]==0 and union_Root["owner"]=="/root"
    assert union_assertions["separate_final_adoption_owner"]=="/root"
    assert union_assertions["review"]==manifest["independent_input_union_review"]
    assert union_assertions["Root_adoption"]==manifest["current_input_union_root_binding"]
    assert union_assertions["current_registry"]==pin_identity158(manifest["registry"])
    assert union_assertions["current_metadata"]==manifest["module_map"]
    assert union_assertions["counts"]=={"pairs":189,"members":378,"raw_member_bytes":143888946}
    for label,document in (("review",union_peer),("Root_adoption",union_Root)):
        assertions=union_assertions[label+"_complete_required_field_assertions"]
        assert type(assertions) is list and len(assertions)>=8
        for assertion in assertions:
            value=document
            assert type(assertion["path"]) is list and len(assertion["path"])>0
            for key in assertion["path"]:
                value=value[key]
            assert value==assertion["expected"]
    added=manifest["added_original_pairs"][52:]
    assert len(manifest["added_original_pairs"])==53 and len(added)==1
    names=[binding["module"] for binding in added]
    assert names==registry["only_added_modules"]==metadata["only_added_modules"]==authority["modules"]
    assert names==[admission["module"]]==["P196.Actual196TenNineSixGrowingMode"]
    assert registry["pairs"][188:]==[binding["registry_pair"] for binding in added]
    assert list(metadata["modules"])[188:]==names
    assert manifest["topological_order"]==metadata["topological_order"]==[pair["module"] for pair in registry["pairs"]]
    assert authority["complete_pairs"]==1 and authority["printed_endpoints"]==20 and authority["raw_member_bytes"]==1635967
    assert authority["creation_time_pending_labels_are_historical"] is True
    assert authority["raw_objects_redecoded_by_preparer"]==0 and authority["original188_execution_scope_unchanged"] is True
    assert authority["whole_conclusion"]=="failure" and authority["original_prefix_direct_runtime_fetch"] is True
    paths={binding["record_bindings"][kind]["original_path"] for binding in added for kind in ("source","object")}
    assert len(paths)==2 and set(copied["files"])==paths
    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous188_members(previous_manifest,previous_registry,get)
    assert len(bodies)==len(pins)==len(base_expected)==376 and len(original_verification)==52
    assert sum(map(len,bodies.values()))==142252979
    module_bindings,expected=registry_members(registry,INPUT_PAIRS)
    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)
    assert all(expected[rel]==value for rel,value in base_expected.items())
    for binding in added:
        name=binding["module"];row=metadata["modules"][name]
        assert binding["accepted_metadata_record"]==row
        target=validate_core26_original_authority(binding,row,admission,canonical_index,owned,review,eligibility,
            target_bindings,source_peer,raw,raw_intent,raw_manifest,raw_starts,raw_results,target_receipt,
            previous_metadata,authority)
        pair=original["captured_complete_pairs"][0]
        assert binding["original_complete_pair"]==target["full_original_prefix_pair"]==pair
        assert pair["module"]==name and pair["index"]==0
        assert pair["endpoints"]==row["endpoints"] and pair["axioms"]==row["axioms"]
        assert pair["receipt_sha256"]==authority["target_receipt"]["sha256"]
        assert pair["source_sha256"]==row["source_sha256"] and pair["object_sha256"]==row["object_sha256"]
        receipt_record=original["files"][pair["receipt_path"]]
        assert receipt_record["sha256"]==pair["receipt_sha256"] and receipt_record["bytes"]==authority["target_receipt"]["bytes"]
        assert len(pair["stages"])==3
        for stage,evidence in zip(pair["stages"],target["complete_original_stage_bindings"]):
            assert stage==evidence["prefix_stage_record"] and stage["exit_code"]==0
            for extension,key in (("json","receipt_pin"),("log","log_pin")):
                saved=original["files"]["gate/"+stage["name"]+"."+extension]
                assert saved["sha256"]==evidence[key]["sha256"] and saved["bytes"]==evidence[key]["bytes"]
        original_utf16=original_text.encode("utf-16-le");copied_utf16=copied_text.encode("utf-16-le")
        for kind,prefix,suffix in (("source","sources/",".lean"),("object","lib/",".olean")):
            selected=binding["record_bindings"][kind]
            rel=prefix+name.replace(".","/")+suffix;safe(rel)
            assert selected["destination"]==row[kind]==rel
            assert selected["original_path"]==pair[kind+"_path"]=="gate/payload/"+rel
            assert selected["raw_decodes_by_preparer"]==0 and binding["preparation_raw_decode"] is False
            path=selected["original_path"];encoded=copied["files"][path]
            assert encoded==original["files"][path]
            assert encoded["bytes"]==selected["raw"]["bytes"] and encoded["sha256"]==selected["raw"]["sha256"]
            assert encoded["encoding"]==selected["encoding"]=="zlib+base64"
            assert type(encoded["data"]) is str and len(encoded["data"])==selected["encoded_characters"]
            check_pin(encoded["data"].encode("ascii"),selected["encoded_data_identity"])
            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(",",":")).encode("utf-8"),selected["compact_record"])
            lo=selected["original_record_start_utf16"];hi=selected["original_record_end_utf16"]
            assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_utf16)//2
            exact=original_utf16[2*lo:2*hi].decode("utf-16-le")
            check_pin(exact.encode("utf-8"),selected["exact_original_record"])
            assert json.loads(exact)==encoded
            clo=selected["copy_record_start_utf16"];chi=selected["copy_record_end_utf16"]
            assert type(clo) is type(chi) is int and 0<=clo<chi<=len(copied_utf16)//2
            assert copied_utf16[2*clo:2*chi].decode("utf-16-le")==exact
            locator=next(x for x in transport["exact_original_member_locators"] if x["member_kind"]==kind)
            assert locator==selected["complete_original_locator"] and locator in eligibility["eligible_members"]
            body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])
            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins
            assert row[kind+"_sha256"]==digest(body) and row[kind+"_bytes"]==len(body)
            bodies[rel]=body;pins[rel]=selected["raw"]
        assert sum(len(bodies[binding["record_bindings"][kind]["destination"]]) for kind in ("source","object"))==1635967
        imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",bodies[row["source"]].decode("utf-8"),re.MULTILINE)
        assert imports==binding["imports"]==row["imports"]
        original_verification.append({"module":name,"original_admission":authority["root_admission"],
            "original_canonical_index":authority["canonical_index"],"original_complete_prefix":authority["original_prefix"],
            "original_complete_pair":pair,"original_raw_authority":authority["raw_seal"],
            "original_metadata_review":authority["metadata_review"],"original_target_receipt":authority["target_receipt"],
            "raw_source_object_bytes":1635967,"both_original_raw_identities_verified":True,
            "encoded_record_streams_preserved":True,"original_overall_run_conclusion":"failure","original_accepted_input_pairs":188,
            "historical_current_source_peer_strict_pending_label_preserved":True,
            "canonical_object_standalone_publication_claimed":False,
            "new_compilation_or_replay":False,"new_admission":False})
    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS
    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES
    assert len(original_verification)==53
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
    assert len(edges)==manifest["accepted_project_edges"]==297 and edges==metadata["accepted_project_edges"]
    assert sum(row["source_bytes"] for row in modules.values())==manifest["input_source_bytes"]==2346922
    assert sum(row["object_bytes"] for row in modules.values())==manifest["input_object_bytes"]==141542024
    return bodies,pins,expected,fingerprints,archive_evidence,original_verification


def hydrate(manifest_path,registry_path,destination,receipt_path):
    """Validate the fixed189 accepted union before creating378 fresh readonly files."""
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
    assert manifest["schema"]=="p196.actual196-eleven-core189.restoration-manifest.v1"
    assert manifest["status"]=="DATA_ONLY_EXACT_EXISTING_ACCEPTED_UNION_NO_REBUILD"
    assert registry["schema"]=="P196_ACCEPTED_189_ORIGINAL_PAIR_REGISTRY_V1"
    assert registry["status"]=="ROOT_CANONICAL_PAIRS_UNION_AUTHOR_COMPLETE_PENDING_UNION_PEER"
    assert manifest["repository"]==REPOSITORY and manifest["toolchain"]==TOOLCHAIN
    assert manifest["input_pairs"]==INPUT_PAIRS and manifest["input_members"]==INPUT_MEMBERS
    assert manifest["input_raw_bytes"]==TOTAL_RAW_MEMBER_BYTES
    assert manifest["hydration_invoked"] is False
    assert all(value is True for value in manifest["requirements"].values())
    assert manifest["data_scope"]["historical_keys_replayed"] is False
    assert all(value is True for key,value in manifest["data_scope"].items()
               if key!="historical_keys_replayed")
    assert manifest["transport_partition"]=={"existing_exporter04":6,"original_recovery01":61,"original_recovery02":69,"root_admitted_actual196_originals":53}
    assert manifest["registry"]["mode"]==0o444
    check_pin(rb,manifest["registry"])
    catalog=manifest["fetch_catalog"]
    allowed={git_identity(pin):pin for pin in catalog}
    assert len(allowed)==len(catalog)==manifest["limits"]["exact_unique_fetch_blobs"]==665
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
    result={"schema":"p196.actual196-eleven-core189.data-hydration-result.v1",
        "status":"EXACT_EXISTING_ACCEPTED_UNION_RESTORED_NO_NEW_ADMISSION",
        "manifest_sha256":MANIFEST_SHA,"registry_sha256":REGISTRY_SHA,
        "dependency_pairs":INPUT_PAIRS,"members":bindings,"member_count":INPUT_MEMBERS,
        "raw_member_bytes":total,"proof_invocations":0,"accepted_proof_rebuilds":0,
        "acceptance_delta":0,"new_mathematical_verification":False,"project_code_invoked":False,
        "historical_project_edges":226,"accepted_project_edges":297,"restoration_partition":manifest["transport_partition"],
        "historical_source_null_size_and_trace_metadata_unchanged":True,
        "exporter04_original_fingerprint_checks":fingerprints,
        "archive_original_verification":archive_evidence,
        "added_original_verification":added_originals,"added_original_pairs":53,"added_original_members":106,
        "original136_records_and_transport_unchanged":True,
        "archive_source_object_parts_validated":261,"archive_source_object_members_validated":260,
        "trace_validation_scope":"Six exporter04 traces validated in memory; archive traces remain original receipt metadata and are not restored.",
        "original39_authority":manifest["base136"]["original39_restoration_map"],
        "original39_root_terminal_binding":manifest["base136"]["original39_root_terminal_binding"],
        "fetched_blobs":fetched,"fetched_raw_bytes":fetched_bytes,
        "input_controls_unchanged_before_after":True,
        "final_exact_inventory_and_readonly_modes_checked":True,
        "materialization":"378_fresh_distinct_readonly_files_from_immutable_original_bytes",
        "original_files_modified":False,"hardlinks_or_original_inodes_claimed":False,
        "standalone_raw_object_git_publication_claimed":False,
        "prior_failed_exports_or_mathematical_statuses_changed":False,
        "global_cap_or_causal_registry_admission_claimed":False,
        "transport_policy":"SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_OR_MALFORMED_SUCCESSFUL_ENVELOPE",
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
