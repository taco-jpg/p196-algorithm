#!/usr/bin/env python3
"""Exact accepted299 restoration with bounded, classified HTTP rate-limit retries."""
from pathlib import Path, PurePosixPath
import base64, email.utils, hashlib, json, os, re, stat, sys, time, urllib.error, urllib.request, zlib

REPOSITORY="taco-jpg/p196-algorithm"
MANIFEST_SHA="13fe015544347d0551a2d44fcfcee874b1351982f721227cb9c55a1e44cbd772"
REGISTRY_SHA="675da3ec9111bdb5af73d5cc6c6c396f31959adc30e71e6c898afd74838fe537"
BUNDLE_SHA="59c46aeb5122f0a0d362af73d1be27a47e1ce9b5563dccc29287933d982cf9a9"
BUNDLE_BYTES=75136691
RAW_MEMBER_BYTES=170826380

def digest(body):
    return hashlib.sha256(body).hexdigest()

def safe(name):
    p=PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts and "\\" not in name
    assert p.as_posix()==name
    return p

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
    raise RuntimeError("accepted299 transport stopped: "+json.dumps(data,sort_keys=True)) from None

def fetch_blob(pin, transport):
    assert re.fullmatch(r"[0-9a-f]{40}",pin["blob"])
    assert 0<pin["bytes"]<=2*1024**2
    url="https://api.github.com/repos/"+REPOSITORY+"/git/blobs/"+pin["blob"]
    headers={"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
             "User-Agent":"p196-exact-accepted299-data-hydration"}
    token=os.environ.get("GH_TOKEN")
    if token:
        headers["Authorization"]="Bearer "+token
    request=urllib.request.Request(url,headers=headers)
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
                wire=response.read(2*pin["bytes"]+65536)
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
            diagnostic={"blob":pin["blob"],"part_index":pin["index"],"http_status":error.code,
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
            print("ACCEPTED299_HTTP_DIAGNOSTIC "+json.dumps(diagnostic,sort_keys=True),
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
    value=json.loads(wire)
    assert value["sha"]==pin["blob"] and value["size"]==pin["bytes"]
    assert value["encoding"]=="base64"
    body=base64.b64decode("".join(value["content"].split()),validate=True)
    assert len(body)==pin["bytes"] and digest(body)==pin["sha256"]
    assert hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()==pin["blob"]
    return body

def hydrate(manifest_path,registry_path,destination,receipt_path):
    """Fetch immutable data, validate all 598 members, and write fresh readonly files."""
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    manifest_path=Path(manifest_path);registry_path=Path(registry_path)
    destination=Path(destination);receipt_path=Path(receipt_path)
    assert not destination.exists() and not destination.is_symlink()
    assert not receipt_path.exists()
    mb=manifest_path.read_bytes();assert digest(mb)==MANIFEST_SHA
    manifest=json.loads(mb)
    assert manifest["schema"]=="p196.accepted299.exact-hydration-bundle-manifest.v1"
    assert manifest["repository"]==REPOSITORY
    assert manifest["registry"]["count"]==299 and manifest["registry"]["sha256"]==REGISTRY_SHA
    bundle=manifest["bundle"]
    assert bundle["schema"]=="p196.accepted299.exact-readonly-hydration-bundle.v1"
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    assert bundle["module_count"]==299 and bundle["member_count"]==598
    assert bundle["raw_member_bytes"]==RAW_MEMBER_BYTES
    parts=manifest["parts"]
    assert len(parts)==36 and [p["index"] for p in parts]==list(range(36))
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray()
    fetched=[]
    transport={"retry_deadline":None,"retry_count":0,"diagnostics":[]}
    for pin in parts:
        body=fetch_blob(pin,transport)
        raw.extend(body)
        fetched.append({k:pin[k] for k in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    packet=json.loads(raw)
    assert packet["schema"]==bundle["schema"]
    assert packet["module_count"]==299 and packet["member_count"]==598
    assert packet["raw_member_bytes"]==RAW_MEMBER_BYTES
    assert packet["proof_executions"]==packet["accepted_proof_rebuilds"]==0
    rb=registry_path.read_bytes()
    assert digest(rb)==REGISTRY_SHA and rb==packet["registry"]["utf8"].encode()
    assert packet["registry"]["sha256"]==REGISTRY_SHA and packet["registry"]["bytes"]==len(rb)
    registry=json.loads(rb)
    assert registry["count"]==299 and len(registry["pairs"])==299
    expected={}
    names=set()
    for binding in registry["pairs"]:
        name=binding["module"]
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name) and name not in names
        names.add(name)
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+extension
            assert rel not in expected
            expected[rel]=(name,kind,binding[kind+"_sha256"])
    files=packet["files"]
    assert len(files)==598 and set(files)==set(expected)
    destination.mkdir(parents=True)
    restored=[]
    total=0
    for rel in sorted(expected):
        binding=files[rel];name,kind,wanted=expected[rel]
        assert binding["module"]==name and binding["kind"]==kind
        assert binding["sha256"]==wanted and binding["mode"]==0o444
        assert binding["encoding"]=="zlib-base64" and 0<binding["bytes"]<=RAW_MEMBER_BYTES
        encoded=base64.b64decode(binding["data"],validate=True)
        stream=zlib.decompressobj()
        body=stream.decompress(encoded,binding["bytes"]+1)
        assert stream.eof and not stream.unconsumed_tail and not stream.unused_data
        assert len(body)==binding["bytes"] and digest(body)==wanted
        path=destination/safe(rel)
        path.parent.mkdir(parents=True,exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        with path.open("xb") as f:
            f.write(body)
        path.chmod(0o444)
        st=path.stat()
        assert stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode)==0o444 and st.st_nlink==1
        assert digest(path.read_bytes())==wanted
        total+=len(body)
        restored.append({"path":rel,"module":name,"kind":kind,"sha256":wanted,
                         "bytes":len(body),"mode":0o444})
    assert total==RAW_MEMBER_BYTES
    observed={p.relative_to(destination).as_posix() for p in destination.rglob("*") if p.is_file()}
    assert observed==set(expected)
    result={"schema":"p196.accepted299.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED_INPUT_BYTES_RESTORED",
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "registry_sha256":REGISTRY_SHA,"accepted_pairs":299,"members":restored,
            "raw_member_bytes":total,"fetched_parts":fetched,
            "materialization":"fresh_readonly_files_from_exact_immutable_bytes",
            "hardlinks_or_original_inodes_claimed":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_native03_outputs_recreated":False,
            "original_acceptance_and_interruption_statuses_changed":False,
            "transport_policy":"SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_ONLY",
            "transport_retry_elapsed_budget_seconds":300,
            "transport_maximum_retries":3,
            "transport_retries_started":transport["retry_count"],
            "transport_diagnostics":transport["diagnostics"]}
    with receipt_path.open("x") as f:
        json.dump(result,f,indent=2);f.write("\n")
    return result
