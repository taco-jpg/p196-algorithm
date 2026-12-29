#!/usr/bin/env python3
"""Preparation-only selective restorer for twelve already admitted historical pairs.
Network acquisition, controller selection and independent review remain outside this module.
No compiler, checker, theorem source, replay, ref or original endpoint is invoked.
"""
from pathlib import Path
import base64, hashlib, json, os, re, stat, zlib

MAX_PLAN_BYTES=2*1024**2
MAX_FETCH_BYTES=2*1024**2
MAX_RECORD_BYTES=64*1024**2
PACKET_BYTES=14777717
MAX_OUTPUT_BYTES=12107719

if not __debug__:
    raise RuntimeError("legacy12 requires Python assertions enabled")

def digest(body):
    return hashlib.sha256(body).hexdigest()

def git_blob(body):
    return hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()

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

def identity(st):
    return (st.st_dev,st.st_ino,st.st_size,stat.S_IMODE(st.st_mode),
            st.st_nlink,st.st_mtime_ns,st.st_ctime_ns)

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

def unique_json(body):
    def build(pairs):
        result={}
        for key,value in pairs:
            assert key not in result
            result[key]=value
        return result
    return json.loads(body.decode("utf-8"),object_pairs_hook=build)

def object_field_spans(text,start):
    assert text[start]=="{"
    decoder=json.JSONDecoder()
    fields={}
    position=start+1
    while True:
        while position<len(text) and text[position] in " \t\r\n":
            position+=1
        assert position<len(text)
        if text[position]=="}":
            return fields,position+1
        key,after_key=decoder.raw_decode(text,position)
        assert type(key) is str and key not in fields
        position=after_key
        while position<len(text) and text[position] in " \t\r\n":
            position+=1
        assert text[position]==":"
        position+=1
        while position<len(text) and text[position] in " \t\r\n":
            position+=1
        value_start=position
        value,value_end=decoder.raw_decode(text,position)
        fields[key]={"value":value,"start":value_start,"end":value_end}
        position=value_end
        while position<len(text) and text[position] in " \t\r\n":
            position+=1
        assert position<len(text) and text[position] in ",}"
        if text[position]=="}":
            return fields,position+1
        position+=1

def relative_member(module,kind):
    assert type(module) is str and re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+",module)
    assert kind in ("source","object")
    return ("sources/" if kind=="source" else "lib/")+module.replace(".","/")+(".lean" if kind=="source" else ".olean")

def decode_gzip_object(member,get):
    transport=member["transport"]
    assert transport["kind"]=="literal_base64_gzip_parts"
    parts=transport["parts"]
    assert 1<=len(parts)<=16
    encoded=b"".join(get(part["pin"]) for part in parts)
    assert len(encoded)==sum(part["pin"]["bytes"] for part in parts)
    assert re.fullmatch(rb"[A-Za-z0-9+/=\r\n]*",encoded)
    compact=encoded.replace(b"\r",b"").replace(b"\n",b"")
    compressed=base64.b64decode(compact,validate=True)
    check_pin(compressed,transport["gzip"])
    size=member["raw"]["bytes"]
    assert type(size) is int and 0<=size<=MAX_RECORD_BYTES
    stream=zlib.decompressobj(16+zlib.MAX_WBITS)
    body=stream.decompress(compressed,size+1)
    assert stream.eof and not stream.unconsumed_tail and not stream.unused_data
    return check_pin(body,member["raw"])

def restore_legacy12_from_cached_blobs(plan_bytes,plan_pin,cached_blobs,destination):
    assert type(plan_bytes) is bytes and len(plan_bytes)<=MAX_PLAN_BYTES
    check_pin(plan_bytes,plan_pin)
    plan=unique_json(plan_bytes)
    assert plan["schema"]=="P196_LEGACY12_ORIGINAL_RESTORATION_PLAN_V1"
    assert plan["status"]=="PREPARATION_ONLY_NOT_SELECTED"
    assert plan["counts"]["modules"]==12 and plan["counts"]["members"]==24
    assert plan["counts"]["base_modules"]==10 and plan["counts"]["slice_modules"]==2
    assert plan["counts"]["raw_member_bytes"]==MAX_OUTPUT_BYTES
    modules=plan["modules"]
    names=[row["module"] for row in modules]
    assert len(names)==len(set(names))==12 and names==plan["restoration_order"]
    assert len(plan["prefix_transports"])==7
    assert len(plan["physical_fetches"])==12
    index={}
    for pin in plan["physical_fetches"]:
        blob=git_identity(pin)
        assert blob not in index and 0<pin["bytes"]<=MAX_FETCH_BYTES
        index[blob]=pin
    assert type(cached_blobs) is dict and set(cached_blobs)==set(index)
    cache=dict(cached_blobs)
    for blob,pin in index.items():
        assert type(cache[blob]) is bytes
        check_pin(cache[blob],pin)
    assert sum(map(len,cache.values()))==plan["counts"]["physical_fetch_bytes"]
    def get(pin):
        blob=git_identity(pin)
        assert blob in index
        return check_pin(cache[blob],pin)
    prefixes={}
    parsed_prefixes={}
    for route in plan["prefix_transports"]:
        key=route["group"]
        assert key not in prefixes
        if route["kind"]=="direct_original_prefix":
            assert route["parts"]==[]
            content=get(route["logical_pin"])
        else:
            assert route["kind"]=="literal_original_prefix_parts"
            assert route["direct_logical_fetch"] is False
            offset=0
            fragments=[]
            for number,part in enumerate(route["parts"]):
                assert part["index"]==number and part["start"]==offset
                fragment=get(part["pin"])
                fragment.decode("ascii")
                offset+=len(fragment)
                assert part["end_exclusive"]==offset
                fragments.append(fragment)
            content=b"".join(fragments)
            check_pin(content,route["logical_pin"])
        content.decode("ascii")
        prefixes[key]=content
        parsed=unique_json(content)
        text=content.decode("ascii")
        root_start=len(text)-len(text.lstrip(" \t\r\n"))
        root_fields,root_end=object_field_spans(text,root_start)
        assert not text[root_end:].strip()
        files=root_fields["files"]
        file_spans,file_end=object_field_spans(text,files["start"])
        assert file_end==files["end"] and set(file_spans)==set(parsed["files"])
        parsed_prefixes[key]=file_spans
    decoded={}
    decoded_pins={}
    accepted_originals=[]
    boundary=set(plan["selected_boundary_modules"])
    done=set(boundary)
    for row in modules:
        module=row["module"]
        assert set(row["imports"])<=done
        assert row["new_native_acceptance"] is False
        for kind in ("source","object"):
            member=row["members"][kind]
            relative=relative_member(module,kind)
            assert member["destination"]==relative and relative not in decoded
            transport=member["transport"]
            if transport["kind"]=="record_in_original_prefix":
                content=prefixes[transport["group"]]
                located=parsed_prefixes[transport["group"]][transport["original_path"]]
                start=located["start"]
                end=located["end"]
                record=located["value"]
                record_bytes=content[start:end]
                if transport["record_start"] is not None:
                    assert start==transport["record_start"] and end==transport["record_end_exclusive"]
                if transport["record_text"] is not None:
                    check_pin(record_bytes,transport["record_text"])
                assert record==unique_json(record_bytes)
                assert type(record) is dict and set(record)=={"bytes","sha256","encoding","data"}
                assert record["encoding"]=="zlib+base64"
                assert record["bytes"]==member["raw"]["bytes"] and record["sha256"]==member["raw"]["sha256"]
                assert type(record["data"]) is str
                encoded=record["data"].encode("ascii")
                assert len(encoded)==transport["encoded_data_characters"]
                assert digest(encoded)==transport["encoded_data_sha256"]
                if transport["encoded_data_identity"] is not None:
                    check_pin(encoded,transport["encoded_data_identity"])
                canonical=json.dumps(record,ensure_ascii=False,separators=(",",":")).encode("utf-8")
                assert digest(canonical)==transport["canonical_record_sha256"]
                if transport["compact_record"] is not None:
                    check_pin(canonical,transport["compact_record"])
                if transport["exact_data_json_lexeme"] is not None:
                    record_fields,record_end=object_field_spans(content.decode("ascii"),start)
                    assert record_end==end
                    data_field=record_fields["data"]
                    check_pin(content[data_field["start"]:data_field["end"]],transport["exact_data_json_lexeme"])
                compressed=base64.b64decode(encoded,validate=True)
                if transport["compressed_identity"] is not None:
                    assert len(compressed)==transport["compressed_identity"]["bytes"]
                    assert digest(compressed)==transport["compressed_identity"]["sha256"]
                body=check_pin(bounded_decode(record,"zlib+base64"),member["raw"])
            elif transport["kind"]=="direct_source_blob":
                assert kind=="source"
                body=get(transport["pin"])
                check_pin(body,member["raw"])
            else:
                assert kind=="object" and transport["kind"]=="literal_base64_gzip_parts"
                body=decode_gzip_object(member,get)
            decoded[relative]=body
            decoded_pins[relative]=member["raw"]
        done.add(module)
        accepted_originals.append({"module":module,"source":row["members"]["source"]["raw"],"object":row["members"]["object"]["raw"],"original_authority":row["original_authority"]})
    assert len(decoded)==24 and sum(map(len,decoded.values()))==MAX_OUTPUT_BYTES
    root=fresh_path(destination)
    root.mkdir(mode=0o700)
    members=[]
    for relative in sorted(decoded):
        path=root/relative
        path.parent.mkdir(parents=True,exist_ok=True)
        assert path.parent==path.parent.resolve(strict=True)
        stamp=exclusive_write(path,decoded[relative])
        assert stamp[3]==0o444 and stamp[4]==1
        check_pin(read_regular(path,len(decoded[relative]))[0],decoded_pins[relative])
        members.append({"path":relative,**decoded_pins[relative],"mode":0o444,"links":1})
    all_files=[]
    for path in root.rglob("*"):
        assert not path.is_symlink()
        if path.is_file():
            all_files.append(path.relative_to(root).as_posix())
    assert sorted(all_files)==sorted(decoded)
    for blob,pin in index.items():
        check_pin(cache[blob],pin)
    return {"schema":"P196_LEGACY12_CACHED_ORIGINAL_RESTORATION_RECEIPT_V1",
        "status":"EXACT12_ORIGINAL_PAIRS_MATERIALIZED_NO_NEW_ACCEPTANCE",
        "plan":plan_pin,"modules":12,"members":members,"member_count":24,
        "raw_member_bytes":MAX_OUTPUT_BYTES,"ordered_originals":accepted_originals,
        "fetched_by_adapter":0,"cached_physical_inputs":len(index),
        "cached_input_bytes":sum(map(len,cache.values())),"proof_invocations":0,
        "accepted_source_rebuilds":0,"same_object_replays":0,
        "new_native_acceptance":False,"current_retry_selection_changed":False,
        "current279_preserved":True,"original_endpoint_calls":0,
        "standalone_raw_object_download_claimed":False}
