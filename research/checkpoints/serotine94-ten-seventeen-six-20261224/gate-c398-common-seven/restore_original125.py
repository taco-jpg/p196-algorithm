#!/usr/bin/env python3
"""Exact original125 transport adapters. Only the owning native intake may call them."""
def transport_pointer(value,pointer):
    assert pointer.startswith("/")
    for token in pointer[1:].split("/"):
        token=token.replace("~1","/").replace("~0","~")
        value=value[int(token)] if isinstance(value,list) else value[token]
    return value

def transport_identity(record):
    assert isinstance(record,dict) and {"bytes","sha256"}<=set(record)
    result={"bytes":record["bytes"],"sha256":record["sha256"]}
    if "blob" in record:result["blob"]=record["blob"]
    if "git_blob" in record:
        assert "blob" not in result or result["blob"]==record["git_blob"]
        result["blob"]=record["git_blob"]
    return result

def transport_base64(data,strip_whitespace=False):
    assert isinstance(data,bytes)
    if strip_whitespace:data=b"".join(data.split())
    return base64.b64decode(data,validate=True)

def transport_inflate(data,expected,gzip=False):
    import zlib
    decoder=zlib.decompressobj((16+zlib.MAX_WBITS) if gzip else zlib.MAX_WBITS)
    raw=decoder.decompress(data,expected["bytes"]+1)
    assert decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data
    assert len(raw)==expected["bytes"]
    return match(raw,expected,"exact bounded decompressed original")

def acquire_original_carrier(p):
    assert {"blob","bytes","sha256"}<=set(p)
    if "path" in p:return acquire_part(p)
    url="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+p["blob"]
    request=urllib.request.Request(url,headers={"Accept":"application/vnd.github+json",
      "User-Agent":"P196-Root94-finite-native","Authorization":"Bearer "+os.environ["GH_TOKEN"]})
    cap=2*p["bytes"]+100000
    with urllib.request.urlopen(request,timeout=300) as response:
        assert response.status==200 and response.geturl().startswith("https://api.github.com/")
        encoded=response.read(cap+1)
    assert len(encoded)<=cap
    return decode_blob(json.loads(encoded),p),"GitHub API existing raw original locator"

def original_transport_selftest():
    import zlib
    raw=b"selected\x00transport\xff";expected=pin(raw)
    assert transport_base64(base64.b64encode(raw))==raw
    assert transport_base64(base64.b64encode(raw)+b"\n",True)==raw
    require_rejection(lambda:transport_base64(b"%%%"))
    encoded=zlib.compress(raw)
    assert transport_inflate(encoded,expected)==raw
    require_rejection(lambda:transport_inflate(encoded,{**expected,"bytes":len(raw)-1}))
    require_rejection(lambda:transport_inflate(encoded+b"x",expected))
    compressor=zlib.compressobj(wbits=16+zlib.MAX_WBITS)
    packed=compressor.compress(raw)+compressor.flush()
    assert transport_inflate(packed,expected,True)==raw
    require_rejection(lambda:transport_inflate(packed+packed,expected,True))
    save("original-transport-synthetic-tests.json",{"status":"passed","base64":True,
      "bounded_zlib":True,"bounded_gzip":True,"oversized_output_rejected":True,
      "trailing_stream_rejected":True,"original_payloads_used":0,"network_calls":0,"proof_processes":0})

def restore_original125():
    routes=json.loads(exact(MANIFEST["restoration_routes"]))
    context=json.loads(exact(MANIFEST["source_context"]))
    bindings=json.loads(exact(MANIFEST["transport_metadata_bindings"]))
    assert routes["rows"]==originals and len(originals)==125
    assert PLAN["original_order"]==routes["original_order"]==[r["module"] for r in originals]
    assert len(context["nodes"])==132 and len({n["module"] for n in context["nodes"]})==132
    nodes={n["module"]:n for n in context["nodes"]}
    metadata={}
    for blob,item in bindings["metadata"].items():
        raw=item["raw"].encode()
        match(raw,item["pin"],"literal transport metadata")
        assert item["pin"]["blob"]==blob
        metadata[blob]=json.loads(raw)
    expected={};nonarchive=[];destinations=set();counts={};trace_present=0
    for row in originals:
        module=row["module"];node=transport_pointer(context,row["literal_context_selector"])
        assert node==nodes[module] and node["module"]==module
        assert node["source"]==row["source"] and node["object"]==row["object"]
        assert node["imports"]==row["imports"]
        authority=transport_pointer(context,row["original_authority_selector"])
        assert authority==node["original_record"]
        assert row["trace_field_present"]==("trace" in authority)
        if row["trace_field_present"]:
            trace_present+=1
            assert row["trace_field_value"]==authority["trace"] and row["trace_field_value"] is None
        else:assert "trace_field_value" not in row
        for kind,root,suffix in (("source",SOURCES,".lean"),("object",OBJECTS,".olean")):
            p=row[kind];assert {"blob","bytes","sha256"}<=set(p)
            dest=module_path(root,module,suffix)
            assert dest not in destinations;destinations.add(dest)
        route=row["route"];kind=route["kind"];counts[kind]=counts.get(kind,0)+1
        if kind=="existing_archive_member":
            complete=route["complete_member_record"]
            assert complete["module"]==module and complete["source"]==route["source_member"]
            assert complete["object"]==route["object_member"] and complete["trace"] is None
            for item,root,suffix in (("source",SOURCES,".lean"),("object",OBJECTS,".olean")):
                p=route[item+"_member"]
                assert transport_identity(p)==transport_identity(row[item])
                assert p["archive_id"]==route["archive_id"]
                assert p["member"] not in expected
                expected[p["member"]]=(row,item,p,module_path(root,module,suffix))
        else:nonarchive.append(row)
    assert counts==routes["route_counts"]=={"existing_archive_member":121,
      "existing_raw_git_object_locator":1,"existing_gzip_base64_file":1,
      "existing_json_base64_zlib_packet":1,"existing_base64_literal_parts":1}
    assert len(expected)==242 and len(destinations)==250 and trace_present==110
    assert len(nonarchive)==4 and len(routes["archives"])==1
    assert not WORK.exists() and not WORK.is_symlink(),"Fresh exact original125 workspace required"
    WORK.mkdir(parents=True)
    selected=set();transport=[]
    def write_original(destination,payload,p,label):
        assert not destination.exists() and not destination.is_symlink(),label
        match(payload,p,label)
        destination.parent.mkdir(parents=True,exist_ok=True)
        destination.write_bytes(payload);destination.chmod(0o444)
    archive=routes["archives"][0];chunks=[];parts=[]
    assert archive["id"]=="c359-local148189-original122"
    for i,p in enumerate(archive["parts"]):
        assert p["index"]==i and p["offset"]==sum(len(c) for c in chunks)
        data,route=acquire_original_carrier(p);chunks.append(data)
        parts.append({"pin":p,"route":route,"observed":pin(data)})
    data=b"".join(chunks);match(data,archive,"whole original Local122 archive")
    seen=set()
    with tarfile.open(fileobj=io.BytesIO(data),mode="r|gz") as tf:
        for member in tf:
            relative(member.name)
            assert member.name not in seen;seen.add(member.name)
            if member.name not in expected:continue
            row,kind,p,destination=expected[member.name]
            assert member.isfile() and member.size==p["bytes"]
            stream=tf.extractfile(member);assert stream is not None
            payload=stream.read(p["bytes"]+1)
            write_original(destination,payload,row[kind],row["module"]+" "+kind)
            selected.add(member.name)
    assert selected==set(expected),"Missing selected original archive member"
    transport.append({"kind":"existing_archive_member","archive":archive,"parts":parts,
      "observed":{"bytes":len(data),"sha256":sha(data)},"selected_members":sorted(selected)})
    del data,chunks
    for row in nonarchive:
        module=row["module"];route=row["route"];kind=route["kind"]
        node=nodes[module];source=node["complete_source_raw"].encode()
        write_original(module_path(SOURCES,module,".lean"),source,row["source"],module+" literal historical source")
        if kind=="existing_raw_git_object_locator":
            historical=route["literal_selected_route"]
            assert transport_identity(historical["source_transport"]["pin"])==transport_identity(row["source"])
            assert transport_identity(historical["object_transport"]["pin"])==transport_identity(row["object"])
            assert historical["object_transport"]["kind"]=="existing_raw_git_blob"
            payload,acquisition=acquire_original_carrier(transport_identity(row["object"]))
            item={"module":module,"kind":kind,"carrier":transport_identity(row["object"]),
              "acquisition":acquisition,"observed":pin(payload)}
        elif kind=="existing_gzip_base64_file":
            owner=metadata[route["metadata"]["blob"]]
            carrier=transport_pointer(owner,route["metadata_selector"])
            assert transport_identity(carrier["pin"])==transport_identity(route["wire"])
            assert owner["module"]==module and owner["object_encoding"]=="gzip+base64"
            assert transport_identity(owner["source"])==transport_identity(row["source"])
            assert transport_identity(owner["object"])==transport_identity(row["object"])
            assert route["encoding"]=="gzip+base64"
            wire,acquisition=acquire_original_carrier(route["wire"])
            compressed=transport_base64(wire,True)
            payload=transport_inflate(compressed,row["object"],True)
            item={"module":module,"kind":kind,"carrier":route["wire"],"acquisition":acquisition,
              "observed_carrier":pin(wire),"observed_original":pin(payload)}
        elif kind=="existing_json_base64_zlib_packet":
            owner=metadata[route["metadata"]["blob"]]
            selected_metadata=transport_pointer(owner,route["metadata_selector"])
            assert selected_metadata["module"]==module
            assert transport_identity(selected_metadata["source"])==transport_identity(row["source"])
            assert transport_identity(selected_metadata["raw_object"])==transport_identity(row["object"])
            assert transport_identity(selected_metadata["packet"])==transport_identity(route["packet"])
            assert selected_metadata["compressed"]==route["compressed"]
            assert selected_metadata["encoded"]==route["encoded_field_identity"]
            assert route["format"]==owner["format"]
            wire,acquisition=acquire_original_carrier(route["packet"]);packet=json.loads(wire)
            assert transport_identity(packet["source"])==transport_identity(row["source"])
            assert transport_identity(packet["raw"])==transport_identity(row["object"])
            assert isinstance(packet["payload"],str)
            encoded=packet["payload"].encode("ascii");match(encoded,route["encoded_field_identity"],module+" encoded payload")
            compressed=transport_base64(encoded);match(compressed,route["compressed"],module+" compressed original")
            payload=transport_inflate(compressed,row["object"])
            item={"module":module,"kind":kind,"carrier":route["packet"],"acquisition":acquisition,
              "observed_carrier":pin(wire),"observed_encoded_field":pin(encoded),
              "observed_compressed":pin(compressed),"observed_original":pin(payload)}
        elif kind=="existing_base64_literal_parts":
            owner=metadata[route["metadata"]["blob"]]
            index=metadata[route["index"]["blob"]]
            entry=transport_pointer(index,route["index_selector"])
            assert owner["module"]==entry["module"]==module
            assert owner["encoding"]==route["encoding"]=="base64-as-UTF8"
            assert owner["logical_encoded_text"]==route["logical_encoded_text"]
            assert owner["logical_text_standalone_publication"] is False
            assert transport_identity(owner["source"])==transport_identity(row["source"])==transport_identity(entry["source"])
            assert transport_identity(owner["object"])==transport_identity(row["object"])==transport_identity(entry["object"])
            assert transport_identity(entry["manifest"])==transport_identity(route["metadata"])
            assert len(owner["parts"])==len(route["parts"])==entry["part_count"]==4
            chunks=[];observed_parts=[]
            for i,p in enumerate(route["parts"]):
                old=owner["parts"][i]
                assert p["ordinal"]==old["ordinal"]==i and p["offset"]==old["offset"]==sum(len(c) for c in chunks)
                assert p["length"]==old["length"]==p["pin"]["bytes"]
                assert transport_identity(p["pin"])==old["pin"] and p["historical_path"]==old["path"]
                data,acquisition=acquire_original_carrier(p["pin"]);chunks.append(data)
                observed_parts.append({"pin":p["pin"],"acquisition":acquisition,"observed":pin(data)})
            encoded=b"".join(chunks);match(encoded,route["logical_encoded_text"],module+" whole original encoded text")
            payload=transport_base64(encoded);match(payload,row["object"],module+" exact original object")
            item={"module":module,"kind":kind,"parts":observed_parts,
              "observed_encoded_text":pin(encoded),"observed_original":pin(payload)}
        else:raise AssertionError("Unselected original transport kind: "+kind)
        write_original(module_path(OBJECTS,module,".olean"),payload,row["object"],module+" restored original object")
        transport.append(item)
    assert set(SOURCES.rglob("*.lean"))=={module_path(SOURCES,r["module"],".lean") for r in originals}
    assert set(OBJECTS.rglob("*.olean"))=={module_path(OBJECTS,r["module"],".olean") for r in originals}
    assert not any(p.is_symlink() for p in WORK.rglob("*")) and not list(WORK.rglob("*.trace"))
    save("original125-transport.json",{"status":"passed","route_counts":counts,"transports":transport,
      "original_modules":125,"exact_source_object_identities":250,"historical_trace_null":110,
      "historical_trace_absent":15,"original_authorities_preserved":True,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"proof_processes":0})
