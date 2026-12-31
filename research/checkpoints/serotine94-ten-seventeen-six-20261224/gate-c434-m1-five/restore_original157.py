#!/usr/bin/env python3
"""Exact original157 restoration from one published archive; historical admission records remain literal."""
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

def acquire_historical_original(row):
    module=row["module"]
    source_route=row["source_route"];route=row["object_route"]
    assert source_route["kind"]=="immutable_utf8_git_blob"
    assert transport_identity(source_route["pin"])==transport_identity(row["source"])
    source,source_acquisition=acquire_original_carrier(source_route["pin"])
    match(source,row["source"],module+" historical source")
    source.decode("utf-8")
    steps=[]
    def acquire(p):
        data,how=acquire_original_carrier(p)
        steps.append({"pin":p,"route":how,"observed":pin(data)})
        return data
    kind=route["kind"]
    if kind=="existing_gzip_original_object":
        assert transport_identity(route["expected_raw"])==transport_identity(row["object"])
        compressed=acquire(route["carrier"])
        payload=transport_inflate(compressed,row["object"],True)
    elif kind=="existing_gzip_base64_original_object":
        if "literal_parts" in route:
            chunks=[]
            for index,part in enumerate(route["literal_parts"]):
                assert part["index"]==index and part["start"]==sum(len(x) for x in chunks)
                assert transport_identity(part["physical_pin"])==transport_identity(part["pin"])
                data=acquire(part["physical_pin"])
                assert part["end"]==part["start"]+len(data)
                chunks.append(data)
            encoded=b"".join(chunks);match(encoded,route["encoded_complete"],module+" complete encoded object")
            compressed=transport_base64(encoded,True)
            match(compressed,route["compressed"],module+" original compressed object")
            assert transport_identity(route["expected_raw"])==transport_identity(row["object"])
        else:
            assert module=="P196.Actual196TwoFourteenPZeroPrehistory"
            assert route["compressed_intermediate_identity"] is None
            assert transport_identity(route["expected_raw_object"])==transport_identity(row["object"])
            encoded=acquire(route["carrier"])
            assert encoded.endswith(b"\n")
            compressed=transport_base64(encoded[:-1])
        payload=transport_inflate(compressed,row["object"],True)
    elif kind=="existing_json_zlib_base64_original_object":
        container=acquire(route["carrier"]);packet=json.loads(container)
        assert isinstance(packet,dict)
        if "json_expected_fields" in route:
            for key,value in route["json_expected_fields"].items():assert packet[key]==value,(module,key)
            encoded_pin=route["encoded_intermediate_identity"]
            compressed_pin=route["compressed_intermediate_identity"]
            assert route["payload_pointer"]=="/payload"
            assert transport_identity(route["expected_raw_object"])==transport_identity(row["object"])
        else:
            assert packet["schema"]==route["packet_schema"]
            assert route["json_payload_field"]=="payload"
            assert packet["compression"]==route["compression"]=="zlib"
            assert packet["encoding"]==route["encoding"]=="base64"
            assert packet["compression_level"]==9 and packet["role"]=="object"
            assert packet["module"]==module
            assert transport_identity(packet["source"])==transport_identity(row["source"])
            assert transport_identity(packet["raw"])==transport_identity(row["object"])==transport_identity(route["expected_raw"])
            encoded_pin=route["expected_encoded"];compressed_pin=route["expected_compressed"]
            assert transport_identity(packet["encoded"])==transport_identity(encoded_pin)
            assert transport_identity(packet["compressed"])==transport_identity(compressed_pin)
        assert isinstance(packet["payload"],str)
        encoded=packet["payload"].encode("ascii")
        match(encoded,encoded_pin,module+" original encoded object")
        compressed=transport_base64(encoded)
        match(compressed,compressed_pin,module+" original compressed object")
        payload=transport_inflate(compressed,row["object"])
    elif kind=="existing_nested_json_gzip_base64_original_object":
        assert module=="P196.Direct196Nongrowth.GrowingMatchedOffset"
        assert route["selectors"]==[
            "members[path=ORIGINAL_CAPTURE.json].content as JSON",
            "new_binaries[path=objects/P196/Direct196Nongrowth/GrowingMatchedOffset.olean].content"]
        assert route["encoded_identity_field_present"] is False
        container=json.loads(acquire(route["carrier"]))
        members=[member for member in container["members"] if member["path"]=="ORIGINAL_CAPTURE.json"]
        assert len(members)==1 and isinstance(members[0]["content"],str)
        inner=members[0]["content"].encode("utf-8")
        match(inner,route["outer_member_identity"],module+" exact inner original capture")
        capture=json.loads(inner)
        binary_path="objects/P196/Direct196Nongrowth/GrowingMatchedOffset.olean"
        binaries=[member for member in capture["new_binaries"] if member["path"]==binary_path]
        assert len(binaries)==1 and isinstance(binaries[0]["content"],str)
        encoded=binaries[0]["content"].encode("ascii")
        compressed=transport_base64(encoded)
        assert base64.b64encode(compressed)==encoded
        match(compressed,route["expected_gzip"],module+" original nested compressed object")
        assert transport_identity(route["expected_raw"])==transport_identity(row["object"])
        payload=transport_inflate(compressed,row["object"],True)
    else:
        raise AssertionError("Unselected historical transport kind: "+str(kind))
    match(payload,row["object"],module+" complete unchanged historical object")
    return source,payload,{"module":module,"kind":kind,
      "source_acquisition":source_acquisition,"source_identity":pin(source),
      "object_identity":pin(payload),"transport_steps":steps,
      "historical_qualification":row["qualification"],
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"proof_processes":0}

def restore_original157():
    routes=json.loads(exact(MANIFEST["restoration_routes"]))
    context=json.loads(exact(MANIFEST["source_context"]))
    ready=json.loads(exact(routes["source_restoration_map"]))
    owner=json.loads(exact(routes["authority_projection"]))
    bindings=json.loads(exact(MANIFEST["transport_metadata_bindings"]))
    assert routes["schema"]=="P196_C434_ORIGINAL157_SINGLE_ARCHIVE_ROUTES_V1"
    assert routes["rows"]==originals and len(originals)==157
    assert PLAN["original_order"]==routes["original_order"]==ready["selected_original_order"]==context["selected_original_order"]==[r["module"] for r in originals]
    assert routes["source_context"]==MANIFEST["source_context"]==bindings["source_context"]
    assert routes["source_restoration_map"]==bindings["source_restoration_map"]
    assert bindings["restoration_routes"]==MANIFEST["restoration_routes"]
    assert routes["authority_projection"]==bindings["authority_projection"]==ready["original203_authority"]==context["current_original203_authority"]
    assert len(owner["provider_nodes"])==len(owner["module_members"])==len(owner["selected_original_order"])==203
    assert owner["status"]=="ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION"
    assert owner["historical_original199_prefix_count"]==199
    assert len(owner["retained_unselected_original46_members"])==46
    assert owner["selected_original_order"]==[n["module"] for n in owner["provider_nodes"]]
    assert owner["selected_original_order"][199:]==[r["module"] for r in owner["accepted_members"]]
    assert len(owner["accepted_members"])==len(owner["original_acceptances"])==4
    assert owner["counts"]["new_theorem_endpoints"]==8 and owner["counts"]["new_full_explicit_inputs"]==51
    assert ready["current4_original_acceptances_literal"]==owner["original_acceptances"]
    assert ready["original203_qualification_literal"]==routes["qualification"]==bindings["qualification"]==owner["qualification"]
    assert ready["original203_historical_qualification_literal"]==routes["historical_qualification"]==owner["historical_qualification"]
    assert ready["original203_parent_historical_qualification_literal"]==routes["parent_historical_qualification"]==owner["parent_historical_qualification"]
    assert ready["historical13_qualifications_and_routes_literal"]==routes["historical13_qualifications_and_routes_literal"]==bindings["historical13_qualifications_and_routes_literal"]==owner["historical13_routes_literal"]
    assert ready["retained_unselected_original46_members_literal"]==owner["retained_unselected_original46_members"]
    assert ready["current_unselected_original46_members_literal"]==[r for r in owner["module_members"] if r["module"] not in PLAN["original_order"]]
    assert len(ready["current_unselected_original46_members_literal"])==46
    assert ready["historical_routes"]==routes["historical_routes"]==[]
    assert len(ready["original_current_routes"])==157
    assert routes["counts"]==bindings["counts"]=={
      "originals":157,"source_object_members":314,"archive_originals":157,"historical_originals":0,
      "historical_trace_null":130,"historical_trace_absent":27,
      "source_node_trace_null":20,"source_node_trace_absent":137}
    archives=routes["archives"]
    assert archives==PLAN["original_archives"]==bindings["archives"]==ready["current_archive_descriptors_literal"]==[owner["archive"]]
    assert len(archives)==1
    assert routes["archive_member_counts"]==bindings["archive_member_counts"]==ready["selected_archive_original_counts"]=={
      "c432-m1-nine-original-run52909856104-1":157}
    archive_by_id={a["id"]:a for a in archives};indices={}
    for archive in archives:
        index=json.loads(exact(archive["file_index"]))
        assert index["source_commit"]==archive["source_commit"] and index["run_id"]==archive["run_id"] and index["attempt"]==archive["attempt"]
        descriptor=json.loads(exact(archive["parts_manifest"]))
        assert descriptor["bytes"]==archive["bytes"] and descriptor["sha256"]==archive["sha256"]
        assert [{**{k:v for k,v in q.items() if k!="blob_sha"},"blob":q["blob_sha"]} for q in descriptor["parts"]]==archive["parts"]
        indices[archive["id"]]=index
    assert routes["current_acceptances"]==bindings["current_acceptances"]=={m:a["pin"] for m,a in owner["original_acceptances"].items()}
    current_archive=owner["archive"];accepted_by_module={r["module"]:r for r in owner["accepted_members"]}
    assert all(m not in TARGETS for m in accepted_by_module)
    assert set(accepted_by_module)&set(PLAN["original_order"])=={
      "P196.Direct196Nongrowth.COneNineFourteenTwelveThird",
      "P196.Direct196Nongrowth.COneNineTenSevenFiveExclusion",
      "P196.Direct196Nongrowth.COneNineFiveFourteenElevenTwoEighteenSecondOne",
      "P196.Direct196Nongrowth.COneNineFiveFourteenElevenTwoEighteenBitCuts"}
    for module,member in accepted_by_module.items():
        accepted=owner["original_acceptances"][module]
        acceptance=json.loads(exact(accepted["pin"]))
        assert acceptance==accepted["complete_record"] and acceptance["status"]=="passed" and acceptance["module"]==module
        assert acceptance["source_commit"]==current_archive["source_commit"]
        assert acceptance["run_id"]==current_archive["run_id"] and acceptance["attempt"]==current_archive["attempt"]
        assert acceptance["same_object_preserved"] is True
        assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
        assert transport_identity(acceptance["source"])==transport_identity(member["source"])
        assert acceptance["object"]=={k:member["object"][k] for k in ("bytes","sha256")}
        assert acceptance["endpoints"]==member["endpoints"]
        assert acceptance["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
        for kind in ("source","object"):
            assert member[kind]["archive_id"]==current_archive["id"]
            assert transport_identity(indices[current_archive["id"]]["files"][member[kind]["member"]])==transport_identity(member[kind])
    nodes={n["module"]:n for n in context["nodes"]}
    assert len(nodes)==162 and set(PLAN["original_order"]).isdisjoint(TARGETS)
    expected={a["id"]:{} for a in archives};historical=[]
    destinations=set();record_traces=0;node_traces=0;current_count=0;missing_git=[]
    for i,row in enumerate(originals):
        module=row["module"];node=nodes[module];route=row["route"]
        assert transport_pointer(context,row["literal_context_selector"])==node
        assert node["imports"]==row["imports"]
        assert bindings["rows"][i]=={k:row[k] for k in (
          "module","literal_context_selector","provider","provider_selector","original_record_authority",
          "original_record_selector","trace_field_present","source_node_trace_field_present","route")}
        authority=node["original_record"]
        assert row["trace_field_present"]==("trace" in authority)
        if row["trace_field_present"]:
            record_traces+=1;assert row["trace_field_value"]==row["trace"]==authority["trace"] and authority["trace"] is None
        else:assert "trace_field_value" not in row and "trace" not in row
        assert row["source_node_trace_field_present"]==("trace" in node)
        if row["source_node_trace_field_present"]:
            node_traces+=1;assert row["source_node_trace_field_value"]==node["trace"] and node["trace"] is None
        else:assert "source_node_trace_field_value" not in row
        if "blob" not in node["object"] and "git_blob" not in node["object"]:missing_git.append(module)
        if route["kind"]=="existing_archive_member":
            current_count+=1
            assert row["provider"]==row["original_record_authority"]==routes["authority_projection"]
            member=transport_pointer(owner,row["provider_selector"])
            assert member==row["complete_member_record"] and member["module"]==module
            assert transport_pointer(owner,row["original_record_selector"])==authority
            oi=route["original_owner_index"]
            assert owner["provider_nodes"][oi]==node and owner["selected_original_order"][oi]==module
            declared=transport_pointer(ready,route["ready_map_selector"])
            assert declared["operative_member_literal"]==member
            assert declared["source_route"]==route["source_route"] and declared["object_route"]==route["object_route"]
            assert declared["authority"]==routes["authority_projection"]
            assert declared["historical_node_selector"]=="/provider_nodes/"+str(oi)
            assert route["archive_id"] in archive_by_id
        else:
            assert route["kind"]=="existing_historical_original"
            assert row["provider"]==row["original_record_authority"]==routes["source_restoration_map"]
            declared=transport_pointer(ready,row["provider_selector"])
            assert declared==ready["historical_routes"][route["historical_index"]]
            assert declared["module"]==module and transport_pointer(ready,row["original_record_selector"])==authority
            assert node["source"]==declared["source"] and node["object"]==declared["object"]
            assert node["qualification"]==declared["qualification"] and node["imports"]==declared["imports"]
            historical.append((row,declared))
        for kind,root,suffix in (("source",SOURCES,".lean"),("object",OBJECTS,".olean")):
            if module=="P196.Actual196FourteenSourceEighteenOneGrowingModes":
                original=transport_identity(authority["complete_selected_original"][kind])
            elif module in {"P196.Actual196FourteenSourceEighteenOneNongrowing","P196.Actual196FourteenSourceEighteenNongrowingReturn"}:
                assert isinstance(authority[kind],str);original=transport_identity(authority[kind+"_pin"])
            elif module=="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction":
                original=transport_identity(authority["source" if kind=="source" else "original_object"])
            else:original=transport_identity(authority[kind])
            selected=transport_identity(row[kind])
            assert set(selected)=={"blob","bytes","sha256"} and all(selected[k]==v for k,v in original.items())
            assert all(selected[k]==v for k,v in transport_identity(node[kind]).items())
            destination=module_path(root,module,suffix)
            assert destination not in destinations;destinations.add(destination)
            if route["kind"]=="existing_archive_member":
                p=route[kind+"_member"]
                assert p==row[kind]==member[kind] and p["archive_id"]==route["archive_id"]
                member_name=p["member"]
                assert relative(member_name)==Path("target-work")/("sources" if kind=="source" else "objects")/Path(*module.split(".")).with_suffix(suffix)
                assert transport_identity(indices[route["archive_id"]]["files"][member_name])==selected
                assert member_name not in expected[route["archive_id"]]
                expected[route["archive_id"]][member_name]=(row,kind,p,destination)
            else:assert transport_identity(declared[kind])==selected
    assert len(destinations)==314 and current_count==157 and historical==[]
    assert sum(len(v) for v in expected.values())==314
    assert all(len(expected[a["id"]])==2*routes["archive_member_counts"][a["id"]] for a in archives)
    assert record_traces==130 and node_traces==20
    assert missing_git==routes["historical_object_git_absent"]==bindings["historical_object_git_absent"]==[]
    assert not WORK.exists() and not WORK.is_symlink(),"Fresh exact original157 workspace required"
    WORK.mkdir(parents=True)
    def write_original(destination,payload,p,label):
        assert not destination.exists() and not destination.is_symlink(),label
        match(payload,p,label)
        destination.parent.mkdir(parents=True,exist_ok=True)
        destination.write_bytes(payload);destination.chmod(0o444)
    transport=[]
    for archive in archives:
        chunks=[];parts=[]
        for i,p in enumerate(archive["parts"]):
            assert p["index"]==i and p["offset"]==sum(len(c) for c in chunks)
            data,acquisition=acquire_original_carrier(p);chunks.append(data)
            parts.append({"pin":p,"route":acquisition,"observed":pin(data)})
        data=b"".join(chunks);match(data,archive,"whole selected original archive")
        selected=set();seen=set();selected_expected=expected[archive["id"]]
        with tarfile.open(fileobj=io.BytesIO(data),mode="r|gz") as tf:
            for member in tf:
                relative(member.name)
                assert member.name not in seen;seen.add(member.name)
                if member.name not in selected_expected:continue
                row,kind,p,destination=selected_expected[member.name]
                assert member.isfile() and member.size==p["bytes"]
                stream=tf.extractfile(member);assert stream is not None
                payload=stream.read(p["bytes"]+1)
                write_original(destination,payload,row[kind],row["module"]+" "+kind);selected.add(member.name)
        assert selected==set(selected_expected),"Missing selected original archive member"
        transport.append({"kind":"existing_archive_member","archive":archive,"parts":parts,
          "observed":{"bytes":len(data),"sha256":sha(data)},"selected_members":sorted(selected)})
        del data,chunks
    for row,declared in historical:
        metadata=declared["acceptance_metadata"];admission,how=acquire_original_carrier(metadata["pin"])
        if "complete_selected_record" in metadata:
            gate=json.loads(admission);selector=metadata["selector"]
            assert (transport_pointer(gate,selector) if selector else gate)==metadata["complete_selected_record"]
        source,payload,record=acquire_historical_original(declared)
        write_original(module_path(SOURCES,row["module"],".lean"),source,row["source"],row["module"]+" original source")
        write_original(module_path(OBJECTS,row["module"],".olean"),payload,row["object"],row["module"]+" original object")
        record["admission"]={"pin":metadata["pin"],"route":how,"observed":pin(admission),
          "literal_metadata":metadata,"qualification":declared["qualification"]}
        transport.append(record)
    assert set(SOURCES.rglob("*.lean"))=={module_path(SOURCES,r["module"],".lean") for r in originals}
    assert set(OBJECTS.rglob("*.olean"))=={module_path(OBJECTS,r["module"],".olean") for r in originals}
    assert not any(p.is_symlink() for p in WORK.rglob("*")) and not list(WORK.rglob("*.trace"))
    save("original-transport-restoration.json",{"status":"passed","selected_original_count":157,
      "source_object_members":314,"retained_trace_members":0,"historical_trace_null":130,
      "historical_trace_absent":27,"source_node_trace_null":20,"source_node_trace_absent":137,
      "historical_object_git_absent":missing_git,"routes":routes,"transport":transport,
      "archive_member_counts":routes["archive_member_counts"],"archive_original_count":157,"historical_original_count":0,
      "authority_projection":routes["authority_projection"],"source_restoration_map":routes["source_restoration_map"],
      "accepted_original_records_unchanged":True,"complete_original203_authority_retained":True,
      "current_four_original_acceptances_preserved":True,"inherited_cross_run_qualifications_preserved":True,
      "historical_gate_qualification_preserved":True,"accepted_dependency_rebuilds":0,
      "accepted_dependency_replays":0,"proof_processes":0})
