#!/usr/bin/env python3
"""Exact original228 restoration from the current original46 archive; complete original264, previous254, and historical qualifications remain literal."""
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
    module=row["module"];steps=[];cache={}
    def acquire(p,partial=False):
        if p["blob"] in cache:
            data,how=cache[p["blob"]]
            match(data,p,module+" cached exact original carrier")
            return data
        if partial:
            assert module=="P196.Direct196Nongrowth.GrowingZeroLowNineTail"
            assert set(p)=={"path","blob","bytes"} and p["blob"]=="21dcdf45c04cf1536da4c80961f23072b00e85b9" and p["bytes"]==425792
            data,how=acquire_part(p)
        else:
            data,how=acquire_original_carrier(p)
        cache[p["blob"]]=(data,how)
        steps.append({"pin":p,"route":how,"observed":pin(data),"recorded_sha256_present":"sha256" in p})
        return data
    def json_member(route,expected):
        assert route["kind"]=="original_json_member_zlib_base64"
        assert transport_identity(route["expected_raw"])==transport_identity(expected)
        value=json.loads(acquire(route["carrier"]))
        for key in route["json_member_path"]:
            assert isinstance(value,dict) and key in value
            value=value[key]
        assert isinstance(value,dict)
        compact=json.dumps(value,ensure_ascii=False,separators=(",",":")).encode("utf-8")
        match(compact,route["expected_compact_member"],module+" insertion-order compact original member")
        assert value[route["encoding_field"]]==route["encoding"]=="zlib+base64"
        assert value[route["bytes_field"]]==expected["bytes"] and value[route["sha256_field"]]==expected["sha256"]
        assert isinstance(value[route["payload_field"]],str)
        encoded=value[route["payload_field"]].encode("ascii")
        match(encoded,route["expected_base64_ascii"],module+" exact original encoded member")
        compressed=transport_base64(encoded)
        assert base64.b64encode(compressed)==encoded
        return transport_inflate(compressed,expected)
    source_route=row["source_route"];route=row["object_route"]
    if source_route["kind"] in {"immutable_utf8_git_blob","original_utf8_file"}:
        assert transport_identity(source_route["pin"])==transport_identity(row["source"])
        source=acquire(source_route["pin"])
        source_acquisition=cache[source_route["pin"]["blob"]][1]
    else:
        source=json_member(source_route,row["source"])
        source_acquisition="Exact existing container member; bounded original zlib restoration"
    match(source,row["source"],module+" historical source")
    source.decode("utf-8")
    kind=route["kind"]
    literal=route.get("prior_complete_route_literal",route)
    assert literal["kind"]==kind
    if "expected_raw_object" in route:
        assert transport_identity(route["expected_raw_object"])==transport_identity(row["object"])
    if "expected_raw_object" in literal:
        assert transport_identity(literal["expected_raw_object"])==transport_identity(row["object"])
    if kind in {"ordered_raw_base64_parts","existing_base64_literal_parts"}:
        chunks=[]
        for index,part in enumerate(literal["parts"]):
            assert part["ordinal"]==index and part["offset"]==sum(len(x) for x in chunks)
            length=part["bytes"] if "bytes" in part else part["length"]
            assert length==part["pin"]["bytes"]
            data=acquire(part["pin"]);assert len(data)==length;chunks.append(data)
        encoded=b"".join(chunks)
        encoded_pin=literal["logical_encoded_identity"] if kind=="ordered_raw_base64_parts" else literal["logical_encoded_text"]
        match(encoded,encoded_pin,module+" exact ordered encoded original")
        payload=transport_base64(encoded)
        assert base64.b64encode(payload)==encoded
    elif kind=="existing_gzip_base64_file":
        assert literal["encoding"]=="gzip+base64"
        encoded=acquire(literal["wire"])
        compressed=transport_base64(encoded,True)
        payload=transport_inflate(compressed,row["object"],True)
    elif kind=="existing_json_base64_zlib_packet":
        packet=json.loads(acquire(literal["packet"]));fmt=literal["format"]
        assert packet["encoding"]==fmt["encoding"]=="base64"
        assert packet["compression"]==fmt["compression"]=="zlib"
        assert transport_identity(packet[fmt["source_identity_field"]])==transport_identity(row["source"])
        assert transport_identity(packet[fmt["raw_identity_field"]])==transport_identity(row["object"])
        assert isinstance(packet[fmt["payload_field"]],str)
        encoded=packet[fmt["payload_field"]].encode("ascii")
        match(encoded,literal["encoded_field_identity"],module+" exact packet encoded original")
        compressed=transport_base64(encoded)
        assert base64.b64encode(compressed)==encoded
        match(compressed,literal["compressed"],module+" exact packet compressed original")
        payload=transport_inflate(compressed,row["object"])
    elif kind=="original_json_member_zlib_base64":
        payload=json_member(route,row["object"])
    elif kind=="existing_ordered_raw_base64_parts":
        original=route["complete_transport_literal"]
        assert original["module"]==module and original["encoding"]=="raw-base64"
        assert transport_identity(original["source"])==transport_identity(row["source"])
        assert transport_identity(original["object"])==transport_identity(row["object"])
        assert transport_identity(original["encoded_logical_whole"])==transport_identity(route["logical_encoded_whole"])
        assert len(route["ordered_parts_literal"])==len(original["parts"])
        chunks=[]
        for index,part in enumerate(route["ordered_parts_literal"]):
            retained=original["parts"][index]
            assert part["index"]==retained["index"]==index+1
            assert part["offset_start"]==retained["offset_start"]==sum(len(x) for x in chunks)
            assert part["offset_end"]==retained["offset_end"]==part["offset_start"]+part["bytes"]
            assert transport_identity(part)==transport_identity(retained["pin"])
            chunks.append(acquire(part))
        encoded=b"".join(chunks);match(encoded,route["logical_encoded_whole"],module+" original logical encoded parts")
        payload=transport_base64(encoded)
        assert base64.b64encode(payload)==encoded
    elif kind=="existing_ordered_gzip_base64_parts":
        original=route["complete_transport_literal"]
        assert original["module"]==module and original["encoding"]=="gzip+base64"
        assert transport_identity(original["source"])==transport_identity(row["source"])
        assert transport_identity(original["raw_object"])==transport_identity(row["object"])
        assert transport_identity(original["compressed"])==transport_identity(route["expected_compressed"])
        assert transport_identity(original["encoded_complete"])==transport_identity(route["expected_encoded"])
        assert len(route["literal_parts"])==len(original["literal_parts"])
        chunks=[]
        for index,part in enumerate(route["literal_parts"]):
            retained=original["literal_parts"][index]
            assert {k:v for k,v in part.items() if k!="physical_pin"}==retained
            assert part["index"]==index and part["start"]==sum(len(x) for x in chunks)
            assert transport_identity(part["physical_pin"])==transport_identity(part["pin"])
            data=acquire(part["physical_pin"]);assert part["end"]==part["start"]+len(data);chunks.append(data)
        encoded=b"".join(chunks);match(encoded,route["expected_encoded"],module+" exact original gzip encoded parts")
        compressed=transport_base64(encoded,True);match(compressed,route["expected_compressed"],module+" exact original gzip")
        payload=transport_inflate(compressed,row["object"],True)
    elif kind=="existing_base64_original_object":
        assert module=="P196.Direct196Nongrowth.GrowingZeroLowNineTail"
        assert route["encoding"]=="base64" and route["compression"] is None
        assert route["encoded_identity_fieldset"]==["blob","bytes"] and route["encoded_sha256_present"] is False
        assert transport_identity(route["expected_raw"])==transport_identity(row["object"])
        encoded=acquire(route["carrier"],True)
        payload=transport_base64(encoded)
        assert base64.b64encode(payload)==encoded
    elif kind=="existing_original_log_raw_base64_member":
        assert module=="P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions"
        spec=route["record_selector"]
        assert spec=={"marker":"P196_RAW_EVIDENCE_V1 ","ordinal":32,
          "path":"targets/HDescendantForwardInvariantExclusions/objects/P196/Actual196NongrowthAdjacency/HDescendantForwardInvariantExclusions.olean",
          "opening_kind":"file","chunk_kind":"chunk","first_chunk_index":0,
          "chunk_count":207,"last_chunk_index":206,"closing_kind":"file_end",
          "selected_record_count":209,"encoding":"base64","compression":None}
        records=[]
        for line in acquire(route["carrier"]).decode("utf-8").splitlines():
            at=line.find(spec["marker"])
            if at<0:continue
            record=json.loads(line[at+len(spec["marker"]):])
            if record.get("ordinal")==spec["ordinal"]:records.append(record)
        assert len(records)==spec["selected_record_count"]
        header,last=records[0],records[-1]
        assert header["kind"]==spec["opening_kind"] and header["path"]==spec["path"]
        assert transport_identity(header["pin"])==transport_identity(row["object"])
        assert last["kind"]==spec["closing_kind"] and last["chunks"]==spec["chunk_count"]
        chunks=records[1:-1]
        assert len(chunks)==spec["chunk_count"]
        assert all(c["kind"]==spec["chunk_kind"] and c["ordinal"]==spec["ordinal"]
          and c["index"]==i and isinstance(c["data"],str) for i,c in enumerate(chunks))
        encoded="".join(c["data"] for c in chunks).encode("ascii")
        assert len(encoded)==4*((row["object"]["bytes"]+2)//3)
        payload=transport_base64(encoded)
        assert base64.b64encode(payload)==encoded
        assert sum(c["raw_bytes"] for c in chunks)==len(payload)==row["object"]["bytes"]
    else:
        raise AssertionError("Unselected historical transport kind: "+str(kind))
    match(payload,row["object"],module+" complete unchanged historical object")
    return source,payload,{"module":module,"kind":kind,
      "source_acquisition":source_acquisition,"source_identity":pin(source),
      "object_identity":pin(payload),"transport_steps":steps,
      "historical_qualification":row["qualification"],
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"proof_processes":0}

def restore_original228():
    routes=json.loads(exact(MANIFEST["restoration_routes"]))
    context=json.loads(exact(MANIFEST["source_context"]))
    ready=json.loads(exact(routes["source_restoration_map"]))
    current=json.loads(exact(routes["authority_projection"]))
    owner=json.loads(exact(current["previous_original264_projection"]))
    prior=json.loads(exact(owner["original254_authority"]))
    extra=json.loads(exact(owner["extra10_authority"]))
    bindings=json.loads(exact(MANIFEST["transport_metadata_bindings"]))
    assert routes["schema"]=="P196_C442_ORIGINAL228_CURRENT_ARCHIVE_ROUTES_V1"
    assert routes["rows"]==ready["rows"]==originals and len(originals)==228
    assert PLAN["original_order"]==routes["original_order"]==ready["selected_original_order"]==context["selected_original_order"]==[r["module"] for r in originals]
    assert routes["source_context"]==MANIFEST["source_context"]==bindings["source_context"]==ready["source_context"]
    assert routes["source_restoration_map"]==bindings["source_restoration_map"]==MANIFEST["source_restoration_map"]
    assert bindings["restoration_routes"]==MANIFEST["restoration_routes"]
    assert routes["authority_projection"]==bindings["authority_projection"]==ready["authority_projection"]==context["current_original264_authority"]
    assert current["previous_original264_projection"]==routes["previous_original264_projection"]==bindings["previous_original264_projection"]==ready["previous_original264_projection"]
    assert current["status"]=="ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION"
    assert current["accepted_members"]==[] and current["original_acceptances"]=={}
    assert current["counts"]["new_accepted_modules"]==current["counts"]["new_theorem_endpoints"]==current["counts"]["new_full_explicit_inputs"]==0
    assert current["original264_prefix_count"]==264 and current["provider_nodes"]==owner["provider_nodes"]
    assert current["selected_original_order"]==current["original264_provider_order_literal"]==owner["selected_original_order"]
    assert current["original264_module_members_literal"]==owner["module_members"]
    previous_metadata=dict(owner);del previous_metadata["provider_nodes"],previous_metadata["module_members"]
    assert current["original264_projection_metadata_literal"]==previous_metadata
    assert current["current_restored_original_order"]==PLAN["original_order"]
    assert owner["original254_authority"]==routes["current_original254_projection"]==bindings["current_original254_projection"]==ready["current_original254_projection"]==context["earlier_original254_authority"]
    assert owner["extra10_authority"]==routes["extra_original10_intake"]==bindings["extra_original10_intake"]==ready["extra_original10_intake"]==context["earlier_extra10_authority"]
    assert len(owner["provider_nodes"])==len(owner["module_members"])==len(owner["selected_original_order"])==264
    assert owner["status"]=="ORIGINAL_ACCEPTANCES_ONLY_NO_PROOF_REEXECUTION"
    assert owner["original254_prefix_count"]==254
    assert owner["selected_original_order"]==[n["module"] for n in owner["provider_nodes"]]
    assert owner["provider_nodes"][:254]==prior["provider_nodes"]
    assert owner["module_members"][:254]==owner["original254_module_members_literal"]==prior["module_members"]
    assert owner["selected_original_order"][:254]==owner["original254_provider_order_literal"]==prior["selected_original_order"]
    assert owner["extra10_complete_records_literal"]==ready["extra10_complete_records_literal"]==extra["providers"]
    assert len(extra["providers"])==10 and owner["selected_original_order"][254:]==[r["module"] for r in extra["providers"]]
    assert len(prior["provider_nodes"])==len(prior["module_members"])==254
    assert prior["status"]=="ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION"
    assert prior["original241_prefix_count"]==241
    assert prior["selected_original_order"][241:]==[r["module"] for r in prior["accepted_members"]]
    assert len(prior["accepted_members"])==len(prior["original_acceptances"])==13
    assert prior["counts"]["new_theorem_endpoints"]==35 and prior["counts"]["new_full_explicit_inputs"]==270
    assert ready["original_current13_acceptances_literal"]==owner["current_original13_acceptances_literal"]==prior["original_acceptances"]
    assert owner["current_original13_members_literal"]==prior["accepted_members"]
    assert ready["unselected_global_original36_members_literal"]==[r for r in owner["module_members"] if r["module"] not in PLAN["original_order"]]
    assert len(ready["unselected_global_original36_members_literal"])==36
    for key in ("qualification","historical_qualification","parent_historical_qualification","previous_parent_historical_qualification"):
        assert ready[key]==routes[key]==bindings[key]==current[key]
        if key!="qualification":assert current[key]==owner[key]==prior[key]
    assert ready["extra10_qualification"]==routes["extra10_qualification"]==bindings["extra10_qualification"]==owner["extra10_qualification"]==extra["qualification"]
    assert ready["historical15_qualifications_and_routes_literal"]==owner["original254_historical15_routes_literal"]==prior["current15_historical_routes_literal"]
    assert len(ready["historical15_qualifications_and_routes_literal"])==15
    assert ready["historical_identity_qualification"]==owner["historical_identity_qualification"]==prior["historical_identity_qualification"]
    assert routes["counts"]==bindings["counts"]==ready["counts"]=={
      "originals":228,"source_object_members":456,"archive_originals":228,"historical_originals":0,
      "historical_trace_null":174,"historical_trace_absent":54,
      "source_node_trace_null":65,"source_node_trace_absent":163}
    archives=routes["archives"]
    assert archives==PLAN["original_archives"]==bindings["archives"]==ready["archives"]==[current["archive"]]
    assert routes["archive_member_counts"]==bindings["archive_member_counts"]==ready["archive_member_counts"]=={current["archive"]["id"]:228}
    assert len(archives)==1 and len(archives[0]["parts"])==18
    indices={}
    for archive in archives:
        index=json.loads(exact(archive["file_index"]))
        assert index["source_commit"]==archive["source_commit"] and index["run_id"]==archive["run_id"] and index["attempt"]==archive["attempt"]
        descriptor=json.loads(exact(archive["parts_manifest"]))
        assert descriptor["bytes"]==archive["bytes"] and descriptor["sha256"]==archive["sha256"]
        assert [{**{k:v for k,v in q.items() if k!="blob_sha"},"blob":q["blob_sha"]} for q in descriptor["parts"]]==archive["parts"]
        indices[archive["id"]]=index
    assert routes["current_acceptances"]==bindings["current_acceptances"]==ready["current_acceptances"]=={m:a["pin"] for m,a in prior["original_acceptances"].items()}
    current_archive=current["archive"];acceptance_archive=prior["archive"]
    acceptance_index=json.loads(exact(acceptance_archive["file_index"]))
    assert acceptance_index["source_commit"]==acceptance_archive["source_commit"] and acceptance_index["run_id"]==acceptance_archive["run_id"] and acceptance_index["attempt"]==acceptance_archive["attempt"]
    accepted_by_module={r["module"]:r for r in prior["accepted_members"]}
    selected_current=[m for m in accepted_by_module if m in PLAN["original_order"]]
    global_only=[m for m in accepted_by_module if m not in PLAN["original_order"]]
    assert set(accepted_by_module).isdisjoint(TARGETS)
    assert selected_current==ready["current13_selected_for_restoration"]==context["previous13_selected_for_restoration"] and len(selected_current)==9
    assert global_only==ready["current13_global_only"]==context["previous13_global_only"] and len(global_only)==4
    for module,member in accepted_by_module.items():
        accepted=prior["original_acceptances"][module]
        acceptance=json.loads(exact(accepted["pin"]))
        assert acceptance==accepted["complete_record"] and acceptance["status"]=="passed" and acceptance["module"]==module
        assert acceptance["source_commit"]==acceptance_archive["source_commit"]
        assert acceptance["run_id"]==acceptance_archive["run_id"] and acceptance["attempt"]==acceptance_archive["attempt"]
        assert acceptance["same_object_preserved"] is True
        assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
        assert transport_identity(acceptance["source"])==transport_identity(member["source"])
        assert acceptance["object"]=={k:member["object"][k] for k in ("bytes","sha256")}
        assert acceptance["endpoints"]==member["endpoints"]
        assert acceptance["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
        for kind in ("source","object"):
            assert member[kind]["archive_id"]==acceptance_archive["id"]
            assert transport_identity(acceptance_index["files"][member[kind]["member"]])==transport_identity(member[kind])
    nodes={n["module"]:n for n in context["nodes"]}
    assert len(nodes)==289 and set(PLAN["original_order"]).isdisjoint(TARGETS)
    expected={a["id"]:{} for a in archives};historical=[]
    destinations=set();record_traces=0;node_traces=0;missing_git=[];source_node_missing_git=[]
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
        if "blob" not in row["object"] and "git_blob" not in row["object"]:missing_git.append(module)
        if "blob" not in node["object"] and "git_blob" not in node["object"]:source_node_missing_git.append(module)
        assert row["provider"]==row["original_record_authority"]==routes["authority_projection"]
        member=transport_pointer(current,row["provider_selector"])
        assert member==row["complete_member_record"] and member["module"]==module
        assert transport_pointer(current,row["original_record_selector"])==authority
        oi=route["original_owner_index"]
        assert owner["provider_nodes"][oi]==node and owner["selected_original_order"][oi]==module
        assert transport_pointer(ready,route["ready_map_selector"])==row
        assert route["kind"]=="existing_archive_member" and route["archive_id"]==current_archive["id"]
        if oi>=254:
            supplied=transport_pointer(extra,route["extra_intake_selector"])
            assert supplied==extra["providers"][oi-254] and supplied["module"]==module
            assert row["extra_acceptance_literal"]==supplied["original_acceptance"]
            assert row["extra_transport_literal"]==supplied["original_transport"]
            expected_authority=supplied["original_acceptance"].get("complete_original_gate",supplied["original_acceptance"].get("complete_result"))
            assert authority==expected_authority and "trace" not in authority and "trace" not in node
            assert row["qualification"]==extra["qualification"]
            if row["object_route"]["kind"]=="existing_gzip_base64_file":
                tr=supplied["original_transport"]["complete_row"]
                assert tr["module"]==module and tr["encoding"]==row["object_route"]["encoding"]=="gzip+base64"
                assert row["object_route"]["wire"]==tr["transport"]
                assert transport_identity(tr["source"])==transport_identity(row["source"])
                assert transport_identity(tr["raw_object"])==transport_identity(row["object"])
                assert isinstance(authority["source"],str) and isinstance(authority["object"],str)
            else:
                assert module=="P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions"
                assert row["object_route"]["kind"]=="existing_original_log_raw_base64_member"
                tr=supplied["original_transport"];verified=tr["verified_original_log_route"]
                assert tr["original_route"]["recipe"]=={"kind":"git"}
                assert row["object_route"]["original_extraction_proof"]==verified["pin"]
                assert transport_identity(row["object_route"]["carrier"])==transport_identity(verified["record"]["original_log"])
                assert transport_identity(row["object_route"]["expected_raw_object"])==transport_identity(verified["record"]["object"])
                assert transport_identity(row["object_route"]["original_extractor"])==transport_identity(verified["record"]["helper"])
                assert row["object_route"]["record_selector"]["ordinal"]==verified["record"]["extraction"]["ordinal"]==32
                assert row["object_route"]["record_selector"]["chunk_count"]==verified["record"]["extraction"]["chunks"]==207
        else:
            assert oi<254
        for kind,root,suffix in (("source",SOURCES,".lean"),("object",OBJECTS,".olean")):
            if oi>=254:
                original=transport_identity(transport_pointer(extra,row["original_identity_selectors"][kind]))
            elif module=="P196.Actual196FourteenSourceEighteenOneGrowingModes":
                original=transport_identity(authority["complete_selected_original"][kind])
            elif module in {"P196.Actual196FourteenSourceEighteenOneNongrowing","P196.Actual196FourteenSourceEighteenNongrowingReturn"}:
                assert isinstance(authority[kind],str);original=transport_identity(authority[kind+"_pin"])
            elif module in {"P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Direct196Nongrowth.Earlier000SecondColumn","P196.Direct196Nongrowth.Earlier000TenNineThirdScalar","P196.Direct196Nongrowth.Earlier000TenNineThirdColumn","P196.Direct196Nongrowth.Earlier000TenNineActual196"}:
                original=transport_identity(authority["source" if kind=="source" else "original_object"])
            elif kind=="object" and module in {"P196.Actual196TwoFourteenOuterOneZeroElevenNine","P196.Actual196TwoFourteenOuterOneZeroTwelveFiveExclusion"}:
                original=transport_identity(authority["logical_object"])
            else:original=transport_identity(authority[kind])
            selected=transport_identity(row[kind])
            assert set(selected)=={"blob","bytes","sha256"} and all(selected[k]==v for k,v in original.items())
            assert all(selected[k]==v for k,v in transport_identity(node[kind]).items())
            assert transport_identity(member[kind])==selected
            destination=module_path(root,module,suffix)
            assert destination not in destinations;destinations.add(destination)
            if route["kind"]=="existing_archive_member":
                p=route[kind+"_member"]
                assert p==row[kind]==member[kind] and p["archive_id"]==current_archive["id"]
                member_name=p["member"]
                assert relative(member_name)==Path("target-work")/("sources" if kind=="source" else "objects")/Path(*module.split(".")).with_suffix(suffix)
                assert transport_identity(indices[current_archive["id"]]["files"][member_name])==selected
                assert member_name not in expected[current_archive["id"]]
                expected[current_archive["id"]][member_name]=(row,kind,p,destination)
    assert len(destinations)==456 and sum(len(v) for v in expected.values())==456 and len(historical)==0
    assert record_traces==174 and node_traces==65
    assert missing_git==routes["historical_object_git_absent"]==bindings["historical_object_git_absent"]==[]
    assert source_node_missing_git==routes["source_node_object_git_absent"]==bindings["source_node_object_git_absent"]==["P196.Direct196Nongrowth.Earlier000SecondColumn","P196.Direct196Nongrowth.Earlier000TenNineThirdScalar","P196.Direct196Nongrowth.Earlier000TenNineThirdColumn","P196.Direct196Nongrowth.Earlier000TenNineActual196"]
    assert not WORK.exists() and not WORK.is_symlink(),"Fresh exact original228 workspace required"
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
    for row in historical:
        source,payload,receipt=acquire_historical_original(row)
        write_original(module_path(SOURCES,row["module"],".lean"),source,row["source"],row["module"]+" original source")
        write_original(module_path(OBJECTS,row["module"],".olean"),payload,row["object"],row["module"]+" original object")
        transport.append(receipt)
    assert set(SOURCES.rglob("*.lean"))=={module_path(SOURCES,r["module"],".lean") for r in originals}
    assert set(OBJECTS.rglob("*.olean"))=={module_path(OBJECTS,r["module"],".olean") for r in originals}
    assert not any(p.is_symlink() for p in WORK.rglob("*")) and not list(WORK.rglob("*.trace"))
    save("original-transport-restoration.json",{"status":"passed","selected_original_count":228,
      "source_object_members":456,"retained_trace_members":0,"historical_trace_null":174,
      "historical_trace_absent":54,"source_node_trace_null":65,"source_node_trace_absent":163,
      "historical_object_git_absent":missing_git,"historical_object_git_absent_scope":"SELECTED_TRANSPORT_ROW_OBJECTS",
      "source_node_object_git_absent":source_node_missing_git,"source_node_object_git_absent_scope":"LITERAL_FROZEN_CONTEXT_NODE_OBJECTS",
      "routes":routes,"transport":transport,"archive_member_counts":routes["archive_member_counts"],
      "archive_original_count":228,"historical_original_count":0,
      "authority_projection":routes["authority_projection"],"source_restoration_map":routes["source_restoration_map"],
      "accepted_original_records_unchanged":True,"complete_original264_authority_retained":True,
      "complete_original254_authority_retained":True,"current_original_acceptance_count":0,
      "previous_thirteen_original_acceptances_preserved":True,"previous_thirteen_selected_for_restoration":9,
      "previous_thirteen_global_only":4,"extra_ten_original_qualifications_preserved":True,
      "inherited_cross_run_qualifications_preserved":True,"historical_gate_qualification_preserved":True,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"proof_processes":0})
