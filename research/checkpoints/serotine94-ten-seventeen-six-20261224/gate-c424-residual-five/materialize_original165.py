#!/usr/bin/env python3
"""Exact original165 transport adapter. Only the owning native intake may call them."""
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

def restore_original165():
    routes=json.loads(exact(MANIFEST["restoration_routes"]))
    context=json.loads(exact(MANIFEST["source_context"]))
    historical=json.loads(exact(routes["original_source_context"]))
    historical_plan=json.loads(exact(routes["original_input_plan"]))
    owner=json.loads(exact(routes["authority_projection"]))
    parent=json.loads(exact(routes["parent_original156_projection"]))
    bindings=json.loads(exact(MANIFEST["transport_metadata_bindings"]))
    assert routes["rows"]==originals and len(originals)==165
    assert PLAN["original_order"]==routes["original_order"]==[r["module"] for r in originals]
    assert routes["context"]==MANIFEST["source_context"]==bindings["source_context"]
    for key in ("authority_projection","parent_original156_projection","original_source_context","original_input_plan"):
        assert bindings[key]==routes[key]
    assert bindings["count"]==165 and bindings["source_object_identities"]==330
    assert bindings["archive_original_count"]==165 and bindings["special_original_count"]==0
    assert bindings["archive_only"] is True and bindings["special_carriers_selected"] is False
    assert bindings["raw_api_original_object_routes_selected"] is False
    assert len(context["nodes"])==170 and len({n["module"] for n in context["nodes"]})==170
    assert owner["status"]=="ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION"
    assert len(parent["module_members"])==len(parent["selected_original_order"])==156
    assert len(owner["module_members"])==len(owner["selected_original_order"])==165
    assert owner["previous_original156_projection"]==routes["parent_original156_projection"]
    assert owner["original156_source_context"]==routes["original_source_context"]
    assert owner["selected_original_order"]==parent["selected_original_order"]+[r["module"] for r in owner["accepted_members"]]
    assert owner["selected_original_order"]==PLAN["original_order"]
    assert owner["historical_original156_nodes"]==historical["nodes"][:156]==context["nodes"][:156]
    assert owner["historical_original156_members"]==historical_plan["accepted_members"]
    assert len(owner["accepted_members"])==len(owner["original_acceptances"])==9
    assert owner["counts"]["new_theorem_endpoints"]==22 and owner["counts"]["new_full_explicit_inputs"]==125
    assert owner["counts"]["restored_original_members"]==165
    assert context["historical_qualification"]==historical["historical_qualification"]
    assert context["extra_original_qualification"]==historical["extra_original_qualification"]
    assert context["one_six_reuse"]==historical["one_six_reuse"]
    assert context["current_original147_qualification"]==historical["current_original147_qualification"]
    assert context["current_original155_qualification"]==historical["current_original155_qualification"]
    assert context["current_EightSeven_cross_run_qualification"]==historical["current_EightSeven_cross_run_qualification"]==parent["qualification"]
    assert context["current_original165_qualification"]==owner["qualification"]==routes["qualification"]
    inherited={**parent["inherited_original_acceptances"],**parent["original_acceptances"]}
    assert owner["inherited_original_acceptances"]=={m:r for m,r in inherited.items() if m in parent["selected_original_order"]}
    archive=owner["archive"]
    assert routes["archives"]==[archive] and bindings["archive"]==archive
    assert archive["id"]=="c423-residual-fourteen-original-run52872299905-1"
    assert archive["source_commit"]=="ce13be9ef5f2114fd8b853e047a9864ee7265405"
    assert archive["evidence_commit"]=="73e82b1e9f3b61c4e9f3009e45eed7a5d97dbd55"
    assert archive["run_id"]=="52872299905" and archive["attempt"]=="1"
    assert archive["bytes"]==44911584 and len(archive["parts"])==11
    assert archive["sha256"]=="5e2bb46b0897b1d1bdad23384b011918ffd277300df295802be2573817561384"
    index=json.loads(exact(archive["file_index"]))
    assert index["source_commit"]==archive["source_commit"]
    assert index["run_id"]==archive["run_id"] and index["attempt"]==archive["attempt"]
    descriptor=json.loads(exact(archive["parts_manifest"]))
    assert descriptor["bytes"]==archive["bytes"] and descriptor["sha256"]==archive["sha256"]
    assert [{**{k:v for k,v in q.items() if k!="blob_sha"},"blob":q["blob_sha"]} for q in descriptor["parts"]]==archive["parts"]
    nodes={n["module"]:n for n in context["nodes"]}
    expected={};destinations=set();trace_present=0;node_trace_present=0;missing_git=[]
    for i,row in enumerate(originals):
        module=row["module"];node=nodes[module];route=row["route"]
        assert row["literal_context_selector"]=="/nodes/"+str(i)
        assert transport_pointer(context,row["literal_context_selector"])==node
        assert context["original_source_selectors"][module]==row["literal_context_selector"]
        assert node["imports"]==row["imports"]
        assert row["original_record_authority"]==routes["authority_projection"]
        if i<156:
            assert node==owner["historical_original156_nodes"][i]
            selector="/historical_original156_nodes/"+str(i)+"/original_record"
        else:
            selector="/accepted_members/"+str(i-156)
            assert node["original_record"]==owner["accepted_members"][i-156]
            assert node["source"]==node["original_record"]["source"] and node["object"]==node["original_record"]["object"]
            assert node["trace"] is None
        assert row["original_record_selector"]==selector
        authority=transport_pointer(owner,selector)
        assert authority==node["original_record"]
        if i>=156:
            adoption=owner["original_acceptances"][module]
            assert adoption["pin"]==authority["acceptance"]
            receipt=json.loads(exact(adoption["pin"]))
            assert receipt==adoption["complete_record"]
            assert receipt["status"]=="passed" and receipt["module"]==module
            assert receipt["source_commit"]==archive["source_commit"]
            assert receipt["run_id"]==archive["run_id"] and receipt["attempt"]==archive["attempt"]
            assert transport_identity(receipt["source"])==transport_identity(node["source"])
            assert receipt["object"]=={k:node["object"][k] for k in ("bytes","sha256")}
            assert receipt["endpoints"]==authority["endpoints"]
            assert receipt["same_object_preserved"] is True
            assert receipt["accepted_dependency_rebuilds"]==receipt["accepted_dependency_replays"]==0
            assert receipt["imported_audit_source"]==authority["imported_audit"]
            assert receipt["actual_stage_receipts"]==authority["actual_stage_receipts"]
            assert receipt["observed_axioms"]==authority["observed_axioms"]
        assert row["trace_field_present"]==("trace" in authority)
        if row["trace_field_present"]:
            trace_present+=1
            assert row["trace_field_value"]==authority["trace"] and authority["trace"] is None
        else:assert "trace_field_value" not in row
        assert row["source_node_trace_field_present"]==("trace" in node)
        if row["source_node_trace_field_present"]:
            node_trace_present+=1
            assert row["source_node_trace_field_value"]==node["trace"] and node["trace"] is None
        else:assert "source_node_trace_field_value" not in row
        binding={k:row[k] for k in ("module","literal_context_selector","provider","provider_selector","original_record_authority","original_record_selector")}
        assert bindings["rows"][i]==binding
        assert row["provider"]==routes["authority_projection"]
        assert row["provider_selector"]=="/module_members/"+str(i)
        member=transport_pointer(owner,row["provider_selector"])
        assert row["complete_member_record"]==member and member["module"]==module
        assert node["imports"]==owner["imports"][module]
        assert ("trace" in member)==row["trace_field_present"]
        if "trace" in member:assert member["trace"] is None
        assert route["kind"]=="existing_archive_member" and route["archive_id"]==archive["id"]
        if "blob" not in node["object"] and "git_blob" not in node["object"]:missing_git.append(module)
        for kind,root,suffix in (("source",SOURCES,".lean"),("object",OBJECTS,".olean")):
            if module=="P196.Actual196FourteenSourceEighteenOneGrowingModes":
                original=transport_identity(authority["complete_selected_original"][kind])
            elif module in {
              "P196.Actual196FourteenSourceEighteenOneNongrowing",
              "P196.Actual196FourteenSourceEighteenNongrowingReturn"}:
                assert isinstance(authority[kind],str) and isinstance(authority[kind+"_pin"],dict)
                original=transport_identity(authority[kind+"_pin"])
            elif 133<=i<138:
                original=transport_identity(authority["source" if kind=="source" else "original_object"])
            else:original=transport_identity(authority[kind])
            selected=transport_identity(row[kind])
            assert {"blob","bytes","sha256"}==set(selected)
            assert all(selected[k]==v for k,v in original.items())
            historical_identity=transport_identity(node[kind])
            assert all(selected[k]==v for k,v in historical_identity.items())
            assert transport_identity(member[kind])==selected
            destination=module_path(root,module,suffix)
            assert destination not in destinations
            destinations.add(destination)
            p=route[kind+"_member"]
            assert p==row[kind]==member[kind] and p["archive_id"]==archive["id"]
            member_name=p["member"]
            assert relative(member_name)==Path("target-work")/("sources" if kind=="source" else "objects")/Path(*module.split(".")).with_suffix(suffix)
            assert transport_identity(index["files"][member_name])==selected
            assert member_name not in expected
            expected[member_name]=(row,kind,p,destination)
    assert len(expected)==len(destinations)==330 and len(bindings["rows"])==165
    assert missing_git==routes["historical_object_git_absent"]==bindings["historical_object_git_absent"] and len(missing_git)==4
    assert routes["route_counts"]=={"existing_archive_member":165}
    assert routes["archive_member_counts"]=={archive["id"]:165}
    assert trace_present==routes["historical_trace_null"]==145 and routes["historical_trace_absent"]==20
    assert node_trace_present==routes["source_node_trace_null"]==36 and routes["source_node_trace_absent"]==129
    assert not WORK.exists() and not WORK.is_symlink(),"Fresh exact original165 workspace required"
    WORK.mkdir(parents=True)
    def write_original(destination,payload,p,label):
        assert not destination.exists() and not destination.is_symlink(),label
        match(payload,p,label)
        destination.parent.mkdir(parents=True,exist_ok=True)
        destination.write_bytes(payload);destination.chmod(0o444)
    chunks=[];parts=[]
    for i,p in enumerate(archive["parts"]):
        assert p["index"]==i and p["offset"]==sum(len(c) for c in chunks)
        data,acquisition=acquire_original_carrier(p);chunks.append(data)
        parts.append({"pin":p,"route":acquisition,"observed":pin(data)})
    data=b"".join(chunks);match(data,archive,"whole selected original archive")
    selected=set();seen=set()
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
    transport=[{"kind":"existing_archive_member","archive":archive,"parts":parts,
      "observed":{"bytes":len(data),"sha256":sha(data)},"selected_members":sorted(selected)}]
    del data,chunks
    assert set(SOURCES.rglob("*.lean"))=={module_path(SOURCES,r["module"],".lean") for r in originals}
    assert set(OBJECTS.rglob("*.olean"))=={module_path(OBJECTS,r["module"],".olean") for r in originals}
    assert not any(p.is_symlink() for p in WORK.rglob("*")) and not list(WORK.rglob("*.trace"))
    save("original-transport-restoration.json",{"status":"passed","selected_original_count":165,
      "source_object_members":330,"retained_trace_members":0,"historical_trace_null":145,
      "historical_trace_absent":20,"source_node_trace_null":36,"source_node_trace_absent":129,
      "historical_object_git_absent":missing_git,
      "routes":routes,"transport":transport,"archive_member_counts":routes["archive_member_counts"],
      "authority_projection":routes["authority_projection"],
      "parent_original156_projection":routes["parent_original156_projection"],
      "original_source_context":routes["original_source_context"],"accepted_original_records_unchanged":True,
      "current_nine_original_acceptances_retained":True,"inherited_cross_run_qualifications_preserved":True,
      "special_original_carriers_selected":False,"raw_original_object_api_routes_selected":False,
      "historical_gate_qualification_preserved":True,"accepted_dependency_rebuilds":0,
      "accepted_dependency_replays":0,"proof_processes":0})
