#!/usr/bin/env python3
"""Exact original156 transport adapter. Only the owning native intake may call them."""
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

def restore_original156():
    routes=json.loads(exact(MANIFEST["restoration_routes"]))
    context=json.loads(exact(MANIFEST["source_context"]))
    historical=json.loads(exact(routes["original_source_context"]))
    owner=json.loads(exact(routes["authority_projection"]))
    parent=json.loads(exact(routes["parent_original155_projection"]))
    bindings=json.loads(exact(MANIFEST["transport_metadata_bindings"]))
    target="P196.Direct196Nongrowth.COneNineEightSixFourteenSeven"
    assert routes["rows"]==originals and len(originals)==156
    assert PLAN["original_order"]==routes["original_order"]==[r["module"] for r in originals]
    assert routes["context"]==MANIFEST["source_context"]==bindings["source_context"]
    for key in ("authority_projection","parent_original155_projection","original_source_context"):
        assert bindings[key]==routes[key]
    assert bindings["count"]==156 and bindings["source_object_identities"]==312
    assert bindings["archive_original_count"]==156 and bindings["special_original_count"]==0
    assert bindings["archive_only"] is True and bindings["special_carriers_selected"] is False
    assert bindings["raw_api_original_object_routes_selected"] is False
    assert len(context["nodes"])==170 and len({n["module"] for n in context["nodes"]})==170
    assert owner["status"]=="ORIGINAL_RECEIPT_IDENTITIES_ONLY_RESTORE_WITHOUT_REEXECUTION"
    assert len(parent["module_members"])==len(parent["selected_original_order"])==155
    assert len(owner["module_members"])==len(owner["selected_original_order"])==156
    assert owner["selected_original_order"]==parent["selected_original_order"]+[target]
    assert owner["selected_original_order"]==PLAN["original_order"]
    assert owner["historical_original155_members"]==parent["module_members"]==owner["module_members"][:155]
    assert owner["historical_original147_nodes"]==parent["historical_original147_nodes"]==historical["nodes"][:147]
    assert context["nodes"][:147]==parent["historical_original147_nodes"]
    assert owner["historical_accepted_eight_nodes"]==parent["accepted_members"]
    assert owner["historical_original155_nodes"]==parent["historical_original147_nodes"]+parent["accepted_members"]
    assert owner["accepted_members"]==[owner["module_members"][155]]
    assert set(owner["original_acceptances"])=={target}
    assert context["nodes"][155]==owner["new_original_node"]
    assert owner["counts"]["new_accepted_modules"]==1
    assert owner["counts"]["new_theorem_endpoints"]==2 and owner["counts"]["new_full_explicit_inputs"]==14
    assert len(parent["accepted_members"])==len(parent["original_acceptances"])==8
    assert parent["counts"]["new_theorem_endpoints"]==13 and parent["counts"]["new_full_explicit_inputs"]==102
    assert context["historical_qualification"]==historical["historical_qualification"]
    assert context["extra_original_qualification"]==historical["extra_original_qualification"]
    assert context["one_six_reuse"]==historical["one_six_reuse"]
    assert context["current_original147_qualification"]==historical["current_original147_qualification"]
    assert context["current_original155_qualification"]==parent["qualification"]
    assert context["current_EightSeven_cross_run_qualification"]==owner["qualification"]==routes["qualification"]
    assert routes["archives"]==[parent["archive"]]
    archive=parent["archive"]
    assert bindings["archive"]==archive
    assert archive["id"]=="c421-residual-nineteen-original-run52863938636-1"
    assert archive["source_commit"]=="3a85433432b0ad7d24180cc6559ba39b16bbe3a4"
    assert archive["evidence_commit"]=="0962b8a9e99620cdd248d83422e857375c2e04ea"
    assert archive["run_id"]=="52863938636" and archive["attempt"]=="1"
    assert archive["bytes"]==43591484 and len(archive["parts"])==11
    assert archive["sha256"]=="cbeca8ab039c1a6bffa172ababfaa1be672546a39b6c1996fb60be84aabcd13c"
    index=json.loads(exact(archive["file_index"]))
    assert index["source_commit"]==archive["source_commit"]
    assert index["run_id"]==archive["run_id"] and index["attempt"]==archive["attempt"]
    descriptor=json.loads(exact(archive["parts_manifest"]))
    assert descriptor["bytes"]==archive["bytes"] and descriptor["sha256"]==archive["sha256"]
    assert [{**{k:v for k,v in q.items() if k!="blob_sha"},"blob":q["blob_sha"]} for q in descriptor["parts"]]==archive["parts"]
    current_index=json.loads(exact(owner["archive"]["file_index"]))
    assert current_index["source_commit"]==owner["source_run"]["source_commit"]
    assert current_index["run_id"]==owner["source_run"]["run_id"] and current_index["attempt"]==owner["source_run"]["attempt"]
    adoption=owner["original_acceptances"][target]
    assert routes["cross_run_admission"]==bindings["cross_run_admission"]==adoption["pin"]
    admitted=json.loads(exact(adoption["pin"]))
    assert admitted==adoption["record"]
    assert admitted["status"]=="passed" and admitted["module"]==target
    assert admitted["verification_scope"]=="AUDIT_ONLY_CROSS_RUN_COMPLETION"
    assert admitted["source_commit"]==owner["source_run"]["source_commit"]
    assert admitted["run_id"]==owner["source_run"]["run_id"] and admitted["attempt"]==owner["source_run"]["attempt"]
    assert admitted["source_compilations"]==admitted["official_replay_invocations"]==0
    assert admitted["new_audit_invocations"]==1 and admitted["same_original_object_preserved"] is True
    assert admitted["endpoint_count"]==2 and admitted["full_explicit_inputs"]==14
    assert admitted["accepted_dependency_rebuilds"]==admitted["accepted_dependency_replays"]==0
    assert admitted["imported_audit_source"]["blob"]=="8af88765fa79a425e88f49955ce75efdaa45b3f5"
    original_evidence=admitted["original_proof_stage_evidence"]
    assert original_evidence["source_commit"]==archive["source_commit"]
    assert original_evidence["evidence_commit"]==archive["evidence_commit"]
    assert original_evidence["run_id"]==archive["run_id"] and original_evidence["attempt"]==archive["attempt"]
    assert original_evidence["complete_original_acceptance"] is False
    assert original_evidence["same_object_post_replay_check_reached"] is True
    assert original_evidence["final_original_post_audit_check_reached"] is False
    assert original_evidence["original_state"]["quarantine_status"]=="COMPLETE"
    assert original_evidence["original_state"]["complete_acceptance_available_for_import"] is False
    assert admitted["original_object"]["member"]=="failed-target-artifacts/COneNineEightSixFourteenSeven/target.olean"
    assert admitted["original_object"]["blob"]=="58d51f1b9dffd05b75e2d8e9a18cd166c25bb187"
    assert admitted["original_object"]["bytes"]==711048
    assert admitted["original_object"]["sha256"]=="074431ab2a29b4c41771ab420a0105b963f3ce8f905144dad68d00c83b7c0103"
    nodes={n["module"]:n for n in context["nodes"]}
    expected={};destinations=set();trace_present=0;node_trace_present=0;missing_git=[]
    for i,row in enumerate(originals):
        module=row["module"];node=nodes[module];route=row["route"]
        assert row["literal_context_selector"]=="/nodes/"+str(i)
        assert transport_pointer(context,row["literal_context_selector"])==node
        assert context["original_source_selectors"][module]==row["literal_context_selector"]
        assert node["imports"]==row["imports"]
        assert row["original_record_authority"]==routes["authority_projection"]
        if i<147:
            assert node==parent["historical_original147_nodes"][i]
            selector="/historical_original147_nodes/"+str(i)+"/original_record"
        elif i<155:
            selector="/historical_accepted_eight_nodes/"+str(i-147)
            assert node["original_record"]==parent["accepted_members"][i-147]
            assert node["source"]==node["original_record"]["source"] and node["object"]==node["original_record"]["object"]
            assert node["trace"] is None
        else:
            assert module==target and node==owner["new_original_node"]
            selector="/new_original_node/original_record"
        assert row["original_record_selector"]==selector
        authority=transport_pointer(owner,selector)
        assert authority==node["original_record"]
        if 147<=i<155:
            old_adoption=parent["original_acceptances"][module]
            assert old_adoption["pin"]==authority["acceptance"]
            receipt=json.loads(exact(old_adoption["pin"]))
            assert receipt==old_adoption["complete_record"]
            assert receipt["status"]=="passed" and receipt["module"]==module
            assert receipt["source_commit"]==archive["source_commit"]
            assert receipt["run_id"]==archive["run_id"] and receipt["attempt"]==archive["attempt"]
            assert transport_identity(receipt["source"])==transport_identity(node["source"])
            assert receipt["object"]=={k:node["object"][k] for k in ("bytes","sha256")}
            assert receipt["endpoints"]==authority["endpoints"]
            assert receipt["same_object_preserved"] is True
            assert receipt["accepted_dependency_rebuilds"]==receipt["accepted_dependency_replays"]==0
            assert receipt["imported_audit_source"]==authority["imported_audit"]
        if i==155:
            assert authority["acceptance"]==adoption["pin"]
            assert authority["endpoints"]==admitted["endpoints"]
            assert authority["observed_axioms"]==admitted["observed_axioms"]
            assert authority["original_proof_stage_evidence"]==admitted["original_proof_stage_evidence"]
            assert authority["actual_new_stage_receipts"]==admitted["actual_new_stage_receipts"]
            assert authority["verification_scope"]==admitted["verification_scope"]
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
            assert p==row[kind] and p["archive_id"]==archive["id"]
            member_name=p["member"]
            if i<155:
                assert p==member[kind]
                assert relative(member_name)==Path("target-work")/("sources" if kind=="source" else "objects")/Path(*module.split(".")).with_suffix(suffix)
            else:
                assert row["cross_run_admission"]==adoption["pin"]
                assert member[kind]["archive_id"]==owner["archive"]["id"]
                current_name="stage-qualified-work/"+("sources/" if kind=="source" else "objects/")+module.replace(".","/")+suffix
                assert member[kind]["member"]==current_name
                assert transport_identity(current_index["files"][current_name])==selected
                if kind=="source":
                    assert member_name=="target-work/sources/P196/Direct196Nongrowth/COneNineEightSixFourteenSeven.lean"
                    assert transport_identity(admitted["source"])==selected
                else:
                    assert member_name==admitted["original_object"]["member"]
                    assert transport_identity(admitted["original_object"])==selected
                    assert admitted["object"]==selected
            assert transport_identity(index["files"][member_name])==selected
            assert member_name not in expected
            expected[member_name]=(row,kind,p,destination)
    assert len(expected)==len(destinations)==312 and len(bindings["rows"])==156
    assert missing_git==routes["historical_object_git_absent"]==bindings["historical_object_git_absent"] and len(missing_git)==4
    assert routes["route_counts"]=={"existing_archive_member":156}
    assert routes["archive_member_counts"]=={archive["id"]:156}
    assert trace_present==routes["historical_trace_null"]==136 and routes["historical_trace_absent"]==20
    assert node_trace_present==routes["source_node_trace_null"]==27 and routes["source_node_trace_absent"]==129
    assert not WORK.exists() and not WORK.is_symlink(),"Fresh exact original156 workspace required"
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
    save("original-transport-restoration.json",{"status":"passed","selected_original_count":156,
      "source_object_members":312,"retained_trace_members":0,"historical_trace_null":136,
      "historical_trace_absent":20,"source_node_trace_null":27,"source_node_trace_absent":129,
      "historical_object_git_absent":missing_git,
      "routes":routes,"transport":transport,"archive_member_counts":routes["archive_member_counts"],
      "authority_projection":routes["authority_projection"],
      "parent_original155_projection":routes["parent_original155_projection"],
      "original_source_context":routes["original_source_context"],"accepted_original_records_unchanged":True,
      "cross_run_admission":adoption["pin"],"newly_admitted_object_restored_from_same_original_bytes":True,
      "special_original_carriers_selected":False,"raw_original_object_api_routes_selected":False,
      "historical_gate_qualification_preserved":True,"accepted_dependency_rebuilds":0,
      "accepted_dependency_replays":0,"proof_processes":0})
