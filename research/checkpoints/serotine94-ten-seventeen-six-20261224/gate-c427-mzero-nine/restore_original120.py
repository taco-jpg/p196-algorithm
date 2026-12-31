#!/usr/bin/env python3
"""Exact minimal original120 transport adapter from two published original archives."""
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

def restore_original120():
    routes=json.loads(exact(MANIFEST["restoration_routes"]))
    context=json.loads(exact(MANIFEST["source_context"]))
    owner=json.loads(exact(routes["authority_projection"]))
    parent=json.loads(exact(routes["parent_original167_projection"]))
    bindings=json.loads(exact(MANIFEST["transport_metadata_bindings"]))
    assert routes["rows"]==originals and len(originals)==120
    assert PLAN["original_order"]==routes["original_order"]==[r["module"] for r in originals]
    assert routes["context"]==MANIFEST["source_context"]==bindings["source_context"]
    for key in ("authority_projection","parent_original167_projection"):
        assert bindings[key]==routes[key]
    assert bindings["count"]==120 and bindings["source_object_identities"]==240
    assert bindings["archive_original_count"]==120 and bindings["special_original_count"]==0
    assert bindings["archive_only"] is True and bindings["special_carriers_selected"] is False
    assert bindings["raw_api_original_object_routes_selected"] is False
    assert len(context["nodes"])==129 and len({n["module"] for n in context["nodes"]})==129
    assert owner["schema"]=="R94_C425_MINIMAL111_GLOBAL167_MULTIARCHIVE_RESTORE_ONLY_PROJECTION_V1"
    assert owner["status"]=="ACTUAL_ORIGINAL_OBJECTS_ONLY_NO_PROOF_REEXECUTION"
    assert len(parent["module_members"])==len(parent["selected_original_order"])==167
    assert len(owner["module_members"])==len(owner["selected_original_order"])==168
    assert owner["previous_original167_projection"]==routes["parent_original167_projection"]
    assert owner["selected_original_order"]==parent["selected_original_order"]+[r["module"] for r in owner["accepted_members"]]
    assert owner["historical_original167_members"]==parent["module_members"]
    assert owner["historical_original165_nodes"]==parent["historical_original165_nodes"]
    assert len(owner["historical_original167_nodes"])==167
    assert owner["historical_original167_nodes"][:165]==parent["historical_original165_nodes"]
    assert owner["provider_nodes"][:167]==owner["historical_original167_nodes"]
    assert len(owner["provider_nodes"])==168
    assert [n["module"] for n in owner["provider_nodes"]]==owner["selected_original_order"]
    assert len(owner["accepted_members"])==len(owner["original_acceptances"])==1
    assert owner["counts"]["new_theorem_endpoints"]==1 and owner["counts"]["new_full_explicit_inputs"]==8
    assert owner["counts"]["restored_original_members"]==168
    assert owner["counts"]["actual_current_restored_original_members"]==111
    assert owner["counts"]["retained_unselected_prior_members"]==56
    assert owner["counts"]["actual_current_indexed_identities"]==224
    assert owner["counts"]["preserved_prior_custody_identities"]==112
    assert len(owner["current_restored_original_order"])==111
    assert owner["retained_unselected_original56_members"]==[
        r for r in parent["module_members"] if r["module"] not in owner["current_restored_original_order"]]
    assert owner["inherited_original_acceptances"]=={
        **parent["inherited_original_acceptances"],**parent["original_acceptances"]}
    assert context["current_original168_qualification"]==owner["qualification"]==routes["qualification"]
    assert context["current_original168_parent_historical_qualification"]==owner["parent_historical_qualification"]==routes["parent_historical_qualification"]
    assert context["current_original168_previous_parent_historical_qualification"]==owner["previous_parent_historical_qualification"]
    assert context["current_original168_historical_qualification"]==owner["historical_qualification"]
    assert set(PLAN["original_order"]).issubset(owner["selected_original_order"])
    archives=owner["archives"]
    assert len(archives)==2 and archives==[parent["archive"],owner["archive"]]
    assert routes["archives"]==archives==PLAN["original_archives"]==bindings["archives"]
    assert [a["id"] for a in archives]==[
        "c424-residual-five-original-run52878264422-1","c425-mzero-five-original-run52883672518-1"]
    assert [a["bytes"] for a in archives]==[45411144,25885885]
    assert [len(a["parts"]) for a in archives]==[11,7]
    assert [a["sha256"] for a in archives]==[
        "7ab98ec5d1247a45583657d52045db8418580baf529189388152587a9aa53cf3",
        "a24e377ee87a8f72061e517f725cbbc037a1015c67d49aed6ce0225b00209a88"]
    assert [a["source_commit"] for a in archives]==[
        "4950874ef3c06134ddf38e359b0326cc696146f3","78b819e219314448d7e11add6ae312a1c6f880ce"]
    assert [a["evidence_commit"] for a in archives]==[
        "0fc6dfb06d3513a293ffd79edf82754313c5219b","bb9305f4818eefc31f577f9dfb19f98f1028d1d1"]
    assert [a["run_id"] for a in archives]==["52878264422","52883672518"]
    assert all(a["attempt"]=="1" for a in archives)
    assert owner["archive_original_counts"]=={archives[0]["id"]:56,archives[1]["id"]:112}
    assert routes["archive_member_counts"]=={archives[0]["id"]:8,archives[1]["id"]:112}
    assert bindings["archive_member_counts"]==routes["archive_member_counts"]
    archive_by_id={a["id"]:a for a in archives};indices={}
    for archive in archives:
        index=json.loads(exact(archive["file_index"]))
        assert index["source_commit"]==archive["source_commit"]
        assert index["run_id"]==archive["run_id"] and index["attempt"]==archive["attempt"]
        descriptor=json.loads(exact(archive["parts_manifest"]))
        assert descriptor["bytes"]==archive["bytes"] and descriptor["sha256"]==archive["sha256"]
        assert [{**{k:v for k,v in q.items() if k!="blob_sha"},"blob":q["blob_sha"]} for q in descriptor["parts"]]==archive["parts"]
        indices[archive["id"]]=index
    accepted_module="P196.Direct196Nongrowth.COneNineFiveFourteenElevenTwoHigh"
    assert owner["accepted_members"][0]["module"]==accepted_module
    accepted=owner["original_acceptances"][accepted_module]
    assert bindings["current_acceptance"]==routes["current_acceptance"]==accepted["pin"]
    acceptance=json.loads(exact(accepted["pin"]))
    assert accepted["complete_record"]==acceptance
    assert acceptance["status"]=="passed" and acceptance["module"]==accepted_module
    assert acceptance["source_commit"]==archives[1]["source_commit"]
    assert acceptance["run_id"]==archives[1]["run_id"] and acceptance["attempt"]=="1"
    assert acceptance["same_object_preserved"] is True
    assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
    assert acceptance["source"]["blob"]=="3d9160fedd2d8671c752afe93653232f736ad92f"
    assert acceptance["object"]["bytes"]==780776
    assert acceptance["object"]["sha256"]=="b7fd3abe708c0404e15bb7b4e1989a2bb1feaa1c015794dc073e9569b9f4088c"
    assert owner["accepted_members"][0]["object"]["blob"]=="684d065516108806c01ff33ef89a571abba06f35"
    assert acceptance["endpoints"]==[
        "Direct196Nongrowth.COneNineFiveFourteenElevenTwoHigh.actual_five_fourteen_eleven_two_high_impossible"]
    assert acceptance["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    nodes={n["module"]:n for n in context["nodes"]}
    expected={a["id"]:{} for a in archives}
    destinations=set();trace_present=0;node_trace_present=0;missing_git=[];owner_indices=set()
    for i,row in enumerate(originals):
        module=row["module"];node=nodes[module];route=row["route"];owner_i=row["original_owner_index"]
        assert isinstance(owner_i,int) and 0<=owner_i<168 and owner_i not in owner_indices
        owner_indices.add(owner_i)
        assert owner["selected_original_order"][owner_i]==module
        assert context["original_owner_indices"][module]==owner_i
        assert row["literal_context_selector"]=="/nodes/"+str(i)
        assert transport_pointer(context,row["literal_context_selector"])==node
        assert context["original_source_selectors"][module]==row["literal_context_selector"]
        assert node["imports"]==row["imports"]==owner["imports"][module]
        assert node==owner["provider_nodes"][owner_i]
        assert row["original_record_authority"]==routes["authority_projection"]
        selector="/provider_nodes/"+str(owner_i)+"/original_record"
        assert row["original_record_selector"]==selector
        authority=transport_pointer(owner,selector)
        assert authority==node["original_record"]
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
        binding={k:row[k] for k in ("module","literal_context_selector","original_owner_index","provider","provider_selector","original_record_authority","original_record_selector")}
        assert bindings["rows"][i]==binding
        assert row["provider"]==routes["authority_projection"]
        assert row["provider_selector"]=="/module_members/"+str(owner_i)
        member=transport_pointer(owner,row["provider_selector"])
        assert row["complete_member_record"]==member and member["module"]==module
        assert ("trace" in member)==row["trace_field_present"]
        if "trace" in member:assert member["trace"] is None
        archive_id=route["archive_id"]
        assert route["kind"]=="existing_archive_member" and archive_id in archive_by_id
        assert member["source"]["archive_id"]==member["object"]["archive_id"]==archive_id
        if "blob" not in node["object"] and "git_blob" not in node["object"]:missing_git.append(module)
        if module==accepted_module:
            assert authority==owner["accepted_members"][0]
            assert node["native_acceptance"]=="ORIGINAL_COMPLETE_THREE_STAGE_ACCEPTANCE"
            assert node["origin"]["kind"]=="ACTUAL_CURRENT_COMPLETE_ORIGINAL_ACCEPTANCE"
            assert node["origin"]["acceptance"]==accepted["pin"]
            assert archive_id==archives[1]["id"]
        for kind,root,suffix in (("source",SOURCES,".lean"),("object",OBJECTS,".olean")):
            if module=="P196.Actual196FourteenSourceEighteenOneGrowingModes":
                original=transport_identity(authority["complete_selected_original"][kind])
            elif module in {
              "P196.Actual196FourteenSourceEighteenOneNongrowing",
              "P196.Actual196FourteenSourceEighteenNongrowingReturn"}:
                assert isinstance(authority[kind],str) and isinstance(authority[kind+"_pin"],dict)
                original=transport_identity(authority[kind+"_pin"])
            elif module=="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction":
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
            assert p==row[kind]==member[kind] and p["archive_id"]==archive_id
            member_name=p["member"]
            assert relative(member_name)==Path("target-work")/("sources" if kind=="source" else "objects")/Path(*module.split(".")).with_suffix(suffix)
            assert transport_identity(indices[archive_id]["files"][member_name])==selected
            assert member_name not in expected[archive_id]
            expected[archive_id][member_name]=(row,kind,p,destination)
    assert sum(len(v) for v in expected.values())==len(destinations)==240 and len(bindings["rows"])==120
    assert all(len(expected[a["id"]])==2*routes["archive_member_counts"][a["id"]] for a in archives)
    assert missing_git==routes["historical_object_git_absent"]==bindings["historical_object_git_absent"]==[]
    assert routes["route_counts"]=={"existing_archive_member":120}
    assert trace_present==routes["historical_trace_null"]==115 and routes["historical_trace_absent"]==5
    assert node_trace_present==routes["source_node_trace_null"]==5 and routes["source_node_trace_absent"]==115
    assert not WORK.exists() and not WORK.is_symlink(),"Fresh exact original120 workspace required"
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
                write_original(destination,payload,row[kind],row["module"]+" "+kind)
                selected.add(member.name)
        assert selected==set(selected_expected),"Missing selected original archive member"
        transport.append({"kind":"existing_archive_member","archive":archive,"parts":parts,
          "observed":{"bytes":len(data),"sha256":sha(data)},"selected_members":sorted(selected)})
        del data,chunks
    assert set(SOURCES.rglob("*.lean"))=={module_path(SOURCES,r["module"],".lean") for r in originals}
    assert set(OBJECTS.rglob("*.olean"))=={module_path(OBJECTS,r["module"],".olean") for r in originals}
    assert not any(p.is_symlink() for p in WORK.rglob("*")) and not list(WORK.rglob("*.trace"))
    save("original-transport-restoration.json",{"status":"passed","selected_original_count":120,
      "source_object_members":240,"retained_trace_members":0,"historical_trace_null":115,
      "historical_trace_absent":5,"source_node_trace_null":5,"source_node_trace_absent":115,
      "historical_object_git_absent":missing_git,
      "routes":routes,"transport":transport,"archive_member_counts":routes["archive_member_counts"],
      "authority_projection":routes["authority_projection"],
      "parent_original167_projection":routes["parent_original167_projection"],
      "accepted_original_records_unchanged":True,"complete_original168_authority_retained":True,
      "current_accepted_TwoHigh_restore_only":True,"inherited_cross_run_qualifications_preserved":True,
      "special_original_carriers_selected":False,"raw_original_object_api_routes_selected":False,
      "historical_gate_qualification_preserved":True,"accepted_dependency_rebuilds":0,
      "accepted_dependency_replays":0,"proof_processes":0})
