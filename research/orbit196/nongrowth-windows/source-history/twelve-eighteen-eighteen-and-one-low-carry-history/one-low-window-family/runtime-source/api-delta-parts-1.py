":binding[\"original_admission\"],\n            \"original_complete_prefix\":binding[\"original_complete_prefix\"],\n            \"original_complete_pair\":pair,\"packet\":binding[\"packet\"],\n            \"original_raw_authority\":binding[\"original_record_text_authority\"],\n            \"original_target_binding\":binding[\"original_metadata_binding\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\n            \"both_original_raw_identities_verified\":True,\"record_texts_preserved\":True,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==22\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==258\n    assert sorted((x[\"from\"],x[\"to\"]) for x in edges)==sorted((x[\"from\"],x[\"to\"]) for x in metadata[\"accepted_project_edges\"])\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==1958772\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==107331856\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\ndef read_history08_original_packet(binding,manifest,get):\n    fragments=binding.get(\"packet_text_fragments\")\n    if fragments is None:\n        return json.loads(get(binding[\"packet\"]))\n    assert binding[\"module\"]==\"P196.Actual196AZeroOnsetTenExclusion\"\n    assert binding[\"original_group\"]==\"history\" and binding[\"original_group_index\"]==0\n    assert len(fragments)==manifest[\"limits\"][\"r8_maximum_packet_fragments\"]==3\n    position=0;chunks=[]\n    for part,fragment in enumerate(fragments):\n        assert fragment[\"part\"]==part and fragment[\"start\"]==position\n        assert 0<fragment[\"pin\"][\"bytes\"]<=manifest[\"limits\"][\"r8_maximum_packet_fragment_bytes\"]==1048576\n        body=get(fragment[\"pin\"]);body.decode(\"ascii\")\n        assert len(body)==fragment[\"end_exclusive\"]-fragment[\"start\"]\n        position=fragment[\"end_exclusive\"];chunks.append(body)\n    packet=b\"\".join(chunks)\n    assert position==len(packet)==manifest[\"limits\"][\"r8_fragmented_packet_bytes\"]==2253302\n    check_pin(packet,binding[\"packet\"])\n    return json.loads(packet)\n\ndef validate_history08_original_authority(binding,row,admission,evidence,review,pair_bindings,raw,target,baseline,authority):\n    source=\"6c47eb6ac0613dbae36fe9f5c441f78a87545e8a\"\n    terminal=\"703fda43d1b39b2d1f80b476912b202ecabd2546\"\n    run=52027582555\n    profiles={\"a0\":(1,2,24,1,22,160866066489,\"c47ebb8df40df491f5ff884e78134742264c7f58\"),\n        \"b\":(2,5,43,1,40,160866066285,\"a9f2986ff224fd1654f275b5bebe27d2f2135db0\"),\n        \"history\":(2,5,2,0,0,160866066655,terminal)}\n    group=binding[\"original_group\"];index=binding[\"original_group_index\"];name=binding[\"module\"]\n    assert group in profiles\n    count,prints,total,failed,blocked,job,report=profiles[group]\n    assert type(index) is int and 0<=index<count\n    assert admission[\"schema\"]==\"P196_R8_ROOT_ADMISSION_OF_FIVE_ORIGINAL_COMPLETE_PAIRS_V1\"\n    assert admission[\"status\"]==\"ROOT_ADMITTED_FIVE_ORIGINAL_PAIRS_FOR_APPEND_TO_FROZEN158\"\n    assert admission[\"reviewer\"]==\"/root\" and admission[\"checks\"]==61\n    assert admission[\"existing158_records_changed\"]==admission[\"new_raw_decodes\"]==admission[\"new_proof_invocations\"]==admission[\"reruns\"]==0\n    assert admission[\"source_or_object_replaced\"] is False and admission[\"FullB01_frozen158_unchanged\"] is True\n    assert admission[\"append\"]=={\"pairs\":163,\"members\":326,\"source_bytes\":2045914,\n        \"object_bytes\":119053216,\"raw_bytes\":121099130,\"project_edges\":267}\n    assert admission[\"new_endpoint_prints\"]==12 and admission[\"blocked_not_admitted\"]==62\n    assert admission[\"failed_not_admitted\"]==[\"P196.Actual196AZeroEarlierInverse\",\"P196.Actual196BNongrowthSixthFinite\"]\n    assert pin_identity158(admission[\"prior_registry\"])==pin_identity158(baseline[\"registry\"])\n    assert pin_identity158(admission[\"prior_metadata\"])==pin_identity158(baseline[\"module_map\"])\n    for field in (\"independent_review\",\"independent_pair_bindings\",\"original_evidence\"):\n        assert pin_identity158(admission[field])==pin_identity158(authority[field])\n    assert review[\"schema\"]==\"P196_R8_ORIGINAL_FIVE_PAIR_INDEPENDENT_EVIDENCE_REVIEW_V1\"\n    assert review[\"status\"]==\"PASS20056_ORIGINAL_EVIDENCE_ROOT_ADMISSION_PENDING\"\n    assert review[\"reviewer\"]==\"/root/orbit_route\" and review[\"repository\"]==REPOSITORY\n    assert review[\"counts\"]=={\"data\":20044,\"manual_scope\":12,\"total\":20056,\n        \"source_object_pairs\":5,\"endpoint_prints\":12,\"failed_targets\":2,\"blocked_targets\":62}\n    assert review[\"candidate_changes\"]==0 and review[\"candidate_findings\"]==[]\n    assert all(value==0 for value in review[\"execution\"].values())\n    assert review[\"admission_claimed\"] is False and review[\"whole_run_conclusion\"]==\"failure\"\n    assert review[\"FullB01_input_union_unchanged\"] is True\n    assert pin_identity158(review[\"five_pair_bindings\"])==pin_identity158(authority[\"independent_pair_bindings\"])\n    assert pin_identity158(review[\"intake\"])==pin_identity158(authority[\"original_evidence\"])\n    assert review[\"unchanged_accepted158\"][\"pairs\"]==158 and review[\"unchanged_accepted158\"][\"members\"]==316\n    assert review[\"unchanged_accepted158\"][\"bytes\"]==109290628\n    assert pin_identity158(review[\"unchanged_accepted158\"][\"registry\"])==pin_identity158(baseline[\"registry\"])\n    assert pin_identity158(review[\"unchanged_accepted158\"][\"metadata\"])==pin_identity158(baseline[\"module_map\"])\n    assert evidence[\"schema\"]==\"P196_R8_ORIGINAL_RUN_EVIDENCE_INTAKE_V1\"\n    assert evidence[\"status\"]==\"ALL_FIVE_COMPLETE_ORIGINAL_PAIRS_VALIDATED_INDEPENDENT_ADMISSION_REVIEW_PENDING\"\n    assert pair_bindings[\"schema\"]==\"P196_R8_FIVE_ORIGINAL_PAIRS_INDEPENDENT_EVIDENCE_BINDINGS_V1\"\n    assert pair_bindings[\"status\"]==\"PASS_ORIGINAL_EVIDENCE_ROOT_ADMISSION_PENDING\"\n    assert pair_bindings[\"prior158_records_changed\"]==0 and pair_bindings[\"prospective_append\"]==admission[\"append\"]\n    assert pin_identity158(pair_bindings[\"prior_accepted_registry\"])==pin_identity158(baseline[\"registry\"])\n    assert pin_identity158(pair_bindings[\"prior_accepted_metadata\"])==pin_identity158(baseline[\"module_map\"])\n    for document in (admission,evidence,review,pair_bindings):\n        assert document[\"source_commit\"]==source and document[\"run\"]==run and document[\"attempt\"]==1\n        assert document[\"terminal_report\"]==terminal\n    assert len(admission[\"admitted\"])==len(pair_bindings[\"pairs\"])==len(review[\"complete_pairs\"])==5\n    admitted=[p for p in admission[\"admitted\"] if p[\"module\"]==name and p[\"group\"]==group and p[\"index\"]==index]\n    independent=[p for p in pair_bindings[\"pairs\"] if p[\"module\"]==name and p[\"group\"]==group and p[\"index\"]==index]\n    assert len(admitted)==len(independent)==1\n    accepted=admitted[0];independent=independent[0]\n    assert accepted[\"status\"]==\"ROOT_ADMITTED_ORIGINAL_COMPLETE_PAIR\"\n    assert independent[\"status\"]==\"INDEPENDENT_ORIGINAL_EVIDENCE_PASS_ROOT_ADMISSION_PENDING\"\n    for field in (\"module\",\"group\",\"index\",\"source\",\"object\",\"endpoints\",\"imports\",\"original_receipt\",\n                  \"original_stage_receipts\",\"encoded_packet\",\"sole_root_raw_seal\"):\n        assert accepted[field]==independent[field]\n    assert target[\"schema\"]==\"P196_R8_ORIGINAL_GROUP_COMPLETE_PAIR_BINDING_V1\"\n    assert target[\"status\"]==\"INDEPENDENT_ORIGINAL_EVIDENCE_PASS_ROOT_ADMISSION_PENDING\"\n    assert target[\"repository\"]==REPOSITORY and target[\"group\"]==group and target[\"job\"]==job\n    assert target[\"source_commit\"]==source and target[\"run\"]==run and target[\"attempt\"]==1\n    assert target[\"report_commit\"]==report==binding[\"original_report_commit\"]\n    original=evidence[\"groups\"][group]\n    assert original[\"report_commit\"]==report and original[\"group_tree\"]==target[\"group_tree\"]\n    assert original[\"outcome\"]==review[\"original_outcomes\"][group]==pair_bindings[\"original_outcomes\"][group]\n    outcome=original[\"outcome\"]\n    assert (outcome[\"planned_targets\"],outcome[\"complete\"],outcome[\"endpoint_count\"],outcome[\"failed\"],outcome[\"blocked\"])==(total,count,prints,failed,blocked)\n    assert pin_identity158(original[\"target_binding\"])==pin_identity158(binding[\"original_metadata_binding\"])\n    assert pin_identity158(original[\"original_prefix\"])==pin_identity158(binding[\"original_complete_prefix\"])\n    assert pin_identity158(original[\"original_manifest\"])==pin_identity158(binding[\"original_collector_manifest\"])\n    assert len(target[\"pairs\"])==count\n    selected=target[\"pairs\"][index]\n    assert selected[\"module\"]==name and selected[\"index\"]==index\n    assert selected[\"source\"]==accepted[\"source\"] and selected[\"object\"]==accepted[\"object\"]\n    assert selected[\"imports\"]==binding[\"imports\"]==row[\"imports\"]==accepted[\"imports\"]\n    assert selected[\"endpoints\"]==accepted[\"endpoints\"]==row[\"printed_endpoints\"]\n    assert selected[\"axioms\"]==accepted[\"axioms\"]==row[\"axioms\"]\n    assert selected[\"printed_endpoint_literals\"]==accepted[\"printed_endpoint_literals\"]==row[\"printed_endpoint_literals\"]\n    assert selected[\"namespace\"]==accepted[\"namespace\"]==row[\"namespace\"]\n    assert selected[\"resource_options\"]==accepted[\"resource_options\"]==row[\"resource_options\"]\n    for field in (\"source_reviews\",\"source_provenances\",\"current_source_binding\"):\n        assert selected[field]==row[field]\n    pair=selected[\"original_pair_receipt\"]\n    assert pair==binding[\"original_complete_pair\"]==row[\"original_complete_pair\"]\n    assert pair[\"module\"]==name and pair[\"index\"]==index\n    assert pair[\"stages\"]==accepted[\"original_stage_receipts\"]\n    assert len(pair[\"stages\"])==3 and all(stage[\"exit_code\"]==0 for stage in pair[\"stages\"])\n    assert [stage[\"name\"] for stage in pair[\"stages\"]]==[\n        \"strict-build-\"+str(index),\"official-same-object-replay-\"+str(index),\"audit-imported-endpoints-\"+str(index)]\n    assert pin_identity158(selected[\"original_target_receipt\"])==pin_identity158(accepted[\"original_receipt\"])\n    assert pair[\"receipt_sha256\"]==accepted[\"original_receipt\"][\"sha256\"]\n    assert pin_identity158(selected[\"encoded_original_pair\"])==pin_identity158(binding[\"packet\"])==pin_identity158(accepted[\"encoded_packet\"])\n    assert pin_identity158(selected[\"independent_new_raw_seal\"])==pin_identity158(binding[\"original_record_text_authority\"])==pin_identity158(accepted[\"sole_root_raw_seal\"])\n    assert raw[\"schema\"]==\"P196_R8_ORIGINAL_NEW_RAW_PAIR_IDENTITY_SEAL_V1\"\n    assert raw[\"status\"]==\"PASS_RAW_AND_ORIGINAL_TARGET_IDENTITY_ROOT_ADMISSION_PENDING\"\n    assert raw[\"source_commit\"]==source and raw[\"run\"]==run and raw[\"attempt\"]==1\n    assert raw[\"group\"]==group and raw[\"index\"]==index and raw[\"module\"]==name and raw[\"report_commit\"]==report\n    assert raw[\"new_source_decode_count\"]==raw[\"new_object_decode_count\"]==1\n    assert raw[\"old_accepted_binary_decodes\"]==raw[\"proof_invocations\"]==0 and raw[\"admission_claimed\"] is False\n    assert pin_identity158(raw[\"encoded_packet\"])==pin_identity158(binding[\"packet\"])\n    assert pin_identity158(raw[\"original_target_receipt\"])==pin_identity158(accepted[\"original_receipt\"])\n    assert raw[\"imports\"]==accepted[\"imports\"] and raw[\"endpoints\"]==accepted[\"endpoints\"] and raw[\"axioms\"]==accepted[\"axioms\"]\n    for kind in (\"source\",\"object\"):\n        descriptor=binding[\"record_bindings\"][kind];seal=raw[kind]\n        assert seal[\"pass\"] is True and seal[\"new_decode_count\"]==1\n        assert pin_identity158(seal[\"raw_pin\"])==descriptor[\"raw\"]==accepted[kind]\n        assert seal[\"original_tree_blob\"]==accepted[kind][\"blob\"]\n        assert seal[\"path\"]==descriptor[\"original_path\"]==pair[kind+\"_path\"]\n        assert pin_identity158(seal[\"original_record_text\"])==pin_identity158(descriptor[\"record_text\"])\n        assert seal[\"canonical_record_sha256\"]==descriptor[\"canonical_record_sha256\"]\n        assert seal[\"compressed_base64_text_sha256\"]==descriptor[\"compressed_base64_text_sha256\"]\n    assert raw[\"new_raw_pair_bytes\"]==binding[\"raw_source_object_bytes\"]\n    assert all(set(values)<=set((\"propext\",\"Classical.choice\",\"Quot.sound\")) for values in accepted[\"axioms\"].values())\n    assert set(accepted[\"axioms\"])==set(accepted[\"endpoints\"])\n    return accepted\n\ndef collect_previous163_members(manifest,registry,get):\n    INPUT_PAIRS=163\n    INPUT_MEMBERS=326\n    TOTAL_RAW_MEMBER_BYTES=121099130\n    baseline=manifest[\"baseline158\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    authority=manifest[\"history08_original_authority\"]\n    admission=json.loads(get(authority[\"root_admission\"]))\n    evidence=json.loads(get(authority[\"original_evidence\"]))\n    review=json.loads(get(authority[\"independent_review\"]))\n    pair_bindings=json.loads(get(authority[\"independent_pair_bindings\"]))\n    assert all(baseline[key] is True for key in (\n        \"all158_registry_module_records_and_order_preserved\",\n        \"all381_fetch_identities_and_order_preserved\",\"all_twenty_two_original_pair_bindings_preserved\"))\n    assert previous_manifest[\"schema\"]==\"p196.actual196-a0-history158.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==pin_identity158(baseline[\"registry\"])\n    assert pin_identity158(previous_manifest[\"module_map\"])==pin_identity158(baseline[\"module_map\"])\n    assert previous_manifest[\"input_pairs\"]==158 and previous_manifest[\"input_members\"]==316\n    assert previous_manifest[\"input_raw_bytes\"]==109290628\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:381]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:22]\n    assert previous_manifest[\"base136\"]==manifest[\"base136\"]\n    assert previous_manifest[\"actual6_catalog\"]==manifest[\"actual6_catalog\"]\n    assert previous_manifest[\"transport_policy\"]==manifest[\"transport_policy\"]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:158]\n    assert previous_registry[\"schema\"]==\"p196-actual196-a0-history08-input-registry158-v1\"\n    assert previous_registry[\"status\"]==\"EXACT_ACCEPTED_INPUT_UNION_151_PLUS_SEVEN_ORIGINAL_R7_PAIRS\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==158\n    assert registry[\"base158_registry\"]==metadata[\"original158_registry\"]==baseline[\"registry\"]\n    assert metadata[\"original158_metadata\"]==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:158]==previous_registry[\"pairs\"]\n    assert registry[\"all158_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all158_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all258_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:158]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:258]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"p196-actual196-a0-history09-input-metadata163-v1\"\n    assert metadata[\"status\"]==\"EXACT_ACCEPTED_163_PAIR_METADATA_NO_NEW_BINARY_DECODE\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":163,\"members\":326,\"raw_member_bytes\":121099130,\n        \"source_bytes\":2045914,\"object_bytes\":119053216,\"base_pairs\":158,\"base_members\":316,\n        \"base_raw_bytes\":109290628,\"added_pairs\":5,\"added_members\":10,\"added_raw_bytes\":11808502,\n        \"accepted_project_edges\":267}\n    assert registry[\"original_admission\"]==metadata[\"original_admission\"]==authority[\"root_admission\"]\n    assert registry[\"independent_original_review\"]==metadata[\"independent_original_review\"]==authority[\"independent_review\"]\n    assert metadata[\"original_evidence\"]==authority[\"original_evidence\"]\n    added=manifest[\"added_original_pairs\"][22:]\n    assert len(manifest[\"added_original_pairs\"])==27 and len(added)==5\n    assert [row[\"module\"] for row in added]==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==[\n        row[\"module\"] for row in admission[\"admitted\"]]\n    assert registry[\"pairs\"][158:]==[row[\"registry_pair\"] for row in added]\n    assert list(metadata[\"modules\"])[158:]==[row[\"module\"] for row in added]\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[row[\"module\"] for row in registry[\"pairs\"]]\n    assert [row[\"original_group\"] for row in added]==[\"a0\",\"b\",\"b\",\"history\",\"history\"]\n    assert [row[\"original_group_index\"] for row in added]==[0,0,1,0,1]\n    assert metadata[\"original_raw_authorities\"]==[\n        {\"module\":row[\"module\"],\"pin\":row[\"original_record_text_authority\"]} for row in added]\n    assert set(authority[\"groups\"])=={\"a0\",\"b\",\"history\"}\n    targets={group:json.loads(get(value[\"target_binding\"])) for group,value in authority[\"groups\"].items()}\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous158_members(\n        previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==316\n    assert sum(map(len,bodies.values()))==109290628\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    for binding in added:\n        name=binding[\"module\"];group=binding[\"original_group\"];index=binding[\"original_group_index\"]\n        row=metadata[\"modules\"][name];target=targets[group]\n        assert binding[\"accepted_metadata_record\"]==row\n        assert binding[\"original_admission\"]==row[\"original_admission\"]==authority[\"root_admission\"]\n        assert binding[\"original_metadata_binding\"]==row[\"original_target_metadata_binding\"]==authority[\"groups\"][group][\"target_binding\"]\n        assert binding[\"original_record_text_authority\"]==row[\"original_raw_authority\"]\n        assert row[\"original_metadata_review\"]==authority[\"independent_review\"]\n        assert row[\"status\"]==\"ACCEPTED_ORIGINAL_HISTORY08_STRICT_REPLAY_AXIOM_AUDIT_PAIR\"\n        raw=json.loads(get(binding[\"original_record_text_authority\"]))\n        accepted=validate_history08_original_authority(binding,row,admission,evidence,review,\n            pair_bindings,raw,target,baseline,authority)\n        packet=read_history08_original_packet(binding,manifest,get)\n        assert packet[\"schema\"]==\"P196_R8_ORIGINAL_COMPLETE_PAIR_ENCODED_TEXT_COPY_V1\"\n        assert packet[\"status\"]==\"COPY_ONLY_RAW_VALIDATION_AND_ROOT_ADMISSION_SEPARATE\"\n        assert packet[\"repository\"]==REPOSITORY and packet[\"module\"]==name and packet[\"group\"]==group\n        assert packet[\"index\"]==index and packet[\"original_source_commit\"]==admission[\"source_commit\"]\n        assert packet[\"original_run\"]==52027582555 and packet[\"original_attempt\"]==1\n        assert packet[\"original_report_commit\"]==binding[\"original_report_commit\"]==target[\"report_commit\"]\n        assert packet[\"original_group_tree\"]==target[\"group_tree\"]\n        assert pin_identity158(packet[\"original_prefix\"])==pin_identity158(binding[\"original_complete_prefix\"])\n        assert pin_identity158(packet[\"original_manifest\"])==pin_identity158(binding[\"original_collector_manifest\"])\n        assert packet[\"record_count\"]==len(packet[\"records\"])==2 and set(packet[\"records\"])=={\"source\",\"object\"}\n        assert packet[\"raw_source_object_bytes\"]==binding[\"raw_source_object_bytes\"]\n        assert packet[\"compressed_data_texts_preserved\"] is True and packet[\"admission_claimed\"] is False\n        assert packet[\"source_object_raw_bytes_decoded_here\"]==packet[\"accepted_binary_decodes\"]==0\n        assert packet[\"copy_checks\"][\"status\"]==\"PASS\" and binding[\"preparation_raw_decode\"] is False\n        assert binding.get(\"packet_text_fragments\")==row[\"original_encoded_locator\"].get(\"packet_text_fragments\")\n        pair=binding[\"original_complete_pair\"]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            record=packet[\"records\"][kind];selected=binding[\"record_bindings\"][kind]\n            selected_original={k:v for k,v in selected.items() if k not in (\"destination\",\"encoding\")}\n            assert {k:v for k,v in record.items() if k!=\"raw_record_text\"}==selected_original\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==rel and selected[\"original_path\"]==\"gate/payload/\"+rel\n            assert pair[kind+\"_path\"]==selected[\"original_path\"] and selected[\"encoding\"]==\"zlib+base64\"\n            assert type(record[\"raw_record_text\"]) is str\n            record_text=record[\"raw_record_text\"].encode(\"ascii\")\n            assert 0<len(record_text)<=manifest[\"limits\"][\"r8_maximum_record_text_bytes\"]==2242809\n            check_pin(record_text,selected[\"record_text\"])\n            assert selected[\"original_character_slice\"][\"end_exclusive\"]-selected[\"original_character_slice\"][\"start\"]==len(record_text)\n            encoded=json.loads(record_text)\n            assert set(encoded)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert encoded[\"encoding\"]==selected[\"encoding\"]\n            assert len(encoded[\"data\"])==selected[\"compressed_base64_characters\"]\n            assert digest(encoded[\"data\"].encode(\"ascii\"))==selected[\"compressed_base64_text_sha256\"]\n            canonical=json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\")\n            assert digest(canonical)==selected[\"canonical_record_sha256\"]==row[\"original_encoded_locator\"][kind+\"_record_sha256\"]\n            assert digest(encoded[\"data\"].encode(\"ascii\"))==row[\"original_encoded_locator\"][kind+\"_encoded_data_sha256\"]\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind]==rel and row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            assert pin_identity158(row[kind+\"_record\"])==selected[\"raw\"]==accepted[kind]\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",\n            bodies[binding[\"record_bindings\"][\"source\"][\"destination\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n            \"original_complete_prefix\":binding[\"original_complete_prefix\"],\n            \"original_complete_pair\":pair,\"packet\":binding[\"packet\"],\n            \"packet_text_fragments\":binding.get(\"packet_text_fragments\"),\n            \"original_raw_authority\":binding[\"original_record_text_authority\"],\n            \"original_target_binding\":binding[\"original_metadata_binding\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\n            \"both_original_raw_identities_verified\":True,\"record_texts_preserved\":True,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==27\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==267\n    assert sorted((x[\"from\"],x[\"to\"]) for x in edges)==sorted((x[\"from\"],x[\"to\"]) for x in metadata[\"accepted_project_edges\"])\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2045914\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==119053216\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\ndef validate_history09_original_authority(binding,row,entry,admission,raw,review,baseline,authority):\n    name=binding[\"module\"];group=binding[\"original_group\"];index=binding[\"original_group_index\"]\n    assert binding[\"original_admission\"]==row[\"original_admission\"]==entry[\"root_admission\"]\n    assert admission[\"schema\"]==binding[\"original_admission_schema\"]==entry[\"schema\"]\n    assert admission[\"status\"]==binding[\"original_admission_status\"]==entry[\"status\"]\n    assert admission[\"reviewer\"]==\"/root\" and admission[\"base_input_registry\"]==baseline[\"registry\"]\n    assert [pair[\"module\"] for pair in admission[\"accepted_pairs\"]]==entry[\"modules\"]\n    assert admission[\"new_accepted_pairs\"]==len(entry[\"modules\"])\n    selected=[pair for pair in admission[\"accepted_pairs\"] if pair[\"module\"]==name]\n    assert len(selected)==1\n    pair=selected[0]\n    for key in (\"source\",\"object\",\"source_blob\",\"source_sha256\",\"object_sha256\",\"source_bytes\",\n                \"object_bytes\",\"object_git_blob_sha1_computed\",\"imports\",\"printed_endpoints\",\"axioms\",\n                \"original_source_ref\",\"original_terminal_report_ref\",\"original_run\",\"original_attempt\",\n                \"original_group\",\"original_group_index\",\"original_target_metadata_binding\",\n                \"original_metadata_review\",\"original_complete_prefix\",\"original_collector_manifest\",\n                \"source_reviews\",\"status\",\"accepted_scope\",\"original_whole_run_conclusion\"):\n        assert pair[key]==row[key]\n    assert pair[\"object_standalone_git_publication_claimed\"] is False\n    assert pair[\"new_compilation\"] is False and pair[\"accepted_rebuild_required\"] is False\n    assert row[\"status\"]==\"ACCEPTED_ORIGINAL_HISTORY09_STRICT_REPLAY_AXIOM_AUDIT_PAIR\"\n    assert pair[\"original_source_ref\"]==authority[\"source_commit\"]==\"060ae34ac2d06f77fe0d8d33170e32123588b4a1\"\n    assert pair[\"original_run\"]==authority[\"run\"]==52037402676\n    assert pair[\"original_attempt\"]==authority[\"attempt\"]==1\n    assert pair[\"original_terminal_report_ref\"]==authority[\"terminal_report\"]==\"5e544d75f8befa1878432b3f116c07f9f473c457\"\n    assert pair[\"original_whole_run_conclusion\"]==authority[\"whole_conclusion\"]==\"failure\"\n    assert admission[\"once_only_raw_seal\"]==entry[\"raw_seal\"]==binding[\"original_record_text_authority\"]\n    assert row[\"original_raw_authority\"]==pair[\"original_raw_seal\"]==entry[\"raw_seal\"]\n    assert row[\"original_metadata_review\"]==binding[\"original_metadata_review\"]==entry[\"metadata_review\"]\n    assert raw[\"status\"]==\"PASS_ONCE_ONLY_ORIGINAL_COMPLETED_PAIR_BYTES\"\n    assert raw[\"proof_invocations\"]==0 and raw[\"admission\"] is False\n    assert raw[\"object_Git_SHA_is_computed_identity\"] is True\n    assert raw[\"object_standalone_Git_publication_claimed\"] is False\n    assert raw[\"actual196_resolved\"] is False and admission[\"actual196_resolved\"] is False\n    if entry[\"schema\"]==\"P196_HISTORY09_A0_EARLIER_INVERSE_ROOT_ADMISSION_V1\":\n        assert entry[\"status\"]==\"ADMITTED_ONE_COMPLETE_ORIGINAL_SOURCE_OBJECT_PAIR\"\n        assert entry[\"modules\"]==[\"P196.Actual196AZeroEarlierInverse\"]\n        assert admission[\"independent_review\"]==entry[\"metadata_review\"]\n        assert admission[\"proof_invocations\"]==admission[\"raw_object_redecodes\"]==0\n        assert admission[\"registry_mutated\"] is False\n        assert admission[\"independent_checks\"]==1342 and admission[\"new_printed_endpoints\"]==3\n        assert raw[\"schema\"]==\"P196_HISTORY09_A0_COMPLETED_PAIR_RAW_SEAL_V1\"\n        assert raw[\"module\"]==name and raw[\"source_commit\"]==authority[\"source_commit\"]\n        assert raw[\"run\"]==52037402676 and raw[\"attempt\"]==1\n        assert raw[\"report_commit\"]==pair[\"original_report_ref\"]==row[\"original_report_ref\"]\n        assert raw[\"prefix\"]==binding[\"packet\"]==row[\"original_complete_prefix\"]\n        assert raw[\"raw_source_decodes\"]==raw[\"raw_object_decodes\"]==1\n        assert raw[\"old_accepted163_objects_decoded\"]==0 and len(raw[\"records\"])==2\n        assert review[\"schema\"]==\"P196_HISTORY09_A0_EARLIER_INVERSE_INDEPENDENT_ORIGINAL_EVIDENCE_REVIEW_V1\"\n        assert review[\"status\"]==\"PASS_1342_ORIGINAL_SINGLE_PAIR_EVIDENCE_ROOT_ADMISSION_SEPARATE\"\n        assert review[\"counts\"][\"total_checks\"]==1342 and review[\"counts\"][\"findings\"]==0\n        assert review[\"counts\"][\"complete_pairs\"]==1 and review[\"counts\"][\"prints\"]==3\n        assert review[\"authority\"][\"raw_seal\"]==entry[\"raw_seal\"]\n        assert review[\"authority\"][\"complete_prefix\"]==binding[\"packet\"]\n        assert review[\"original_inputs\"][\"registry\"]==baseline[\"registry\"]\n        assert review[\"original_inputs\"][\"metadata\"]==baseline[\"module_map\"]\n        assert review[\"exact_pair\"][\"module\"]==name\n        assert review[\"exact_pair\"][\"endpoints\"]==row[\"printed_endpoints\"]\n        assert review[\"exact_pair\"][\"axioms\"]==row[\"axioms\"]\n        assert review[\"exact_pair\"][\"receipt\"]==row[\"original_target_receipt\"]\n        complete=binding[\"original_complete_pair\"]\n        assert len(review[\"stages\"])==len(complete[\"stages\"])==3\n        for reviewed,stage in zip(review[\"stages\"],complete[\"stages\"]):\n            assert reviewed[\"name\"]==stage[\"name\"] and reviewed[\"exit_code\"]==stage[\"exit_code\"]==0\n            assert reviewed[\"receipt\"][\"sha256\"]==stage[\"receipt_sha256\"]\n            assert reviewed[\"log\"][\"sha256\"]==stage[\"log_sha256\"]\n            assert reviewed[\"strict_object_unchanged\"] is True\n    else:\n        assert entry[\"schema\"]==\"P196_HISTORY09_THREE_ORIGINAL_PAIR_ADMISSION_V1\"\n        assert entry[\"status\"]==\"ADMITTED_THREE_COMPLETE_ORIGINAL_SOURCE_OBJECT_PAIRS\"\n        assert entry[\"modules\"]==[\"P196.Actual196FullBCentreFinite\",\n            \"P196.Direct196Overflow.Finite110\",\"P196.Actual196Finite129\"]\n        assert admission[\"metadata_review\"]==entry[\"metadata_review\"]\n        assert admission[\"review_proof_invocations\"]==admission[\"review_finite_or_inverse_queries\"]==0\n        assert admission[\"new_printed_endpoints\"]==7\n        assert all(value is False for value in admission[\"preservation\"].values())\n        assert raw[\"schema\"]==\"P196_HISTORY09_THREE_COMPLETED_PAIRS_RAW_SEAL_V1\"\n        assert raw[\"original_source\"]==authority[\"source_commit\"] and raw[\"original_run\"]==52037402676\n        assert raw[\"attempt\"]==1 and raw[\"metadata_review\"]==entry[\"metadata_review\"]\n        assert raw[\"prefixes\"][group]==binding[\"packet\"]\n        assert raw[\"raw_source_decodes\"]==raw[\"raw_object_decodes\"]==3 and len(raw[\"records\"])==6\n        assert raw[\"old_accepted163_object_decodes\"]==raw[\"EarlierInverse_redecodes\"]==0\n        assert raw[\"A6_historical_redecodes\"]==raw[\"failed_object_decodes\"]==0\n        assert review[\"schema\"]==\"P196_HISTORY09_THREE_COMPLETED_OUTPUTS_METADATA_REVIEW_V1\"\n        assert review[\"status\"]==\"PASS_METADATA_RAW_SEAL_PENDING\"\n        assert review[\"pass\"] is True and review[\"data_checks\"]==len(review[\"checks\"])==1428\n        assert all(check[\"pass\"] is True for check in review[\"checks\"])\n        assert review[\"raw_source_decodes\"]==review[\"raw_object_decodes\"]==0\n        assert review[\"accepted_binary_decodes\"]==review[\"proof_invocations\"]==0\n        assert review[\"admission\"] is False\n        completed=[item for item in review[\"completed\"] if item[\"module\"]==name]\n        assert len(completed)==1\n        completed=completed[0]\n        assert completed[\"group\"]==group and completed[\"index\"]==index\n        assert completed[\"endpoints\"]==row[\"printed_endpoints\"] and completed[\"axioms\"]==row[\"axioms\"]\n        assert completed[\"receipt\"]==row[\"original_target_receipt\"]\n        assert completed[\"source_path\"]==pair[\"original_encoded_locator\"][\"source_path\"]\n        assert completed[\"object_path\"]==pair[\"original_encoded_locator\"][\"object_path\"]\n        assert completed[\"source\"]==binding[\"record_bindings\"][\"source\"][\"raw\"]\n        assert completed[\"object\"]=={key:row[\"object_\"+key] for key in (\"sha256\",\"bytes\")}\n    accepted={}\n    for kind in (\"source\",\"object\"):\n        selected=binding[\"record_bindings\"][kind]\n        path=selected[\"original_path\"]\n        assert path==pair[\"original_encoded_locator\"][kind+\"_path\"]\n        sealed=[record for record in raw[\"records\"] if record[\"path\"]==path]\n        assert len(sealed)==1\n        sealed=sealed[0]\n        assert sealed==selected[\"raw_seal_record\"] and sealed[\"raw_decodes\"]==1\n        assert sealed[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n        assert pin_identity158(sealed)==selected[\"raw\"]==pin_identity158(row[kind+\"_record\"])\n        assert sealed[\"sha256\"]==row[kind+\"_sha256\"] and sealed[\"bytes\"]==row[kind+\"_bytes\"]\n        if group==\"a0\":\n            assert review[\"exact_pair\"][kind]==sealed\n        else:\n            assert sealed[\"module\"]==name and sealed[\"group\"]==group\n            assert sealed[\"kind\"]==kind and sealed[\"state\"]==\"SEALED\"\n        accepted[kind]=selected[\"raw\"]\n    return accepted\n\ndef collect_previous167_members(manifest,registry,get):\n    INPUT_PAIRS=167\n    INPUT_MEMBERS=334\n    TOTAL_RAW_MEMBER_BYTES=125963588\n    baseline=manifest[\"baseline163\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    authority=manifest[\"history09_original_authority\"]\n    copy_authority=json.loads(get(manifest[\"history09_encoded_copy_authority\"]))\n    assert all(baseline[key] is True for key in (\n        \"all163_registry_module_records_and_order_preserved\",\n        \"all403_fetch_identities_and_order_preserved\",\"all_twenty_seven_original_pair_bindings_preserved\"))\n    assert previous_manifest[\"schema\"]==\"p196.actual196-a0-history163.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==pin_identity158(baseline[\"registry\"])\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==163 and previous_manifest[\"input_members\"]==326\n    assert previous_manifest[\"input_raw_bytes\"]==121099130\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:403]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:27]\n    assert previous_manifest[\"base136\"]==manifest[\"base136\"]\n    assert previous_manifest[\"actual6_catalog\"]==manifest[\"actual6_catalog\"]\n    assert previous_manifest[\"transport_policy\"]==manifest[\"transport_policy\"]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:163]\n    assert previous_registry[\"schema\"]==\"p196-actual196-a0-history09-input-registry163-v1\"\n    assert previous_registry[\"status\"]==\"EXACT_ACCEPTED_INPUT_UNION_158_PLUS_FIVE_ORIGINAL_R8_PAIRS\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==163\n    assert registry[\"base163_registry\"]==metadata[\"original163_registry\"]==baseline[\"registry\"]\n    assert metadata[\"original163_metadata\"]==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:163]==previous_registry[\"pairs\"]\n    assert registry[\"all163_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all163_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all267_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:163]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:267]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"p196-actual196-a0-history10-input-metadata167-v1\"\n    assert metadata[\"status\"]==\"EXACT_ACCEPTED_167_PAIR_METADATA_NO_NEW_BINARY_DECODE\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":167,\"members\":334,\"raw_member_bytes\":125963588,\n        \"source_bytes\":2089820,\"object_bytes\":123873768,\"base_pairs\":163,\"base_members\":326,\n        \"base_raw_bytes\":121099130,\"added_pairs\":4,\"added_members\":8,\"added_raw_bytes\":4864458,\n        \"accepted_project_edges\":271}\n    entries=authority[\"admissions\"]\n    assert len(entries)==2\n    assert registry[\"original_admissions\"]==metadata[\"original_admissions\"]==[e[\"root_admission\"] for e in entries]\n    assert registry[\"original_metadata_reviews\"]==metadata[\"original_metadata_reviews\"]==[e[\"metadata_review\"] for e in entries]\n    assert metadata[\"original_raw_authorities\"]==[e[\"raw_seal\"] for e in entries]\n    assert metadata[\"original_encoded_copy_authority\"]==manifest[\"history09_encoded_copy_authority\"]\n    assert copy_authority[\"schema\"]==\"p196.actual196.history09.four-original-encoded-record-binding.v1\"\n    assert copy_authority[\"status\"]==\"PASS_DATA_ONLY_ENCODED_TEXT_BINDING_NO_RAW_DECODE\"\n    assert copy_authority[\"baseline_registry\"]==baseline[\"registry\"]\n    assert copy_authority[\"baseline_metadata\"]==baseline[\"module_map\"]\n    assert copy_authority[\"root_admissions\"]==registry[\"original_admissions\"]\n    assert copy_authority[\"raw_seals\"]==metadata[\"original_raw_authorities\"]\n    assert copy_authority[\"data_checks\"]==len(copy_authority[\"checks\"])==99\n    assert all(check[\"pass\"] is True for check in copy_authority[\"checks\"])\n    assert copy_authority[\"raw_source_decodes\"]==copy_authority[\"raw_object_decodes\"]==0\n    assert copy_authority[\"accepted_proofs_rebuilt\"]==copy_authority[\"new_mathematical_admissions\"]==0\n    assert copy_authority[\"source_or_object_bytes_modified\"] is False\n    assert copy_authority[\"transport_uses_original_complete_prefixes\"] is True\n    added=manifest[\"added_original_pairs\"][27:]\n    assert len(manifest[\"added_original_pairs\"])==31 and len(added)==4\n    names=[row[\"module\"] for row in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==[\n        name for entry in entries for name in entry[\"modules\"]]\n    assert names==[\"P196.Actual196AZeroEarlierInverse\",\"P196.Actual196FullBCentreFinite\",\n        \"P196.Direct196Overflow.Finite110\",\"P196.Actual196Finite129\"]\n    assert [row[\"original_group\"] for row in added]==[\"a0\",\"full_b\",\"finite_recovery\",\"finite_recovery\"]\n    assert [row[\"original_group_index\"] for row in added]==[0,0,0,1]\n    assert registry[\"pairs\"][163:]==[row[\"registry_pair\"] for row in added]\n    assert list(metadata[\"modules\"])[163:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[row[\"module\"] for row in registry[\"pairs\"]]\n    assert authority[\"complete_pairs\"]==4 and authority[\"printed_endpoints\"]==10\n    assert set(authority[\"original_prefixes\"])=={\"a0\",\"full_b\",\"finite_recovery\"}\n    assert copy_authority[\"original_prefixes\"]==[authority[\"original_prefixes\"][group]\n        for group in (\"a0\",\"full_b\",\"finite_recovery\")]\n    admissions={entry[\"root_admission\"][\"blob\"]:json.loads(get(entry[\"root_admission\"])) for entry in entries}\n    reviews={entry[\"metadata_review\"][\"blob\"]:json.loads(get(entry[\"metadata_review\"])) for entry in entries}\n    raw_seals={entry[\"raw_seal\"][\"blob\"]:json.loads(get(entry[\"raw_seal\"])) for entry in entries}\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous163_members(\n        previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==326\n    assert sum(map(len,bodies.values()))==121099130\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    for binding in added:\n        name=binding[\"module\"];group=binding[\"original_group\"];index=binding[\"original_group_index\"]\n        row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        candidates=[entry for entry in entries if name in entry[\"modules\"]]\n        assert len(candidates)==1\n        entry=candidates[0]\n        admission=admissions[entry[\"root_admission\"][\"blob\"]]\n        raw=raw_seals[entry[\"raw_seal\"][\"blob\"]]\n        review=reviews[entry[\"metadata_review\"][\"blob\"]]\n        accepted=validate_history09_original_authority(binding,row,entry,admission,raw,review,baseline,authority)\n        copied=[item for item in copy_authority[\"records\"] if item[\"module\"]==name]\n        assert len(copied)==1\n        copied=copied[0]\n        assert copied[\"group\"]==group and copied[\"index\"]==index\n        assert copied[\"original_admission\"]==binding[\"original_admission\"]\n        assert copied[\"original_raw_seal\"]==binding[\"original_record_text_authority\"]\n        assert copied[\"original_prefix\"]==binding[\"packet\"]==binding[\"original_complete_prefix\"]\n        assert copied[\"complete_pair\"]==binding[\"original_complete_pair\"]==row[\"original_complete_pair\"]\n        assert binding[\"packet\"]==authority[\"original_prefixes\"][group]\n        packet_bytes=get(binding[\"packet\"])\n        assert 0<len(packet_bytes)<=manifest[\"limits\"][\"r9_maximum_original_prefix_bytes\"]==2033233\n        packet_text=packet_bytes.decode(\"ascii\")\n        packet=json.loads(packet_text)\n        assert packet[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n        assert packet[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\"\n        assert packet[\"source_commit\"]==authority[\"source_commit\"] and packet[\"group\"]==group\n        assert str(packet[\"run_id\"])==\"52037402676\" and str(packet[\"run_attempt\"])==\"1\"\n        assert packet[\"accepted_input_count\"]==163 and packet[\"accepted_dependency_payloads_embedded\"] is False\n        assert packet[\"acceptance_claimed\"] is False and packet[\"original_master_was_not_rewritten\"] is True\n        assert packet[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True\n        complete=[item for item in packet[\"captured_complete_pairs\"] if item[\"module\"]==name]\n        assert len(complete)==1 and complete[0]==binding[\"original_complete_pair\"]\n        pair=complete[0]\n        assert name in packet[\"captured_complete_targets\"] and name in packet[\"original_completed_targets\"]\n        assert pair[\"index\"]==index and pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==row[\"original_target_receipt\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        stages=pair[\"stages\"]\n        assert len(stages)==3\n        for stage,prefix in zip(stages,(\"strict-build-\",\"official-same-object-replay-\",\"audit-imported-endpoints-\")):\n            assert stage[\"name\"]==prefix+str(index) and stage[\"exit_code\"]==0\n            assert re.fullmatch(r\"[0-9a-f]{64}\",stage[\"receipt_sha256\"])\n            assert re.fullmatch(r\"[0-9a-f]{64}\",stage[\"log_sha256\"])\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            assert {key:value for key,value in selected.items() if key!=\"destination\"}==copied[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            bounds=selected[\"original_character_slice\"]\n            start=bounds[\"start\"];end=bounds[\"end_exclusive\"]\n            assert type(start) is int and type(end) is int and 0<=start<end<=len(packet_text)\n            record_text=packet_text[start:end].encode(\"ascii\")\n            assert len(record_text)<=manifest[\"limits\"][\"r9_maximum_original_record_text_bytes\"]==1785989\n            check_pin(record_text,selected[\"record_text\"])\n            encoded=json.loads(record_text)\n            assert encoded==packet[\"files\"][selected[\"original_path\"]]\n            assert set(encoded)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_data_characters\"]\n            assert digest(encoded[\"data\"].encode(\"ascii\"))==selected[\"compressed_base64_text_sha256\"]\n            canonical=json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\")\n            assert digest(canonical)==selected[\"canonical_record_sha256\"]==row[\"original_encoded_locator\"][kind+\"_record_sha256\"]\n            assert selected[\"compressed_base64_text_sha256\"]==row[\"original_encoded_locator\"][kind+\"_encoded_data_sha256\"]\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            assert pin_identity158(row[kind+\"_record\"])==selected[\"raw\"]==accepted[kind]\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",\n            bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n            \"original_complete_prefix\":binding[\"original_complete_prefix\"],\"original_complete_pair\":pair,\n            \"packet\":binding[\"packet\"],\"original_raw_authority\":binding[\"original_record_text_authority\"],\n            \"original_metadata_review\":binding[\"original_metadata_review\"],\n            \"original_target_binding\":binding[\"original_metadata_binding\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\n            \"both_original_raw_identities_verified\":True,\"record_texts_preserved\":True,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==31\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==271\n    assert sorted((x[\"from\"],x[\"to\"]) for x in edges)==sorted((x[\"from\"],x[\"to\"]) for x in metadata[\"accepted_project_edges\"])\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2089820\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==123873768\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\ndef validate_core01_original_authority(binding,row,admission,raw,review,target_binding,authority):\n    name=binding[\"module\"];index=binding[\"original_group_index\"]\n    assert binding[\"original_group\"]==\"core\" and index in (0,1)\n    assert binding[\"original_admission\"]==row[\"original_admission\"]==authority[\"root_admission\"]\n    assert admission[\"schema\"]==\"P196_CORE01_TWO_ORIGINAL_PAIR_ROOT_ADMISSION_V1\"\n    assert admission[\"status\"]==\"ADMITTED_TWO_COMPLETE_ORIGINAL_SOURCE_OBJECT_PAIRS\"\n    assert admission[\"reviewer\"]==\"/root\" and admission[\"independent_reviewer\"]==\"/root/cap_analysis\"\n    assert admission[\"original_source_ref\"]==authority[\"source_commit\"]==\"fabb5a79c146bf58fbd5a0478d9af69852286568\"\n    assert admission[\"original_terminal_report_ref\"]==authority[\"terminal_report\"]==\"1e008ce5a60cbfd1c4a9b1a56e2fc1786c191774\"\n    assert admission[\"original_run\"]==authority[\"run\"]==52041558093 and admission[\"attempt\"]==authority[\"attempt\"]==1\n    assert admission[\"base_input_registry\"]==authority[\"original_input_registry\"]\n    assert admission[\"independent_metadata_review\"]==binding[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert admission[\"once_only_raw_seal\"]==binding[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert [pair[\"module\"] for pair in admission[\"accepted_pairs\"]]==authority[\"modules\"]\n    assert admission[\"new_accepted_pairs\"]==admission[\"new_printed_endpoints\"]==2\n    assert all(item[\"pass\"] is True for item in admission[\"root_identity_checks\"])\n    assert admission[\"review_proof_invocations\"]==admission[\"review_inverse_queries\"]==0\n    assert admission[\"registry_mutated\"] is False and admission[\"actual196_resolved\"] is False\n    assert all(value is False for value in admission[\"preservation\"].values())\n    selected=[pair for pair in admission[\"accepted_pairs\"] if pair[\"module\"]==name]\n    assert len(selected)==1\n    pair=selected[0]\n    for key,value in pair.items():\n        if key==\"module\":\n            assert value==name\n        elif key==\"original_encoded_locator\":\n            assert all(row[key][field]==expected for field,expected in value.items())\n        else:\n            assert row[key]==value\n    assert row[\"status\"]==\"ACCEPTED_ORIGINAL_CORE01_STRICT_REPLAY_AXIOM_AUDIT_PAIR\"\n    assert row[\"original_whole_run_conclusion\"]==authority[\"whole_conclusion\"]==\"success\"\n    assert row[\"new_compilation\"] is False and row[\"accepted_rebuild_required\"] is False\n    assert row[\"object_standalone_git_publication_claimed\"] is False\n    assert row[\"original_raw_authority\"]==row[\"original_raw_seal\"]==authority[\"raw_seal\"]\n    assert row[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert row[\"original_target_binding\"]==binding[\"original_target_binding\"]==authority[\"target_binding\"]\n    assert review[\"schema\"]==\"P196_CORE01_ORIGINAL_COMPLETE_INDEPENDENT_EVIDENCE_REVIEW_V1\"\n    assert review[\"status\"]==\"PASS_COMPLETE_METADATA_REVIEW_ROOT_RAW_SEAL_AND_ADMISSION_SEPARATE\"\n    assert review[\"reviewer\"]==\"/root/cap_analysis\"\n    assert review[\"original\"][\"source_commit\"]==authority[\"source_commit\"]\n    assert review[\"original\"][\"report_commit\"]==authority[\"terminal_report\"]\n    assert review[\"original\"][\"run_id\"]==52041558093 and review[\"original\"][\"attempt\"]==1\n    assert review[\"original\"][\"job_id\"]==160911218248 and review[\"original\"][\"group\"]==\"core\"\n    assert review[\"original\"][\"run_conclusion\"]==\"success\"\n    assert pin_identity158(review[\"fixed_authorities\"][\"accepted_registry\"])==authority[\"original_input_registry\"]\n    assert pin_identity158(review[\"fixed_authorities\"][\"accepted_metadata\"])==authority[\"original_input_metadata\"]\n    assert pin_identity158(review[\"fixed_authorities\"][\"source_cut\"])==admission[\"source_cut\"]\n    assert admission[\"independent_checks\"]==review[\"checks\"]\n    assert review[\"checks\"][\"data_total\"]==4539 and review[\"checks\"][\"source_scope_dispositions\"]==8\n    assert review[\"checks\"][\"total\"]==4547\n    assert review[\"counts\"]=={\"original_accepted_pairs\":163,\"original_accepted_members\":326,\n        \"original_accepted_raw_bytes\":121099130,\"new_complete_pairs\":2,\"new_complete_prints\":2,\n        \"new_source_bytes\":8287,\"new_object_bytes\":478304,\"new_pair_raw_bytes\":486591,\n        \"strict_builds\":2,\"same_object_replays\":2,\"imported_endpoint_audits\":2,\n        \"failed_targets\":0,\"blocked_targets\":0}\n    assert review[\"raw_payload_decodes\"]==review[\"accepted_proof_rebuilds\"]==review[\"review_proof_invocations\"]==0\n    assert review[\"root_admission_claimed\"] is False and review[\"actual196_resolved\"] is False\n    assert pin_identity158(review[\"target_binding\"])==authority[\"target_binding\"]\n    assert pin_identity158(review[\"original_evidence\"][\"prefix\"])==authority[\"original_prefix\"]==binding[\"packet\"]\n    assert raw[\"schema\"]==\"P196_CORE01_ORIGINAL_ONCE_ONLY_RAW_SEAL_V1\"\n    assert raw[\"status\"]==\"PASS_FOUR_ORIGINAL_COMPLETE_RECORD_IDENTITIES\"\n    assert raw[\"original_source\"]==authority[\"source_commit\"] and raw[\"original_report\"]==authority[\"terminal_report\"]\n    assert raw[\"original_run\"]==52041558093 and raw[\"attempt\"]==1\n    assert raw[\"prefix\"]==authority[\"original_prefix\"] and raw[\"metadata_review\"]==authority[\"metadata_review\"]\n    assert raw[\"target_bindings\"]==authority[\"target_binding\"]\n    assert raw[\"raw_source_decodes\"]==raw[\"raw_object_decodes\"]==2 and len(raw[\"records\"])==4\n    assert raw[\"old_accepted163_object_decodes\"]==raw[\"previously_sealed_object_decodes\"]==0\n    assert raw[\"raw_bytes\"]==486591 and raw[\"proof_invocations\"]==0 and raw[\"admission\"] is False\n    assert raw[\"object_Git_SHA_is_computed_identity\"] is True\n    assert raw[\"object_standalone_Git_publication_claimed\"] is False and raw[\"actual196_resolved\"] is False\n    assert target_binding[\"schema\"]==\"P196_CORE01_ORIGINAL_TWO_TARGET_BINDING_V1\"\n    assert target_binding[\"status\"]==\"METADATA_SOURCE_RECEIPT_BINDINGS_COMPLETE_RAW_SEAL_AND_ROOT_ADMISSION_SEPARATE\"\n    assert target_binding[\"original_source_commit\"]==authority[\"source_commit\"]\n    assert target_binding[\"original_report_commit\"]==authority[\"terminal_report\"]\n    assert target_binding[\"original_run\"]==52041558093 and target_binding[\"original_attempt\"]==1\n    assert target_binding[\"original_job\"]==160911218248\n    assert target_binding[\"totals\"]=={\"pairs\":2,\"source_bytes\":8287,\"object_bytes\":478304,\n        \"raw_pair_bytes\":486591,\"prints\":2}\n    assert target_binding[\"raw_object_decodes\"]==target_binding[\"raw_source_decodes\"]==0\n    assert target_binding[\"accepted\"] is False and target_binding[\"actual196_resolved\"] is False\n    assert pin_identity158(target_binding[\"complete_originals\"][\"prefix\"])==binding[\"packet\"]\n    assert [item[\"module\"] for item in target_binding[\"targets\"]]==authority[\"modules\"]\n    target=target_binding[\"targets\"][index]\n    assert target[\"module\"]==name and target[\"index\"]==index\n    assert target[\"imports\"]==row[\"imports\"] and target[\"endpoints\"]==row[\"printed_endpoints\"]\n    assert target[\"axioms\"]==row[\"axioms\"] and target[\"stages\"]==row[\"original_stages\"]\n    assert target[\"receipt\"]==row[\"original_target_metadata_binding\"]\n    assert target[\"predecessor_objects\"]==row[\"original_predecessor_objects\"]\n    assert target[\"raw_identity_status\"]==\"METADATA_JOIN_ONLY_ROOT_ONCE_ONLY_RAW_SEAL_REQUIRED\"\n    assert len(target[\"stages\"])==3 and all(stage[\"exit_code\"]==0 for stage in target[\"stages\"])\n    for endpoint in target[\"endpoints\"]:\n        assert target[\"axioms\"][endpoint]==[\"propext\",\"Classical.choice\",\"Quot.sound\"]\n    accepted={}\n    for kind in (\"source\",\"object\"):\n        record=binding[\"record_bindings\"][kind]\n        matches=[item for item in raw[\"records\"] if item[\"module\"]==name and item[\"kind\"]==kind]\n        assert len(matches)==1\n        sealed=matches[0]\n        assert sealed==record[\"raw_seal_record\"] and sealed[\"state\"]==\"SEALED\" and sealed[\"raw_decodes\"]==1\n        assert sealed[\"path\"]==record[\"original_path\"]==row[\"original_encoded_locator\"][kind+\"_path\"]\n        assert sealed[\"encoding\"]==record[\"encoding\"]==\"zlib+base64\"\n        assert pin_identity158(sealed)==record[\"raw\"]==target[kind]==pin_identity158(row[kind+\"_record\"])\n        assert sealed[\"sha256\"]==row[kind+\"_sha256\"] and sealed[\"bytes\"]==row[kind+\"_bytes\"]\n        accepted[kind]=record[\"raw\"]\n    return accepted\n\ndef collect_previous169_members(manifest,registry,get):\n    INPUT_PAIRS,INPUT_MEMBERS,TOTAL_RAW_MEMBER_BYTES=169,338,126450179\n    baseline=manifest[\"baseline167\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    authority=manifest[\"core01_original_authority\"]\n    copy_authority=json.loads(get(manifest[\"core01_encoded_copy_authority\"]))\n    admission=json.loads(get(authority[\"root_admission\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    target_binding=json.loads(get(authority[\"target_binding\"]))\n    assert all(baseline[key] is True for key in (\n        \"all167_registry_module_records_and_order_preserved\",\n        \"all416_fetch_identities_and_order_preserved\",\"all_thirty_one_original_pair_bindings_preserved\"))\n    assert previous_manifest[\"schema\"]==\"p196.actual196-a0-history167.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==167 and previous_manifest[\"input_members\"]==334\n    assert previous_manifest[\"input_raw_bytes\"]==125963588\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:416]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:31]\n    assert previous_manifest[\"base136\"]==manifest[\"base136\"]\n    assert previous_manifest[\"actual6_catalog\"]==manifest[\"actual6_catalog\"]\n    assert previous_manifest[\"transport_policy\"]==manifest[\"transport_policy\"]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:167]\n    assert previous_registry[\"schema\"]==\"p196-actual196-a0-history10-input-registry167-v1\"\n    assert previous_registry[\"status\"]==\"EXACT_ACCEPTED_INPUT_UNION_163_PLUS_FOUR_ORIGINAL_R9_PAIRS\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==167\n    assert registry[\"base167_registry\"]==metadata[\"original167_registry\"]==baseline[\"registry\"]\n    assert metadata[\"original167_metadata\"]==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:167]==previous_registry[\"pairs\"]\n    assert registry[\"all167_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all167_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all271_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:167]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:271]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"p196.actual196.core02.accepted169-metadata.v1\"\n    assert metadata[\"status\"]==\"EXACT_ACCEPTED_INPUT_METADATA_167_PLUS_TWO_ORIGINAL_CORE01_PAIRS\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":169,\"members\":338,\"raw_member_bytes\":126450179,\n        \"source_bytes\":2098107,\"object_bytes\":124352072,\"base_pairs\":167,\"base_members\":334,\n        \"base_raw_bytes\":125963588,\"added_pairs\":2,\"added_members\":4,\"added_raw_bytes\":486591,\n        \"accepted_project_edges\":274}\n    assert authority[\"original_input_registry\"]==previous_manifest[\"baseline163\"][\"registry\"]\n    assert authority[\"original_input_metadata\"]==previous_manifest[\"baseline163\"][\"module_map\"]\n    assert registry[\"original_admission\"]==metadata[\"original_admission\"]==authority[\"root_admission\"]\n    assert registry[\"independent_original_review\"]==metadata[\"independent_original_review\"]==authority[\"metadata_review\"]\n    assert metadata[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert metadata[\"original_encoded_copy_authority\"]==manifest[\"core01_encoded_copy_authority\"]\n    assert copy_authority[\"schema\"]==\"P196_CORE02_ACCEPTED169_ORIGINAL_CORE01_ENCODED_BINDINGS_V1\"\n    assert copy_authority[\"status\"]==\"AUTHOR_EXACT_ORIGINAL_JSON_AND_ENCODED_STREAM_BINDINGS_NO_DECODE\"\n    assert copy_authority[\"original_packets_modified\"] is False\n    assert copy_authority[\"original_encoded_streams_changed\"] is False\n    assert copy_authority[\"raw_payload_decodes\"]==copy_authority[\"proof_invocations\"]==0\n    added=manifest[\"added_original_pairs\"][31:]\n    assert len(manifest[\"added_original_pairs\"])==33 and len(added)==2\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==[\"P196.Actual196BSecondNongrowingElevenAncestryCore\",\n        \"P196.Actual196BSecondNongrowingElevenAncestrySecondCore\"]\n    assert [binding[\"original_group\"] for binding in added]==[\"core\",\"core\"]\n    assert [binding[\"original_group_index\"] for binding in added]==[0,1]\n    assert registry[\"pairs\"][167:]==[binding[\"registry_pair\"] for binding in added]\n    assert list(metadata[\"modules\"])[167:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert [record[\"module\"] for record in copy_authority[\"records\"]]==names\n    assert authority[\"complete_pairs\"]==authority[\"printed_endpoints\"]==2\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0\n    assert registry[\"frozen_R10_inputs_changed\"] is False and metadata[\"frozen_R10_inputs_changed\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous167_members(\n        previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==334 and len(original_verification)==31\n    assert sum(map(len,bodies.values()))==125963588\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    packet_bytes=get(authority[\"original_prefix\"])\n    assert len(packet_bytes)==manifest[\"limits\"][\"core01_maximum_original_prefix_bytes\"]==411052\n    packet_text=packet_bytes.decode(\"ascii\")\n    packet=json.loads(packet_text)\n    assert packet[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n    assert packet[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\"\n    assert packet[\"source_commit\"]==authority[\"source_commit\"] and packet[\"group\"]==\"core\"\n    assert str(packet[\"run_id\"])==\"52041558093\" and str(packet[\"run_attempt\"])==\"1\"\n    assert packet[\"source_plan_sha256\"]==target_binding[\"source_plan\"][\"sha256\"]\n    assert packet[\"original_master_status\"]==\"passed\" and packet[\"original_process_returncode\"]==0\n    assert packet[\"accepted_input_count\"]==163 and packet[\"accepted_dependency_payloads_embedded\"] is False\n    assert packet[\"acceptance_claimed\"] is False and packet[\"original_master_was_not_rewritten\"] is True\n    assert packet[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True\n    assert packet[\"original_completed_targets\"]==packet[\"captured_complete_targets\"]==names\n    assert packet[\"captured_endpoint_count\"]==2 and packet[\"original_blocked_targets\"] is None\n    assert packet[\"unaccepted_object_inventory\"]=={}\n    assert [pair[\"module\"] for pair in packet[\"captured_complete_pairs\"]]==names\n    for binding,copied,pair in zip(added,copy_authority[\"records\"],packet[\"captured_complete_pairs\"]):\n        name=binding[\"module\"];index=binding[\"original_group_index\"]\n        row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        accepted=validate_core01_original_authority(binding,row,admission,raw,review,target_binding,authority)\n        assert copied[\"module\"]==name and copied[\"original_admission\"]==binding[\"original_admission\"]\n        assert copied[\"prior_once_only_raw_seal\"]==binding[\"original_raw_authority\"]\n        assert copied[\"original_prefix\"]==binding[\"packet\"]==authority[\"original_prefix\"]\n        assert copied[\"encoded_locator\"]==row[\"original_encoded_locator\"]\n        assert copied[\"complete_pair\"]==binding[\"original_complete_pair\"]==row[\"original_complete_pair\"]==pair\n        assert pair[\"index\"]==index and pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==row[\"original_target_metadata_binding\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        receipt_record=packet[\"files\"][pair[\"receipt_path\"]]\n        assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"]\n        assert receipt_record[\"bytes\"]==row[\"original_target_metadata_binding\"][\"bytes\"]\n        stages=pair[\"stages\"]\n        assert len(stages)==len(row[\"original_stages\"])==3\n        for stage,record,prefix in zip(stages,row[\"original_stages\"],\n                (\"strict-build-\",\"official-same-object-replay-\",\"audit-imported-endpoints-\")):\n            assert stage[\"name\"]==record[\"name\"]==prefix+str(index)\n            assert stage[\"exit_code\"]==record[\"exit_code\"]==0\n            assert stage[\"receipt_sha256\"]==record[\"receipt\"][\"sha256\"]\n            assert stage[\"log_sha256\"]==record[\"log\"][\"sha256\"]\n            for extension,key in ((\"json\",\"receipt\"),(\"log\",\"log\")):\n                saved=packet[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n                assert saved[\"sha256\"]==record[key][\"sha256\"] and saved[\"bytes\"]==record[key][\"bytes\"]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            assert copied[kind+\"_record\"]==row[kind+\"_record\"]\n            assert pin_identity158(copied[kind+\"_record\"])==selected[\"raw\"]==accepted[kind]\n            bounds=selected[\"original_character_slice\"]\n            start=bounds[\"start\"];end=bounds[\"end_exclusive\"]\n            assert type(start) is int and type(end) is int and 0<=start<end<=len(packet_text)\n            record_text=packet_text[start:end].encode(\"ascii\")\n            assert 0<len(record_text)<=manifest[\"limits\"][\"core01_maximum_original_record_text_bytes\"]==130564\n            check_pin(record_text,selected[\"record_text\"])\n            assert selected[\"record_text\"]==row[\"original_encoded_locator\"][kind+\"_record_text\"]\n            encoded=json.loads(record_text)\n            assert encoded==packet[\"files\"][selected[\"original_path\"]]\n            assert set(encoded)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_data_characters\"]\n            assert digest(encoded[\"data\"].encode(\"ascii\"))==selected[\"compressed_base64_text_sha256\"]\n            canonical=json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\")\n            assert digest(canonical)==selected[\"canonical_record_sha256\"]==row[\"original_encoded_locator\"][kind+\"_record_sha256\"]\n            assert selected[\"compressed_base64_text_sha256\"]==row[\"original_encoded_locator\"][kind+\"_encoded_data_sha256\"]\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",\n            bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n            \"original_complete_prefix\":binding[\"packet\"],\"original_complete_pair\":pair,\n            \"original_raw_authority\":binding[\"original_raw_authority\"],\n            \"original_metadata_review\":binding[\"original_metadata_review\"],\n            \"original_target_binding\":binding[\"original_target_binding\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\n            \"both_original_raw_identities_verified\":True,\"record_texts_preserved\":True,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==33\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==274\n    assert edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2098107\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==124352072\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\ndef validate_history10_original_authority(binding,row,admission,raw,review,target_binding,authority):\n    name=binding[\"module\"];group=binding[\"original_group\"];index=binding[\"original_group_index\"]\n    assert group in (\"b\",\"full_b\") and index==0\n    assert binding[\"original_admission\"]==pin_identity158(row[\"original_admission\"])==authority[\"root_admission\"]\n    assert admission[\"schema\"]==\"p196.root.original-r10-two-pair-admission.v1\"\n    assert admission[\"status\"]==\"ADMITTED_ORIGINAL_STRICT_REPLAY_ENDPOINT_AUDIT_AND_RAW_IDENTITY\"\n    assert admission[\"reviewer\"]==\"root\"\n    original=admission[\"original_run\"]\n    assert original==review[\"original_run\"]==target_binding[\"original_run\"]\n    assert original[\"run_id\"]==authority[\"run\"]==52045560636 and original[\"attempt\"]==authority[\"attempt\"]==1\n    assert original[\"source_commit\"]==authority[\"source_commit\"]==\"e69f5b299fb8d5f42659a63e7d915569da24b473\"\n    assert original[\"terminal_report\"]==authority[\"terminal_report\"]==\"99f7cc5fcf2a8f2514a3cff681ff93f3f73fc234\"\n    assert original[\"overall_conclusion\"]==authority[\"whole_conclusion\"]==\"failure\"\n    assert original[\"groups\"]=={\"a0\":{\"completed\":0,\"failed\":1,\"blocked\":21,\"completed_endpoint_prints\":0,\"master_status\":\"failed\"},\n        \"b\":{\"completed\":1,\"failed\":1,\"blocked\":41,\"completed_endpoint_prints\":2,\"master_status\":\"failed\"},\n        \"full_b\":{\"completed\":1,\"failed\":0,\"blocked\":0,\"completed_endpoint_prints\":2,\"master_status\":\"passed\"}}\n    assert pin_identity158(admission[\"independent_metadata_review\"])==binding[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert pin_identity158(admission[\"independent_pair_binding\"])==binding[\"original_target_binding\"]==authority[\"target_binding\"]\n    assert pin_identity158(admission[\"raw_seal\"])==binding[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert admission[\"delta\"]=={\"pairs\":2,\"members\":4,\"source_bytes\":36323,\"object_bytes\":1553384,\n        \"raw_bytes\":1589707,\"printed_endpoints\":4,\"direct_project_edges_added\":3}\n    assert admission[\"preservation\"]=={\"overall_run_conclusion\":\"failure\",\"failed_targets\":2,\"blocked_targets\":62,\n        \"old_accepted_pairs_rebuilt\":0,\"old_raw_records_redecoded\":0,\"original_attempt_reruns\":0,\"source_changes\":0}\n    assert admission[\"strict_gate\"][\"allowed_axioms\"]==[\"propext\",\"Classical.choice\",\"Quot.sound\"]\n    assert admission[\"strict_gate\"][\"resource_parameters_unchanged\"] is True\n    assert admission[\"actual196_resolved\"] is False\n    assert [pair[\"module\"] for pair in admission[\"completed_pairs\"]]==authority[\"modules\"]\n    selected=[pair for pair in admission[\"completed_pairs\"] if pair[\"module\"]==name]\n    assert len(selected)==1\n    pair=selected[0]\n    target_matches=[item for item in target_binding[\"completed_pairs\"] if item[\"module\"]==name]\n    assert len(target_matches)==1\n    target=target_matches[0]\n    updates={\"raw_identity_status\":\"COMPLETE_SEALED_ORIGINAL_BYTES\",\n        \"raw_byte_identity_status\":\"COMPLETE_SEALED_ORIGINAL_BYTES\",\"admission_status\":\"ROOT_ADMITTED\"}\n    assert set(pair)==set(target)|{\"root_raw_records\"}\n    for key,value in target.items():\n        assert pair[key]==(updates[key] if key in updates else value)\n    assert pair[\"group\"]==group and pair[\"index\"]==index\n    assert pair[\"run_id\"]==52045560636 and pair[\"run_attempt\"]==1\n    assert pair[\"original_source_ref\"]==row[\"original_source_ref\"]==authority[\"source_commit\"]\n    assert pair[\"original_terminal_report_ref\"]==row[\"original_terminal_report_ref\"]==authority[\"terminal_report\"]\n    assert pair[\"receipt\"]==row[\"original_target_metadata_binding\"]\n    assert pair[\"imports\"]==binding[\"imports\"]==row[\"imports\"]\n    assert pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n    assert pair[\"stages\"]==row[\"original_stages\"] and pair[\"predecessor_objects\"]==row[\"original_predecessor_objects\"]=={}\n    assert len(pair[\"stages\"])==3 and all(stage[\"exit_code\"]==0 for stage in pair[\"stages\"])\n    assert row[\"status\"]==\"ACCEPTED_ORIGINAL_HISTORY10_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR\"\n    assert row[\"original_run\"]==52045560636 and row[\"original_attempt\"]==1\n    assert row[\"original_group\"]==group and row[\"original_group_index\"]==0\n    assert row[\"original_whole_run_conclusion\"]==\"failure\"\n    assert row[\"new_compilation\"] is False and row[\"accepted_rebuild_required\"] is False\n    assert row[\"object_standalone_git_publication_claimed\"] is False\n    assert pin_identity158(row[\"original_raw_authority\"])==pin_identity158(row[\"original_raw_seal\"])==authority[\"raw_seal\"]\n    assert pin_identity158(row[\"original_metadata_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(row[\"original_target_binding\"])==authority[\"target_binding\"]\n    assert pin_identity158(row[\"original_complete_prefix\"])==binding[\"packet\"]==authority[\"groups\"][group][\"prefix\"]\n    assert pin_identity158(row[\"original_collector_manifest\"])==binding[\"original_collector_manifest\"]==authority[\"groups\"][group][\"manifest\"]\n    assert review[\"schema\"]==\"P196_HISTORY10_ORIGINAL_TWO_COMPLETE_INDEPENDENT_METADATA_REVIEW_V1\"\n    assert review[\"status\"]==\"PASS11139_DATA_PLUS8_SCOPE_RAW_SEAL_AND_ROOT_ADMISSION_REQUIRED\"\n    assert review[\"reviewer\"]==\"/root/cap_analysis\" and review[\"result\"]==\"NO_ORIGINAL_EVIDENCE_FINDING\"\n    assert review[\"counts\"]=={\"data_checks\":11139,\"scope_dispositions\":8,\"total_checks\":11147,\n        \"new_original_complete_pairs\":2,\"new_members\":4,\"new_raw_declared_bytes\":1589707,\n        \"new_endpoint_prints\":4,\"raw_payload_decodes\":0}\n    assert pin_identity158(review[\"pair_binding\"])==authority[\"target_binding\"]\n    assert review[\"frozen_input_scope\"]==target_binding[\"frozen_input_scope\"]\n    frozen=review[\"frozen_input_scope\"]\n    assert frozen[\"pairs\"]==167 and frozen[\"members\"]==334 and frozen[\"raw_bytes\"]==125963588 and frozen[\"edges\"]==271\n    assert pin_identity158(frozen[\"registry\"])==authority[\"original_input_registry\"]\n    assert pin_identity158(frozen[\"metadata\"])==authority[\"original_input_metadata\"]\n    assert review[\"source_changes\"]==review[\"original_outcome_changes\"]==0\n    assert review[\"accepted_proofs_rebuilt\"]==review[\"original_attempt_reruns\"]==review[\"execution_ref_mutations\"]==0\n    assert review[\"new_accepted_pairs_claimed\"]==0 and review[\"candidate_findings\"]==[]\n    assert review[\"actual196_resolved\"] is False\n    assert target_binding[\"schema\"]==\"P196_HISTORY10_TWO_ORIGINAL_COMPLETE_TARGET_METADATA_BINDING_V1\"\n    assert target_binding[\"status\"]==\"COMPLETE_INDEPENDENT_METADATA_PASS_RAW_IDENTITY_AND_ROOT_ADMISSION_PENDING\"\n    assert target_binding[\"raw_payload_decodes\"]==target_binding[\"proof_invocations\"]==target_binding[\"new_admissions\"]==0\n    assert target_binding[\"activation_ref_mutations\"]==0 and target_binding[\"actual196_resolved\"] is False\n    assert [item[\"module\"] for item in target_binding[\"completed_pairs\"]]==authority[\"modules\"]\n    assert raw[\"schema\"]==\"p196.root.original-r10-two-pair-raw-seal.v1\" and raw[\"status\"]==\"COMPLETE\"\n    ro=raw[\"original_run\"]\n    assert ro[\"id\"]==52045560636 and ro[\"attempt\"]==1 and ro[\"event\"]==\"push\"\n    assert ro[\"source_commit\"]==authority[\"source_commit\"] and ro[\"final_report_commit\"]==authority[\"terminal_report\"]\n    assert ro[\"overall_conclusion\"]==\"failure\"\n    assert pin_identity158(raw[\"independent_metadata_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(raw[\"pair_binding\"])==authority[\"target_binding\"]\n    assert raw[\"delta\"]=={\"pairs\":2,\"members\":4,\"raw_bytes\":1589707,\"printed_endpoints\":4}\n    assert len(raw[\"records\"])==raw[\"raw_decode_count\"]==4\n    assert raw[\"old_accepted_raw_redecodes\"]==raw[\"proof_invocations\"]==raw[\"original_attempt_reruns\"]==0\n    assert raw[\"original_failures_preserved\"] is True and raw[\"actual196_resolved\"] is False\n    assert pair[\"root_raw_records\"]==[item for item in raw[\"records\"] if item[\"module\"]==name]\n    for endpoint in pair[\"endpoints\"]:\n        assert set(pair[\"axioms\"][endpoint])<=set(admission[\"strict_gate\"][\"allowed_axioms\"])\n    accepted={}\n    for kind in (\"source\",\"object\"):\n        record=binding[\"record_bindings\"][kind]\n        matches=[item for item in raw[\"records\"] if item[\"module\"]==name and item[\"kind\"]==kind]\n        assert len(matches)==1\n        sealed=matches[0]\n        assert sealed==record[\"raw_seal_record\"] and sealed[\"state\"]==\"SEALED\" and sealed[\"raw_decodes\"]==1\n        assert sealed[\"group\"]==group\n        assert sealed[\"path\"]==record[\"original_path\"]==row[\"original_encoded_locator\"][kind+\"_path\"]\n        assert sealed[\"encoding\"]==record[\"encoding\"]==\"zlib+base64\"\n        assert pin_identity158(sealed)==record[\"raw\"]==target[kind]==pin_identity158(row[kind+\"_record\"])\n        assert sealed[\"sha256\"]==row[kind+\"_sha256\"] and sealed[\"bytes\"]==row[kind+\"_bytes\"]\n        accepted[kind]=record[\"raw\"]\n    return accepted\n\ndef collect_previous171_members(manifest,registry,get):\n    INPUT_PAIRS,INPUT_MEMBERS,TOTAL_RAW_MEMBER_BYTES=171,342,128039886\n    baseline=manifest[\"baseline169\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    authority=manifest[\"history10_original_authority\"]\n    copy_authority=json.loads(get(manifest[\"history10_encoded_copy_authority\"]))\n    admission=json.loads(get(authority[\"root_admission\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    target_binding=json.loads(get(authority[\"target_binding\"]))\n    assert all(baseline[key] is True for key in (\n        \"all169_registry_module_records_and_order_preserved\",\n        \"all425_fetch_identities_and_order_preserved\",\"all_thirty_three_original_pair_bindings_preserved\"))\n    assert previous_manifest[\"schema\"]==\"p196.actual196-eleven-core169.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==169 and previous_manifest[\"input_members\"]==338\n    assert previous_manifest[\"input_raw_bytes\"]==126450179\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:425]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:33]\n    assert previous_manifest[\"base136\"]==manifest[\"base136\"]\n    assert previous_manifest[\"actual6_catalog\"]==manifest[\"actual6_catalog\"]\n    assert previous_manifest[\"transport_policy\"]==manifest[\"transport_policy\"]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:169]\n    assert previous_registry[\"schema\"]==\"p196-actual196-eleven-core02-input-registry169-v1\"\n    assert previous_registry[\"status\"]==\"EXACT_ACCEPTED_INPUT_UNION_167_PLUS_TWO_ORIGINAL_CORE01_PAIRS\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==169\n    assert pin_identity158(registry[\"base169_registry\"])==pin_identity158(metadata[\"original169_registry\"])==baseline[\"registry\"]\n    assert pin_identity158(metadata[\"original169_metadata\"])==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:169]==previous_registry[\"pairs\"]\n    assert registry[\"all169_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all169_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all274_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:169]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:274]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"P196_ACCEPTED_171_COMPLETE_MODULE_METADATA_V1\"\n    assert metadata[\"status\"]==\"CURRENT171_ROOT_ADMITTED_METADATA_RESTORATION_ONLY\"\n    assert metadata[\"registry\"]==manifest[\"registry\"]\n    assert metadata[\"counts\"]=={\"pairs\":171,\"members\":342,\"raw_member_bytes\":128039886,\n        \"source_bytes\":2134430,\"object_bytes\":125905456,\"base_pairs\":169,\"base_members\":338,\n        \"base_raw_bytes\":126450179,\"added_pairs\":2,\"added_members\":4,\"added_raw_bytes\":1589707,\n        \"accepted_project_edges\":277}\n    assert authority[\"original_input_registry\"]==previous_manifest[\"baseline167\"][\"registry\"]\n    assert authority[\"original_input_metadata\"]==previous_manifest[\"baseline167\"][\"module_map\"]\n    assert pin_identity158(registry[\"original_admission\"])==pin_identity158(metadata[\"original_admission\"])==authority[\"root_admission\"]\n    assert pin_identity158(registry[\"independent_original_review\"])==pin_identity158(metadata[\"independent_original_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(metadata[\"original_raw_authority\"])==authority[\"raw_seal\"]\n    assert pin_identity158(metadata[\"original_encoded_copy_authority\"])==manifest[\"history10_encoded_copy_authority\"]\n    assert copy_authority[\"schema\"]==\"P196_HISTORY10_ORIGINAL_TWO_PAIRS_PORTABLE_ENCODED_COPY_V1\"\n    assert copy_authority[\"status\"]==\"EXACT_ORIGINAL_ENCODED_TEXT_COPY_ONLY_NOT_RAW_SEAL_OR_ADMISSION\"\n    assert copy_authority[\"original_run\"]==admission[\"original_run\"]\n    assert pin_identity158(copy_authority[\"metadata_binding\"])==authority[\"target_binding\"]\n    assert copy_authority[\"counts\"]=={\"pairs\":2,\"members\":4,\"raw_declared_bytes\":1589707}\n    assert copy_authority[\"raw_payload_decodes\"]==copy_authority[\"proof_invocations\"]==0\n    assert copy_authority[\"root_admission_required_separately\"] is True\n    added=manifest[\"added_original_pairs\"][33:]\n    assert len(manifest[\"added_original_pairs\"])==35 and len(added)==2\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==[\"P196.Actual196BNongrowthSixthFinite\",\"P196.Actual196FullBExclusion\"]\n    assert [binding[\"original_group\"] for binding in added]==[\"b\",\"full_b\"]\n    assert [binding[\"original_group_index\"] for binding in added]==[0,0]\n    assert registry[\"pairs\"][169:]==[binding[\"registry_pair\"] for binding in added]\n    assert list(metadata[\"modules\"])[169:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert [record[\"module\"] for record in copy_authority[\"pairs\"]]==names\n    assert authority[\"complete_pairs\"]==2 and authority[\"printed_endpoints\"]==4\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0 and authority[\"original167_execution_scope_unchanged\"] is True\n    assert registry[\"frozen_R10_and_Core02_inputs_changed\"] is False and metadata[\"frozen_R10_and_Core02_inputs_changed\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    assert registry[\"new_proof_admissions\"]==metadata[\"new_proof_admissions\"]==0\n    assert registry[\"root_prior_admissions_materialized\"]==metadata[\"root_prior_admissions_materialized\"]==2\n    assert set(copy_authority[\"files\"])==set(copy_authority[\"original_record_texts\"])\n    assert set(copy_authority[\"files\"])=={binding[\"record_bindings\"][kind][\"original_path\"]\n        for binding in added for kind in (\"source\",\"object\")}\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous169_members(\n        previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==338 and len(original_verification)==33\n    assert sum(map(len,bodies.values()))==126450179\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    for binding,copied in zip(added,copy_authority[\"pairs\"]):\n        name=binding[\"module\"];group=binding[\"original_group\"];index=binding[\"original_group_index\"]\n        row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        accepted=validate_history10_original_authority(binding,row,admission,raw,review,target_binding,authority)\n        assert copied[\"module\"]==name and copied[\"group\"]==group\n        assert pin_identity158(copied[\"original_prefix\"])==binding[\"packet\"]==authority[\"groups\"][group][\"prefix\"]\n        assert pin_identity158(copied[\"original_manifest\"])==binding[\"original_collector_manifest\"]\n        packet_bytes=get(binding[\"packet\"])\n        assert 0<len(packet_bytes)<=manifest[\"limits\"][\"r10_maximum_original_prefix_bytes\"]==612644\n        packet_text=packet_bytes.decode(\"ascii\")\n        packet=json.loads(packet_text)\n        assert packet[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n        assert packet[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\"\n        assert packet[\"source_commit\"]==authority[\"source_commit\"] and packet[\"group\"]==group\n        assert str(packet[\"run_id\"])==\"52045560636\" and str(packet[\"run_attempt\"])==\"1\"\n        target=[item for item in target_binding[\"completed_pairs\"] if item[\"module\"]==name][0]\n        assert packet[\"source_plan_sha256\"]==target[\"plan\"][\"sha256\"]\n        assert packet[\"original_master_status\"]==authority[\"groups\"][group][\"original_master_status\"]\n        assert packet[\"original_process_returncode\"]==(1 if group==\"b\" else 0)\n        assert packet[\"accepted_input_count\"]==167 and packet[\"accepted_dependency_payloads_embedded\"] is False\n        assert packet[\"acceptance_claimed\"] is False and packet[\"original_master_was_not_rewritten\"] is True\n        assert packet[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True\n        assert packet[\"original_completed_targets\"]==packet[\"captured_complete_targets\"]==[name]\n        assert packet[\"captured_endpoint_count\"]==2 and packet[\"unaccepted_object_inventory\"]=={}\n        if group==\"b\":\n            assert type(packet[\"original_blocked_targets\"]) is list and len(packet[\"original_blocked_targets\"])==41\n        else:\n            assert packet[\"original_blocked_targets\"] is None\n        assert len(packet[\"captured_complete_pairs\"])==authority[\"groups\"][group][\"complete_pair_count\"]==1\n        pair=packet[\"captured_complete_pairs\"][0]\n        assert copied[\"original_complete_pair\"]==binding[\"original_complete_pair\"]==row[\"original_complete_pair\"]==pair\n        assert pair[\"index\"]==index and pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==row[\"original_target_metadata_binding\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        receipt_record=packet[\"files\"][pair[\"receipt_path\"]]\n        assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"]\n        assert receipt_record[\"bytes\"]==row[\"original_target_metadata_binding\"][\"bytes\"]\n        stages=pair[\"stages\"]\n        assert len(stages)==len(row[\"original_stages\"])==3\n        for stage,record,prefix in zip(stages,row[\"original_stages\"],\n                (\"strict-build-\",\"official-same-object-replay-\",\"audit-imported-endpoints-\")):\n            assert stage[\"name\"]==record[\"name\"]==prefix+str(index)\n            assert stage[\"exit_code\"]==record[\"exit_code\"]==0\n            assert stage[\"receipt_sha256\"]==record[\"receipt\"][\"sha256\"]\n            assert stage[\"log_sha256\"]==record[\"log\"][\"sha256\"]\n            for extension,key in ((\"json\",\"receipt\"),(\"log\",\"log\")):\n                saved=packet[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n                assert saved[\"sha256\"]==record[key][\"sha256\"] and saved[\"bytes\"]==record[key][\"bytes\"]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            assert selected[\"raw\"]==accepted[kind]\n            bounds=selected[\"original_character_slice\"]\n            start=bounds[\"start\"];end=bounds[\"end_exclusive\"]\n            assert type(start) is int and type(end) is int and 0<=start<end<=len(packet_text)\n            record_text=packet_text[start:end].encode(\"ascii\")\n            assert 0<len(record_text)<=manifest[\"limits\"][\"r10_maximum_original_record_text_bytes\"]==389440\n            check_pin(record_text,selected[\"record_text\"])\n            assert pin_identity158(selected[\"record_text\"])==pin_identity158(row[\"original_encoded_locator\"][kind+\"_record_text\"])\n            assert record_text==copy_authority[\"original_record_texts\"][selected[\"original_path\"]].encode(\"ascii\")\n            encoded=json.loads(record_text)\n            assert encoded==packet[\"files\"][selected[\"original_path\"]]==copy_authority[\"files\"][selected[\"original_path\"]]\n            assert set(encoded)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_data_characters\"]\n            assert digest(encoded[\"data\"].encode(\"ascii\"))==selected[\"compressed_base64_text_sha256\"]\n            canonical=json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\")\n            assert digest(canonical)==selected[\"canonical_record_sha256\"]==row[\"original_encoded_locator\"][kind+\"_record_sha256\"]\n            assert selected[\"compressed_base64_text_sha256\"]==row[\"original_encoded_locator\"][kind+\"_encoded_data_sha256\"]\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",\n            bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n            \"original_complete_prefix\":binding[\"packet\"],\"original_complete_pair\":pair,\n            \"original_raw_authority\":binding[\"original_raw_authority\"],\n            \"original_metadata_review\":binding[\"original_metadata_review\"],\n            \"original_target_binding\":binding[\"original_target_binding\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\n            \"both_original_raw_identities_verified\":True,\"record_texts_preserved\":True,\n            \"original_overall_run_conclusion\":\"failure\",\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==35\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==277\n    assert edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2134430\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==125905456\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\ndef validate_core02_original_authority(binding,row,admission,raw,review,target,authority):\n    name=binding[\"module\"];index=binding[\"original_group_index\"]\n    assert binding[\"original_group\"]==\"core\" and index in (0,1)\n    assert binding[\"original_admission\"]==row[\"original_admission\"]==authority[\"root_admission\"]\n    assert admission[\"schema\"]==\"p196.root.original-core02-two-pair-admission.v1\"\n    assert admission[\"status\"]==\"ADMITTED_ORIGINAL_STRICT_REPLAY_ENDPOINT_AUDIT_AND_RAW_IDENTITY\"\n    assert admission[\"reviewer\"]==\"root\" and admission[\"independent_reviewer\"]==\"orbit_route\"\n    assert admission[\"original_run\"]=={\"id\":52048175893,\"attempt\":1,\"event\":\"push\",\n        \"job_id\":160932636347,\"source\":authority[\"source_commit\"],\"terminal\":authority[\"terminal_report\"],\n        \"conclusion\":\"success\",\"accepted_inputs\":169,\"complete_targets\":2,\"printed_endpoints\":2,\n        \"failed\":0,\"blocked\":0}\n    assert authority[\"source_commit\"]==\"1320039647ec54d8df7b39772a7aa8a9f31e7fad\"\n    assert authority[\"terminal_report\"]==\"e94d5885dc558c1c9508b869e29f15f4af73f8c5\"\n    assert authority[\"run\"]==52048175893 and authority[\"attempt\"]==1 and authority[\"job\"]==160932636347\n    assert admission[\"independent_metadata_review\"]==binding[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert admission[\"independent_target_bindings\"]==authority[\"target_bindings\"]\n    assert admission[\"once_only_raw_seal\"]==binding[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert admission[\"original_complete_prefix\"]==binding[\"packet\"]==authority[\"original_prefix\"]\n    assert admission[\"delta\"]=={\"pairs\":2,\"members\":4,\"source_bytes\":14193,\"object_bytes\":420072,\n        \"raw_bytes\":434265,\"printed_endpoints\":2,\"direct_project_edges_added\":2}\n    assert admission[\"preservation\"]=={\"accepted_proofs_rebuilt\":0,\"old_raw_redecodes\":0,\n        \"original_reruns\":0,\"source_changes\":0,\"R11_frozen171_scope_changed\":False}\n    assert admission[\"actual196_resolved\"] is False\n    assert [item[\"module\"] for item in admission[\"completed_pairs\"]]==authority[\"modules\"]\n    assert target[\"schema\"]==\"p196.core02.original-target-metadata-binding.v1\"\n    assert target[\"status\"]==\"ORIGINAL_COMPLETE_THREE_STAGE_METADATA_VERIFIED_ROOT_RAW_IDENTITY_AND_ADMISSION_SEPARATE\"\n    assert target[\"module\"]==name and target[\"index\"]==index\n    assert target[\"original\"]=={\"source_commit\":authority[\"source_commit\"],\n        \"terminal_commit\":authority[\"terminal_report\"],\"run_id\":52048175893,\n        \"run_attempt\":1,\"job_id\":160932636347,\n        \"report_prefix\":\"reports/research/TwoFdaActual196ElevenCore02/52048175893_1/core/\"}\n    assert target[\"raw_decodes\"]==target[\"proof_invocations\"]==0\n    assert target[\"root_admission_claimed\"] is False and target[\"same_object_replay_observed\"] is True\n    assert binding[\"original_target_binding\"]==row[\"original_target_metadata_binding\"]==authority[\"target_bindings\"][index]\n    assert target[\"complete_prefix\"]==row[\"original_complete_prefix\"]==binding[\"packet\"]\n    assert target[\"receipt_manifest\"]==row[\"original_collector_manifest\"]==binding[\"original_collector_manifest\"]\n    assert target[\"target_receipt\"]==row[\"original_target_receipt\"]\n    assert target[\"stages\"]==row[\"original_stages\"]\n    assert target[\"imports\"]==row[\"imports\"]==[\"P196.Actual196BSecondNongrowingElevenAncestryCore\"]\n    assert target[\"endpoints\"]==row[\"printed_endpoints\"] and len(target[\"endpoints\"])==1\n    assert target[\"axioms\"]==row[\"axioms\"]\n    assert target[\"accepted_import_bindings\"]==row[\"original_accepted_import_bindings\"]\n    assert len(target[\"accepted_import_bindings\"])==1\n    assert target[\"source_reviews\"]==row[\"source_reviews\"]\n    assert target[\"accepted_input_authority\"][\"pairs\"]==169 and target[\"accepted_input_authority\"][\"members\"]==338\n    assert target[\"accepted_input_authority\"][\"raw_bytes\"]==126450179\n    for field,key in ((\"registry\",\"original_input_registry\"),(\"metadata\",\"original_input_metadata\"),\n                      (\"restoration_manifest\",\"original_input_restoration_manifest\")):\n        assert target[\"accepted_input_authority\"][field]==authority[key]\n    assert row[\"status\"]==\"ACCEPTED_ORIGINAL_CORE02_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR\"\n    assert row[\"original_source_ref\"]==authority[\"source_commit\"]\n    assert row[\"original_terminal_report_ref\"]==authority[\"terminal_report\"]\n    assert row[\"original_run\"]==52048175893 and row[\"original_attempt\"]==1\n    assert row[\"original_group\"]==\"core\" and row[\"original_group_index\"]==index\n    assert row[\"original_whole_run_conclusion\"]==authority[\"whole_conclusion\"]==\"success\"\n    assert row[\"new_compilation\"] is False and row[\"accepted_rebuild_required\"] is False\n    assert row[\"object_standalone_git_publication_claimed\"] is False\n    assert row[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert row[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert review[\"schema\"]==\"p196.core02.complete-independent-original-metadata-review.v1\"\n    assert review[\"status\"]==\"PASS_8499_DATA_PLUS10_EVIDENCE_SCOPE_DISPOSITIONS_ROOT_RAW_AND_ADMISSION_SEPARATE\"\n    assert review[\"reviewer\"]==\"/root/orbit_route\"\n    for key,value in ((\"source_commit\",authority[\"source_commit\"]),(\"terminal_commit\",authority[\"terminal_report\"]),\n                      (\"run_id\",52048175893),(\"attempt\",1),(\"job_id\",160932636347)):\n        assert review[\"original\"][key]==value\n    assert review[\"checks\"]=={\"lineage\":452,\"controls_inputs\":7528,\"stages_prefix\":457,\n        \"encoded_record_copy\":62,\"data_total\":8499,\"manual_scope_dispositions\":10,\"combined\":8509,\"findings\":0}\n    assert review[\"current_result\"]=={\"whole_original_run\":\"success\",\"complete_targets\":2,\n        \"printed_endpoints\":2,\"failed_targets\":0,\"blocked_targets\":0,\"accepted_inputs\":169,\n        \"new_source_bytes\":14193,\"new_object_bytes\":420072,\"new_raw_declared_bytes\":434265}\n    assert review[\"target_binding_records\"]==authority[\"target_bindings\"]\n    assert review[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert review[\"original_receipt_manifest\"]==authority[\"original_collector_manifest\"]\n    assert review[\"raw_source_object_decodes\"]==review[\"accepted_object_decodes\"]==review[\"proof_invocations\"]==0\n    assert review[\"original_reruns\"]==review[\"ref_mutations\"]==0 and review[\"root_admission_claimed\"] is False\n    assert raw[\"schema\"]==\"p196.root.original-core02-complete-four-record-raw-seal.v1\"\n    assert raw[\"status\"]==\"COMPLETE\" and raw[\"intent\"]==admission[\"once_only_raw_intent\"]\n    assert raw[\"independent_metadata_review\"]==authority[\"metadata_review\"]\n    assert raw[\"original_run\"]=={\"id\":52048175893,\"attempt\":1,\"source\":authority[\"source_commit\"],\n        \"terminal\":authority[\"terminal_report\"],\"conclusion\":\"success\"}\n    assert raw[\"original_prefix\"]==authority[\"original_prefix\"]\n    assert raw[\"raw_decodes\"]==len(raw[\"records\"])==4 and raw[\"raw_bytes\"]==434265\n    assert raw[\"old_raw_redecodes\"]==raw[\"proof_invocations\"]==raw[\"original_reruns\"]==0\n    assert raw[\"actual196_resolved\"] is False\n    sealed=[item for item in raw[\"records\"] if item[\"module\"]==name]\n    assert len(sealed)==2 and {item[\"kind\"] for item in sealed}=={\"source\",\"object\"}\n    admitted=admission[\"completed_pairs\"][index]\n    reconstructed=json.loads(json.dumps(target))\n    reconstructed[\"status\"]=\"ROOT_ADMITTED_ORIGINAL_PAIR\"\n    reconstructed[\"object\"][\"raw_identity_status\"]=\"ROOT_ORIGINAL_RAW_IDENTITY_SEALED\"\n    reconstructed[\"object\"][\"standalone_git_publication_claimed\"]=False\n    reconstructed[\"root_admission_claimed\"]=True\n    reconstructed[\"raw_byte_identity_status\"]=\"COMPLETE_SEALED_ORIGINAL_BYTES\"\n    reconstructed[\"admission_status\"]=\"ROOT_ADMITTED\"\n    reconstructed[\"root_raw_records\"]=sealed\n    assert reconstructed==admitted\n    accepted={}\n    for kind in (\"source\",\"object\"):\n        record=binding[\"record_bindings\"][kind]\n        matching=[item for item in sealed if item[\"kind\"]==kind]\n        assert len(matching)==1 and matching[0]==record[\"raw_seal_record\"]\n        observed=matching[0]\n        assert observed[\"state\"]==\"SEALED\" and observed[\"raw_decodes\"]==1\n        assert observed[\"path\"]==record[\"original_path\"]==row[\"original_encoded_locator\"][kind+\"_path\"]\n        assert observed[\"encoding\"]==record[\"encoding\"]==\"zlib+base64\"\n        assert pin_identity158(observed)==record[\"raw\"]==pin_identity158(target[kind])==pin_identity158(row[kind+\"_record\"])\n        assert observed[\"sha256\"]==row[kind+\"_sha256\"] and observed[\"bytes\"]==row[kind+\"_bytes\"]\n        assert target[kind][\"report_path\"]==observed[\"path\"]\n        accepted[kind]=record[\"raw\"]\n    assert len(target[\"stages\"])==3\n    for stage,role,prefix in zip(target[\"stages\"],(\"build\",\"replay\",\"endpoint_audit\"),\n            (\"strict-build-\",\"official-same-object-replay-\",\"audit-imported-endpoints-\")):\n        assert stage[\"role\"]==role and stage[\"name\"]==prefix+str(index) and stage[\"exit_code\"]==0\n    for endpoint in target[\"endpoints\"]:\n        assert target[\"axioms\"][endpoint]==[\"propext\",\"Classical.choice\",\"Quot.sound\"]\n    return accepted\n\n\ndef collect_previous173_members(manifest,registry,get):\n    INPUT_PAIRS=173\n    INPUT_MEMBERS=346\n    TOTAL_RAW_MEMBER_BYTES=128474151\n    MAX_DECODED_BYTES=134217728\n    baseline=manifest[\"baseline171\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    authority=manifest[\"core02_original_authority\"]\n    copy_authority=json.loads(get(manifest[\"core02_encoded_copy_authority\"]))\n    admission=json.loads(get(authority[\"root_admission\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    targets=[json.loads(get(pin)) for pin in authority[\"target_bindings\"]]\n    packet_bytes=get(authority[\"original_prefix\"])\n    assert all(baseline[key] is True for key in (\n        \"all171_registry_module_records_and_order_preserved\",\n        \"all435_fetch_identities_and_order_preserved\",\"all_thirty_five_original_pair_bindings_preserved\"))\n    assert previous_manifest[\"schema\"]==\"p196.actual196-a0-history171.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==171 and previous_manifest[\"input_members\"]==342\n    assert previous_manifest[\"input_raw_bytes\"]==128039886\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:435]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:35]\n    assert previous_manifest[\"base136\"]==manifest[\"base136\"]\n    assert previous_manifest[\"actual6_catalog\"]==manifest[\"actual6_catalog\"]\n    assert previous_manifest[\"transport_policy\"]==manifest[\"transport_policy\"]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:171]\n    assert previous_registry[\"schema\"]==\"P196_ACCEPTED_171_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert previous_registry[\"status\"]==\"CURRENT171_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==171\n    assert pin_identity158(registry[\"base171_registry\"])==pin_identity158(metadata[\"original171_registry\"])==baseline[\"registry\"]\n    assert pin_identity158(metadata[\"original171_metadata\"])==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:171]==previous_registry[\"pairs\"]\n    assert registry[\"all171_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all171_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all277_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:171]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:277]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"P196_ACCEPTED_173_COMPLETE_MODULE_METADATA_V1\"\n    assert metadata[\"status\"]==\"CURRENT173_ROOT_ADMITTED_METADATA_RESTORATION_ONLY\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":173,\"members\":346,\"raw_member_bytes\":128474151,\n        \"source_bytes\":2148623,\"object_bytes\":126325528,\"base_pairs\":171,\"base_members\":342,\n        \"base_raw_bytes\":128039886,\"added_pairs\":2,\"added_members\":4,\"added_raw_bytes\":434265,\n        \"accepted_project_edges\":279}\n    assert authority[\"original_input_registry\"]==previous_manifest[\"baseline169\"][\"registry\"]\n    assert authority[\"original_input_metadata\"]==previous_manifest[\"baseline169\"][\"module_map\"]\n    assert authority[\"original_input_restoration_manifest\"]==previous_manifest[\"baseline169\"][\"manifest\"]\n    assert pin_identity158(registry[\"original_admission\"])==pin_identity158(metadata[\"original_admission\"])==authority[\"root_admission\"]\n    assert pin_identity158(registry[\"independent_original_review\"])==pin_identity158(metadata[\"independent_original_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(metadata[\"original_raw_authority\"])==authority[\"raw_seal\"]\n    assert pin_identity158(metadata[\"original_encoded_copy_authority\"])==manifest[\"core02_encoded_copy_authority\"]\n    assert admission[\"original_encoded_copy\"]==manifest[\"core02_encoded_copy_authority\"]\n    assert review[\"exact_original_encoded_record_copy\"]==manifest[\"core02_encoded_copy_authority\"]\n    assert copy_authority[\"schema\"]==\"p196.core02.original-two-pair-encoded-record-copy.v1\"\n    assert copy_authority[\"status\"]==\"EXACT_ORIGINAL_ENCODED_JSON_AND_LEXEMES_DATA_ONLY_NOT_ADMISSION\"\n    assert copy_authority[\"source_commit\"]==authority[\"source_commit\"]\n    assert copy_authority[\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert copy_authority[\"run_id\"]==52048175893 and copy_authority[\"run_attempt\"]==1\n    assert copy_authority[\"job_id\"]==160932636347\n    assert copy_authority[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert copy_authority[\"original_receipt_manifest\"]==authority[\"original_collector_manifest\"]\n    assert copy_authority[\"counts\"]=={\"new_pairs\":2,\"new_records\":4,\"new_sources_bytes\":14193,\n        \"new_objects_bytes\":420072,\"new_raw_declared_bytes\":434265,\"accepted_input_pairs\":169}\n    assert copy_authority[\"raw_decodes\"]==copy_authority[\"proof_invocations\"]==copy_authority[\"accepted_payloads_copied\"]==0\n    assert copy_authority[\"root_admission_claimed\"] is False\n    added=manifest[\"added_original_pairs\"][35:]\n    assert len(manifest[\"added_original_pairs\"])==37 and len(added)==2\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==[\"P196.Actual196BSecondNongrowingElevenAncestryThirdCore\",\n                   \"P196.Actual196BSecondNongrowingElevenAncestryFourthCore\"]\n    assert [binding[\"original_group\"] for binding in added]==[\"core\",\"core\"]\n    assert [binding[\"original_group_index\"] for binding in added]==[0,1]\n    assert registry[\"pairs\"][171:]==[binding[\"registry_pair\"] for binding in added]\n    assert list(metadata[\"modules\"])[171:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert authority[\"complete_pairs\"]==authority[\"printed_endpoints\"]==2\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0 and authority[\"original169_execution_scope_unchanged\"] is True\n    assert registry[\"frozen_R11_inputs_changed\"] is False and metadata[\"frozen_R11_inputs_changed\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    assert registry[\"new_proof_admissions\"]==metadata[\"new_proof_admissions\"]==0\n    assert registry[\"root_prior_admissions_materialized\"]==metadata[\"root_prior_admissions_materialized\"]==2\n    paths={binding[\"record_bindings\"][kind][\"original_path\"] for binding in added for kind in (\"source\",\"object\")}\n    assert len(paths)==4\n    assert set(copy_authority[\"files\"])==set(copy_authority[\"exact_original_lexemes\"])==paths\n    assert len(copy_authority[\"record_bindings\"])==4\n    assert {record[\"record_key\"] for record in copy_authority[\"record_bindings\"]}==paths\n    assert 0<len(packet_bytes)<=manifest[\"limits\"][\"core02_maximum_original_prefix_bytes\"]==402253\n    packet_text=packet_bytes.decode(\"ascii\");packet=json.loads(packet_text)\n    assert packet[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n    assert packet[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\"\n    assert packet[\"source_commit\"]==authority[\"source_commit\"] and packet[\"group\"]==\"core\"\n    assert str(packet[\"run_id\"])==\"52048175893\" and str(packet[\"run_attempt\"])==\"1\"\n    assert packet[\"source_plan_sha256\"]==authority[\"original_plan_sha256\"]==\"7a1e060db8098a17bd1c85ce8d96aa6f1954a74b6b13c4adcebc2607599729f8\"\n    assert packet[\"original_master_status\"]==\"passed\" and packet[\"original_process_returncode\"]==0\n    assert packet[\"accepted_input_count\"]==169 and packet[\"accepted_dependency_payloads_embedded\"] is False\n    assert packet[\"acceptance_claimed\"] is False and packet[\"original_master_was_not_rewritten\"] is True\n    assert packet[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True\n    assert packet[\"original_completed_targets\"]==packet[\"captured_complete_targets\"]==names\n    assert packet[\"captured_endpoint_count\"]==2 and packet[\"unaccepted_object_inventory\"]=={}\n    assert packet[\"original_blocked_targets\"] is None and len(packet[\"captured_complete_pairs\"])==2\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous171_members(\n        previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==342 and len(original_verification)==35\n    assert sum(map(len,bodies.values()))==128039886\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    for binding,target in zip(added,targets):\n        name=binding[\"module\"];index=binding[\"original_group_index\"];row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        accepted=validate_core02_original_authority(binding,row,admission,raw,review,target,authority)\n        assert target[\"encoded_copy_packet\"]==manifest[\"core02_encoded_copy_authority\"]\n        assert binding[\"packet\"]==authority[\"original_prefix\"]\n        assert binding[\"original_collector_manifest\"]==authority[\"original_collector_manifest\"]\n        pair=packet[\"captured_complete_pairs\"][index]\n        assert binding[\"original_complete_pair\"]==row[\"original_complete_pair\"]==pair\n        assert pair[\"module\"]==name and pair[\"index\"]==index\n        assert pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==row[\"original_target_receipt\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        receipt_record=packet[\"files\"][pair[\"receipt_path\"]]\n        assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"]\n        assert receipt_record[\"bytes\"]==row[\"original_target_receipt\"][\"bytes\"]\n        assert len(pair[\"stages\"])==3\n        for stage,record in zip(pair[\"stages\"],target[\"stages\"]):\n            assert stage[\"name\"]==record[\"name\"] and stage[\"exit_code\"]==record[\"exit_code\"]==0\n            assert stage[\"receipt_sha256\"]==record[\"receipt\"][\"sha256\"] and stage[\"log_sha256\"]==record[\"log\"][\"sha256\"]\n            for extension,key in ((\"json\",\"receipt\"),(\"log\",\"log\")):\n                saved=packet[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n                assert saved[\"sha256\"]==record[key][\"sha256\"] and saved[\"bytes\"]==record[key][\"bytes\"]\n        assert len(target[\"encoded_records\"])==2\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            assert selected[\"raw\"]==accepted[kind]\n            path=selected[\"original_path\"]\n            descriptors=[item for item in copy_authority[\"record_bindings\"] if item[\"record_key\"]==path]\n            assert len(descriptors)==1 and descriptors[0] in target[\"encoded_records\"]\n            descriptor=descriptors[0]\n            assert descriptor[\"original_prefix_packet\"]==authority[\"original_prefix\"]\n            assert descriptor[\"raw_declared\"]=={\"bytes\":selected[\"raw\"][\"bytes\"],\"sha256\":selected[\"raw\"][\"sha256\"]}\n            bounds=selected[\"original_character_slice\"];start=bounds[\"start\"];end=bounds[\"end_exclusive\"]\n            assert type(start) is int and type(end) is int and 0<=start<end<=len(packet_text)\n            assert start==descriptor[\"record_start_character\"] and end==descriptor[\"record_end_character\"]\n            record_text=packet_text[start:end].encode(\"ascii\")\n            assert 0<len(record_text)<=manifest[\"limits\"][\"core02_maximum_original_record_text_bytes\"]==92484\n            check_pin(record_text,selected[\"record_text\"])\n            assert selected[\"record_text\"]==descriptor[\"exact_record_lexeme_identity\"]\n            assert pin_identity158(selected[\"record_text\"])==pin_identity158(row[\"original_encoded_locator\"][kind+\"_record_text\"])\n            copied=copy_authority[\"exact_original_lexemes\"][path]\n            assert copied[\"text\"].encode(\"ascii\")==record_text and copied[\"identity\"]==selected[\"record_text\"]\n            assert copied[\"start_character\"]==start and copied[\"end_character\"]==end\n            encoded=json.loads(record_text)\n            assert encoded==packet[\"files\"][path]==copy_authority[\"files\"][path]\n            assert set(encoded)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==descriptor[\"encoding\"]==\"zlib+base64\"\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert type(encoded[\"data\"]) is str\n            assert len(encoded[\"data\"])==selected[\"encoded_data_characters\"]==descriptor[\"encoded_characters\"]\n            encoded_bytes=encoded[\"data\"].encode(\"ascii\")\n            check_pin(encoded_bytes,descriptor[\"encoded_string_identity\"])\n            assert digest(encoded_bytes)==selected[\"compressed_base64_text_sha256\"]\n            canonical=json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\")\n            check_pin(canonical,descriptor[\"compact_record_identity\"])\n            assert digest(canonical)==selected[\"canonical_record_sha256\"]==row[\"original_encoded_locator\"][kind+\"_record_sha256\"]\n            assert selected[\"compressed_base64_text_sha256\"]==row[\"original_encoded_locator\"][kind+\"_encoded_data_sha256\"]\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        for observed_import in target[\"accepted_import_bindings\"]:\n            assert observed_import[\"module\"] in previous_metadata[\"modules\"]\n            original_import=previous_metadata[\"modules\"][observed_import[\"module\"]]\n            assert observed_import[\"source_sha256\"]==original_import[\"source_sha256\"]\n            assert observed_import[\"object_sha256\"]==original_import[\"object_sha256\"]\n        observed_predecessors={} if index==0 else {names[0]:metadata[\"modules\"][names[0]][\"object_sha256\"]}\n        assert row[\"original_predecessor_objects\"]==observed_predecessors\n        original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n            \"original_complete_prefix\":binding[\"packet\"],\"original_complete_pair\":pair,\n            \"original_raw_authority\":binding[\"original_raw_authority\"],\n            \"original_metadata_review\":binding[\"original_metadata_review\"],\n            \"original_target_binding\":binding[\"original_target_binding\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\n            \"both_original_raw_identities_verified\":True,\"record_texts_preserved\":True,\n            \"original_overall_run_conclusion\":\"success\",\"original_accepted_input_pairs\":169,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==37\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==279 and edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2148623\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==126325528\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\n\ndef read_core11_original_packets(authority,get):\n    transport=json.loads(get(authority[\"bounded_transport\"]))\n    assert transport[\"schema\"]==\"P196_CORE11_ORIGINAL_GROWING_PAIR_ENCODED_TRANSPORT_V1\"\n    assert transport[\"status\"]==\"EXACT_UNCHANGED_ORIGINAL_RECORDS_BOUNDED_TEXT_PACKET\"\n    assert transport[\"packet\"]==authority[\"encoded_copy\"]\n    assert transport[\"encoding\"]==\"raw_utf8_json\" and transport[\"files_field\"]==\"files\"\n    assert transport[\"records\"]==2 and transport[\"raw_member_bytes\"]==1239678\n    assert transport[\"maximum_text_fetch_bytes\"]==MAX_FETCH_BYTES==2097152\n    assert transport[\"root_once_only_raw_authority\"]==authority[\"raw_seal\"]\n    assert transport[\"records_modified\"] is False and transport[\"raw_decodes\"]==transport[\"proof_invocations\"]==0\n    copy_bytes=get(authority[\"encoded_copy\"]);original_bytes=get(authority[\"original_prefix\"])\n    assert 0<len(copy_bytes)<=authority[\"encoded_copy\"][\"bytes\"]==557715\n    assert 0<len(original_bytes)<=authority[\"original_prefix\"][\"bytes\"]==790964\n    copied=json.loads(copy_bytes.decode(\"ascii\"));original=json.loads(original_bytes.decode(\"ascii\"))\n    assert copied[\"schema\"]==\"P196_CORE11_ORIGINAL_GROWING_PAIR_OPAQUE_ENCODED_COPY_V1\"\n    assert copied[\"source_commit\"]==authority[\"source_commit\"]\n    assert copied[\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert copied[\"run\"]==52089737556 and copied[\"attempt\"]==1\n    assert copied[\"original_prefix\"]==authority[\"original_prefix\"]\n    assert copied[\"records_unchanged\"] is True and copied[\"raw_decode_count\"]==0\n    assert original[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n    assert original[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\"\n    assert original[\"group\"]==\"core\" and original[\"source_commit\"]==authority[\"source_commit\"]\n    assert str(original[\"run_id\"])==\"52089737556\" and str(original[\"run_attempt\"])==\"1\"\n    assert original[\"source_plan_sha256\"]==authority[\"original_plan_sha256\"]\n    assert original[\"original_master_status\"]==\"failed\" and original[\"original_process_returncode\"]==1\n    assert original[\"original_completed_targets\"]==original[\"captured_complete_targets\"]==authority[\"modules\"]\n    assert original[\"original_blocked_targets\"]==authority[\"blocked_modules\"]\n    assert len(original[\"captured_complete_pairs\"])==original[\"captured_endpoint_count\"]==1\n    assert original[\"accepted_input_count\"]==173 and original[\"accepted_dependency_payloads_embedded\"] is False\n    assert original[\"acceptance_claimed\"] is False and original[\"original_master_was_not_rewritten\"] is True\n    assert original[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True\n    assert original[\"unaccepted_object_inventory\"]=={}\n    return copied,original\n\n\ndef validate_core11_original_authority(binding,row,admission,raw,review,target,\n        raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):\n    name=binding[\"module\"]\n    assert name==\"P196.Actual196BSecondNongrowingRootOneGrowingRestriction\"\n    assert binding[\"original_group\"]==\"core\" and binding[\"original_group_index\"]==0\n    assert authority[\"source_commit\"]==\"2e8a5d1adb64b22f9eb5cc342c91f9b1cb29d4cf\"\n    assert authority[\"terminal_report\"]==\"00f2f05ad17ba24ed2b2370589fde03d05e3d956\"\n    assert authority[\"run\"]==52089737556 and authority[\"attempt\"]==1 and authority[\"job\"]==161065450349\n    assert admission[\"schema\"]==\"P196_ROOT_CORE11_ORIGINAL_GROWING_PAIR_ADMISSION_V1\"\n    assert admission[\"status\"]==\"ACCEPTED_ORIGINAL_ONE_PAIR_NO_REBUILD\" and admission[\"owner\"]==\"/root\"\n    assert admission[\"source_commit\"]==authority[\"source_commit\"]\n    assert admission[\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert admission[\"original_run\"]==52089737556 and admission[\"original_attempt\"]==1\n    assert admission[\"event\"]==\"push\" and admission[\"whole_run_conclusion\"]==\"failure\"\n    assert admission[\"metadata_review\"]==binding[\"original_metadata_review\"]==row[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert admission[\"complete_target_bindings\"]==binding[\"original_target_binding\"]==row[\"original_target_metadata_binding\"]==authority[\"target_binding\"]\n    assert admission[\"raw_authority\"]==binding[\"original_raw_authority\"]==row[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert admission[\"encoded_copy\"]==authority[\"encoded_copy\"]\n    assert admission[\"bounded_transport\"]==authority[\"bounded_transport\"]\n    assert admission[\"input173_registry\"]==authority[\"original_input_registry\"]\n    assert admission[\"input173_metadata\"]==authority[\"original_input_metadata\"]\n    assert admission[\"counts\"]=={\"pairs\":1,\"members\":2,\"raw_bytes\":1239678,\"source_bytes\":10454,\n        \"object_bytes\":1229224,\"printed_endpoints\":1,\"root_binding_checks\":57,\"failed_targets\":1,\"blocked_targets\":3}\n    assert len(admission[\"accepted_pairs\"])==1\n    pair=admission[\"accepted_pairs\"][0]\n    assert pair[\"module\"]==name\n    assert all(row[key]==value for key,value in pair.items() if key!=\"module\")\n    assert admission[\"failed_modules\"]==authority[\"failed_modules\"]\n    assert admission[\"blocked_modules\"]==authority[\"blocked_modules\"]\n    assert admission[\"original_failure_unchanged\"] is True\n    assert admission[\"source_or_proof_changes\"]==admission[\"accepted_proof_rebuilds\"]==admission[\"raw_redecodes\"]==0\n    assert admission[\"actual196_resolved\"] is False\n    assert row[\"original_admission\"]==binding[\"original_admission\"]==authority[\"root_admission\"]\n    assert row[\"status\"]==\"ACCEPTED_ORIGINAL_CORE11_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR\"\n    assert row[\"new_compilation\"] is False and row[\"accepted_rebuild_required\"] is False\n    assert row[\"object_standalone_git_publication_claimed\"] is True\n    assert row[\"original_group\"]==\"core\" and row[\"original_group_index\"]==0\n    assert row[\"original_whole_run_conclusion\"]==\"failure\"\n    assert target[\"schema\"]==\"p196.core11.original-completed-target-independent-binding.v1\"\n    assert target[\"status\"]==\"ONE_ORIGINAL_COMPLETE_TRIPLE_METADATA_VERIFIED_ROOT_ADMISSION_SEPARATE\"\n    assert target[\"reviewer\"]==\"/root/construction\"\n    assert target[\"original_source_commit\"]==authority[\"source_commit\"]\n    assert target[\"original_terminal_commit\"]==authority[\"terminal_report\"]\n    assert target[\"original_run\"]==52089737556 and target[\"original_attempt\"]==1 and target[\"original_job\"]==161065450349\n    assert target[\"original_group\"]==\"core\" and target[\"original_index\"]==0 and target[\"module\"]==name\n    assert target[\"object_standalone_git_publication_claimed\"] is True\n    assert target[\"complete_prefix\"]==authority[\"original_prefix\"]==row[\"original_complete_prefix\"]\n    assert target[\"original_target_receipt\"]==authority[\"target_receipt\"]==row[\"original_target_receipt\"]\n    assert target[\"raw_authority\"]==authority[\"raw_seal\"]\n    assert target[\"raw_member_manifest\"]==authority[\"raw_manifest\"]\n    assert target[\"raw_results\"]==authority[\"raw_results\"]\n    assert pin_identity158(target[\"fixed_input_registry\"])==authority[\"original_input_registry\"]\n    assert target[\"fixed_input_metadata\"]==authority[\"original_input_metadata\"]\n    assert target[\"raw_decodes_by_reviewer\"]==target[\"proof_invocations_by_reviewer\"]==0\n    assert target[\"original_run_repeated\"] is False and target[\"canonical_admission\"] is False\n    assert target[\"registry_mutated\"] is False and target[\"actual196_resolved\"] is False\n    assert target[\"imports\"]==row[\"imports\"]==[\"P196.Actual196BSecondNongrowingElevenAncestryCore\"]\n    assert target[\"namespace\"]==row[\"namespace\"] and target[\"resource_options\"]==row[\"resource_options\"]\n    assert target[\"printed_endpoints\"]==row[\"printed_endpoints\"] and len(target[\"printed_endpoints\"])==1\n    assert target[\"printed_endpoint_literals\"]==row[\"printed_endpoint_literals\"]\n    assert target[\"axioms\"]==row[\"axioms\"]\n    assert target[\"source_mathematical_reviews\"]==row[\"source_reviews\"]\n    assert target[\"source_provenances\"]==row[\"source_provenances\"]\n    assert target[\"current_source_binding\"]==row[\"current_source_binding\"]\n    assert len(target[\"direct_accepted_import_records\"])==1\n    for imported in target[\"direct_accepted_import_records\"]:\n        assert imported[\"module\"] in previous_metadata[\"modules\"]\n        assert imported[\"record\"]==previous_metadata[\"modules\"][imported[\"module\"]]\n    assert target_receipt==target[\"full_original_target_record\"]\n    assert target_receipt[\"status\"]==\"passed\" and target_receipt[\"stage\"]==\"complete\"\n    assert target_receipt[\"module\"]==name and target_receipt[\"endpoints\"]==row[\"printed_endpoints\"]\n    assert target_receipt[\"completed_predecessors\"]==[] and target_receipt[\"predecessor_objects\"]=={}\n    assert target_receipt[\"source_sha256\"]==row[\"source_sha256\"]\n    assert target_receipt[\"object_sha256\"]==row[\"object_sha256\"]\n    assert target_receipt[\"build_axioms\"]==target_receipt[\"axioms\"]==row[\"axioms\"]\n    assert target_receipt[\"audit_source_sha256\"]==target[\"imported_audit_source\"][\"sha256\"]\n    assert all(target_receipt[field] is True for field in (\n        \"source_unchanged\",\"object_unchanged\",\"object_unchanged_after_replay\",\"strict_object_and_replayed_object_identical\"))\n    assert len(target[\"stages\"])==len(stage_receipts)==3\n    roles=(\"build\",\"replay\",\"endpoint_audit\")\n    names=(\"strict-build-0\",\"official-same-object-replay-0\",\"audit-imported-endpoints-0\")\n    for role,wanted,stage,receipt in zip(roles,names,target[\"stages\"],stage_receipts):\n        assert stage[\"name\"]==wanted and stage[\"receipt\"]==row[\"original_stage_receipts\"][role]\n        assert stage[\"log\"]==row[\"original_stage_logs\"][role]\n        assert receipt==stage[\"complete_original_record\"]==target_receipt[role]\n        assert receipt[\"name\"]==wanted and receipt[\"status\"]==\"passed\" and receipt[\"exit_code\"]==0\n        assert receipt[\"wall_timeout\"] is False\n        assert receipt[\"cpu_limit_seconds\"]==1200 and receipt[\"wall_limit_seconds\"]==1210\n        assert receipt[\"address_space_limit_bytes\"]==8589934592 and receipt[\"LEAN_NUM_THREADS\"]==\"1\"\n        assert len(receipt[\"cpu_affinity\"])==1 and 0<=receipt[\"seconds\"]<=1210\n        assert 0<=receipt[\"cpu_user_seconds\"]+receipt[\"cpu_system_seconds\"]<=1200\n        assert 0<=receipt[\"max_child_rss_so_far_kib\"]<=8388608\n        assert receipt[\"log_sha256\"]==stage[\"log\"][\"sha256\"]\n    for endpoint in target[\"printed_endpoints\"]:\n        assert target[\"axioms\"][endpoint]==[\"propext\",\"Classical.choice\",\"Quot.sound\"]\n    assert review[\"schema\"]==\"p196.core11.complete-independent-original-metadata-review.v1\"\n    assert review[\"status\"]==\"COMPLETE_INDEPENDENT_METADATA_PASS_ROOT_RAW_SEAL_REUSED\"\n    assert review[\"reviewer\"]==\"/root/construction\"\n    assert review[\"result\"][\"data_failed\"]==0 and review[\"result\"][\"total_passed\"]==2883\n    assert review[\"result\"][\"findings\"]==[] and review[\"result\"][\"candidate_changes\"]==0\n    assert review[\"original\"][\"source_commit\"]==authority[\"source_commit\"]\n    assert review[\"original\"][\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert review[\"original\"][\"run\"]==52089737556 and review[\"original\"][\"attempt\"]==1\n    assert review[\"original\"][\"job\"]==161065450349\n    assert review[\"outcome\"][\"whole_group\"]==\"failed\"\n    assert review[\"outcome\"][\"completed_targets\"]==authority[\"modules\"]\n    assert review[\"outcome\"][\"failed_targets\"]==authority[\"failed_modules\"]\n    assert review[\"outcome\"][\"blocked_targets\"]==authority[\"blocked_modules\"]\n    assert review[\"outcome\"][\"new_verified_raw_members\"]==2 and review[\"outcome\"][\"new_verified_raw_bytes\"]==1239678\n    assert review[\"completed_pair\"][\"complete_target_binding\"]==authority[\"target_binding\"]\n    assert review[\"root_raw_authority\"]==authority[\"raw_seal\"] and review[\"original_prefix\"]==authority[\"original_prefix\"]\n    assert raw[\"schema\"]==\"P196_CORE11_ROOT_COMPLETE_ONCE_ONLY_RAW_SEAL_V1\"\n    assert raw[\"status\"]==\"COMPLETE_TWO_NEW_ORIGINAL_MEMBERS\"\n    assert raw[\"source\"]==authority[\"source_commit\"] and raw[\"terminal\"]==authority[\"terminal_report\"]\n    assert raw[\"run\"]==52089737556 and raw[\"attempt\"]==1 and raw[\"manifest\"]==authority[\"raw_manifest\"]\n    assert raw[\"raw_members\"]==raw[\"base64_calls\"]==raw[\"zlib_decodes\"]==2\n    assert raw[\"raw_bytes\"]==1239678 and raw[\"prior_accepted_redecodes\"]==0\n    assert raw[\"prior_seals\"]==\"COMPLETE_NEVER_REDECODE\"\n    assert len(raw[\"member_results\"])==len(raw_manifest)==len(raw_results)==2\n    for index,kind in enumerate((\"source\",\"object\")):\n        selected=binding[\"record_bindings\"][kind];member=raw_manifest[index]\n        sealed=raw[\"member_results\"][index];result=raw_results[index]\n        assert sealed[\"index\"]==member[\"index\"]==index\n        assert sealed[\"module\"]==member[\"module\"]==name and sealed[\"role\"]==member[\"role\"]==kind\n        assert sealed[\"raw\"]==member[\"raw\"]==selected[\"raw\"]==target[kind]==pin_identity158(row[kind+\"_record\"])\n        assert sealed[\"result\"]==authority[\"raw_results\"][index]\n        assert member[\"group\"]==\"core\" and member[\"prefix\"]==authority[\"original_prefix\"]\n        assert member[\"path\"]==selected[\"original_path\"]\n        assert member[\"original_encoded_record\"]==selected[\"compact_record\"]\n        assert member[\"encoded_chars\"]==selected[\"encoded_characters\"]\n        assert result[\"schema\"]==\"P196_CORE11_ONCE_ONLY_RAW_MEMBER_V1\" and result[\"status\"]==\"PASS_RAW_IDENTITIES\"\n        assert result[\"intent\"]==raw[\"intent\"] and result[\"start\"]==sealed[\"start\"]\n        assert result[\"member\"]==member and result[\"actual\"]==selected[\"raw\"]\n        assert result[\"base64_calls\"]==result[\"zlib_decodes\"]==1 and result[\"prior_accepted_redecodes\"]==0\n        assert result[\"original_encoded_record_unchanged\"] is True and result[\"acceptance_claimed\"] is False\n        assert selected[\"raw\"][\"sha256\"]==row[kind+\"_sha256\"] and selected[\"raw\"][\"bytes\"]==row[kind+\"_bytes\"]\n        assert member==selected[\"original_raw_manifest_member\"]\n    return {kind:binding[\"record_bindings\"][kind][\"raw\"] for kind in (\"source\",\"object\")}\n\n\ndef collect_previous174_members(manifest,registry,get):\n    INPUT_PAIRS=174\n    INPUT_MEMBERS=348\n    TOTAL_RAW_MEMBER_BYTES=129713829\n    MAX_DECODED_BYTES=134217728\n    baseline=manifest[\"baseline173\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    authority=manifest[\"core11_original_authority\"]\n    admission=json.loads(get(authority[\"root_admission\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    target=json.loads(get(authority[\"target_binding\"]))\n    raw_manifest=json.loads(get(authority[\"raw_manifest\"]))\n    raw_results=[json.loads(get(pin)) for pin in authority[\"raw_results\"]]\n    target_receipt=json.loads(get(authority[\"target_receipt\"]))\n    stage_receipts=[json.loads(get(pin)) for pin in authority[\"stage_receipts\"]]\n    copied,original=read_core11_original_packets(authority,get)\n    assert all(baseline[key] is True for key in (\n        \"all173_registry_module_records_and_order_preserved\",\n        \"all445_fetch_identities_and_order_preserved\",\"all_thirty_seven_original_pair_bindings_preserved\"))\n    assert previous_manifest[\"schema\"]==\"p196.actual196-eleven-core173.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==173 and previous_manifest[\"input_members\"]==346\n    assert previous_manifest[\"input_raw_bytes\"]==128474151\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:445]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:37]\n    assert previous_manifest[\"base136\"]==manifest[\"base136\"]\n    assert previous_manifest[\"actual6_catalog\"]==manifest[\"actual6_catalog\"]\n    assert previous_manifest[\"transport_policy\"]==manifest[\"transport_policy\"]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:173]\n    assert previous_registry[\"schema\"]==\"P196_ACCEPTED_173_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert previous_registry[\"status\"]==\"CURRENT173_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==173\n    assert pin_identity158(registry[\"base173_registry\"])==pin_identity158(metadata[\"original173_registry\"])==baseline[\"registry\"]\n    assert pin_identity158(metadata[\"original173_metadata\"])==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:173]==previous_registry[\"pairs\"]\n    assert registry[\"all173_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all173_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all279_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:173]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:279]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"P196_ACCEPTED_174_COMPLETE_MODULE_METADATA_V1\"\n    assert metadata[\"status\"]==\"CURRENT174_ROOT_ADMITTED_METADATA_RESTORATION_ONLY\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":174,\"members\":348,\"raw_member_bytes\":129713829,\n        \"source_bytes\":2159077,\"object_bytes\":127554752,\"base_pairs\":173,\"base_members\":346,\n        \"base_raw_bytes\":128474151,\"added_pairs\":1,\"added_members\":2,\"added_raw_bytes\":1239678,\n        \"accepted_project_edges\":280}\n    assert authority[\"original_input_registry\"]==baseline[\"registry\"]\n    assert authority[\"original_input_metadata\"]==baseline[\"module_map\"]\n    assert pin_identity158(registry[\"original_admission\"])==pin_identity158(metadata[\"original_admission\"])==authority[\"root_admission\"]\n    assert pin_identity158(registry[\"independent_original_review\"])==pin_identity158(metadata[\"independent_original_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(metadata[\"original_raw_authority\"])==authority[\"raw_seal\"]\n    assert pin_identity158(metadata[\"original_encoded_copy_authority\"])==authority[\"encoded_copy\"]\n    assert pin_identity158(metadata[\"original_encoded_bounded_transport\"])==authority[\"bounded_transport\"]\n    assert registry[\"frozen_Core11_inputs_changed\"] is False and metadata[\"frozen_Core11_inputs_changed\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    assert registry[\"new_proof_admissions\"]==metadata[\"new_proof_admissions\"]==0\n    assert registry[\"root_prior_admissions_materialized\"]==metadata[\"root_prior_admissions_materialized\"]==1\n    added=manifest[\"added_original_pairs\"][37:]\n    assert len(manifest[\"added_original_pairs\"])==38 and len(added)==1\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==[\"P196.Actual196BSecondNongrowingRootOneGrowingRestriction\"]\n    assert registry[\"pairs\"][173:]==[binding[\"registry_pair\"] for binding in added]\n    assert list(metadata[\"modules\"])[173:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert authority[\"complete_pairs\"]==authority[\"printed_endpoints\"]==1\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0 and authority[\"original173_execution_scope_unchanged\"] is True\n    assert authority[\"whole_conclusion\"]==\"failure\"\n    paths={binding[\"record_bindings\"][kind][\"original_path\"] for binding in added for kind in (\"source\",\"object\")}\n    assert len(paths)==2 and set(copied[\"files\"])==paths\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous173_members(\n        previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==346 and len(original_verification)==37\n    assert sum(map(len,bodies.values()))==128474151\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    binding=added[0];name=binding[\"module\"];row=metadata[\"modules\"][name]\n    assert binding[\"accepted_metadata_record\"]==row\n    accepted=validate_core11_original_authority(binding,row,admission,raw,review,target,\n        raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority)\n    pair=original[\"captured_complete_pairs\"][0]\n    assert binding[\"original_complete_pair\"]==target[\"full_original_prefix_pair\"]==pair\n    assert pair[\"module\"]==name and pair[\"index\"]==0\n    assert pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n    assert pair[\"receipt_sha256\"]==row[\"original_target_receipt\"][\"sha256\"]\n    assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n    receipt_record=original[\"files\"][pair[\"receipt_path\"]]\n    assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"] and receipt_record[\"bytes\"]==row[\"original_target_receipt\"][\"bytes\"]\n    assert len(pair[\"stages\"])==3\n    for stage,record in zip(pair[\"stages\"],target[\"stages\"]):\n        assert stage[\"name\"]==record[\"name\"] and stage[\"exit_code\"]==0\n        assert stage[\"receipt_sha256\"]==record[\"receipt\"][\"sha256\"] and stage[\"log_sha256\"]==record[\"log\"][\"sha256\"]\n        for extension,key in ((\"json\",\"receipt\"),(\"log\",\"log\")):\n            saved=original[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n            assert saved[\"sha256\"]==record[key][\"sha256\"] and saved[\"bytes\"]==record[key][\"bytes\"]\n    for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n        selected=binding[\"record_bindings\"][kind]\n        rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n        assert selected[\"destination\"]==row[kind]==rel\n        assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n        assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n        assert selected[\"raw\"]==accepted[kind]\n        path=selected[\"original_path\"];encoded=copied[\"files\"][path]\n        assert encoded==original[\"files\"][path]\n        assert set(encoded)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n        assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n        assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n        assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_characters\"]\n        check_pin(encoded[\"data\"].encode(\"ascii\"),selected[\"encoded_data_identity\"])\n        canonical=json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\")\n        check_pin(canonical,selected[\"compact_record\"])\n        assert selected[\"compact_record\"]==row[\"original_encoded_locator\"][kind+\"_record\"]\n        matched=[item for item in target[\"encoded_original_records\"] if item[\"role\"]==kind]\n        assert len(matched)==1 and matched[0][\"path\"]==path\n        assert matched[0][\"record\"]==selected[\"compact_record\"] and matched[0][\"encoded_chars\"]==selected[\"encoded_characters\"]\n        body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n        assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n        assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n        bodies[rel]=body;pins[rel]=selected[\"raw\"]\n    assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]==1239678\n    imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n    assert imports==binding[\"imports\"]==row[\"imports\"]\n    original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n        \"original_complete_prefix\":authority[\"original_prefix\"],\"original_complete_pair\":pair,\n        \"original_raw_authority\":binding[\"original_raw_authority\"],\n        \"original_metadata_review\":binding[\"original_metadata_review\"],\n        \"original_target_binding\":binding[\"original_target_binding\"],\n        \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\n        \"both_original_raw_identities_verified\":True,\"encoded_record_streams_preserved\":True,\n        \"original_overall_run_conclusion\":\"failure\",\"original_accepted_input_pairs\":173,\n        \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==38\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==280 and edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2159077\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==127554752\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\n\ndef read_core12_original_packets(authority,get):\n    transport=json.loads(get(authority[\"bounded_transport\"]))\n    assert transport[\"schema\"]==\"p196.core12.unchanged-original-raw-transport.v1\"\n    assert transport[\"packet\"]==authority[\"encoded_copy\"] and transport[\"raw_seal\"]==authority[\"raw_seal\"]\n    assert transport[\"encoding\"]==\"raw_utf8_json\" and transport[\"files_field\"]==\"files\"\n    assert transport[\"records\"]==4 and transport[\"raw_decodes\"]==0\n    copied=json.loads(get(authority[\"encoded_copy\"]))\n    original=json.loads(get(authority[\"original_prefix\"]))\n    assert copied[\"schema\"]==\"p196.core12.unchanged-original-record-copy.v1\"\n    assert copied[\"source\"]==authority[\"source_commit\"] and copied[\"terminal\"]==authority[\"terminal_report\"]\n    assert copied[\"run\"]==52101143265 and copied[\"attempt\"]==1\n    assert copied[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert copied[\"original_raw_seal\"]==authority[\"raw_seal\"]\n    assert copied[\"original_independent_metadata_review\"]==authority[\"metadata_review\"]\n    assert copied[\"records\"]==copied[\"raw_members\"]==4 and copied[\"raw_member_bytes\"]==1307593\n    assert copied[\"raw_decodes\"]==0 and copied[\"encoded_streams_changed\"] is False\n    assert copied[\"record_fingerprints_are_computed_subrecord_identities\"] is True\n    assert original[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n    assert original[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\"\n    assert original[\"group\"]==\"core\" and original[\"source_commit\"]==authority[\"source_commit\"]\n    assert str(original[\"run_id\"])==\"52101143265\" and str(original[\"run_attempt\"])==\"1\"\n    assert original[\"source_plan_sha256\"]==authority[\"original_plan_sha256\"]\n    assert original[\"original_master_status\"]==\"failed\" and original[\"original_process_returncode\"]==1\n    assert original[\"original_completed_targets\"]==original[\"captured_complete_targets\"]==authority[\"modules\"]\n    assert original[\"original_blocked_targets\"]==authority[\"blocked_modules\"]\n    assert len(original[\"captured_complete_pairs\"])==2 and original[\"captured_endpoint_count\"]==4\n    assert original[\"accepted_input_count\"]==174 and original[\"accepted_dependency_payloads_embedded\"] is False\n    assert original[\"acceptance_claimed\"] is False and original[\"original_master_was_not_rewritten\"] is True\n    assert original[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True\n    assert original[\"unaccepted_object_inventory\"]=={}\n    return copied,original\n\n\ndef validate_core12_original_authority(binding,row,admission,raw,review,target_bindings,\n        raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):\n    name=binding[\"module\"];index=binding[\"original_group_index\"]\n    assert index in (0,1) and name==authority[\"modules\"][index]\n    assert binding[\"original_group\"]==\"core\" and binding[\"original_target_binding_index\"]==index\n    assert authority[\"source_commit\"]==\"40c63317b411de3da0276fff0c5e7f61d9ae5975\"\n    assert authority[\"terminal_report\"]==\"c53c0f26c8b6e5becb8c75ee8d29d09f8e6f21e7\"\n    assert authority[\"run\"]==52101143265 and authority[\"attempt\"]==1 and authority[\"job\"]==161102101711\n    assert admission[\"schema\"]==\"p196.core12.root-original-success-prefix-admission.v1\"\n    assert admission[\"status\"]==\"COMPLETE_TWO_ORIGINAL_CORE12_PAIRS_ACCEPTED\" and admission[\"owner\"]==\"/root\"\n    assert admission[\"source_commit\"]==authority[\"source_commit\"]\n    assert admission[\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert admission[\"original_run\"]==52101143265 and admission[\"original_attempt\"]==1\n    assert admission[\"event\"]==\"push\" and admission[\"whole_run_conclusion\"]==\"failure\"\n    assert admission[\"metadata_review\"]==binding[\"original_metadata_review\"]==row[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert admission[\"complete_target_bindings\"]==binding[\"original_target_binding\"]==row[\"original_target_metadata_binding\"]==authority[\"target_bindings\"]\n    assert admission[\"raw_authority\"]==binding[\"original_raw_authority\"]==row[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert admission[\"encoded_copy\"]==authority[\"encoded_copy\"] and admission[\"bounded_transport\"]==authority[\"bounded_transport\"]\n    assert admission[\"input174_registry\"]==authority[\"original_input_registry\"]\n    assert admission[\"input174_metadata\"]==authority[\"original_input_metadata\"]\n    assert admission[\"counts\"]=={\"pairs\":2,\"members\":4,\"raw_bytes\":1307593,\"source_bytes\":9761,\n        \"object_bytes\":1297832,\"printed_endpoints\":4,\"root_binding_checks\":110,\"failed_targets\":1,\"blocked_targets\":8}\n    assert len(admission[\"checks\"])==110 and all(x[\"passed\"] is True for x in admission[\"checks\"])\n    assert len(admission[\"accepted_pairs\"])==2\n    canonical=admission[\"accepted_pairs\"][index]\n    assert canonical[\"module\"]==name and all(row[k]==v for k,v in canonical.items() if k!=\"module\")\n    assert admission[\"original_run_repeated\"] is False\n    assert admission[\"source_or_proof_changes\"]==admission[\"accepted_proof_rebuilds\"]==admission[\"raw_redecodes\"]==0\n    assert admission[\"failed_and_blocked_admissions\"]==0 and admission[\"actual196_resolved\"] is False\n    assert row[\"original_admission\"]==binding[\"original_admission\"]==authority[\"root_admission\"]\n    assert row[\"status\"]==\"ACCEPTED_ORIGINAL_CORE12_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR\"\n    assert row[\"new_compilation\"] is False and row[\"accepted_rebuild_required\"] is False\n    assert row[\"object_standalone_git_publication_claimed\"] is False\n    assert row[\"original_group\"]==\"core\" and row[\"original_group_index\"]==index\n    assert row[\"original_whole_run_conclusion\"]==\"failure\"\n    assert target_bindings[\"schema\"]==\"P196_CORE12_ORIGINAL_COMPLETE_TARGET_BINDINGS_V1\"\n    assert target_bindings[\"status\"]==\"COMPLETE_INDEPENDENT_ORIGINAL_METADATA_BINDING_ROOT_ADMISSION_PENDING\"\n    assert target_bindings[\"reviewer\"]==\"/root/construction\"\n    scope=target_bindings[\"scope\"]\n    assert scope[\"source\"]==authority[\"source_commit\"] and scope[\"terminal\"]==authority[\"terminal_report\"]\n    assert scope[\"run\"]==52101143265 and scope[\"attempt\"]==1 and scope[\"job\"]==161102101711\n    assert scope[\"input_pairs\"]==174 and scope[\"input_members\"]==348 and scope[\"input_raw_bytes\"]==129713829\n    assert target_bindings[\"complete_prefix\"]==authority[\"original_prefix\"]\n    assert target_bindings[\"original_raw_seal\"]==authority[\"raw_seal\"]\n    assert target_bindings[\"current_accepted_registry\"]==authority[\"original_input_registry\"]\n    assert target_bindings[\"current_accepted_metadata\"]==authority[\"original_input_metadata\"]\n    assert target_bindings[\"completed_counts\"]=={\"pairs\":2,\"source_bytes\":9761,\"object_bytes\":1297832,\n        \"endpoint_count\":4,\"members\":4,\"raw_bytes\":1307593}\n    assert target_bindings[\"failed\"][\"module\"]==authority[\"failed_modules\"][0]\n    assert [x[\"module\"] for x in target_bindings[\"blocked\"]]==authority[\"blocked_modules\"]\n    assert target_bindings[\"new_metadata_admissions\"]==target_bindings[\"new_raw_decodes\"]==target_bindings[\"accepted_proof_rebuilds\"]==0\n    assert target_bindings[\"actual196_resolved\"] is False\n    target=target_bindings[\"completed_pairs\"][index]\n    assert target[\"index\"]==index and target[\"module\"]==name\n    assert target[\"status\"]==\"COMPLETE_ORIGINAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_ENDPOINTS\"\n    assert target[\"accepted\"] is False and target[\"canonical_admission_owner\"]==\"/root\"\n    assert target[\"complete_prefix\"]==row[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert target[\"original_target_receipt\"]==row[\"original_target_receipt\"]==authority[\"target_receipts\"][index]\n    assert target[\"original_raw_seal\"]==authority[\"raw_seal\"]\n    assert target[\"raw_decode_performed_by_this_reviewer\"] is False\n    for field in (\"imports\",\"namespace\",\"resource_options\",\"printed_endpoints\",\"printed_endpoint_literals\",\"axioms\"):\n        assert target[field]==row[field]\n    assert target[\"object_standalone_git_publication_claimed\"] is True\n    assert target[\"dependency_edges\"]==[{\"from\":name,\"to\":dep} for dep in row[\"imports\"] if dep!=\"Std\"]\n    for dep in row[\"imports\"]:\n        assert dep==\"Std\" or dep in previous_metadata[\"modules\"]\n    assert target_receipt==target[\"original_target_full\"]\n    assert target_receipt[\"status\"]==\"passed\" and target_receipt[\"stage\"]==\"complete\"\n    assert target_receipt[\"module\"]==name and target_receipt[\"endpoints\"]==row[\"printed_endpoints\"]\n    assert target_receipt[\"source_sha256\"]==row[\"source_sha256\"]\n    assert target_receipt[\"object_sha256\"]==row[\"object_sha256\"]\n    assert target_receipt[\"build_axioms\"]==target_receipt[\"axioms\"]==row[\"axioms\"]\n    assert target_receipt[\"completed_predecessors\"]==authority[\"modules\"][:index]\n    assert target_receipt[\"predecessor_objects\"]=={\n        p[\"module\"]:p[\"object_sha256\"] for p in admission[\"accepted_pairs\"][:index]}\n    assert all(target_receipt[field] is True for field in (\n        \"source_unchanged\",\"object_unchanged\",\"object_unchanged_after_replay\",\"strict_object_and_replayed_object_identical\"))\n    assert len(target[\"stage_bindings\"])==len(stage_receipts)==3\n    roles=(\"build\",\"replay\",\"endpoint_audit\")\n    stage_names=(\"strict-build-\"+str(index),\"official-same-object-replay-\"+str(index),\"audit-imported-endpoints-\"+str(index))\n    for role,wanted,stage,receipt in zip(roles,stage_names,target[\"stage_bindings\"],stage_receipts):\n        assert stage[\"name\"]==wanted and stage[\"receipt\"]==row[\"original_stage_receipts\"][role]\n        assert stage[\"log\"]==row[\"original_stage_logs\"][role]\n        assert receipt==stage[\"full\"]==target_receipt[role]\n        assert receipt[\"name\"]==wanted and receipt[\"status\"]==\"passed\" and receipt[\"exit_code\"]==0\n        assert receipt[\"wall_timeout\"] is False\n        assert receipt[\"cpu_limit_seconds\"]==1200 and receipt[\"wall_limit_seconds\"]==1210\n        assert receipt[\"address_space_limit_bytes\"]==8589934592 and receipt[\"LEAN_NUM_THREADS\"]==\"1\"\n        assert len(receipt[\"cpu_affinity\"])==1 and 0<=receipt[\"seconds\"]<=1210\n        assert 0<=receipt[\"cpu_user_seconds\"]+receipt[\"cpu_system_seconds\"]<=1200\n        assert 0<=receipt[\"max_child_rss_so_far_kib\"]<=8388608\n        assert receipt[\"log_sha256\"]==stage[\"log\"][\"sha256\"]\n    for endpoint in target[\"printed_endpoints\"]:\n        assert set(target[\"axioms\"][endpoint])<=set((\"propext\",\"Classical.choice\",\"Quot.sound\"))\n    assert review[\"schema\"]==\"P196_CORE12_ORIGINAL_COMPLETE_METADATA_INDEPENDENT_REVIEW_V1\"\n    assert review[\"status\"]==\"COMPLETE_INDEPENDENT_PASS9651_ROOT_CANONICAL_ADMISSION_PENDING\"\n    assert review[\"reviewer\"]==\"/root/construction\" and review[\"scope\"]==scope\n    assert review[\"summary\"][\"data_fail\"]==0 and review[\"summary\"][\"complete_pass_count\"]==9651\n    assert review[\"summary\"][\"metadata_findings\"]==[]\n    assert review[\"summary\"][\"complete_targets\"]==2 and review[\"summary\"][\"failed_targets\"]==1\n    assert review[\"summary\"][\"blocked_targets\"]==8 and review[\"summary\"][\"new_original_raw_bytes\"]==1307593\n    assert review[\"complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert review[\"candidate_changed\"] is False and review[\"canonical_admission_claimed\"] is False\n    assert raw[\"schema\"]==\"P196_CORE12_ONCE_ONLY_RAW_SEAL_V1\" and raw[\"status\"]==\"COMPLETE_FOUR_NEW_ORIGINAL_MEMBERS\"\n    assert raw[\"source\"]==authority[\"source_commit\"] and raw[\"terminal\"]==authority[\"terminal_report\"]\n    assert raw[\"run\"]==52101143265 and raw[\"attempt\"]==1 and raw[\"manifest\"]==authority[\"raw_manifest\"]\n    assert raw[\"counts\"]=={\"pairs\":2,\"members\":4,\"raw_bytes\":1307593,\"base64_calls\":4,\"zlib_decodes\":4}\n    assert raw[\"prior_accepted_redecodes\"]==raw[\"replay_or_proof_invocations\"]==0\n    assert raw[\"acceptance_claimed\"] is False and raw[\"actual196_resolved\"] is False\n    assert len(raw[\"members\"])==len(raw_manifest)==len(raw_results)==4\n    assert target[\"original_raw_members\"]==raw[\"members\"][2*index:2*index+2]\n    for offset,kind in enumerate((\"source\",\"object\")):\n        j=2*index+offset;selected=binding[\"record_bindings\"][kind]\n        sealed=raw[\"members\"][j];member=raw_manifest[j];result=raw_results[j]\n        assert sealed[\"index\"]==member[\"index\"]==j\n        assert sealed[\"member\"]==member==selected[\"original_raw_manifest_member\"]\n        assert member[\"module\"]==name and member[\"kind\"]==kind\n        assert member[\"path\"]==selected[\"original_path\"] and member[\"original_prefix\"]==authority[\"original_prefix\"]\n        assert member[\"raw\"]==sealed[\"actual\"]==selected[\"raw\"]==target[kind]\n        assert member[\"original_encoded_record\"]==selected[\"compact_record\"]\n        assert sealed[\"result\"]==authority[\"raw_results\"][j]==selected[\"raw_seal_result\"]\n        assert result[\"schema\"]==\"P196_CORE12_ONCE_ONLY_RAW_MEMBER_V1\" and result[\"status\"]==\"PASS_RAW_IDENTITIES\"\n        assert result[\"intent\"]==raw[\"intent\"] and result[\"start\"]==sealed[\"start\"]\n        assert result[\"member\"]==member and result[\"actual\"]==selected[\"raw\"]\n        assert result[\"base64_calls\"]==result[\"zlib_decodes\"]==1 and result[\"prior_accepted_redecodes\"]==0\n        assert result[\"original_encoded_record_unchanged\"] is True and result[\"acceptance_claimed\"] is False\n        assert selected[\"raw\"][\"sha256\"]==row[kind+\"_sha256\"] and selected[\"raw\"][\"bytes\"]==row[kind+\"_bytes\"]\n    return target\n\n\ndef collect_previous176_members(manifest,registry,get):\n    INPUT_PAIRS,INPUT_MEMBERS,TOTAL_RAW_MEMBER_BYTES,MAX_DECODED_BYTES=176,352,131021422,134217728\n    baseline=manifest[\"baseline174\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    authority=manifest[\"core12_original_authority\"]\n    admission=json.loads(get(authority[\"root_admission\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    target_bindings=json.loads(get(authority[\"target_bindings\"]))\n    raw_manifest=json.loads(get(authority[\"raw_manifest\"]))\n    raw_results=[json.loads(get(pin)) for pin in authority[\"raw_results\"]]\n    target_receipts=[json.loads(get(pin)) for pin in authority[\"target_receipts\"]]\n    stage_receipts=[[json.loads(get(pin)) for pin in group] for group in authority[\"stage_receipts\"]]\n    copied,original=read_core12_original_packets(authority,get)\n    assert all(baseline[k] is True for k in (\n        \"all174_registry_module_records_and_order_preserved\",\n        \"all462_fetch_identities_and_order_preserved\",\"all_thirty_eight_original_pair_bindings_preserved\"))\n    assert previous_manifest[\"schema\"]==\"p196.actual196-eleven-core174.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==174 and previous_manifest[\"input_members\"]==348\n    assert previous_manifest[\"input_raw_bytes\"]==129713829\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:462]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:38]\n    assert previous_manifest[\"base136\"]==manifest[\"base136\"]\n    assert previous_manifest[\"actual6_catalog\"]==manifest[\"actual6_catalog\"]\n    assert previous_manifest[\"transport_policy\"]==manifest[\"transport_policy\"]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:174]\n    assert previous_registry[\"schema\"]==\"P196_ACCEPTED_174_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert previous_registry[\"status\"]==\"CURRENT174_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==174\n    assert pin_identity158(registry[\"base174_registry\"])==pin_identity158(metadata[\"original174_registry\"])==baseline[\"registry\"]\n    assert pin_identity158(metadata[\"original174_metadata\"])==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:174]==previous_registry[\"pairs\"]\n    assert registry[\"all174_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all174_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all280_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:174]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:280]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"P196_ACCEPTED_176_COMPLETE_MODULE_METADATA_V1\"\n    assert metadata[\"status\"]==\"CURRENT176_ROOT_ADMITTED_METADATA_RESTORATION_ONLY\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":176,\"members\":352,\"raw_member_bytes\":131021422,\n        \"source_bytes\":2168838,\"object_bytes\":128852584,\"base_pairs\":174,\"base_members\":348,\n        \"base_raw_bytes\":129713829,\"added_pairs\":2,\"added_members\":4,\"added_raw_bytes\":1307593,\n        \"accepted_project_edges\":282}\n    assert authority[\"original_input_registry\"]==baseline[\"registry\"]\n    assert authority[\"original_input_metadata\"]==baseline[\"module_map\"]\n    assert pin_identity158(registry[\"original_admission\"])==pin_identity158(metadata[\"original_admission\"])==authority[\"root_admission\"]\n    assert pin_identity158(registry[\"independent_original_review\"])==pin_identity158(metadata[\"independent_original_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(metadata[\"original_raw_authority\"])==authority[\"raw_seal\"]\n    assert pin_identity158(metadata[\"original_encoded_copy_authority\"])==authority[\"encoded_copy\"]\n    assert pin_identity158(metadata[\"original_encoded_bounded_transport\"])==authority[\"bounded_transport\"]\n    assert registry[\"frozen_Core12_inputs_changed\"] is False and metadata[\"frozen_Core12_inputs_changed\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    assert registry[\"new_proof_admissions\"]==metadata[\"new_proof_admissions\"]==0\n    assert registry[\"root_prior_admissions_materialized\"]==metadata[\"root_prior_admissions_materialized\"]==2\n    added=manifest[\"added_original_pairs\"][38:]\n    assert len(manifest[\"added_original_pairs\"])==40 and len(added)==2\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==[\"P196.LowZeroForwardCounterexample\",\"P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness\"]\n    assert registry[\"pairs\"][174:]==[binding[\"registry_pair\"] for binding in added]\n    assert list(metadata[\"modules\"])[174:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert authority[\"complete_pairs\"]==2 and authority[\"printed_endpoints\"]==4\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True\n    assert authority[\"canonical_record_body_join_complete\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0 and authority[\"original174_execution_scope_unchanged\"] is True\n    assert authority[\"whole_conclusion\"]==\"failure\"\n    paths={binding[\"record_bindings\"][kind][\"original_path\"] for binding in added for kind in (\"source\",\"object\")}\n    assert len(paths)==4 and set(copied[\"files\"])==paths\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous174_members(\n        previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==348 and len(original_verification)==38\n    assert sum(map(len,bodies.values()))==129713829\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    for index,binding in enumerate(added):\n        name=binding[\"module\"];row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        target=validate_core12_original_authority(binding,row,admission,raw,review,target_bindings,\n            raw_manifest,raw_results,target_receipts[index],stage_receipts[index],previous_metadata,authority)\n        pair=original[\"captured_complete_pairs\"][index]\n        assert binding[\"original_complete_pair\"]==row[\"original_complete_pair\"]==pair\n        assert pair[\"module\"]==name and pair[\"index\"]==index\n        assert pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==row[\"original_target_receipt\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        receipt_record=original[\"files\"][pair[\"receipt_path\"]]\n        assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"] and receipt_record[\"bytes\"]==row[\"original_target_receipt\"][\"bytes\"]\n        assert len(pair[\"stages\"])==3\n        for stage,record in zip(pair[\"stages\"],target[\"stage_bindings\"]):\n            assert stage[\"name\"]==record[\"name\"] and stage[\"exit_code\"]==0\n            assert stage[\"receipt_sha256\"]==record[\"receipt\"][\"sha256\"] and stage[\"log_sha256\"]==record[\"log\"][\"sha256\"]\n            for extension,key in ((\"json\",\"receipt\"),(\"log\",\"log\")):\n                saved=original[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n                assert saved[\"sha256\"]==record[key][\"sha256\"] and saved[\"bytes\"]==record[key][\"bytes\"]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            path=selected[\"original_path\"];encoded=copied[\"files\"][path]\n            assert encoded==original[\"files\"][path]\n            assert set(encoded)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_characters\"]\n            check_pin(encoded[\"data\"].encode(\"ascii\"),selected[\"encoded_data_identity\"])\n            canonical=json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\")\n            check_pin(canonical,selected[\"compact_record\"])\n            assert selected[\"compact_record\"]==row[\"original_encoded_locator\"][kind+\"_record\"]\n            target_record=target[kind+\"_record\"]\n            assert target_record[\"record_identity\"]==selected[\"compact_record\"]\n            assert target_record[\"encoded_text_identity\"]==selected[\"encoded_data_identity\"]\n            assert target_record[\"raw_bytes\"]==selected[\"raw\"][\"bytes\"]\n            assert target_record[\"raw_sha256\"]==selected[\"raw\"][\"sha256\"]\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n            \"original_complete_prefix\":authority[\"original_prefix\"],\"original_complete_pair\":pair,\n            \"original_raw_authority\":binding[\"original_raw_authority\"],\n            \"original_metadata_review\":binding[\"original_metadata_review\"],\n            \"original_target_binding\":binding[\"original_target_binding\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\n            \"both_original_raw_identities_verified\":True,\"encoded_record_streams_preserved\":True,\n            \"original_overall_run_conclusion\":\"failure\",\"original_accepted_input_pairs\":174,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==40\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==282 and edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2168838\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==128852584\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\n\ndef read_core15_original_packets(authority,get):\n    transport=json.loads(get(authority[\"bounded_transport\"]))\n    assert transport[\"schema\"]==\"p196.core15.original-three-pair-bounded-opaque-transport.v1\"\n    assert transport[\"status\"]==\"EXACT_UTF8_TEXT_CHUNKS_NO_MEMBER_DECODING\"\n    assert transport[\"whole\"]==authority[\"encoded_copy\"]\n    assert transport[\"encoding\"]==\"utf8-concatenation\" and transport[\"maximum_chunk_bytes\"]==950000\n    assert transport[\"expected_member_records\"]==6 and transport[\"author_raw_member_decodes\"]==0\n    assert transport[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert transport[\"root_once_only_raw_seal\"]==authority[\"raw_seal\"]\n    assert transport[\"chunks\"]==authority[\"encoded_chunks\"] and len(transport[\"chunks\"])==1\n    parts=[];offset=0\n    for index,chunk in enumerate(transport[\"chunks\"]):\n        assert chunk[\"index\"]==index and chunk[\"utf8_offset\"]==offset\n        assert 0<chunk[\"bytes\"]<=950000\n        body=get(chunk);parts.append(body);offset+=len(body)\n    copied_raw=check_pin(b\"\".join(parts),authority[\"encoded_copy\"])\n    copied=json.loads(copied_raw)\n    original_raw=get(authority[\"original_prefix\"])\n    original_text=original_raw.decode(\"utf-8\")\n    assert original_text.isascii()\n    original=json.loads(original_raw)\n    assert copied[\"schema\"]==\"p196.core15.original-three-pair-opaque-member-copy.v1\"\n    assert copied[\"status\"]==\"EXACT_ORIGINAL_ENCODED_RECORD_COPY_ROOT_RAW_ALREADY_SEALED\"\n    assert copied[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert copied[\"canonical_admission\"]==authority[\"root_admission\"]\n    assert copied[\"independent_original_metadata_review\"]==authority[\"metadata_review\"]\n    assert copied[\"root_once_only_raw_seal\"]==authority[\"raw_seal\"]\n    assert copied[\"counts\"]=={\"pairs\":3,\"members\":6,\"raw_bytes\":1865700}\n    assert copied[\"author_raw_member_decodes\"]==0\n    assert copied[\"record_order\"]==sorted(copied[\"files\"]) and len(copied[\"files\"])==6\n    assert original[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n    assert original[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\"\n    assert original[\"group\"]==\"core\" and original[\"source_commit\"]==authority[\"source_commit\"]\n    assert str(original[\"run_id\"])==\"52137873394\" and str(original[\"run_attempt\"])==\"1\"\n    assert original[\"source_plan_sha256\"]==authority[\"original_plan_sha256\"]\n    assert original[\"original_master_status\"]==\"failed\" and original[\"original_process_returncode\"]==1\n    assert original[\"original_completed_targets\"]==original[\"captured_complete_targets\"]==authority[\"modules\"]\n    assert original[\"original_blocked_targets\"]==authority[\"blocked_modules\"]\n    assert len(original[\"captured_complete_pairs\"])==3 and original[\"captured_endpoint_count\"]==6\n    assert original[\"accepted_input_count\"]==176 and original[\"accepted_dependency_payloads_embedded\"] is False\n    assert original[\"acceptance_claimed\"] is False and original[\"original_master_was_not_rewritten\"] is True\n    assert original[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True\n    assert original[\"unaccepted_object_inventory\"]=={}\n    for path,record in copied[\"files\"].items():\n        safe(path)\n        assert record==original[\"files\"][path]\n        assert set(record)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n        assert record[\"encoding\"]==\"zlib+base64\" and type(record[\"data\"]) is str\n    return copied,original,original_text\n\n\ndef validate_core15_original_authority(binding,row,admission,raw,review,target_bindings,\n        raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):\n    name=binding[\"module\"];index=binding[\"original_target_index\"]\n    assert type(index) is int and 0<=index<3\n    assert admission[\"schema\"]==\"p196.core15.root-original-three-pair-canonical-admission.v1\"\n    assert admission[\"owner\"]==\"/root\" and admission[\"status\"]==\"ACCEPTED_ORIGINAL_THREE_PAIRS_NO_REBUILD\"\n    assert admission[\"source_commit\"]==authority[\"source_commit\"]\n    assert admission[\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert admission[\"original_run\"]==52137873394 and admission[\"original_attempt\"]==1\n    assert admission[\"event\"]==\"push\" and admission[\"whole_run_conclusion\"]==\"failure\"\n    assert admission[\"metadata_review\"]==authority[\"metadata_review\"]\n    assert admission[\"complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert admission[\"raw_authority\"]==authority[\"raw_seal\"]\n    assert admission[\"input176_registry\"]==authority[\"original_input_registry\"]\n    assert admission[\"input176_metadata\"]==authority[\"original_input_metadata\"]\n    assert admission[\"counts\"][\"pairs\"]==3 and admission[\"counts\"][\"members\"]==6\n    assert admission[\"counts\"][\"raw_bytes\"]==1865700 and admission[\"counts\"][\"printed_endpoints\"]==6\n    assert admission[\"counts\"][\"source_bytes\"]==29244 and admission[\"counts\"][\"object_bytes\"]==1836456\n    assert admission[\"counts\"][\"root_binding_checks\"]==288 and admission[\"counts\"][\"failed_checks\"]==0\n    assert admission[\"failed_modules\"]==authority[\"failed_modules\"]\n    assert admission[\"blocked_modules\"]==authority[\"blocked_modules\"]\n    assert admission[\"source_or_proof_changes\"]==admission[\"accepted_proof_rebuilds\"]==0\n    assert admission[\"raw_redecodes\"]==0 and admission[\"original_run_repeated\"] is False\n    assert admission[\"actual196_resolved\"] is False\n    canonical=admission[\"accepted_pairs\"][index]\n    assert canonical[\"module\"]==name and all(row[key]==value for key,value in canonical.items())\n    assert binding[\"canonical_record\"]==canonical and binding[\"accepted_metadata_record\"]==row\n    assert row[\"status\"]==\"ACCEPTED_ORIGINAL_CORE15_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR\"\n    assert row[\"original_target_metadata_binding\"]==authority[\"target_bindings\"]\n    assert row[\"original_target_metadata_field\"]==\"target_bindings\"\n    assert row[\"original_target_metadata_index\"]==index\n    assert row[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert row[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert row[\"original_source_ref\"]==authority[\"source_commit\"]\n    assert row[\"original_terminal_report_ref\"]==authority[\"terminal_report\"]\n    assert row[\"original_run\"]==52137873394 and row[\"original_attempt\"]==1\n    assert row[\"original_group\"]==\"core\" and row[\"original_group_index\"]==index\n    assert row[\"new_compilation\"] is False and row[\"accepted_rebuild_required\"] is False\n    assert row[\"source_or_object_redecodes\"]==0 and row[\"original_whole_run_conclusion\"]==\"failure\"\n    assert row[\"object_standalone_git_publication_claimed\"] is False\n    assert all(dependency==\"Std\" or dependency in previous_metadata[\"modules\"] for dependency in row[\"imports\"])\n    assert review[\"schema\"]==\"p196.core15.complete-original-metadata-and-root-raw-independent-review.v1\"\n    assert review[\"reviewer\"]==\"/root/cap_analysis\"\n    assert review[\"status\"]==\"PASS_COMPLETE_ORIGINAL_METADATA_AND_ROOT_RAW_JOIN_ADMISSION_READY\"\n    assert review[\"source\"]==authority[\"source_commit\"] and review[\"terminal\"]==authority[\"terminal_report\"]\n    assert review[\"run\"]==52137873394 and review[\"attempt\"]==1 and review[\"original_conclusion\"]==\"failure\"\n    assert review[\"root_once_only_raw_seal\"]==authority[\"raw_seal\"]\n    assert review[\"root_raw_manifest\"]==authority[\"raw_manifest\"]\n    assert review[\"final_complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert review[\"counts\"][\"completed_pairs\"]==3 and review[\"counts\"][\"raw_members\"]==6\n    assert review[\"counts\"][\"raw_bytes\"]==1865700 and review[\"counts\"][\"endpoints\"]==6\n    assert review[\"counts\"][\"total\"]==6297 and review[\"counts\"][\"failed_checks\"]==0\n    assert review[\"raw_object_reads\"]==review[\"raw_decodes\"]==review[\"proof_invocations\"]==review[\"original_reruns\"]==0\n    assert review[\"candidate_findings\"]==[] and review[\"candidate_changes\"]==0\n    assert raw[\"schema\"]==\"p196.core15.root-original-once-only-raw-seal.v1\"\n    assert raw[\"owner\"]==\"/root\" and raw[\"status\"]==\"PASS_ALL_SIX_ORIGINAL_RAW_IDENTITIES_NO_REDECODE_PERMITTED\"\n    assert raw[\"source\"]==authority[\"source_commit\"] and raw[\"terminal\"]==authority[\"terminal_report\"]\n    assert raw[\"run\"]==52137873394 and raw[\"attempt\"]==1 and raw[\"manifest\"]==authority[\"raw_manifest\"]\n    assert raw[\"counts\"]=={\"pairs\":3,\"members\":6,\"raw_bytes\":1865700,\"source_bytes\":29244,\n        \"object_bytes\":1836456,\"base64_calls\":6,\"zlib_decodes\":6,\"raw_identity_checks\":18,\"failures\":0}\n    assert raw[\"all_original_encoded_records_unchanged\"] is True\n    assert raw[\"prior_accepted_redecodes\"]==raw[\"failed_or_blocked_member_decodes\"]==0\n    assert raw[\"proof_invocations\"]==raw[\"original_attempt_reruns\"]==0\n    assert len(raw_manifest)==len(raw_results)==len(raw[\"members\"])==6\n    assert target_bindings[\"schema\"]==\"p196.core15.final-original-complete-target-bindings.v1\"\n    assert target_bindings[\"status\"]==\"COMPLETE_ORIGINAL_METADATA_AND_ROOT_RAW_JOIN_ADMISSION_READY\"\n    assert target_bindings[\"root_once_only_raw_seal\"]==authority[\"raw_seal\"]\n    assert len(target_bindings[\"target_bindings\"])==3\n    target=target_bindings[\"target_bindings\"][index]\n    check_pin(json.dumps(target,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),\n              binding[\"target_binding_record\"])\n    assert target[\"module\"]==name and target[\"group\"]==\"core\" and target[\"index\"]==index\n    assert target[\"original\"][\"source_commit\"]==authority[\"source_commit\"]\n    assert target[\"original\"][\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert target[\"original\"][\"run\"]==52137873394 and target[\"original\"][\"attempt\"]==1\n    assert target[\"original\"][\"prefix\"]==authority[\"original_prefix\"]\n    assert target[\"original\"][\"plan\"][\"sha256\"]==authority[\"original_plan_sha256\"]\n    assert target[\"original_target_receipt\"]==row[\"original_target_receipt\"]==authority[\"target_receipts\"][index]\n    assert target[\"imports\"]==row[\"imports\"] and target[\"resource_options\"]==row[\"resource_options\"]\n    assert target[\"endpoints\"]==row[\"printed_endpoints\"] and target[\"axioms\"]==row[\"axioms\"]\n    assert target[\"current_metadata_eligibility\"]==\"COMPLETE_ORIGINAL_STRICT_REPLAY_IMPORTED_AUDIT_WITH_ROOT_RAW_IDENTITIES_SEALED\"\n    assert target[\"root_once_only_raw_seal\"]==authority[\"raw_seal\"]\n    assert target_receipt[\"module\"]==name and target_receipt[\"status\"]==\"passed\"\n    assert target_receipt[\"stage\"]==\"complete\" and target_receipt[\"endpoints\"]==row[\"printed_endpoints\"]\n    assert target_receipt[\"source_sha256\"]==row[\"source_sha256\"]\n    assert target_receipt[\"object_sha256\"]==row[\"object_sha256\"]\n    assert target_receipt[\"axioms\"]==target_receipt[\"build_axioms\"]==row[\"axioms\"]\n    assert all(set(value)<={\"propext\",\"Classical.choice\",\"Quot.sound\"} for value in row[\"axioms\"].values())\n    assert target_receipt[\"completed_predecessors\"]==target[\"completed_predecessors\"]==authority[\"modules\"][:index]\n    assert target_receipt[\"predecessor_objects\"]==target[\"predecessor_objects\"]\n    assert target_receipt[\"predecessor_objects\"]=={\n        item[\"module\"]:item[\"object_sha256\"] for item in admission[\"accepted_pairs\"][:index]}\n    assert all(target_receipt[key] is True for key in (\"source_unchanged\",\"object_unchanged\",\n        \"object_unchanged_after_replay\",\"strict_object_and_replayed_object_identical\"))\n    base=\"/home/runner/work/_temp/p196-hosted-actual196-eleven-core15/\"\n    gate=base+\"outputs/hosted_actual196_eleven_core15_core_attempt01/\"\n    assert target_receipt[\"source\"]==gate+\"payload/\"+row[\"source\"]\n    assert target_receipt[\"object\"]==gate+\"payload/\"+row[\"object\"]\n    expected_commands=[\n        [base+\"runtime/lean-4.19.0-linux/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"-o\",\n         gate+\"payload/\"+row[\"object\"],gate+\"payload/\"+row[\"source\"]],\n        [base+\"runtime/lean4checker/.lake/build/bin/lean4checker\",name],\n        [base+\"runtime/lean-4.19.0-linux/bin/lean\",\"-j1\",\"-DwarningAsError=true\",gate+\"AuditTarget\"+str(index)+\".lean\"]]\n    stage_names=(\"strict-build\",\"official-same-object-replay\",\"audit-imported-endpoints\")\n    target_fields=(\"build\",\"replay\",\"endpoint_audit\")\n    assert len(stage_receipts)==len(target[\"stages\"])==3\n    for j,(stem,field,action,evidence,command) in enumerate(zip(\n            stage_names,target_fields,stage_receipts,target[\"stages\"],expected_commands)):\n        assert action==target_receipt[field]\n        assert action[\"name\"]==stem+\"-\"+str(index) and action[\"command\"]==evidence[\"command\"]==command\n        assert evidence[\"stage\"]==stem and evidence[\"status\"]==\"passed\" and evidence[\"exit_code\"]==0\n        assert evidence[\"receipt\"]==authority[\"stage_receipts\"][index][j]\n        assert row[\"original_stage_evidence\"][stem][\"receipt\"]==evidence[\"receipt\"]\n        assert row[\"original_stage_evidence\"][stem][\"log\"]==evidence[\"log\"]\n        assert action[\"status\"]==\"passed\" and action[\"exit_code\"]==0 and action[\"wall_timeout\"] is False\n        assert action[\"cpu_limit_seconds\"]==1200 and action[\"wall_limit_seconds\"]==1210\n        assert action[\"address_space_limit_bytes\"]==8589934592 and action[\"LEAN_NUM_THREADS\"]==\"1\"\n        assert len(action[\"cpu_affinity\"])==1 and action[\"cpu_affinity\"]==stage_receipts[0][\"cpu_affinity\"]\n        assert action[\"cwd\"]==gate+\"payload/sources\" and action[\"LEAN_PATH\"]==gate+\"payload/lib\"\n        assert action[\"log\"]==gate+stem+\"-\"+str(index)+\".log\"\n        assert action[\"log_sha256\"]==evidence[\"log\"][\"sha256\"]\n    for j,kind in enumerate((\"source\",\"object\")):\n        member_index=2*index+j\n        member=raw_manifest[member_index];sealed=raw[\"members\"][member_index];result=raw_results[member_index]\n        selected=binding[\"record_bindings\"][kind];opaque=target[\"opaque_members\"][kind]\n        assert member[\"index\"]==member_index and member[\"target_index\"]==index\n        assert member[\"module\"]==name and member[\"kind\"]==kind and member[\"group\"]==\"core\"\n        assert member[\"prefix\"]==authority[\"original_prefix\"] and member[\"record_path\"]==selected[\"original_path\"]\n        assert member[\"expected_raw\"]==target[kind]==selected[\"raw\"]\n        assert member[\"original_exact_record_pin\"]==opaque[\"exact_original_record_text_pin\"]==selected[\"exact_original_record\"]\n        assert member[\"original_compact_record_pin\"]==selected[\"compact_record\"]\n        assert member[\"base64_ascii_pin\"]==opaque[\"base64_ascii_pin\"]==selected[\"encoded_data_identity\"]\n        assert opaque==row[\"original_encoded_locators\"][kind]\n        assert opaque[\"expected_raw\"]==selected[\"raw\"] and opaque[\"record_path\"]==selected[\"original_path\"]\n        assert opaque[\"exact_original_data_json_lexeme_pin\"]==selected[\"exact_original_data_json_lexeme\"]\n        assert sealed[\"index\"]==member_index and sealed[\"module\"]==name and sealed[\"kind\"]==kind\n        assert sealed[\"raw\"]==selected[\"raw\"] and sealed[\"result\"]==authority[\"raw_results\"][member_index]\n        assert sealed[\"base64_calls\"]==sealed[\"zlib_decodes\"]==1\n        assert result[\"schema\"]==\"p196.core15.root-once-only-member-result.v1\"\n        assert result[\"status\"]==\"PASS_EXACT_ORIGINAL_RAW_IDENTITIES\" and result[\"owner\"]==\"/root\"\n        assert result[\"member_index\"]==member_index and result[\"member\"]==member\n        assert result[\"actual\"]==selected[\"raw\"] and result[\"start\"]==sealed[\"start\"]\n        assert result[\"base64_calls\"]==result[\"zlib_decodes\"]==1\n        assert result[\"original_encoded_record_unchanged\"] is True\n        assert result[\"prior_accepted_redecodes\"]==result[\"proof_invocations\"]==0\n        assert row[kind+\"_sha256\"]==selected[\"raw\"][\"sha256\"] and row[kind+\"_bytes\"]==selected[\"raw\"][\"bytes\"]\n        expected_git=row[\"source_blob\"] if kind==\"source\" else row[\"object_git_blob_sha1_computed\"]\n        assert expected_git==selected[\"raw\"][\"blob\"]\n    return target\n\n\ndef collect_previous179_members(manifest,registry,get):\n    INPUT_PAIRS,INPUT_MEMBERS,TOTAL_RAW_MEMBER_BYTES,MAX_DECODED_BYTES=179,358,132887122,134217728\n    baseline=manifest[\"baseline176\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    authority=manifest[\"core15_original_authority\"]\n    admission=json.loads(get(authority[\"root_admission\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    target_bindings=json.loads(get(authority[\"target_bindings\"]))\n    raw_manifest=json.loads(get(authority[\"raw_manifest\"]))\n    raw_results=[json.loads(get(pin)) for pin in authority[\"raw_results\"]]\n    target_receipts=[json.loads(get(pin)) for pin in authority[\"target_receipts\"]]\n    stage_receipts=[[json.loads(get(pin)) for pin in group] for group in authority[\"stage_receipts\"]]\n    copied,original,original_text=read_core15_original_packets(authority,get)\n    assert all(baseline[k] is True for k in (\n        \"all176_registry_module_records_and_order_preserved\",\n        \"all485_fetch_identities_and_order_preserved\",\"all_forty_original_pair_bindings_preserved\"))\n    assert previous_manifest[\"schema\"]==\"p196.actual196-eleven-core176.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==176 and previous_manifest[\"input_members\"]==352\n    assert previous_manifest[\"input_raw_bytes\"]==131021422\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:485]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:40]\n    assert previous_manifest[\"base136\"]==manifest[\"base136\"]\n    assert previous_manifest[\"actual6_catalog\"]==manifest[\"actual6_catalog\"]\n    assert previous_manifest[\"transport_policy\"]==manifest[\"transport_policy\"]\n    assert previous_manifest[\"requirements\"]==manifest[\"requirements\"]\n    assert previous_manifest[\"data_scope\"]==manifest[\"data_scope\"]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:176]\n    assert previous_registry[\"schema\"]==\"P196_ACCEPTED_176_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert previous_registry[\"status\"]==\"CURRENT176_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==176\n    assert pin_identity158(registry[\"base176_registry\"])==pin_identity158(metadata[\"original176_registry\"])==baseline[\"registry\"]\n    assert pin_identity158(registry[\"base176_metadata\"])==pin_identity158(metadata[\"original176_metadata\"])==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:176]==previous_registry[\"pairs\"]\n    assert registry[\"all176_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all176_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all282_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:176]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:282]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"P196_ACCEPTED_179_COMPLETE_MODULE_METADATA_V1\"\n    assert metadata[\"status\"]==\"ROOT_ADMITTED_ROWS_MATERIALIZED_INDEPENDENT_UNION_REVIEW_PENDING\"\n    assert registry[\"status\"]==metadata[\"status\"]\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":179,\"members\":358,\"raw_member_bytes\":132887122,\n        \"source_bytes\":2198082,\"object_bytes\":130689040,\"base_pairs\":176,\"base_members\":352,\n        \"base_raw_bytes\":131021422,\"added_pairs\":3,\"added_members\":6,\"added_raw_bytes\":1865700,\n        \"accepted_project_edges\":287}\n    assert authority[\"original_input_registry\"]==baseline[\"registry\"]\n    assert authority[\"original_input_metadata\"]==baseline[\"module_map\"]\n    assert pin_identity158(registry[\"original_admission\"])==pin_identity158(metadata[\"original_admission\"])==authority[\"root_admission\"]\n    assert pin_identity158(registry[\"independent_original_review\"])==pin_identity158(metadata[\"independent_original_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(metadata[\"original_raw_authority\"])==authority[\"raw_seal\"]\n    assert pin_identity158(metadata[\"original_encoded_copy_authority\"])==authority[\"encoded_copy\"]\n    assert pin_identity158(metadata[\"original_encoded_bounded_transport\"])==authority[\"bounded_transport\"]\n    assert registry[\"frozen_Core15_inputs_changed\"] is False and metadata[\"frozen_Core15_inputs_changed\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    assert registry[\"new_proof_admissions\"]==metadata[\"new_proof_admissions\"]==0\n    assert registry[\"root_prior_admissions_materialized\"]==metadata[\"root_prior_admissions_materialized\"]==3\n    assert registry[\"raw_objects_decoded\"]==metadata[\"raw_objects_decoded\"]==0\n    assert registry[\"accepted_rebuilds\"]==metadata[\"accepted_proofs_rebuilt\"]==0\n    added=manifest[\"added_original_pairs\"][40:]\n    assert len(manifest[\"added_original_pairs\"])==43 and len(added)==3\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==[\"P196.Actual196BSecondNongrowingRootOneLowReturnObstruction\",\n        \"P196.Actual196BSecondNongrowingRootOneLowBranchBoundary\",\n        \"P196.Actual196BSecondNongrowingRootOneDeadTen\"]\n    assert registry[\"pairs\"][176:]==[binding[\"registry_pair\"] for binding in added]\n    assert list(metadata[\"modules\"])[176:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert authority[\"complete_pairs\"]==3 and authority[\"printed_endpoints\"]==6\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True\n    assert authority[\"canonical_record_body_join_complete\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0 and authority[\"original176_execution_scope_unchanged\"] is True\n    assert authority[\"whole_conclusion\"]==\"failure\"\n    paths={binding[\"record_bindings\"][kind][\"original_path\"] for binding in added for kind in (\"source\",\"object\")}\n    assert len(paths)==6 and set(copied[\"files\"])==paths\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous176_members(\n        previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==352 and len(original_verification)==40\n    assert sum(map(len,bodies.values()))==131021422\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    for index,binding in enumerate(added):\n        name=binding[\"module\"];row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        target=validate_core15_original_authority(binding,row,admission,raw,review,target_bindings,\n            raw_manifest,raw_results,target_receipts[index],stage_receipts[index],previous_metadata,authority)\n        pair=original[\"captured_complete_pairs\"][index]\n        assert binding[\"original_complete_pair\"]==row[\"original_complete_pair\"]==pair\n        assert pair[\"module\"]==name and pair[\"index\"]==index\n        assert pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==row[\"original_target_receipt\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        receipt_record=original[\"files\"][pair[\"receipt_path\"]]\n        assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"] and receipt_record[\"bytes\"]==row[\"original_target_receipt\"][\"bytes\"]\n        assert len(pair[\"stages\"])==3\n        for stage,evidence in zip(pair[\"stages\"],target[\"stages\"]):\n            assert stage[\"name\"]==evidence[\"stage\"]+\"-\"+str(index) and stage[\"exit_code\"]==0\n            assert stage[\"receipt_sha256\"]==evidence[\"receipt\"][\"sha256\"]\n            assert stage[\"log_sha256\"]==evidence[\"log\"][\"sha256\"]\n            for extension,key in ((\"json\",\"receipt\"),(\"log\",\"log\")):\n                saved=original[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n                assert saved[\"sha256\"]==evidence[key][\"sha256\"] and saved[\"bytes\"]==evidence[key][\"bytes\"]\n        assert row[\"original_encoded_locator\"][\"packet\"]==authority[\"encoded_copy\"]\n        assert row[\"original_encoded_locator\"][\"bounded_transport\"]==authority[\"bounded_transport\"]\n        assert row[\"original_encoded_locator\"][\"encoded_streams_changed\"] is False\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            path=selected[\"original_path\"];encoded=copied[\"files\"][path]\n            assert encoded==original[\"files\"][path]\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n            assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_characters\"]\n            check_pin(encoded[\"data\"].encode(\"ascii\"),selected[\"encoded_data_identity\"])\n            compact=json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\")\n            check_pin(compact,selected[\"compact_record\"])\n            opaque=target[\"opaque_members\"][kind]\n            exact_record=original_text[opaque[\"record_utf16_start\"]:opaque[\"record_utf16_end\"]]\n            check_pin(exact_record.encode(\"utf-8\"),selected[\"exact_original_record\"])\n            assert json.loads(exact_record)==encoded\n            exact_data=json.dumps(encoded[\"data\"],ensure_ascii=False,separators=(\",\",\":\")).encode(\"ascii\")\n            check_pin(exact_data,selected[\"exact_original_data_json_lexeme\"])\n            assert selected[\"exact_original_record\"]==row[\"original_encoded_locator\"][kind+\"_record\"]\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n            \"original_complete_prefix\":authority[\"original_prefix\"],\"original_complete_pair\":pair,\n            \"original_raw_authority\":binding[\"original_raw_authority\"],\n            \"original_metadata_review\":binding[\"original_metadata_review\"],\n            \"original_target_binding\":binding[\"original_target_binding\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\n            \"both_original_raw_identities_verified\":True,\"encoded_record_streams_preserved\":True,\n            \"original_overall_run_conclusion\":\"failure\",\"original_accepted_input_pairs\":176,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==43\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==287 and edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2198082\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==130689040\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\n\ndef read_core17_original_packets(authority,get):\n    transport=json.loads(get(authority[\"bounded_transport\"]))\n    assert transport[\"schema\"]==\"P196_CORE17_TWO_ORIGINAL_PAIRS_OPAQUE_TRANSPORT_V1\"\n    assert transport[\"status\"]==\"COMPLETE_EXACT_OPAQUE_LEXEMES_NO_DECODER\"\n    assert transport[\"whole\"]==authority[\"encoded_copy\"]\n    assert transport[\"fetches\"]==[authority[\"encoded_copy\"]] and transport[\"fetch_count\"]==1\n    assert transport[\"total_fetch_bytes\"]==authority[\"encoded_copy\"][\"bytes\"]\n    assert transport[\"per_fetch_limit\"]==MAX_FETCH_BYTES\n    assert transport[\"reassemble\"]==\"single exact UTF-8 JSON blob\"\n    assert transport[\"original_admission\"]==authority[\"root_admission\"]\n    assert transport[\"closed_Root_raw_seal\"]==authority[\"raw_seal\"]\n    assert transport[\"original_independent_metadata_review\"]==authority[\"metadata_review\"]\n    assert transport[\"raw_decodes\"]==transport[\"proof_invocations\"]==0\n    copied_raw=get(authority[\"encoded_copy\"])\n    copied_text=copied_raw.decode(\"utf-8\")\n    assert copied_text.isascii()\n    copied=json.loads(copied_raw)\n    original_raw=get(authority[\"original_prefix\"])\n    original_text=original_raw.decode(\"utf-8\")\n    assert original_text.isascii()\n    original=json.loads(original_raw)\n    assert copied[\"schema\"]==\"P196_CORE17_TWO_ORIGINAL_PAIRS_OPAQUE_COPY_V1\"\n    assert copied[\"status\"]==\"EXACT_ORIGINAL_RECORD_LEXEMES_ROOT_RAW_SEAL_REUSED\"\n    assert copied[\"original_admission\"]==authority[\"root_admission\"]\n    assert copied[\"original_raw_seal\"]==authority[\"raw_seal\"]\n    assert copied[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert copied[\"original_target_bindings\"]==authority[\"target_bindings\"]\n    assert copied[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert copied[\"original_run\"]==authority[\"original_run\"]\n    assert copied[\"record_count\"]==4 and copied[\"raw_bytes\"]==2349022\n    assert copied[\"failed_or_blocked_members_included\"] is False\n    assert copied[\"new_or_prior_raw_decodes\"]==copied[\"proof_invocations\"]==copied[\"original_run_reruns\"]==0\n    assert copied[\"actual196_resolved\"] is False\n    assert original[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n    assert original[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\"\n    assert original[\"group\"]==\"core\" and original[\"source_commit\"]==authority[\"source_commit\"]\n    assert str(original[\"run_id\"])==\"52159639839\" and str(original[\"run_attempt\"])==\"1\"\n    assert original[\"source_plan_sha256\"]==authority[\"original_plan_sha256\"]\n    assert original[\"original_master_status\"]==\"failed\" and original[\"original_process_returncode\"]==1\n    assert original[\"original_completed_targets\"]==original[\"captured_complete_targets\"]==authority[\"modules\"]\n    assert original[\"original_blocked_targets\"]==authority[\"blocked_modules\"]\n    assert len(original[\"captured_complete_pairs\"])==2 and original[\"captured_endpoint_count\"]==8\n    assert original[\"accepted_input_count\"]==179 and original[\"accepted_dependency_payloads_embedded\"] is False\n    assert original[\"acceptance_claimed\"] is False and original[\"original_master_was_not_rewritten\"] is True\n    assert original[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True\n    assert original[\"unaccepted_object_inventory\"]=={}\n    assert len(copied[\"files\"])==len(transport[\"records\"])==4\n    paths=[]\n    for selected in transport[\"records\"]:\n        path=selected[\"path\"];safe(path);paths.append(path)\n        assert selected[\"module\"] in authority[\"modules\"] and selected[\"kind\"] in (\"source\",\"object\")\n        record=copied[\"files\"][path]\n        assert record==original[\"files\"][path]\n        assert set(record)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n        assert record[\"encoding\"]==\"zlib+base64\" and type(record[\"data\"]) is str\n        lo=selected[\"copy_record_utf16_start\"];hi=selected[\"copy_record_utf16_end\"]\n        assert type(lo) is type(hi) is int and 0<=lo<hi<=len(copied_text)\n        exact=copied_text[lo:hi]\n        check_pin(exact.encode(\"ascii\"),selected[\"original_record_lexeme_identity\"])\n        assert json.loads(exact)==record\n        locator=selected[\"original_locator\"]\n        assert locator[\"original_prefix\"]==authority[\"original_prefix\"] and locator[\"record_path\"]==path\n        start=locator[\"original_record_lexeme_start_utf16\"];end=locator[\"original_record_lexeme_end_utf16_exclusive\"]\n        assert type(start) is type(end) is int and 0<=start<end<=len(original_text)\n        assert exact==original_text[start:end]\n        check_pin(json.dumps(record,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),\n                  selected[\"original_compact_record_identity\"])\n        check_pin(record[\"data\"].encode(\"ascii\"),selected[\"original_opaque_ASCII_identity\"])\n    assert len(set(paths))==4 and set(paths)==set(copied[\"files\"])\n    return copied,original,original_text,transport\n\n\ndef validate_core17_original_authority(binding,row,admission,raw,review,target_bindings,\n        raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):\n    name=binding[\"module\"];index=binding[\"original_target_index\"]\n    assert type(index) is int and 0<=index<2\n    assert admission[\"schema\"]==\"p196.core17.root-original-two-pair-canonical-admission.v1\"\n    assert admission[\"owner\"]==\"/root\" and admission[\"status\"]==\"ACCEPTED_ORIGINAL_TWO_PAIRS_NO_REBUILD\"\n    assert admission[\"original_run\"]==authority[\"original_run\"]\n    assert admission[\"original_run\"][\"source_commit\"]==authority[\"source_commit\"]\n    assert admission[\"original_run\"][\"terminal\"]==authority[\"terminal_report\"]\n    assert admission[\"original_run\"][\"run\"]==52159639839 and admission[\"original_run\"][\"attempt\"]==1\n    assert admission[\"original_run\"][\"event\"]==\"push\" and admission[\"original_run\"][\"whole_run_status\"]==\"failure\"\n    assert admission[\"metadata_review\"]==authority[\"metadata_review\"]\n    assert admission[\"complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert admission[\"raw_authority\"]==authority[\"raw_seal\"]\n    assert admission[\"input179_registry\"]==authority[\"original_input_registry\"]\n    assert admission[\"input179_metadata\"]==authority[\"original_input_metadata\"]\n    assert admission[\"counts\"][\"pairs\"]==2 and admission[\"counts\"][\"members\"]==4\n    assert admission[\"counts\"][\"raw_bytes\"]==2349022 and admission[\"counts\"][\"printed_endpoints\"]==8\n    assert admission[\"counts\"][\"source_bytes\"]==26942 and admission[\"counts\"][\"object_bytes\"]==2322080\n    assert admission[\"counts\"][\"root_binding_checks\"]==1053 and admission[\"counts\"][\"failed_checks\"]==0\n    assert admission[\"failed_modules\"]==authority[\"failed_modules\"]\n    assert admission[\"blocked_modules\"]==authority[\"blocked_modules\"]\n    assert admission[\"source_or_proof_changes\"]==admission[\"accepted_proof_rebuilds\"]==0\n    assert admission[\"raw_redecodes\"]==0 and admission[\"original_run_repeated\"] is False\n    assert admission[\"original_failure_unchanged\"] is True and admission[\"actual196_resolved\"] is False\n    canonical=admission[\"accepted_pairs\"][index]\n    assert canonical[\"module\"]==name and all(row[key]==value for key,value in canonical.items())\n    assert binding[\"canonical_record\"]==canonical and binding[\"accepted_metadata_record\"]==row\n    assert row[\"status\"]==\"ACCEPTED_ORIGINAL_CORE17_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR\"\n    assert row[\"original_target_metadata_binding\"]==authority[\"target_bindings\"]\n    assert row[\"original_target_metadata_field\"]==\"targets\" and row[\"original_target_metadata_key\"]==name\n    assert row[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert row[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert row[\"original_source_ref\"]==authority[\"source_commit\"]\n    assert row[\"original_terminal_report_ref\"]==authority[\"terminal_report\"]\n    assert row[\"original_run\"]==52159639839 and row[\"original_attempt\"]==1\n    assert row[\"original_group\"]==\"core\" and row[\"original_group_index\"]==index\n    assert row[\"new_compilation\"] is False and row[\"accepted_rebuild_required\"] is False\n    assert row[\"source_or_object_redecodes\"]==0 and row[\"original_whole_run_conclusion\"]==\"failure\"\n    assert row[\"object_standalone_git_publication_claimed\"] is False\n    assert row[\"original_target_object_standalone_git_publication_claimed\"] is True\n    earlier={p[\"module\"]:p for p in admission[\"accepted_pairs\"][:index]}\n    assert all(d==\"Std\" or d in previous_metadata[\"modules\"] or d in earlier for d in row[\"imports\"])\n    assert review[\"schema\"]==\"p196.Core17.complete-independent-original-metadata-review.v1\"\n    assert review[\"reviewer\"]==\"/root/orbit_route\"\n    assert review[\"status\"]==\"PASS_COMPLETE_ORIGINAL_TWO_PAIR_METADATA_ROOT_RAW_AND_CANONICAL_ADMISSION_PENDING\"\n    assert review[\"original\"]==authority[\"original_run\"]\n    assert review[\"full_target_bindings\"]==authority[\"target_bindings\"]\n    assert review[\"complete_input_registry\"]==authority[\"original_input_registry\"]\n    assert review[\"complete_input_metadata\"]==authority[\"original_input_metadata\"]\n    assert review[\"counts\"][\"completed_targets\"]==2 and review[\"counts\"][\"new_raw_members\"]==4\n    assert review[\"counts\"][\"new_raw_bytes\"]==2349022 and review[\"counts\"][\"successful_endpoint_prints\"]==8\n    assert review[\"counts\"][\"total\"]==9697 and review[\"counts\"][\"candidate_findings\"]==0\n    assert review[\"counts\"][\"candidate_changes\"]==0\n    assert review[\"raw_member_decodes\"]==review[\"proof_invocations\"]==review[\"original_run_reruns\"]==0\n    assert review[\"hydration_invocations\"]==review[\"branch_or_ref_mutations\"]==0\n    assert review[\"all_original_evidence_bytes_unchanged\"] is True\n    assert raw[\"schema\"]==\"p196.core17.root-four-original-member-raw-seal.v1\"\n    assert raw[\"owner\"]==\"/root\" and raw[\"status\"]==\"CLOSED_COMPLETE_ORIGINAL_RAW_IDENTITIES_MATCH\"\n    assert raw[\"original_source\"]==authority[\"source_commit\"] and raw[\"original_terminal\"]==authority[\"terminal_report\"]\n    assert raw[\"original_run\"]==52159639839 and raw[\"original_attempt\"]==1\n    assert raw[\"original_job\"]==161289312992 and raw[\"original_whole_status\"]==\"failure\"\n    assert raw[\"original_completed\"]==2 and raw[\"original_failed\"]==1 and raw[\"original_blocked\"]==9\n    assert raw[\"metadata_review\"]==authority[\"metadata_review\"] and raw[\"complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert raw[\"manifest\"]==authority[\"raw_manifest\"] and raw[\"original_prefix\"]==authority[\"original_prefix\"]\n    assert raw[\"totals\"]=={\"members\":4,\"raw_bytes\":2349022,\"source_bytes\":26942,\n        \"object_bytes\":2322080,\"base64_calls\":4,\"zlib_decodes\":4,\"identity_checks\":12,\"failed_checks\":0}\n    assert raw[\"all_four_members_complete\"] is True and raw[\"further_original_decoding_forbidden\"] is True\n    assert raw[\"prior_raw_redecodes\"]==raw[\"failed_or_blocked_raw_decodes\"]==raw[\"proof_invocations\"]==0\n    assert len(raw_manifest)==len(raw_results)==len(raw[\"members\"])==4\n    assert target_bindings[\"schema\"]==\"p196.Core17.original-two-pair-independent-bindings.v1\"\n    assert target_bindings[\"reviewer\"]==\"/root/orbit_route\"\n    assert target_bindings[\"original_source\"]==authority[\"source_commit\"]\n    assert target_bindings[\"original_terminal\"]==authority[\"terminal_report\"]\n    assert target_bindings[\"original_run_id\"]==52159639839 and target_bindings[\"original_attempt\"]==1\n    assert target_bindings[\"original_event\"]==\"push\" and target_bindings[\"original_whole_run_status\"]==\"failure\"\n    assert len(target_bindings[\"targets\"])==2 and set(target_bindings[\"targets\"])==set(authority[\"modules\"])\n    assert target_bindings[\"raw_decodes\"]==target_bindings[\"proof_invocations\"]==target_bindings[\"original_reruns\"]==0\n    target=target_bindings[\"targets\"][name]\n    check_pin(json.dumps(target,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),\n              binding[\"target_binding_record\"])\n    assert target[\"module\"]==name and target[\"group\"]==\"core\" and target[\"index\"]==index\n    assert target[\"original_source_commit\"]==authority[\"source_commit\"]\n    assert target[\"original_terminal_commit\"]==authority[\"terminal_report\"]\n    assert target[\"original_run_id\"]==52159639839 and target[\"original_run_attempt\"]==1\n    assert target[\"original_event\"]==\"push\" and target[\"original_job_id\"]==161289312992\n    assert target[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert target[\"exact_executed_plan\"][\"sha256\"]==authority[\"original_plan_sha256\"]\n    assert target[\"original_target_receipt\"]==row[\"original_target_receipt\"]==authority[\"target_receipts\"][index]\n    assert target[\"imports\"]==row[\"imports\"] and target[\"resource_options\"]==row[\"resource_options\"]\n    assert target[\"endpoints\"]==row[\"printed_endpoints\"] and target[\"axioms\"]==row[\"axioms\"]\n    assert target[\"printed_endpoint_literals\"]==row[\"printed_endpoint_literals\"]\n    assert target[\"object_standalone_git_publication_claimed\"] is True\n    assert row[\"original_target_object_publication_qualification\"]==target[\"object_publication_qualification\"]\n    assert target[\"complete_executed_source_contract\"]==row[\"full_executed_source_contract\"]\n    assert target[\"exact_source_review_chain\"]==row[\"source_reviews\"]\n    assert target[\"exact_source_provenances\"]==row[\"source_provenances\"]\n    assert target[\"original_target_unchanged\"] is True\n    assert target[\"source_object_identity_unchanged_through_all_three_original_stages\"] is True\n    assert target[\"exact_current179_registry\"]==authority[\"original_input_registry\"]\n    assert target[\"exact_current179_metadata\"]==authority[\"original_input_metadata\"]\n    scope=target[\"completed_dependency_scope\"]\n    assert scope==row[\"original_complete_dependency_scope\"]\n    assert scope[\"accepted_input_count\"]==179 and scope[\"accepted_input_member_count\"]==358\n    assert scope[\"accepted_input_raw_bytes\"]==132887122 and scope[\"direct_imports\"]==row[\"imports\"]\n    assert scope[\"same_run_completed_count\"]==index and len(scope[\"same_run_completed_bindings\"])==index\n    assert scope[\"same_run_completed_bindings\"]==row[\"original_same_run_import_bindings\"]\n    assert scope[\"same_run_inputs_are_not_claimed_as_prior179\"] is True\n    assert scope[\"no_unresolved_predecessor_required\"] is True\n    assert scope[\"completed_predecessors\"]==row[\"original_same_run_predecessors\"]==authority[\"modules\"][:index]\n    assert scope[\"predecessor_objects\"]==row[\"original_predecessor_objects\"]=={\n        p[\"module\"]:p[\"object_sha256\"] for p in admission[\"accepted_pairs\"][:index]}\n    used=scope[\"full_current_input_identity_bindings\"]\n    assert scope[\"used_accepted_count\"]==len(used) and len({x[\"module\"] for x in used})==len(used)\n    for item in used:\n        old=previous_metadata[\"modules\"][item[\"module\"]]\n        check_pin(json.dumps(old,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),\n                  item[\"complete_accepted_metadata_record_identity\"])\n        assert item[\"imports\"]==old[\"imports\"] and item[\"original_and_payload_identities_equal\"] is True\n        assert item[\"source\"][\"blob\"]==old[\"source_blob\"]\n        assert item[\"object\"][\"git_blob_sha1_from_prior_metadata\"]==old[\"object_git_blob_sha1_computed\"]\n        for kind in (\"source\",\"object\"):\n            assert item[kind][\"sha256\"]==old[kind+\"_sha256\"] and item[kind][\"bytes\"]==old[kind+\"_bytes\"]\n            assert item[kind][\"original_mode\"]==item[kind][\"payload_mode\"]==0o444\n    for prior in scope[\"same_run_completed_bindings\"]:\n        p=earlier[prior[\"module\"]]\n        assert prior[\"index\"]<index and prior[\"completed_before_consumer_started\"] is True\n        assert prior[\"prior179_member\"] is False\n        assert prior[\"source\"]=={\"blob\":p[\"source_blob\"],\"sha256\":p[\"source_sha256\"],\"bytes\":p[\"source_bytes\"]}\n        assert prior[\"object\"]=={\"blob\":p[\"object_git_blob_sha1_computed\"],\"sha256\":p[\"object_sha256\"],\"bytes\":p[\"object_bytes\"]}\n        assert prior[\"consumer_predecessor_object_sha256\"]==p[\"object_sha256\"]\n        assert prior[\"complete_target_receipt\"]==p[\"original_target_receipt\"]\n    assert target_receipt[\"module\"]==name and target_receipt[\"status\"]==\"passed\"\n    assert target_receipt[\"stage\"]==\"complete\" and target_receipt[\"endpoints\"]==row[\"printed_endpoints\"]\n    assert target_receipt[\"source_sha256\"]==row[\"source_sha256\"]\n    assert target_receipt[\"object_sha256\"]==row[\"object_sha256\"]\n    assert target_receipt[\"axioms\"]==target_receipt[\"build_axioms\"]==row[\"axioms\"]\n    assert all(set(value)<={\"propext\",\"Classical.choice\",\"Quot.sound\"} for value in row[\"axioms\"].values())\n    assert target_receipt[\"completed_predecessors\"]==scope[\"completed_predecessors\"]\n    assert target_receipt[\"predecessor_objects\"]==scope[\"predecessor_objects\"]\n    assert all(target_receipt[key] is True for key in (\"source_unchanged\",\"object_unchanged\",\n        \"object_unchanged_after_replay\",\"strict_object_and_replayed_object_identical\"))\n    base=\"/home/runner/work/_temp/p196-hosted-actual196-eleven-core17/\"\n    gate=base+\"outputs/hosted_actual196_eleven_core17_core_attempt01/\"\n    assert target_receipt[\"source\"]==gate+\"payload/\"+row[\"source\"]\n    assert target_receipt[\"object\"]==gate+\"payload/\"+row[\"object\"]\n    expected_commands=[\n        [base+\"runtime/lean-4.19.0-linux/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"-o\",\n         gate+\"payload/\"+row[\"object\"],gate+\"payload/\"+row[\"source\"]],\n        [base+\"runtime/lean4checker/.lake/build/bin/lean4checker\",name],\n        [base+\"runtime/lean-4.19.0-linux/bin/lean\",\"-j1\",\"-DwarningAsError=true\",gate+\"AuditTarget\"+str(index)+\".lean\"]]\n    stage_names=(\"strict-build\",\"official-same-object-replay\",\"audit-imported-endpoints\")\n    target_fields=(\"build\",\"replay\",\"endpoint_audit\")\n    roles=(\"strict_compile\",\"official_same_object_kernel_replay\",\"imported_endpoint_axiom_audit\")\n    assert len(stage_receipts)==len(target[\"original_stages\"])==3\n    for j,(stem,field,role,action,evidence,command) in enumerate(zip(\n            stage_names,target_fields,roles,stage_receipts,target[\"original_stages\"],expected_commands)):\n        assert action==target_receipt[field]==evidence[\"complete_original_receipt\"]\n        assert action[\"name\"]==stem+\"-\"+str(index) and action[\"command\"]==command\n        assert evidence[\"role\"]==role and evidence[\"receipt\"]==authority[\"stage_receipts\"][index][j]\n        assert row[\"original_stage_evidence\"][role][\"receipt\"]==evidence[\"receipt\"]\n        assert row[\"original_stage_evidence\"][role][\"log\"]==evidence[\"log\"]\n        assert action[\"status\"]==\"passed\" and action[\"exit_code\"]==0 and action[\"wall_timeout\"] is False\n        assert action[\"cpu_limit_seconds\"]==1200 and action[\"wall_limit_seconds\"]==1210\n        assert action[\"address_space_limit_bytes\"]==8589934592 and action[\"LEAN_NUM_THREADS\"]==\"1\"\n        assert len(action[\"cpu_affinity\"])==1 and action[\"cpu_affinity\"]==stage_receipts[0][\"cpu_affinity\"]\n        assert action[\"cwd\"]==gate+\"payload/sources\" and action[\"LEAN_PATH\"]==gate+\"payload/lib\"\n        assert action[\"log\"]==gate+stem+\"-\"+str(index)+\".log\"\n        assert action[\"log_sha256\"]==evidence[\"log\"][\"sha256\"]\n    for j,kind in enumerate((\"source\",\"object\")):\n        member_index=2*index+j\n        member=raw_manifest[member_index];sealed=raw[\"members\"][member_index];result=raw_results[member_index]\n        selected=binding[\"record_bindings\"][kind];opaque=target[\"original_encoded_records\"][kind]\n        assert member[\"index\"]==member_index and member[\"module\"]==name and member[\"kind\"]==kind\n        assert member[\"group\"]==\"core\" and member[\"prefix\"]==authority[\"original_prefix\"]\n        assert member[\"record_path\"]==selected[\"original_path\"] and member[\"codec\"]==\"zlib+base64\"\n        assert member[\"expected_raw\"]==selected[\"raw\"]\n        assert member[\"original_exact_record_pin\"]==opaque[\"original_record_lexeme_identity\"]==selected[\"exact_original_record\"]\n        assert member[\"original_compact_record_pin\"]==opaque[\"record_JSON_stringify_identity\"]==selected[\"compact_record\"]\n        assert member[\"base64_ascii_pin\"]==selected[\"encoded_data_identity\"]\n        assert opaque==row[\"original_encoded_locators\"][kind]\n        assert opaque[\"raw_sha256\"]==selected[\"raw\"][\"sha256\"] and opaque[\"raw_bytes\"]==selected[\"raw\"][\"bytes\"]\n        assert opaque[\"original_report_git_blob\"]==selected[\"raw\"][\"blob\"]\n        assert opaque[\"record_path\"]==selected[\"original_path\"] and opaque[\"original_prefix\"]==authority[\"original_prefix\"]\n        assert opaque[\"encoded_ascii_sha256\"]==selected[\"encoded_data_identity\"][\"sha256\"]\n        assert opaque[\"encoded_ascii_bytes\"]==selected[\"encoded_characters\"]\n        assert member[\"record_utf16_start\"]==opaque[\"original_record_lexeme_start_utf16\"]\n        assert member[\"record_utf16_end\"]==opaque[\"original_record_lexeme_end_utf16_exclusive\"]\n        assert sealed[\"index\"]==member_index and sealed[\"module\"]==name and sealed[\"kind\"]==kind\n        assert sealed[\"actual\"]==selected[\"raw\"] and sealed[\"result\"]==authority[\"raw_results\"][member_index]\n        assert sealed[\"original_record\"]==selected[\"compact_record\"] and sealed[\"original_exact_record\"]==selected[\"exact_original_record\"]\n        assert sealed[\"raw_decode_calls\"]==1\n        assert result[\"schema\"]==\"p196.core17.root-once-only-member-result.v1\"\n        assert result[\"status\"]==\"PASS_EXACT_ORIGINAL_RAW_IDENTITIES\" and result[\"owner\"]==\"/root\"\n        assert result[\"member_index\"]==member_index and result[\"member\"]==member\n        assert result[\"actual\"]==selected[\"raw\"] and result[\"start\"]==sealed[\"start\"]\n        assert result[\"base64_calls\"]==result[\"zlib_decodes\"]==1\n        assert result[\"original_encoded_record_unchanged\"] is True\n        assert result[\"prior_accepted_redecodes\"]==result[\"proof_invocations\"]==0\n        assert row[kind+\"_sha256\"]==selected[\"raw\"][\"sha256\"] and row[kind+\"_bytes\"]==selected[\"raw\"][\"bytes\"]\n        expected_git=row[\"source_blob\"] if kind==\"source\" else row[\"object_git_blob_sha1_computed\"]\n        assert expected_git==selected[\"raw\"][\"blob\"]\n        joined=row[\"joined_original_raw_members\"][kind]\n        assert joined[\"root_result\"]==sealed[\"result\"] and joined[\"root_start\"]==sealed[\"start\"]\n        assert joined[\"expected_raw\"]==selected[\"raw\"] and joined[\"original_path\"]==selected[\"original_path\"]\n    return target\n\n\ndef collect_previous181_members(manifest,registry,get):\n    INPUT_PAIRS=181\n    INPUT_MEMBERS=362\n    TOTAL_RAW_MEMBER_BYTES=135236144\n    MAX_DECODED_BYTES=135236144\n    baseline=manifest[\"baseline179\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    authority=manifest[\"core17_original_authority\"]\n    admission=json.loads(get(authority[\"root_admission\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    target_bindings=json.loads(get(authority[\"target_bindings\"]))\n    raw_manifest=json.loads(get(authority[\"raw_manifest\"]))\n    raw_results=[json.loads(get(pin)) for pin in authority[\"raw_results\"]]\n    target_receipts=[json.loads(get(pin)) for pin in authority[\"target_receipts\"]]\n    stage_receipts=[[json.loads(get(pin)) for pin in group] for group in authority[\"stage_receipts\"]]\n    copied,original,original_text,transport=read_core17_original_packets(authority,get)\n    assert all(baseline[k] is True for k in (\n        \"all179_registry_module_records_and_order_preserved\",\n        \"all514_fetch_identities_and_order_preserved\",\"all_forty_three_original_pair_bindings_preserved\"))\n    assert previous_manifest[\"schema\"]==\"p196.actual196-eleven-core179.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==179 and previous_manifest[\"input_members\"]==358\n    assert previous_manifest[\"input_raw_bytes\"]==132887122\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:514]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:43]\n    assert previous_manifest[\"base136\"]==manifest[\"base136\"]\n    assert previous_manifest[\"actual6_catalog\"]==manifest[\"actual6_catalog\"]\n    assert previous_manifest[\"transport_policy\"]==manifest[\"transport_policy\"]\n    assert previous_manifest[\"requirements\"]==manifest[\"requirements\"]\n    assert previous_manifest[\"data_scope\"]==manifest[\"data_scope\"]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:179]\n    assert previous_registry[\"schema\"]==\"P196_ACCEPTED_179_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert previous_registry[\"status\"]==\"ROOT_ADMITTED_ROWS_MATERIALIZED_INDEPENDENT_UNION_REVIEW_PENDING\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==179\n    assert pin_identity158(registry[\"base179_registry\"])==pin_identity158(metadata[\"original179_registry\"])==baseline[\"registry\"]\n    assert pin_identity158(registry[\"base179_metadata\"])==pin_identity158(metadata[\"original179_metadata\"])==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:179]==previous_registry[\"pairs\"]\n    assert registry[\"all179_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all179_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all287_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:179]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:287]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"P196_ACCEPTED_181_COMPLETE_MODULE_METADATA_V1\"\n    assert metadata[\"status\"]==\"CURRENT181_ROOT_ADMITTED_METADATA_RESTORATION_ONLY\"\n    assert registry[\"status\"]==\"CURRENT181_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":181,\"members\":362,\"raw_member_bytes\":135236144,\n        \"source_bytes\":2225024,\"object_bytes\":133011120,\"base_pairs\":179,\"base_members\":358,\n        \"base_raw_bytes\":132887122,\"added_pairs\":2,\"added_members\":4,\"added_raw_bytes\":2349022,\n        \"accepted_project_edges\":289}\n    assert authority[\"original_input_registry\"]==baseline[\"registry\"]\n    assert authority[\"original_input_metadata\"]==baseline[\"module_map\"]\n    assert pin_identity158(registry[\"original_admission\"])==pin_identity158(metadata[\"original_admission\"])==authority[\"root_admission\"]\n    assert pin_identity158(registry[\"independent_original_review\"])==pin_identity158(metadata[\"independent_original_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(metadata[\"original_raw_authority\"])==authority[\"raw_seal\"]\n    assert pin_identity158(metadata[\"original_encoded_copy_authority\"])==authority[\"encoded_copy\"]\n    assert pin_identity158(metadata[\"original_encoded_bounded_transport\"])==authority[\"bounded_transport\"]\n    assert registry[\"frozen_Core17_inputs_changed\"] is False and metadata[\"frozen_Core17_inputs_changed\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    assert registry[\"new_proof_admissions\"]==metadata[\"new_proof_admissions\"]==0\n    assert registry[\"root_prior_admissions_materialized\"]==metadata[\"root_prior_admissions_materialized\"]==2\n    assert registry[\"raw_objects_decoded\"]==metadata[\"raw_objects_decoded\"]==0\n    assert registry[\"accepted_rebuilds\"]==metadata[\"accepted_proofs_rebuilt\"]==0\n    added=manifest[\"added_original_pairs\"][43:]\n    assert len(manifest[\"added_original_pairs\"])==45 and len(added)==2\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==[\"P196.Actual196BSecondNongrowingRootOneThreeStepMode\",\n        \"P196.Actual196BSecondNongrowingRootOneLowFourStepMode\"]\n    assert registry[\"pairs\"][179:]==[binding[\"registry_pair\"] for binding in added]\n    assert list(metadata[\"modules\"])[179:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert authority[\"complete_pairs\"]==2 and authority[\"printed_endpoints\"]==8\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True\n    assert authority[\"canonical_record_body_join_complete\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0 and authority[\"original179_execution_scope_unchanged\"] is True\n    assert authority[\"whole_conclusion\"]==\"failure\"\n    paths={binding[\"record_bindings\"][kind][\"original_path\"] for binding in added for kind in (\"source\",\"object\")}\n    assert len(paths)==4 and set(copied[\"files\"])==paths\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous179_members(\n        previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==358 and len(original_verification)==43\n    assert sum(map(len,bodies.values()))==132887122\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    for index,binding in enumerate(added):\n        name=binding[\"module\"];row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        target=validate_core17_original_authority(binding,row,admission,raw,review,target_bindings,\n            raw_manifest,raw_results,target_receipts[index],stage_receipts[index],previous_metadata,authority)\n        pair=original[\"captured_complete_pairs\"][index]\n        assert binding[\"original_complete_pair\"]==target[\"original_pair_descriptor\"]==pair\n        assert pair[\"module\"]==name and pair[\"index\"]==index\n        assert pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==row[\"original_target_receipt\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        receipt_record=original[\"files\"][pair[\"receipt_path\"]]\n        assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"] and receipt_record[\"bytes\"]==row[\"original_target_receipt\"][\"bytes\"]\n        assert len(pair[\"stages\"])==3\n        for stage,evidence in zip(pair[\"stages\"],target[\"original_stages\"]):\n            assert stage[\"name\"]==evidence[\"complete_original_receipt\"][\"name\"] and stage[\"exit_code\"]==0\n            assert stage[\"receipt_sha256\"]==evidence[\"receipt\"][\"sha256\"]\n            assert stage[\"log_sha256\"]==evidence[\"log\"][\"sha256\"]\n            for extension,key in ((\"json\",\"receipt\"),(\"log\",\"log\")):\n                saved=original[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n                assert saved[\"sha256\"]==evidence[key][\"sha256\"] and saved[\"bytes\"]==evidence[key][\"bytes\"]\n        assert row[\"original_encoded_copy\"]==authority[\"encoded_copy\"]\n        assert row[\"original_encoded_transport\"]==authority[\"bounded_transport\"]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            path=selected[\"original_path\"];encoded=copied[\"files\"][path]\n            assert encoded==original[\"files\"][path]\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n            assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_characters\"]\n            check_pin(encoded[\"data\"].encode(\"ascii\"),selected[\"encoded_data_identity\"])\n            compact=json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\")\n            check_pin(compact,selected[\"compact_record\"])\n            opaque=target[\"original_encoded_records\"][kind]\n            exact_record=original_text[opaque[\"original_record_lexeme_start_utf16\"]:opaque[\"original_record_lexeme_end_utf16_exclusive\"]]\n            check_pin(exact_record.encode(\"utf-8\"),selected[\"exact_original_record\"])\n            assert json.loads(exact_record)==encoded\n            assert selected[\"exact_original_record\"]==row[\"original_encoded_locators\"][kind][\"original_record_lexeme_identity\"]\n            selected_transport=next(x for x in transport[\"records\"] if x[\"module\"]==name and x[\"kind\"]==kind)\n            assert selected_transport[\"original_locator\"]==opaque\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n            \"original_complete_prefix\":authority[\"original_prefix\"],\"original_complete_pair\":pair,\n            \"original_raw_authority\":binding[\"original_raw_authority\"],\n            \"original_metadata_review\":binding[\"original_metadata_review\"],\n            \"original_target_binding\":binding[\"original_target_binding\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\n            \"both_original_raw_identities_verified\":True,\"encoded_record_streams_preserved\":True,\n            \"original_overall_run_conclusion\":\"failure\",\"original_accepted_input_pairs\":179,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==45\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==289 and edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2225024\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==133011120\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\n\ndef read_core18_original_packets(authority,get):\n    transport=json.loads(get(authority[\"bounded_transport\"]))\n    assert transport[\"schema\"]==\"p196.fixed185.original-Core18-bounded-opaque-transport.v1\"\n    assert transport[\"logical_encoded_copy\"]==authority[\"encoded_copy\"]\n    assert transport[\"copy_chunks\"]==authority[\"copy_chunks\"]\n    assert transport[\"original_prefix\"][\"logical_identity\"]==authority[\"original_prefix\"]\n    assert transport[\"original_prefix\"][\"chunks\"]==authority[\"original_prefix_chunks\"]\n    assert transport[\"original_prefix\"][\"direct_runtime_fetch_permitted\"] is False\n    assert transport[\"limits\"]=={\"max_runtime_fetch_bytes\":2097152,\"chunk_text_bytes\":1500000,\n        \"max_inherited_record_raw_bytes\":67108864}\n    assert transport[\"canonical_admission\"]==authority[\"root_admission\"]\n    assert transport[\"closed_Root_raw_seal\"]==authority[\"raw_seal\"]\n    assert transport[\"original_complete_metadata_review\"]==authority[\"metadata_review\"]\n    assert transport[\"final_join_review\"]==authority[\"final_join\"]\n    assert transport[\"counts\"]=={\"pairs\":4,\"members\":8,\"source_bytes\":45614,\n        \"object_bytes\":3804040,\"raw_bytes\":3849654,\"successful_endpoint_prints\":18}\n    preservation=transport[\"preservation\"]\n    assert all(value is True for key,value in preservation.items()\n               if key not in (\"raw_redecodes\",\"proof_invocations\"))\n    assert preservation[\"raw_redecodes\"]==preservation[\"proof_invocations\"]==0\n    def read_parts(parts,whole):\n        assert len(parts)==2\n        chunks=[];offset=0\n        for index,pin in enumerate(parts):\n            assert pin[\"index\"]==index and pin[\"start_utf16\"]==offset\n            assert 0<pin[\"bytes\"]<=1500000<=MAX_FETCH_BYTES\n            body=get(pin)\n            text=body.decode(\"ascii\")\n            assert len(text)==len(body)==pin[\"bytes\"]\n            offset+=len(text)\n            assert pin[\"end_utf16_exclusive\"]==offset\n            chunks.append(body)\n        joined=b\"\".join(chunks)\n        assert len(joined)==offset==whole[\"bytes\"]\n        return check_pin(joined,whole)\n    copied_raw=read_parts(authority[\"copy_chunks\"],authority[\"encoded_copy\"])\n    original_raw=read_parts(authority[\"original_prefix_chunks\"],authority[\"original_prefix\"])\n    copied_text=copied_raw.decode(\"ascii\");original_text=original_raw.decode(\"ascii\")\n    copied=json.loads(copied_raw);original=json.loads(original_raw)\n    assert copied[\"schema\"]==\"p196.fixed185.original-Core18-opaque-eight-copy.v1\"\n    assert copied[\"owner\"]==\"/root/construction\"\n    assert copied[\"original_prefix\"]==authority[\"original_prefix\"]\n    assert copied[\"canonical_admission\"]==authority[\"root_admission\"]\n    assert copied[\"original_complete_metadata_review\"]==authority[\"metadata_review\"]\n    assert copied[\"original_complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert copied[\"final_join_review\"]==authority[\"final_join\"]\n    assert copied[\"final_joined_target_bindings\"]==authority[\"final_target_bindings\"]\n    assert copied[\"closed_Root_raw_seal\"]==authority[\"raw_seal\"]\n    assert copied[\"closed_Root_raw_manifest\"]==authority[\"raw_manifest\"]\n    assert copied[\"original_run\"]==authority[\"original_run\"]\n    assert copied[\"counts\"]==transport[\"counts\"]\n    assert copied[\"original_failed_and_blocked_outputs_excluded\"] is True\n    assert copied[\"raw_members_decoded_by_preparer\"]==copied[\"new_proof_invocations\"]==0\n    assert copied[\"new_acceptance_claim\"] is False and copied[\"Root_existing_admission_materialized\"] is True\n    assert copied[\"actual196_resolved\"] is False\n    assert original[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n    assert original[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\"\n    assert original[\"group\"]==\"core\" and original[\"source_commit\"]==authority[\"source_commit\"]\n    assert str(original[\"run_id\"])==\"52174406465\" and str(original[\"run_attempt\"])==\"1\"\n    assert original[\"source_plan_sha256\"]==authority[\"original_plan_sha256\"]\n    assert original[\"original_master_status\"]==\"failed\" and original[\"original_process_returncode\"]==1\n    assert original[\"original_completed_targets\"]==original[\"captured_complete_targets\"]==authority[\"modules\"]\n    assert original[\"original_blocked_targets\"]==authority[\"blocked_modules\"]\n    assert len(original[\"captured_complete_pairs\"])==4 and original[\"captured_endpoint_count\"]==18\n    assert original[\"accepted_input_count\"]==181 and original[\"accepted_dependency_payloads_embedded\"] is False\n    assert original[\"acceptance_claimed\"] is False and original[\"original_master_was_not_rewritten\"] is True\n    assert original[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True\n    assert original[\"unaccepted_object_inventory\"]=={}\n    assert len(copied[\"files\"])==len(transport[\"records\"])==8\n    paths=[]\n    for selected in transport[\"records\"]:\n        path=selected[\"record_path\"];safe(path);paths.append(path)\n        assert selected[\"module\"] in authority[\"modules\"] and selected[\"member\"] in (\"source\",\"object\")\n        assert authority[\"modules\"][selected[\"target_index\"]]==selected[\"module\"]\n        record=copied[\"files\"][path]\n        assert record==original[\"files\"][path]\n        assert set(record)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n        assert record[\"encoding\"]==\"zlib+base64\" and type(record[\"data\"]) is str\n        assert record[\"bytes\"]==selected[\"expected_raw\"][\"bytes\"]\n        assert record[\"sha256\"]==selected[\"expected_raw\"][\"sha256\"]\n        lo=selected[\"copy_record_lexeme_start_utf16\"];hi=selected[\"copy_record_lexeme_end_utf16_exclusive\"]\n        assert type(lo) is type(hi) is int and 0<=lo<hi<=len(copied_text)\n        exact=copied_text[lo:hi]\n        check_pin(exact.encode(\"ascii\"),selected[\"copy_record_lexeme_identity\"])\n        assert json.loads(exact)==record\n        locator=selected[\"original_locator\"]\n        assert locator[\"original_prefix\"]==authority[\"original_prefix\"] and locator[\"record_path\"]==path\n        start=locator[\"original_record_lexeme_start_utf16\"];end=locator[\"original_record_lexeme_end_utf16_exclusive\"]\n        assert type(start) is type(end) is int and 0<=start<end<=len(original_text)\n        assert exact==original_text[start:end]\n        assert selected[\"copy_record_lexeme_identity\"]==locator[\"original_record_lexeme_identity\"]\n        check_pin(json.dumps(record,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),\n                  selected[\"compact_record_identity\"])\n        check_pin(record[\"data\"].encode(\"ascii\"),selected[\"encoded_ASCII_identity\"])\n    assert len(set(paths))==8 and set(paths)==set(copied[\"files\"])\n    return copied,original,original_text,transport\n\n\ndef validate_core18_original_authority(binding,row,admission,review,final_join,target_bindings,\n        final_bindings,raw,raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):\n    name=binding[\"module\"];index=binding[\"original_target_index\"]\n    assert type(index) is int and 0<=index<4\n    assert admission[\"schema\"]==\"p196.Core18.root-original-four-pair-canonical-admission.v1\"\n    assert admission[\"owner\"]==\"/root\" and admission[\"status\"]==\"ACCEPTED_ORIGINAL_FOUR_PAIRS_NO_REBUILD\"\n    assert admission[\"original_run\"]==authority[\"original_run\"]\n    assert admission[\"original_run\"]=={\"source_commit\":authority[\"source_commit\"],\n        \"terminal_commit\":authority[\"terminal_report\"],\"run\":52174406465,\"attempt\":1,\n        \"event\":\"push\",\"whole_run_status\":\"failure\"}\n    assert admission[\"metadata_review\"]==authority[\"metadata_review\"]\n    assert admission[\"complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert admission[\"final_independent_join\"]==authority[\"final_join\"]\n    assert admission[\"final_joined_bindings\"]==authority[\"final_target_bindings\"]\n    assert admission[\"raw_authority\"]==authority[\"raw_seal\"]\n    assert admission[\"input181_registry\"]==authority[\"original_input_registry\"]\n    assert admission[\"input181_metadata\"]==authority[\"original_input_metadata\"]\n    assert admission[\"counts\"][\"pairs\"]==4 and admission[\"counts\"][\"members\"]==8\n    assert admission[\"counts\"][\"raw_bytes\"]==3849654 and admission[\"counts\"][\"printed_endpoints\"]==18\n    assert admission[\"counts\"][\"source_bytes\"]==45614 and admission[\"counts\"][\"object_bytes\"]==3804040\n    assert admission[\"counts\"][\"root_binding_checks\"]==2124 and admission[\"counts\"][\"failed_checks\"]==0\n    assert admission[\"failed_modules\"]==authority[\"failed_modules\"] and admission[\"blocked_modules\"]==authority[\"blocked_modules\"]\n    assert admission[\"source_or_proof_changes\"]==admission[\"accepted_proof_rebuilds\"]==admission[\"raw_redecodes\"]==0\n    assert admission[\"original_run_repeated\"] is False and admission[\"original_failure_unchanged\"] is True\n    assert admission[\"actual196_resolved\"] is False\n    canonical=admission[\"accepted_pairs\"][index]\n    assert canonical[\"module\"]==name and all(row[key]==value for key,value in canonical.items())\n    assert binding[\"canonical_record\"]==canonical and binding[\"accepted_metadata_record\"]==row\n    assert row[\"status\"]==\"ACCEPTED_ORIGINAL_Core18_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR\"\n    assert row[\"original_target_metadata_binding\"]==authority[\"target_bindings\"]\n    assert row[\"original_target_metadata_field\"]==\"targets\" and row[\"original_target_metadata_key\"]==name\n    assert row[\"original_metadata_review\"]==authority[\"metadata_review\"] and row[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert row[\"original_source_ref\"]==authority[\"source_commit\"] and row[\"original_terminal_report_ref\"]==authority[\"terminal_report\"]\n    assert row[\"original_run\"]==52174406465 and row[\"original_attempt\"]==1\n    assert row[\"original_group\"]==\"core\" and row[\"original_group_index\"]==index\n    assert row[\"new_compilation\"] is False and row[\"accepted_rebuild_required\"] is False\n    assert row[\"source_or_object_redecodes\"]==0 and row[\"original_whole_run_conclusion\"]==\"failure\"\n    assert row[\"object_standalone_git_publication_claimed\"] is False\n    assert row[\"original_target_object_standalone_git_publication_claimed\"] is True\n    earlier={p[\"module\"]:p for p in admission[\"accepted_pairs\"][:index]}\n    assert all(d==\"Std\" or d in previous_metadata[\"modules\"] or d in earlier for d in row[\"imports\"])\n    assert review[\"schema\"]==\"p196.core18.complete-original-independent-metadata-review.v1\"\n    assert review[\"reviewer\"]==\"/root/cap_analysis\"\n    assert review[\"status\"]==\"COMPLETE_PASS13315_ORIGINAL_METADATA_ROOT_RAW_VERIFICATION_AND_CANONICAL_ADMISSION_PENDING\"\n    assert review[\"source_commit\"]==authority[\"source_commit\"] and review[\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert review[\"run\"]==52174406465 and review[\"attempt\"]==1 and review[\"event\"]==\"push\"\n    assert review[\"original_whole_run_status\"]==\"failure\"\n    assert review[\"complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert review[\"counts\"][\"completed_pairs\"]==4 and review[\"counts\"][\"new_source_object_members\"]==8\n    assert review[\"counts\"][\"new_raw_bytes\"]==3849654 and review[\"counts\"][\"successful_endpoint_prints\"]==18\n    assert review[\"counts\"][\"total\"]==13315 and review[\"counts\"][\"failed\"]==0\n    assert final_join[\"schema\"]==\"p196.core18.complete-original-metadata-and-closed-raw-join-review.v1\"\n    assert final_join[\"reviewer\"]==\"/root/cap_analysis\"\n    assert final_join[\"status\"]==\"COMPLETE_ADMISSION_READY_ROOT_CANONICAL_ADMISSION_PENDING\"\n    assert final_join[\"original_complete_metadata_review\"]==authority[\"metadata_review\"]\n    assert final_join[\"original_complete_metadata_target_bindings\"]==authority[\"target_bindings\"]\n    assert final_join[\"full_final_admission_ready_target_bindings\"]==authority[\"final_target_bindings\"]\n    assert final_join[\"Root_raw_authority\"][\"seal\"]==authority[\"raw_seal\"]\n    assert final_join[\"counts\"][\"failed\"]==0 and final_join[\"counts\"][\"combined_total\"]==14074\n    assert final_join[\"counts\"][\"completed_pairs\"]==4 and final_join[\"counts\"][\"source_object_members\"]==8\n    assert final_join[\"counts\"][\"raw_bytes\"]==3849654 and final_join[\"counts\"][\"successful_endpoints\"]==18\n    for evidence in (review,final_join):\n        assert evidence[\"source_commit\"]==authority[\"source_commit\"] and evidence[\"terminal_commit\"]==authority[\"terminal_report\"]\n        assert evidence[\"run\"]==52174406465 and evidence[\"attempt\"]==1 and evidence[\"original_whole_run_status\"]==\"failure\"\n        assert evidence[\"accepted\"] is False and evidence[\"canonical_admission_owner\"]==\"/root\"\n    assert raw[\"schema\"]==\"p196.Core18.root-original-once-only-raw-seal.v1\"\n    assert raw[\"owner\"]==\"/root\" and raw[\"status\"]==\"CLOSED_COMPLETE_ORIGINAL_RAW_IDENTITIES_MATCH\"\n    assert raw[\"source_commit\"]==authority[\"source_commit\"] and raw[\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert raw[\"run\"]==52174406465 and raw[\"attempt\"]==1 and raw[\"job\"]==161336853978\n    assert raw[\"metadata_review\"]==authority[\"metadata_review\"] and raw[\"complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert raw[\"manifest\"]==authority[\"raw_manifest\"]\n    assert raw[\"totals\"]=={\"pairs\":4,\"members\":8,\"source_bytes\":45614,\"object_bytes\":3804040,\n        \"raw_bytes\":3849654,\"base64_calls\":8,\"zlib_decodes\":8,\"raw_identity_checks\":24,\"failed_checks\":0}\n    assert raw[\"all_eight_members_complete\"] is True and raw[\"further_original_decoding_forbidden\"] is True\n    assert raw[\"prior_raw_redecodes\"]==raw[\"failed_or_blocked_raw_decodes\"]==raw[\"proof_invocations\"]==0\n    assert len(raw_manifest)==len(raw_results)==len(raw[\"members\"])==8\n    assert target_bindings[\"schema\"]==\"p196.actual196.core18.original-four-pair-independent-bindings.v1\"\n    assert final_bindings[\"schema\"]==\"p196.core18.final-admission-ready-original-four-pair-bindings.v1\"\n    for document in (target_bindings,final_bindings):\n        assert document[\"reviewer\"]==\"/root/cap_analysis\"\n        assert document[\"source_commit\"]==authority[\"source_commit\"] and document[\"terminal_commit\"]==authority[\"terminal_report\"]\n        assert document[\"run\"]==52174406465 and document[\"attempt\"]==1 and document[\"event\"]==\"push\"\n        assert document[\"original_whole_run_status\"]==\"failure\"\n        assert len(document[\"targets\"])==4 and set(document[\"targets\"])==set(authority[\"modules\"])\n        assert document[\"raw_decodes\"]==document[\"object_body_reads\"]==document[\"proof_invocations\"]==document[\"original_reruns\"]==0\n    target=target_bindings[\"targets\"][name];joined_target=final_bindings[\"targets\"][name]\n    check_pin(json.dumps(target,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),binding[\"target_binding_record\"])\n    check_pin(json.dumps(joined_target,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),binding[\"final_target_binding_record\"])\n    changed={\"status\",\"raw_seal\"}\n    assert all(joined_target[key]==value for key,value in target.items() if key not in changed)\n    assert joined_target[\"original_metadata_status\"]==target[\"status\"]\n    assert joined_target[\"original_metadata_raw_seal_field\"]==target[\"raw_seal\"]\n    assert target[\"module\"]==name and target[\"group\"]==\"core\" and target[\"index\"]==index\n    assert target[\"original_source_commit\"]==authority[\"source_commit\"] and target[\"original_terminal_commit\"]==authority[\"terminal_report\"]\n    assert target[\"original_run_id\"]==52174406465 and target[\"original_run_attempt\"]==1\n    assert target[\"original_event\"]==\"push\" and target[\"original_job_id\"]==161336853978\n    assert target[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert target[\"exact_executed_plan\"][\"sha256\"]==authority[\"original_plan_sha256\"]\n    assert target[\"original_target_receipt\"]==row[\"original_target_receipt\"]==authority[\"target_receipts\"][index]\n    assert target[\"imports\"]==row[\"imports\"] and target[\"resource_options\"]==row[\"resource_options\"]\n    assert target[\"endpoints\"]==row[\"printed_endpoints\"] and target[\"axioms\"]==row[\"axioms\"]\n    assert target[\"printed_endpoint_literals\"]==row[\"printed_endpoint_literals\"]\n    assert target[\"object_standalone_git_publication_claimed\"] is True\n    assert row[\"original_target_object_publication_qualification\"]==target[\"original_target_object_publication_qualification\"]\n    assert target[\"complete_executed_source_contract\"]==row[\"full_executed_source_contract\"]\n    assert target[\"exact_source_review_chain\"]==row[\"source_reviews\"] and target[\"exact_source_provenances\"]==row[\"source_provenances\"]\n    assert target[\"original_target_unchanged\"] is True and target[\"source_object_identity_unchanged_through_all_three_original_stages\"] is True\n    assert target[\"exact_current181_registry\"]==authority[\"original_input_registry\"]\n    assert target[\"exact_current181_metadata\"]==authority[\"original_input_metadata\"]\n    scope=target[\"completed_dependency_scope\"]\n    assert joined_target[\"completed_dependency_scope\"]==scope\n    assert row[\"original_dependency_scope_binding\"]=={\"full_binding\":authority[\"target_bindings\"],\"target\":name,\"field\":\"completed_dependency_scope\"}\n    current_scope=row[\"original_complete_dependency_scope_binding\"]\n    assert current_scope[\"artifact\"]==authority[\"final_target_bindings\"] and current_scope[\"target\"]==name\n    assert current_scope[\"field\"]==\"completed_dependency_scope\"\n    check_pin(json.dumps(scope,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),current_scope[\"compact_field_identity\"])\n    assert scope[\"accepted_input_count\"]==181 and scope[\"accepted_input_member_count\"]==362\n    assert scope[\"accepted_input_raw_bytes\"]==135236144 and scope[\"direct_imports\"]==row[\"imports\"]\n    assert scope[\"complete_same_run_dependency_bindings\"]==row[\"original_same_run_dependency_bindings\"]==row[\"original_same_run_import_bindings\"]\n    assert scope[\"no_failed_or_blocked_predecessor_required\"] is True\n    assert scope[\"same_group_prefix_object_map_is_preserved_without_claiming_all_are_direct_imports\"] is True\n    assert scope[\"completed_predecessors\"]==row[\"original_same_run_predecessors\"]==authority[\"modules\"][:index]\n    assert scope[\"predecessor_objects\"]==row[\"original_predecessor_objects\"]=={p[\"module\"]:p[\"object_sha256\"] for p in admission[\"accepted_pairs\"][:index]}\n    used=scope[\"full_current_input_identity_bindings\"]\n    assert scope[\"used_accepted_count\"]==len(used) and len({x[\"module\"] for x in used})==len(used)\n    for item in used:\n        old=previous_metadata[\"modules\"][item[\"module\"]]\n        check_pin(json.dumps(old,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),item[\"complete_accepted_metadata_record_identity\"])\n        assert item[\"imports\"]==old[\"imports\"] and item[\"original_and_payload_identities_equal\"] is True\n        assert item[\"source\"][\"blob\"]==old[\"source_blob\"]\n        assert item[\"object\"][\"git_blob_sha1_from_prior_metadata\"]==old[\"object_git_blob_sha1_computed\"]\n        for kind in (\"source\",\"object\"):\n            assert item[kind][\"sha256\"]==old[kind+\"_sha256\"] and item[kind][\"bytes\"]==old[kind+\"_bytes\"]\n            assert item[kind][\"original_mode\"]==item[kind][\"payload_mode\"]==0o444\n    direct_same=[d for d in row[\"imports\"] if d in earlier]\n    assert scope[\"completed_same_run_modules\"]==direct_same\n    assert [x[\"module\"] for x in scope[\"complete_same_run_dependency_bindings\"]]==direct_same\n    for prior in scope[\"complete_same_run_dependency_bindings\"]:\n        p=earlier[prior[\"module\"]]\n        assert prior[\"original_completed_target_index\"]<index and prior[\"same_original_run\"] is True\n        assert prior[\"accepted_before_this_run\"] is False\n        assert prior[\"source\"]=={\"blob\":p[\"source_blob\"],\"sha256\":p[\"source_sha256\"],\"bytes\":p[\"source_bytes\"]}\n        assert prior[\"object\"]=={\"blob\":p[\"object_git_blob_sha1_computed\"],\"sha256\":p[\"object_sha256\"],\"bytes\":p[\"object_bytes\"]}\n        assert prior[\"current_predecessor_object_sha256\"]==p[\"object_sha256\"] and prior[\"target_receipt\"]==p[\"original_target_receipt\"]\n    assert target_receipt==target[\"complete_original_target_receipt\"]\n    assert target_receipt[\"module\"]==name and target_receipt[\"status\"]==\"passed\" and target_receipt[\"stage\"]==\"complete\"\n    assert target_receipt[\"endpoints\"]==row[\"printed_endpoints\"] and target_receipt[\"source_sha256\"]==row[\"source_sha256\"]\n    assert target_receipt[\"object_sha256\"]==row[\"object_sha256\"] and target_receipt[\"axioms\"]==target_receipt[\"build_axioms\"]==row[\"axioms\"]\n    assert all(set(value)<={\"propext\",\"Classical.choice\",\"Quot.sound\"} for value in row[\"axioms\"].values())\n    assert target_receipt[\"completed_predecessors\"]==scope[\"completed_predecessors\"]\n    assert target_receipt[\"predecessor_objects\"]==scope[\"predecessor_objects\"]\n    assert all(target_receipt[key] is True for key in (\"source_unchanged\",\"object_unchanged\",\"object_unchanged_after_replay\",\"strict_object_and_replayed_object_identical\"))\n    base=\"/home/runner/work/_temp/p196-hosted-actual196-eleven-core18/\"\n    gate=base+\"outputs/hosted_actual196_eleven_core18_core_attempt01/\"\n    assert target_receipt[\"source\"]==gate+\"payload/\"+row[\"source\"] and target_receipt[\"object\"]==gate+\"payload/\"+row[\"object\"]\n    commands=[[base+\"runtime/lean-4.19.0-linux/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"-o\",gate+\"payload/\"+row[\"object\"],gate+\"payload/\"+row[\"source\"]],\n        [base+\"runtime/lean4checker/.lake/build/bin/lean4checker\",name],\n        [base+\"runtime/lean-4.19.0-linux/bin/lean\",\"-j1\",\"-DwarningAsError=true\",gate+\"AuditTarget\"+str(index)+\".lean\"]]\n    stems=(\"strict-build\",\"official-same-object-replay\",\"audit-imported-endpoints\")\n    fields=(\"build\",\"replay\",\"endpoint_audit\")\n    roles=(\"strict_compile\",\"official_same_object_kernel_replay\",\"imported_endpoint_axiom_audit\")\n    assert len(stage_receipts)==len(target[\"original_stages\"])==3\n    for j,(stem,field,role,action,evidence,command) in enumerate(zip(stems,fields,roles,stage_receipts,target[\"original_stages\"],commands)):\n        assert action==target_receipt[field]==evidence[\"complete_original_receipt\"]\n        assert action[\"name\"]==stem+\"-\"+str(index) and action[\"command\"]==command\n        assert evidence[\"role\"]==role and evidence[\"receipt\"]==authority[\"stage_receipts\"][index][j]\n        assert row[\"original_stage_evidence\"][role]=={\"receipt\":evidence[\"receipt\"],\"log\":evidence[\"log\"]}\n        assert action[\"status\"]==\"passed\" and action[\"exit_code\"]==0 and action[\"wall_timeout\"] is False\n        assert action[\"cpu_limit_seconds\"]==1200 and action[\"wall_limit_seconds\"]==1210\n        assert action[\"address_space_limit_bytes\"]==8589934592 and action[\"LEAN_NUM_THREADS\"]==\"1\"\n        assert len(action[\"cpu_affinity\"])==1 and action[\"cpu_affinity\"]==stage_receipts[0][\"cpu_affinity\"]\n        assert action[\"cwd\"]==gate+\"payload/sources\" and action[\"LEAN_PATH\"]==gate+\"payload/lib\"\n        assert action[\"log\"]==gate+stem+\"-\"+str(index)+\".log\" and action[\"log_sha256\"]==evidence[\"log\"][\"sha256\"]\n    for j,kind in enumerate((\"source\",\"object\")):\n        mi=2*index+j;member=raw_manifest[mi];sealed=raw[\"members\"][mi];result=raw_results[mi]\n        selected=binding[\"record_bindings\"][kind];opaque=target[\"original_encoded_records\"][kind]\n        assert member[\"index\"]==mi and member[\"module\"]==name and member[\"member\"]==kind and member[\"group\"]==\"core\"\n        assert member[\"original_prefix\"]==authority[\"original_prefix\"] and member[\"record_path\"]==selected[\"original_path\"]\n        assert member[\"expected_raw\"]==selected[\"raw\"]\n        assert member[\"original_record_lexeme_identity\"]==opaque[\"original_record_lexeme_identity\"]==selected[\"exact_original_record\"]\n        assert member[\"original_compact_record_pin\"]==opaque[\"record_JSON_stringify_identity\"]==selected[\"compact_record\"]\n        assert member[\"base64_ascii_pin\"]==selected[\"encoded_data_identity\"]\n        assert opaque==row[\"original_encoded_locators\"][kind]\n        assert opaque[\"raw_sha256\"]==selected[\"raw\"][\"sha256\"] and opaque[\"raw_bytes\"]==selected[\"raw\"][\"bytes\"]\n        assert opaque[\"original_report_git_blob\"]==selected[\"raw\"][\"blob\"] and opaque[\"record_path\"]==selected[\"original_path\"]\n        assert opaque[\"encoded_ascii_sha256\"]==selected[\"encoded_data_identity\"][\"sha256\"]\n        assert opaque[\"encoded_ascii_bytes\"]==selected[\"encoded_characters\"] and opaque[\"encoding\"]==\"zlib+base64\"\n        assert sealed[\"index\"]==mi and sealed[\"module\"]==name and sealed[\"member\"]==kind and sealed[\"group\"]==\"core\"\n        assert sealed[\"actual\"]==sealed[\"expected_raw\"]==selected[\"raw\"] and sealed[\"result\"]==authority[\"raw_results\"][mi]\n        assert sealed[\"base64_calls\"]==sealed[\"zlib_decodes\"]==1 and sealed[\"original_encoded_record_unchanged\"] is True\n        assert result[\"schema\"]==\"p196.core18.root-once-only-member-result.v1\"\n        assert result[\"status\"]==\"PASS_EXACT_ORIGINAL_RAW_IDENTITIES\" and result[\"owner\"]==\"/root\"\n        assert result[\"member_index\"]==mi and result[\"member\"]==member and result[\"actual\"]==selected[\"raw\"]\n        assert result[\"start\"]==sealed[\"start\"] and result[\"base64_calls\"]==result[\"zlib_decodes\"]==1\n        assert result[\"original_encoded_record_unchanged\"] is True and result[\"prior_accepted_redecodes\"]==result[\"proof_invocations\"]==0\n        joined=row[\"joined_original_raw_members\"][kind]\n        assert joined[\"root_result\"]==sealed[\"result\"] and joined[\"root_start\"]==sealed[\"start\"]\n        assert joined[\"expected_raw\"]==selected[\"raw\"] and joined[\"original_path\"]==selected[\"original_path\"]\n        assert joined[\"raw_state\"]==\"ROOT_ONCE_ONLY_SEALED_NEVER_DECODE_AGAIN\"\n        final_member=joined_target[\"Root_once_only_raw_members\"][j]\n        assert final_member[\"module\"]==name and final_member[\"member\"]==kind and final_member[\"target_index\"]==index\n        assert final_member[\"verified_raw\"]==final_member[\"expected_raw\"]==selected[\"raw\"]\n        assert final_member[\"Root_result\"]==sealed[\"result\"] and final_member[\"Root_seal\"]==authority[\"raw_seal\"]\n        assert final_member[\"reviewer_raw_decodes\"]==0\n    return target\n\n\ndef collect_previous185_members(manifest,registry,get):\n    INPUT_PAIRS=185\n    INPUT_MEMBERS=370\n    TOTAL_RAW_MEMBER_BYTES=139085798\n    MAX_DECODED_BYTES=139085798\n    baseline=manifest[\"baseline181\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    union_peer=json.loads(get(manifest[\"independent_input_union_review\"]))\n    union_Root=json.loads(get(manifest[\"current_input_union_root_binding\"]))\n    authority=manifest[\"core18_original_authority\"]\n    admission=json.loads(get(authority[\"root_admission\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    target_bindings=json.loads(get(authority[\"target_bindings\"]))\n    final_join=json.loads(get(authority[\"final_join\"]))\n    final_bindings=json.loads(get(authority[\"final_target_bindings\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    raw_manifest=json.loads(get(authority[\"raw_manifest\"]))\n    raw_results=[json.loads(get(pin)) for pin in authority[\"raw_results\"]]\n    target_receipts=[json.loads(get(pin)) for pin in authority[\"target_receipts\"]]\n    stage_receipts=[[json.loads(get(pin)) for pin in group] for group in authority[\"stage_receipts\"]]\n    copied,original,original_text,transport=read_core18_original_packets(authority,get)\n    assert all(baseline[k] is True for k in (\"all181_registry_module_records_and_order_preserved\",\n        \"all537_fetch_identities_and_order_preserved\",\"all_forty_five_original_pair_bindings_preserved\"))\n    assert previous_manifest[\"schema\"]==\"p196.actual196-eleven-core181.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==181 and previous_manifest[\"input_members\"]==362\n    assert previous_manifest[\"input_raw_bytes\"]==135236144\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:537]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:45]\n    for field in (\"base136\",\"actual6_catalog\",\"transport_policy\",\"requirements\",\"data_scope\"):\n        assert previous_manifest[field]==manifest[field]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:181]\n    assert previous_registry[\"schema\"]==\"P196_ACCEPTED_181_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert previous_registry[\"status\"]==\"CURRENT181_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==181\n    assert pin_identity158(registry[\"base181_registry\"])==pin_identity158(metadata[\"original181_registry\"])==baseline[\"registry\"]\n    assert pin_identity158(registry[\"base181_metadata\"])==pin_identity158(metadata[\"original181_metadata\"])==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:181]==previous_registry[\"pairs\"]\n    assert registry[\"all181_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all181_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all289_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:181]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:289]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"P196_ACCEPTED_185_COMPLETE_MODULE_METADATA_V1\"\n    assert metadata[\"status\"]==\"CURRENT185_ROOT_ADMITTED_METADATA_RESTORATION_ONLY\"\n    assert registry[\"status\"]==\"CURRENT185_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":185,\"members\":370,\"raw_member_bytes\":139085798,\n        \"source_bytes\":2270638,\"object_bytes\":136815160,\"base_pairs\":181,\"base_members\":362,\n        \"base_raw_bytes\":135236144,\"added_pairs\":4,\"added_members\":8,\"added_raw_bytes\":3849654,\n        \"accepted_project_edges\":293}\n    assert authority[\"original_input_registry\"]==baseline[\"registry\"]\n    assert authority[\"original_input_metadata\"]==baseline[\"module_map\"]\n    assert pin_identity158(registry[\"original_admission\"])==pin_identity158(metadata[\"original_admission\"])==authority[\"root_admission\"]\n    assert pin_identity158(registry[\"independent_original_review\"])==pin_identity158(metadata[\"independent_original_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(metadata[\"original_raw_authority\"])==authority[\"raw_seal\"]\n    assert pin_identity158(metadata[\"original_encoded_copy_authority\"])==authority[\"encoded_copy\"]\n    assert pin_identity158(metadata[\"original_encoded_bounded_transport\"])==authority[\"bounded_transport\"]\n    assert registry[\"frozen_Core18_inputs_changed\"] is False and metadata[\"frozen_Core18_inputs_changed\"] is False\n    assert registry[\"separate_fixed195_inputs_changed\"] is False and metadata[\"separate_fixed195_inputs_changed\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    assert registry[\"new_proof_admissions\"]==metadata[\"new_proof_admissions\"]==0\n    assert registry[\"root_prior_admissions_materialized\"]==metadata[\"root_prior_admissions_materialized\"]==4\n    assert registry[\"raw_objects_decoded\"]==metadata[\"raw_objects_decoded\"]==0\n    assert registry[\"accepted_rebuilds\"]==metadata[\"accepted_proofs_rebuilt\"]==0\n    assert pin_identity158(union_peer[\"current_registry\"])==pin_identity158(manifest[\"registry\"])\n    assert pin_identity158(union_peer[\"current_metadata\"])==manifest[\"module_map\"]\n    assert union_peer[\"reviewer\"]==\"/root/cap_analysis\"\n    assert union_peer[\"counts\"][\"total\"]==7160 and union_peer[\"counts\"][\"failed\"]==0\n    assert union_peer[\"original_Core18_canonical_admission\"]==authority[\"root_admission\"]\n    assert union_Root[\"owner\"]==\"/root\" and union_Root[\"actual_independent_reviewer\"]==\"/root/cap_analysis\"\n    assert pin_identity158(union_Root[\"current_registry\"])==pin_identity158(manifest[\"registry\"])\n    assert pin_identity158(union_Root[\"current_metadata\"])==manifest[\"module_map\"]\n    assert union_Root[\"complete_independent_review\"]==manifest[\"independent_input_union_review\"]\n    assert union_Root[\"canonical_original_admission\"]==authority[\"root_admission\"]\n    assert union_Root[\"counts\"][\"pairs\"]==185 and union_Root[\"counts\"][\"members\"]==370\n    assert union_Root[\"counts\"][\"raw_bytes\"]==139085798 and union_Root[\"counts\"][\"failed\"]==0\n    added=manifest[\"added_original_pairs\"][45:]\n    assert len(manifest[\"added_original_pairs\"])==49 and len(added)==4\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==[row[\"module\"] for row in admission[\"accepted_pairs\"]]\n    assert registry[\"pairs\"][181:]==[binding[\"registry_pair\"] for binding in added]\n    assert list(metadata[\"modules\"])[181:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert authority[\"complete_pairs\"]==4 and authority[\"printed_endpoints\"]==18\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True and authority[\"canonical_record_body_join_complete\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0 and authority[\"original181_execution_scope_unchanged\"] is True\n    assert authority[\"whole_conclusion\"]==\"failure\" and authority[\"original_prefix_direct_runtime_fetch\"] is False\n    paths={binding[\"record_bindings\"][kind][\"original_path\"] for binding in added for kind in (\"source\",\"object\")}\n    assert len(paths)==8 and set(copied[\"files\"])==paths\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous181_members(previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==362 and len(original_verification)==45\n    assert sum(map(len,bodies.values()))==135236144\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    for index,binding in enumerate(added):\n        name=binding[\"module\"];row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        target=validate_core18_original_authority(binding,row,admission,review,final_join,target_bindings,\n            final_bindings,raw,raw_manifest,raw_results,target_receipts[index],stage_receipts[index],previous_metadata,authority)\n        pair=original[\"captured_complete_pairs\"][index]\n        assert binding[\"original_complete_pair\"]==target[\"original_pair_descriptor\"]==pair\n        assert pair[\"module\"]==name and pair[\"index\"]==index\n        assert pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==row[\"original_target_receipt\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        receipt_record=original[\"files\"][pair[\"receipt_path\"]]\n        assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"] and receipt_record[\"bytes\"]==row[\"original_target_receipt\"][\"bytes\"]\n        assert len(pair[\"stages\"])==3\n        for stage,evidence in zip(pair[\"stages\"],target[\"original_stages\"]):\n            assert stage[\"name\"]==evidence[\"complete_original_receipt\"][\"name\"] and stage[\"exit_code\"]==0\n            assert stage[\"receipt_sha256\"]==evidence[\"receipt\"][\"sha256\"] and stage[\"log_sha256\"]==evidence[\"log\"][\"sha256\"]\n            for extension,key in ((\"json\",\"receipt\"),(\"log\",\"log\")):\n                saved=original[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n                assert saved[\"sha256\"]==evidence[key][\"sha256\"] and saved[\"bytes\"]==evidence[key][\"bytes\"]\n        assert row[\"original_encoded_copy\"]==authority[\"encoded_copy\"] and row[\"original_encoded_transport\"]==authority[\"bounded_transport\"]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            path=selected[\"original_path\"];encoded=copied[\"files\"][path]\n            assert encoded==original[\"files\"][path]\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n            assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_characters\"]\n            check_pin(encoded[\"data\"].encode(\"ascii\"),selected[\"encoded_data_identity\"])\n            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),selected[\"compact_record\"])\n            opaque=target[\"original_encoded_records\"][kind]\n            exact=original_text[opaque[\"original_record_lexeme_start_utf16\"]:opaque[\"original_record_lexeme_end_utf16_exclusive\"]]\n            check_pin(exact.encode(\"ascii\"),selected[\"exact_original_record\"])\n            assert json.loads(exact)==encoded\n            assert selected[\"exact_original_record\"]==row[\"original_encoded_locators\"][kind][\"original_record_lexeme_identity\"]\n            selected_transport=next(x for x in transport[\"records\"] if x[\"module\"]==name and x[\"member\"]==kind)\n            assert selected_transport[\"original_locator\"]==opaque\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n            \"original_complete_prefix\":authority[\"original_prefix\"],\"original_complete_pair\":pair,\n            \"original_raw_authority\":binding[\"original_raw_authority\"],\"original_metadata_review\":binding[\"original_metadata_review\"],\n            \"original_target_binding\":binding[\"original_target_binding\"],\"original_final_metadata_raw_join\":binding[\"original_final_metadata_raw_join\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\"both_original_raw_identities_verified\":True,\n            \"encoded_record_streams_preserved\":True,\"original_overall_run_conclusion\":\"failure\",\"original_accepted_input_pairs\":181,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==49\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==293 and edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2270638\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==136815160\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\n\ndef read_core20_original_packets(authority,get):\n    descriptor=authority[\"target_bindings\"]\n    assert descriptor[\"storage\"]==\"TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB\"\n    binding_transport=json.loads(get(descriptor[\"transport\"]))\n    assert binding_transport[\"schema\"]==\"p196.core20.cap-complete-UTF8-output-transport.v1\"\n    assert binding_transport[\"logical_output\"]==\"complete_target_bindings\"\n    assert binding_transport[\"logical\"]==descriptor[\"logical\"] and binding_transport[\"parts\"]==descriptor[\"parts\"]\n    assert binding_transport[\"storage\"]==descriptor[\"storage\"] and binding_transport[\"encoding\"]==\"UTF8_LITERAL_TEXT\"\n    assert binding_transport[\"no_encoded_member_decoding\"] is True and len(descriptor[\"parts\"])==4\n    chunks=[]\n    for i,pin in enumerate(descriptor[\"parts\"]):\n        assert pin[\"index\"]==i and 0<pin[\"bytes\"]<=1200000<=MAX_FETCH_BYTES\n        chunks.append(get(pin))\n    target_bindings=json.loads(check_pin(b\"\".join(chunks),descriptor[\"logical\"]))\n    transport=json.loads(get(authority[\"bounded_transport\"]))\n    assert transport[\"schema\"]==\"P196_ACCEPTED_187_CORE20_EXACT_OPAQUE_FOUR_MEMBER_TRANSPORT_V1\"\n    assert transport[\"status\"]==\"EXACT_ORIGINAL_ENCODED_TEXT_ONLY_ROOT_RAW_WINDOW_CLOSED\"\n    assert transport[\"logical\"]==authority[\"encoded_copy\"] and transport[\"parts\"]==authority[\"copy_parts\"]\n    assert transport[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert transport[\"Root_canonical_admission\"]==authority[\"root_admission\"]\n    assert transport[\"Root_closed_raw_seal\"]==authority[\"raw_seal\"]\n    assert transport[\"complete_original_metadata_review\"]==authority[\"metadata_review\"]\n    assert transport[\"complete_final_metadata_join\"]==authority[\"final_join\"]\n    assert transport[\"original_source_commit\"]==authority[\"source_commit\"]\n    assert transport[\"original_terminal_commit\"]==authority[\"terminal_report\"]\n    assert transport[\"original_run\"]==52207630251 and transport[\"original_attempt\"]==1\n    assert transport[\"original_whole_run_status\"]==\"failure\"\n    assert transport[\"counts\"]=={\"pairs\":2,\"members\":4,\"declared_raw_bytes\":1967282,\n        \"encoded_record_paths\":4,\"UTF8_parts\":1,\"copy_bytes\":883283}\n    assert transport[\"raw_decodes\"]==transport[\"base64_calls\"]==transport[\"zlib_calls\"]==transport[\"accepted_rebuilds\"]==0\n    assert type(transport[\"encoded_lexemes_modified\"]) is int and transport[\"encoded_lexemes_modified\"]==0\n    assert transport[\"all_original_raw_windows_remain_closed\"] is True\n    assert len(authority[\"copy_parts\"])==1\n    chunks=[];offset=0\n    for i,part in enumerate(authority[\"copy_parts\"]):\n        assert part[\"index\"]==i and part[\"start_utf16\"]==offset\n        body=get(part[\"pin\"]);text=body.decode(\"ascii\")\n        assert len(text)==len(body)==part[\"pin\"][\"bytes\"]<=MAX_FETCH_BYTES\n        offset+=len(text);assert part[\"end_utf16\"]==offset\n        chunks.append(body)\n    copied_raw=check_pin(b\"\".join(chunks),authority[\"encoded_copy\"])\n    original_raw=get(authority[\"original_prefix\"])\n    copied_text=copied_raw.decode(\"ascii\");original_text=original_raw.decode(\"ascii\")\n    copied=json.loads(copied_raw);original=json.loads(original_raw)\n    assert copied[\"schema\"]==\"p196.core20.original-four-member-exact-opaque-copy.v1\"\n    assert copied[\"source_commit\"]==authority[\"source_commit\"] and copied[\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert copied[\"run\"]==52207630251 and copied[\"attempt\"]==1\n    assert copied[\"original_prefix\"]==authority[\"original_prefix\"]\n    assert original[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n    assert original[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\" and original[\"group\"]==\"core\"\n    assert original[\"source_commit\"]==authority[\"source_commit\"]\n    assert str(original[\"run_id\"])==\"52207630251\" and str(original[\"run_attempt\"])==\"1\"\n    assert original[\"source_plan_sha256\"]==authority[\"original_plan_sha256\"]\n    assert original[\"original_master_status\"]==\"failed\" and original[\"original_process_returncode\"]==1\n    assert original[\"original_completed_targets\"]==original[\"captured_complete_targets\"]==authority[\"modules\"]\n    assert original[\"original_blocked_targets\"]==authority[\"blocked_modules\"]\n    assert len(original[\"captured_complete_pairs\"])==2 and original[\"captured_endpoint_count\"]==12\n    assert original[\"accepted_input_count\"]==185 and original[\"accepted_dependency_payloads_embedded\"] is False\n    assert original[\"acceptance_claimed\"] is False and original[\"original_master_was_not_rewritten\"] is True\n    assert original[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True and original[\"unaccepted_object_inventory\"]=={}\n    assert len(copied[\"files\"])==len(transport[\"exact_original_record_locators\"])==4\n    paths=[]\n    for locator in transport[\"exact_original_record_locators\"]:\n        path=locator[\"path\"];safe(path);paths.append(path)\n        assert locator[\"module\"] in authority[\"modules\"] and locator[\"kind\"] in (\"source\",\"object\")\n        assert authority[\"modules\"][locator[\"index\"]]==locator[\"module\"]\n        assert locator[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n        opaque=locator[\"opaque_record\"];record=copied[\"files\"][path]\n        assert record==original[\"files\"][path] and set(record)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n        assert opaque[\"path\"]==path and opaque[\"original_prefix\"]==authority[\"original_prefix\"]\n        assert opaque[\"original_raw_counterpart\"]==locator[\"raw\"] and opaque[\"decoded\"] is False\n        assert record[\"bytes\"]==opaque[\"declared_raw_bytes\"]==locator[\"raw\"][\"bytes\"]\n        assert record[\"sha256\"]==opaque[\"declared_raw_sha256\"]==locator[\"raw\"][\"sha256\"]\n        assert record[\"encoding\"]==\"zlib+base64\" and type(record[\"data\"]) is str\n        assert len(record[\"data\"])==opaque[\"encoded_characters\"]\n        check_pin(record[\"data\"].encode(\"ascii\"),opaque[\"encoded_lexeme\"])\n        lo=opaque[\"start_utf16\"];hi=opaque[\"end_utf16\"]\n        assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_text)\n        exact=original_text[lo:hi]\n        check_pin(exact.encode(\"ascii\"),opaque[\"record_lexeme\"])\n        assert json.loads(exact)==record and copied_text.count(exact)==1\n    assert len(set(paths))==4 and set(paths)==set(copied[\"files\"])\n    assert sorted(paths)==transport[\"exact_original_record_paths\"]\n    return target_bindings,copied,original,original_text,transport\n\n\ndef validate_core20_original_authority(binding,row,admission,review,final_join,target_bindings,\n        final_bindings,raw,raw_manifest,raw_results,target_receipt,stage_receipts,previous_metadata,authority):\n    name=binding[\"module\"];index=binding[\"original_target_index\"]\n    assert type(index) is int and 0<=index<2 and authority[\"modules\"][index]==name\n    assert admission[\"schema\"]==\"p196.core20.root-original-two-pair-canonical-admission.v1\"\n    assert admission[\"owner\"]==\"/root\" and admission[\"status\"]==\"ACCEPTED_ORIGINAL_TWO_PAIRS_NO_REBUILD\"\n    assert admission[\"original_run\"]==authority[\"original_run\"]=={\n        \"source_commit\":authority[\"source_commit\"],\"terminal_commit\":authority[\"terminal_report\"],\n        \"run\":52207630251,\"attempt\":1,\"event\":\"push\",\"whole_run_status\":\"failure\"}\n    assert admission[\"metadata_review\"]==authority[\"metadata_review\"]\n    assert admission[\"complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert admission[\"final_independent_join\"]==authority[\"final_join\"]\n    assert admission[\"final_joined_bindings\"]==authority[\"final_target_bindings\"]\n    assert admission[\"raw_authority\"]==authority[\"raw_seal\"]\n    assert admission[\"input185_registry\"]==authority[\"original_input_registry\"]\n    assert admission[\"input185_metadata\"]==authority[\"original_input_metadata\"]\n    assert admission[\"counts\"][\"pairs\"]==2 and admission[\"counts\"][\"members\"]==4\n    assert admission[\"counts\"][\"raw_bytes\"]==1967282 and admission[\"counts\"][\"printed_endpoints\"]==12\n    assert admission[\"counts\"][\"source_bytes\"]==26178 and admission[\"counts\"][\"object_bytes\"]==1941104\n    assert admission[\"counts\"][\"root_binding_checks\"]==679 and admission[\"counts\"][\"failed_checks\"]==0\n    assert admission[\"failed_modules\"]==authority[\"failed_modules\"] and admission[\"blocked_modules\"]==authority[\"blocked_modules\"]\n    assert admission[\"source_or_proof_changes\"]==admission[\"accepted_proof_rebuilds\"]==admission[\"raw_redecodes\"]==0\n    assert admission[\"original_run_repeated\"] is False and admission[\"original_failure_unchanged\"] is True\n    assert admission[\"actual196_resolved\"] is False\n    canonical=admission[\"accepted_pairs\"][index]\n    assert canonical[\"module\"]==name and all(row[key]==value for key,value in canonical.items())\n    assert binding[\"canonical_record\"]==canonical and binding[\"accepted_metadata_record\"]==row\n    assert row[\"status\"]==\"ACCEPTED_ORIGINAL_CORE20_STRICT_REPLAY_IMPORTED_ENDPOINT_PAIR\"\n    assert row[\"original_target_metadata_binding\"]==authority[\"target_bindings\"][\"logical\"]\n    assert row[\"original_target_metadata_transport\"]==authority[\"target_bindings\"]\n    assert row[\"original_target_metadata_field\"]==\"full_metadata_eligible_target_bindings\"\n    assert row[\"original_target_metadata_key\"]==name\n    assert row[\"original_metadata_review\"]==authority[\"metadata_review\"] and row[\"original_raw_authority\"]==authority[\"raw_seal\"]\n    assert row[\"original_source_ref\"]==authority[\"source_commit\"] and row[\"original_terminal_report_ref\"]==authority[\"terminal_report\"]\n    assert row[\"original_run\"]==52207630251 and row[\"original_attempt\"]==1 and row[\"original_job_id\"]==161443727373\n    assert row[\"original_group\"]==\"core\" and row[\"original_group_index\"]==index\n    assert row[\"new_compilation\"] is False and row[\"accepted_rebuild_required\"] is False\n    assert row[\"source_or_object_redecodes\"]==0 and row[\"original_whole_run_conclusion\"]==\"failure\"\n    assert row[\"object_standalone_git_publication_claimed\"] is False\n    assert row[\"original_target_object_standalone_git_publication_claimed\"] is True\n    assert review[\"schema\"]==\"p196.core20.cap-complete-independent-original-metadata-review.v1\"\n    assert review[\"reviewer\"]==\"/root/cap_analysis\"\n    assert review[\"status\"]==\"COMPLETE_PASS18360_ORIGINAL_METADATA_TWO_ELIGIBLE_PAIRS_PENDING_ROOT_RAW_SEAL\"\n    assert review[\"full_original_metadata_target_bindings\"]==authority[\"target_bindings\"]\n    assert review[\"counts\"][\"total\"]==18360 and review[\"counts\"][\"failed\"]==0\n    assert review[\"counts\"][\"completed\"]==2 and review[\"counts\"][\"new_raw_members\"]==4\n    assert review[\"counts\"][\"new_raw_bytes\"]==1967282 and review[\"counts\"][\"completed_endpoint_prints\"]==12\n    assert review[\"original_whole_run_conclusion\"]==\"failure\" and review[\"event\"]==\"push\"\n    assert final_join[\"schema\"]==\"p196.core20.cap-complete-final-metadata-raw-join-review.v1\"\n    assert final_join[\"reviewer\"]==\"/root/cap_analysis\"\n    assert final_join[\"status\"]==\"COMPLETE_PASS279_FINAL_JOIN_COMBINED18639_ADMISSION_READY_ROOT_CANONICAL_SEPARATE\"\n    assert final_join[\"original_complete_metadata_review\"]==authority[\"metadata_review\"]\n    assert final_join[\"original_complete_metadata_target_bindings\"]==authority[\"target_bindings\"]\n    assert final_join[\"full_final_admission_ready_target_bindings\"]==authority[\"final_target_bindings\"]\n    assert final_join[\"Root_raw_authority\"][\"seal\"]==authority[\"raw_seal\"]\n    assert final_join[\"counts\"][\"prior_metadata_total\"]==18360 and final_join[\"counts\"][\"new_join_total\"]==279\n    assert final_join[\"counts\"][\"combined_total\"]==18639 and final_join[\"counts\"][\"failed\"]==0\n    assert final_join[\"counts\"][\"completed_pairs\"]==2 and final_join[\"counts\"][\"raw_members\"]==4\n    assert final_join[\"counts\"][\"raw_bytes\"]==1967282 and final_join[\"counts\"][\"completed_endpoint_prints\"]==12\n    assert final_join[\"all_original_members_closed_no_further_decoding\"] is True\n    for evidence in (review,final_join):\n        assert evidence[\"source_commit\"]==authority[\"source_commit\"] and evidence[\"terminal_commit\"]==authority[\"terminal_report\"]\n        assert evidence[\"run\"]==52207630251 and evidence[\"attempt\"]==1\n        assert evidence[\"completed_targets\"]==authority[\"modules\"]\n        assert evidence[\"original_failed_targets\"]==authority[\"failed_modules\"]\n        assert evidence[\"original_blocked_targets\"]==authority[\"blocked_modules\"]\n        assert evidence[\"canonical_admission_performed\"] is False\n        assert all(value==0 and type(value) is int for value in evidence[\"operations\"].values())\n    assert raw[\"schema\"]==\"p196.core20.root-once-only-raw-seal.v1\"\n    assert raw[\"owner\"]==\"/root\" and raw[\"status\"]==\"CLOSED_ALL_FOUR_ORIGINAL_MEMBERS_EXACT_NO_FURTHER_DECODING\"\n    assert raw[\"source_commit\"]==authority[\"source_commit\"] and raw[\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert raw[\"run\"]==52207630251 and raw[\"attempt\"]==1 and raw[\"job\"]==authority[\"job\"]==161443727373\n    assert raw[\"metadata_review\"]==authority[\"metadata_review\"] and raw[\"complete_target_bindings\"]==authority[\"target_bindings\"]\n    assert raw[\"manifest\"]==authority[\"raw_manifest\"]\n    assert raw[\"totals\"]=={\"members\":4,\"pairs\":2,\"raw_bytes\":1967282,\"source_bytes\":26178,\n        \"object_bytes\":1941104,\"successful_endpoint_prints\":12,\"base64_calls\":4,\"zlib_decodes\":4}\n    assert raw[\"all_four_members_complete\"] is True and raw[\"further_original_decoding_forbidden\"] is True\n    assert raw[\"prior_raw_redecodes\"]==raw[\"failed_or_blocked_raw_decodes\"]==raw[\"proof_invocations\"]==0\n    assert len(raw_manifest)==len(raw_results)==len(raw[\"members\"])==4\n    assert target_bindings[\"schema\"]==\"p196.core20.cap-complete-original-target-bindings.v1\"\n    assert final_bindings[\"schema\"]==\"p196.core20.cap-full-final-admission-ready-target-bindings.v1\"\n    assert target_bindings[\"original_whole_run_conclusion\"]==\"failure\" and target_bindings[\"group\"]==\"core\"\n    assert target_bindings[\"counts\"][\"input_pairs\"]==185 and target_bindings[\"counts\"][\"targets\"]==20\n    assert target_bindings[\"counts\"][\"failed\"]==1 and target_bindings[\"counts\"][\"blocked\"]==17\n    assert final_bindings[\"all_original_members_closed_no_further_decoding\"] is True\n    assert final_bindings[\"Root_raw_authority\"][\"seal\"]==authority[\"raw_seal\"]\n    assert final_bindings[\"original_complete_metadata_review\"]==authority[\"metadata_review\"]\n    assert final_bindings[\"original_complete_metadata_target_bindings\"]==authority[\"target_bindings\"]\n    for document in (target_bindings,final_bindings):\n        assert document[\"reviewer\"]==\"/root/cap_analysis\"\n        assert document[\"source_commit\"]==authority[\"source_commit\"] and document[\"terminal_commit\"]==authority[\"terminal_report\"]\n        assert document[\"run\"]==52207630251 and document[\"attempt\"]==1\n        assert document[\"completed_targets\"]==authority[\"modules\"]\n        assert document[\"original_failed_targets\"]==authority[\"failed_modules\"]\n        assert document[\"original_blocked_targets\"]==authority[\"blocked_modules\"]\n        assert document[\"canonical_admission_performed\"] is False\n    targets=target_bindings[\"full_metadata_eligible_target_bindings\"]\n    joined_targets=final_bindings[\"full_final_admission_ready_target_bindings\"]\n    assert list(targets)==list(joined_targets)==authority[\"modules\"]\n    target=targets[name];joined_target=joined_targets[name]\n    check_pin(json.dumps(target,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),binding[\"target_binding_record\"])\n    check_pin(json.dumps(joined_target,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),binding[\"final_target_binding_record\"])\n    changed={\"actual_status\",\"raw_verification_scope_qualification\",\"Root_raw_authority\"}\n    assert all(joined_target[key]==value for key,value in target.items() if key not in changed)\n    assert joined_target[\"original_metadata_status\"]==target[\"actual_status\"]\n    assert joined_target[\"original_metadata_raw_seal_field\"]==target[\"Root_raw_authority\"]\n    assert joined_target[\"original_metadata_raw_scope_qualification\"]==target[\"raw_verification_scope_qualification\"]\n    assert target[\"actual_status\"]==\"COMPLETE_ORIGINAL_TRIPLE_PENDING_ROOT_RAW_SEAL\"\n    assert joined_target[\"actual_status\"]==\"COMPLETE_ORIGINAL_TRIPLE_AND_ROOT_ONCE_ONLY_RAW_SEAL_ADMISSION_READY\"\n    assert joined_target[\"Root_raw_authority\"][\"seal\"]==authority[\"raw_seal\"]\n    assert joined_target[\"Root_raw_authority\"][\"status\"]==raw[\"status\"]\n    assert joined_target[\"all_original_members_closed_no_further_decoding\"] is True\n    assert joined_target[\"canonical_admission_owner\"]==\"/root\"\n    assert joined_target[\"canonical_admission_performed_by_metadata_reviewer\"] is False\n    assert target[\"module\"]==name and target[\"index\"]==index\n    assert all(target[key] is True for key in (\"completed_triple\",\"same_object_replay_performed\",\n        \"imported_axiom_audit_performed\",\"strict_success_does_not_expand_mathematical_provenance\"))\n    assert target[\"accepted_by_this_review\"] is False\n    assert target[\"original_target_receipt_pin\"]==row[\"original_target_receipt\"]==authority[\"target_receipts\"][index]\n    assert target[\"object_standalone_git_publication_claimed\"] is True\n    assert target[\"original_target_object_standalone_git_publication_claimed\"] is True\n    assert row[\"original_target_object_publication_qualification\"]==target[\"original_target_object_publication_qualification\"]\n    contract=target[\"complete_frozen_target_contract\"]\n    assert contract==row[\"full_executed_source_contract\"]\n    assert contract[\"module\"]==name and contract[\"imports\"]==row[\"imports\"]\n    assert contract[\"source_reviews\"]==target[\"source_review_authorities\"]==row[\"source_reviews\"]\n    assert target[\"source_provenances\"]==row[\"source_provenances\"]\n    assert row[\"current_source_binding\"]==contract.get(\"current_source_binding\")\n    assert target[\"full_mathematical_authority\"]==row[\"full_mathematical_authority\"]\n    assert target[\"mathematical_scope_qualification\"]==row[\"mathematical_scope_qualification\"]\n    assert row[\"strict_success_does_not_expand_mathematical_provenance\"] is True\n    assert contract[\"resource_options\"]==row[\"resource_options\"]\n    assert contract[\"endpoints\"]==target[\"printed_endpoints\"]==row[\"printed_endpoints\"]\n    assert contract[\"printed_endpoint_literals\"]==row[\"printed_endpoint_literals\"]\n    assert contract[\"namespace\"]==row[\"namespace\"] and contract[\"namespace_declarations\"]==row[\"namespace_declarations\"]\n    for kind in (\"source\",\"object\"):\n        expected={\"blob\":row[\"source_blob\"] if kind==\"source\" else row[\"object_git_blob_sha1_computed\"],\n            \"sha256\":row[kind+\"_sha256\"],\"bytes\":row[kind+\"_bytes\"]}\n        assert target[kind+\"_pin\"]==binding[\"record_bindings\"][kind][\"raw\"]==expected\n        assert contract[kind]==row[kind]\n    assert contract[\"source_blob\"]==row[\"source_blob\"]\n    assert contract[\"source_sha256\"]==row[\"source_sha256\"] and contract[\"source_bytes\"]==row[\"source_bytes\"]\n    earlier={p[\"module\"]:p for p in admission[\"accepted_pairs\"][:index]}\n    assert all(d==\"Std\" or d in previous_metadata[\"modules\"] or d in earlier for d in row[\"imports\"])\n    scope=target[\"completed_dependency_scope\"]\n    assert joined_target[\"completed_dependency_scope\"]==scope\n    assert row[\"original_dependency_scope_binding\"]=={\"full_binding\":authority[\"target_bindings\"][\"logical\"],\n        \"transport\":authority[\"target_bindings\"],\"target\":name,\"field\":\"completed_dependency_scope\"}\n    assert scope[\"direct_imports_are_distinct_from_complete_prior_prefix\"] is True\n    assert row[\"same_group_predecessor_map_is_not_direct_import_set\"] is True\n    assert scope[\"all_prior_original_targets\"]==row[\"original_same_run_predecessors\"]==authority[\"modules\"][:index]\n    assert scope[\"all_prior_original_object_map\"]==row[\"original_predecessor_objects\"]=={\n        p[\"module\"]:p[\"object_sha256\"] for p in admission[\"accepted_pairs\"][:index]}\n    assert scope[\"same_run_transitive_predecessors\"]==authority[\"modules\"][:index]\n    used=scope[\"full_accepted_records\"]\n    assert scope[\"accepted_module_order\"]==list(used)\n    assert all(used[module]==previous_metadata[\"modules\"][module] for module in used)\n    direct=scope[\"direct_import_bindings\"]\n    assert [x[\"module\"] for x in direct]==row[\"imports\"]\n    direct_same=[x for x in direct if x[\"module\"] in earlier]\n    assert direct_same==row[\"original_same_run_dependency_bindings\"]\n    for item in direct:\n        dependency=item[\"module\"]\n        if dependency in earlier:\n            old=earlier[dependency]\n            assert item[\"kind\"]==\"EARLIER_COMPLETED_ORIGINAL_TARGET_SAME_RUN\"\n            assert item[\"target_index\"]<index and authority[\"modules\"][item[\"target_index\"]]==dependency\n            assert item[\"original_target_receipt\"]==old[\"original_target_receipt\"]\n        else:\n            old=previous_metadata[\"modules\"][dependency]\n            assert item[\"kind\"]==\"RESTORED_ORIGINAL_ACCEPTED_INPUT\" and dependency in used\n            assert item[\"full_record_reference\"]=={\"input_binding_field\":\"whole_current_records\",\"module\":dependency}\n        assert item[\"source\"]=={\"blob\":old[\"source_blob\"],\"sha256\":old[\"source_sha256\"],\"bytes\":old[\"source_bytes\"]}\n        assert item[\"object\"]=={\"blob\":old[\"object_git_blob_sha1_computed\"],\"sha256\":old[\"object_sha256\"],\"bytes\":old[\"object_bytes\"]}\n    complete=dict(used);complete.update(earlier);complete[name]=canonical\n    edges=[];standard=[]\n    for module,item in complete.items():\n        for dependency in item[\"imports\"]:\n            assert dependency==\"Std\" or dependency in complete\n            (standard if dependency==\"Std\" else edges).append({\"from\":module,\"to\":dependency})\n    sort_edges=lambda entries: sorted((edge[\"from\"],edge[\"to\"]) for edge in entries)\n    assert sort_edges(edges)==sort_edges(scope[\"complete_project_edges\"])\n    assert sort_edges(standard)==sort_edges(scope[\"complete_Std_edges\"])\n    assert target_receipt==target[\"original_target_receipt\"]\n    assert target_receipt[\"module\"]==name and target_receipt[\"status\"]==\"passed\" and target_receipt[\"stage\"]==\"complete\"\n    assert target_receipt[\"endpoints\"]==row[\"printed_endpoints\"] and target_receipt[\"source_sha256\"]==row[\"source_sha256\"]\n    assert target_receipt[\"object_sha256\"]==row[\"object_sha256\"]\n    assert target_receipt[\"axioms\"]==target_receipt[\"build_axioms\"]==target[\"original_axioms\"]==row[\"axioms\"]\n    assert list(row[\"axioms\"])==row[\"printed_endpoints\"]\n    assert all(type(value) is list and all(type(a) is str for a in value)\n        and len(value)==len(set(value)) and set(value)<={\"propext\",\"Classical.choice\",\"Quot.sound\"}\n        for value in row[\"axioms\"].values())\n    assert target_receipt[\"completed_predecessors\"]==scope[\"all_prior_original_targets\"]\n    assert target_receipt[\"predecessor_objects\"]==scope[\"all_prior_original_object_map\"]\n    assert all(target_receipt[key] is True for key in (\"source_unchanged\",\"object_unchanged\",\n        \"object_unchanged_after_replay\",\"strict_object_and_replayed_object_identical\"))\n    base=\"/home/runner/work/_temp/p196-hosted-actual196-eleven-core20/\"\n    gate=base+\"outputs/hosted_actual196_eleven_core20_core_attempt01/\"\n    assert target_receipt[\"source\"]==gate+\"payload/\"+row[\"source\"] and target_receipt[\"object\"]==gate+\"payload/\"+row[\"object\"]\n    commands=[[base+\"runtime/lean-4.19.0-linux/bin/lean\",\"-j1\",\"-DwarningAsError=true\",\"-o\",gate+\"payload/\"+row[\"object\"],gate+\"payload/\"+row[\"source\"]],\n        [base+\"runtime/lean4checker/.lake/build/bin/lean4checker\",name],\n        [base+\"runtime/lean-4.19.0-linux/bin/lean\",\"-j1\",\"-DwarningAsError=true\",gate+\"AuditTarget\"+str(index)+\".lean\"]]\n    stems=(\"strict-build\",\"official-same-object-replay\",\"audit-imported-endpoints\")\n    fields=(\"build\",\"replay\",\"endpoint_audit\")\n    roles=(\"strict_compile\",\"official_same_object_kernel_replay\",\"imported_endpoint_axiom_audit\")\n    assert len(stage_receipts)==len(target[\"original_stage_evidence\"])==3\n    assert row[\"original_stage_evidence\"]==target[\"original_stage_evidence\"]\n    for j,(stem,field,role,action,command) in enumerate(zip(stems,fields,roles,stage_receipts,commands)):\n        evidence=target[\"original_stage_evidence\"][role]\n        assert action==target_receipt[field]==evidence[\"complete_original_receipt\"]\n        assert evidence[\"receipt\"]==authority[\"stage_receipts\"][index][j]\n        assert action[\"name\"]==stem+\"-\"+str(index) and action[\"command\"]==command\n        assert action[\"status\"]==\"passed\" and action[\"exit_code\"]==0 and action[\"wall_timeout\"] is False\n        assert action[\"cpu_limit_seconds\"]==1200 and action[\"wall_limit_seconds\"]==1210\n        assert action[\"address_space_limit_bytes\"]==8589934592 and action[\"LEAN_NUM_THREADS\"]==\"1\"\n        assert len(action[\"cpu_affinity\"])==1 and action[\"cpu_affinity\"]==stage_receipts[0][\"cpu_affinity\"]\n        assert action[\"cwd\"]==gate+\"payload/sources\" and action[\"LEAN_PATH\"]==gate+\"payload/lib\"\n        assert action[\"log\"]==gate+stem+\"-\"+str(index)+\".log\" and action[\"log_sha256\"]==evidence[\"log\"][\"sha256\"]\n    for kind in (\"source\",\"object\"):\n        selected=binding[\"record_bindings\"][kind];mi=selected[\"raw_manifest_index\"]\n        assert type(mi) is int and 0<=mi<4\n        member=raw_manifest[mi];sealed=raw[\"members\"][mi];result=raw_results[mi]\n        locator=selected[\"complete_original_locator\"];opaque=locator[\"opaque_record\"]\n        assert member[\"index\"]==mi and member[\"module\"]==name and member[\"member\"]==kind and member[\"group\"]==\"core\"\n        assert member[\"original_prefix\"]==authority[\"original_prefix\"] and member[\"record_path\"]==selected[\"original_path\"]\n        assert member[\"expected_raw\"]==selected[\"raw\"]==locator[\"raw\"]\n        assert member[\"original_record_lexeme_identity\"]==opaque[\"record_lexeme\"]==selected[\"exact_original_record\"]\n        assert member[\"original_compact_record_pin\"]==selected[\"compact_record\"]\n        assert member[\"base64_ascii_pin\"]==opaque[\"encoded_lexeme\"]==selected[\"encoded_data_identity\"]\n        assert locator in row[\"original_encoded_locators\"] and locator[\"module\"]==name and locator[\"kind\"]==kind\n        assert locator[\"index\"]==index and locator[\"target_receipt\"]==row[\"original_target_receipt\"]\n        assert opaque[\"declared_raw_sha256\"]==selected[\"raw\"][\"sha256\"] and opaque[\"declared_raw_bytes\"]==selected[\"raw\"][\"bytes\"]\n        assert opaque[\"encoded_characters\"]==selected[\"encoded_characters\"]\n        assert sealed[\"index\"]==mi and sealed[\"module\"]==name and sealed[\"member\"]==kind\n        assert sealed[\"actual\"]==selected[\"raw\"] and sealed[\"result\"]==authority[\"raw_results\"][mi]\n        assert result[\"schema\"]==\"p196.core20.root-once-only-member-result.v1\"\n        assert result[\"status\"]==\"PASS_EXACT_ORIGINAL_RAW_IDENTITIES\" and result[\"owner\"]==\"/root\"\n        assert result[\"member_index\"]==mi and result[\"member\"]==member and result[\"actual\"]==selected[\"raw\"]\n        assert result[\"start\"]==sealed[\"start\"] and result[\"intent\"]==raw[\"intent\"]\n        assert result[\"base64_calls\"]==result[\"zlib_decodes\"]==1\n        assert result[\"original_encoded_record_unchanged\"] is True\n        assert result[\"prior_accepted_redecodes\"]==result[\"proof_invocations\"]==0 and result[\"acceptance_claimed\"] is False\n        joined=row[\"joined_original_raw_members\"][kind]\n        assert joined[\"root_result\"]==sealed[\"result\"] and joined[\"root_start\"]==sealed[\"start\"]\n        assert joined[\"expected_raw\"]==selected[\"raw\"] and joined[\"original_path\"]==selected[\"original_path\"]\n        assert joined[\"original_prefix\"]==authority[\"original_prefix\"]\n        assert joined[\"raw_state\"]==\"ROOT_ONCE_ONLY_SEALED_NEVER_DECODE_AGAIN\"\n        final_member=joined_target[\"Root_once_only_raw_members\"][kind]\n        assert final_member[\"original_locator\"]==locator and final_member[\"Root_manifest_row\"]==member\n        assert final_member[\"Root_result\"]==sealed[\"result\"] and final_member[\"complete_result\"]==result\n        assert final_member[\"durable_start\"]==sealed[\"start\"] and final_member[\"Root_closed_seal\"]==authority[\"raw_seal\"]\n        start=final_member[\"complete_start\"]\n        check_pin((json.dumps(start,ensure_ascii=False,indent=2)+\"\\n\").encode(\"utf-8\"),sealed[\"start\"])\n        assert start[\"schema\"]==\"p196.core20.root-once-only-member-start.v1\" and start[\"owner\"]==\"/root\"\n        assert start[\"intent\"]==raw[\"intent\"] and start[\"member_index\"]==mi and start[\"member\"]==member\n        assert start[\"raw_decode_attempts_intended\"]==1 and start[\"prior_accepted_redecodes\"]==0\n    return target\n\n\ndef collect_previous187_members(manifest,registry,get):\n    INPUT_PAIRS=187\n    INPUT_MEMBERS=374\n    TOTAL_RAW_MEMBER_BYTES=141053080\n    MAX_DECODED_BYTES=141053080\n    baseline=manifest[\"baseline185\"]\n    previous_manifest=json.loads(get(baseline[\"manifest\"]))\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    previous_review=json.loads(get(baseline[\"complete_independent_hydration_review\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    union_peer=json.loads(get(manifest[\"independent_input_union_review\"]))\n    union_Root=json.loads(get(manifest[\"current_input_union_root_binding\"]))\n    authority=manifest[\"core20_original_authority\"]\n    admission=json.loads(get(authority[\"root_admission\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    final_join=json.loads(get(authority[\"final_join\"]))\n    final_bindings=json.loads(get(authority[\"final_target_bindings\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    raw_manifest=json.loads(get(authority[\"raw_manifest\"]))\n    raw_results=[json.loads(get(pin)) for pin in authority[\"raw_results\"]]\n    target_receipts=[json.loads(get(pin)) for pin in authority[\"target_receipts\"]]\n    stage_receipts=[[json.loads(get(pin)) for pin in group] for group in authority[\"stage_receipts\"]]\n    target_bindings,copied,original,original_text,transport=read_core20_original_packets(authority,get)\n    assert all(baseline[k] is True for k in (\"all185_registry_module_records_and_order_preserved\",\n        \"all578_fetch_identities_and_order_preserved\",\"all_forty_nine_original_pair_bindings_preserved\"))\n    assert previous_review[\"reviewer\"]==\"/root/cap_analysis\"\n    assert previous_review[\"status\"]==\"PASS_COMPLETE_SOURCE_API_MANIFEST_GUARDS_REPRODUCTION_NO_EXECUTION\"\n    assert previous_review[\"counts\"]=={\"DATA\":13048,\"source_API_scope\":24,\"total\":13072,\"failed\":0}\n    assert previous_review[\"current_helper\"]==baseline[\"helper\"]\n    assert previous_review[\"current_manifest\"]==baseline[\"manifest\"]\n    assert previous_manifest[\"schema\"]==\"p196.actual196-eleven-core185.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==185 and previous_manifest[\"input_members\"]==370\n    assert previous_manifest[\"input_raw_bytes\"]==139085798\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:578]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:49]\n    for field in (\"base136\",\"actual6_catalog\",\"transport_policy\",\"requirements\",\"data_scope\"):\n        assert previous_manifest[field]==manifest[field]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:185]\n    assert previous_registry[\"schema\"]==\"P196_ACCEPTED_185_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert previous_registry[\"status\"]==\"CURRENT185_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==185\n    assert pin_identity158(registry[\"base185_registry\"])==pin_identity158(metadata[\"original185_registry\"])==baseline[\"registry\"]\n    assert pin_identity158(registry[\"base185_metadata\"])==pin_identity158(metadata[\"original185_metadata\"])==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:185]==previous_registry[\"pairs\"]\n    assert registry[\"all185_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all185_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all293_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:185]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:293]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"P196_ACCEPTED_187_COMPLETE_MODULE_METADATA_V1\"\n    assert metadata[\"status\"]==\"CURRENT187_ROOT_ADMITTED_METADATA_RESTORATION_ONLY\"\n    assert registry[\"status\"]==\"CURRENT187_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":187,\"members\":374,\"raw_member_bytes\":141053080,\n        \"source_bytes\":2296816,\"object_bytes\":138756264,\"base_pairs\":185,\"base_members\":370,\n        \"base_raw_bytes\":139085798,\"added_pairs\":2,\"added_members\":4,\"added_raw_bytes\":1967282,\n        \"accepted_project_edges\":295}\n    assert authority[\"original_input_registry\"]==baseline[\"registry\"] and authority[\"original_input_metadata\"]==baseline[\"module_map\"]\n    assert pin_identity158(registry[\"original_admission\"])==pin_identity158(metadata[\"original_admission\"])==authority[\"root_admission\"]\n    assert pin_identity158(registry[\"independent_original_review\"])==pin_identity158(metadata[\"independent_original_review\"])==authority[\"metadata_review\"]\n    assert metadata[\"complete_original_target_bindings\"]==authority[\"target_bindings\"]\n    assert metadata[\"final_original_join\"]==authority[\"final_join\"] and metadata[\"final_joined_bindings\"]==authority[\"final_target_bindings\"]\n    assert pin_identity158(metadata[\"original_raw_authority\"])==authority[\"raw_seal\"]\n    assert pin_identity158(metadata[\"original_encoded_copy_authority\"])==authority[\"encoded_copy\"]\n    assert pin_identity158(metadata[\"original_encoded_bounded_transport\"])==authority[\"bounded_transport\"]\n    assert registry[\"frozen_Core20_inputs_changed\"] is False and metadata[\"frozen_Core20_inputs_changed\"] is False\n    assert registry[\"original_Core20_rerun\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    assert registry[\"new_proof_admissions\"]==metadata[\"new_proof_admissions\"]==0\n    assert registry[\"root_prior_admissions_materialized\"]==metadata[\"root_prior_admissions_materialized\"]==2\n    assert registry[\"raw_objects_decoded\"]==metadata[\"raw_objects_decoded\"]==0\n    assert registry[\"accepted_rebuilds\"]==metadata[\"accepted_proofs_rebuilt\"]==0\n    assert union_peer[\"schema\"]==\"p196.fixed187.root-complete-independent-review.v1\"\n    assert union_peer[\"reviewer\"]==\"/root\" and union_peer[\"status\"]==\"PASS_COMPLETE_2737_NO_CANDIDATE_CHANGES\"\n    assert pin_identity158(union_peer[\"current_registry\"])==pin_identity158(manifest[\"registry\"])\n    assert pin_identity158(union_peer[\"current_metadata\"])==manifest[\"module_map\"]\n    assert union_peer[\"counts\"][\"total\"]==2737 and union_peer[\"counts\"][\"failed\"]==0\n    assert union_Root[\"schema\"]==\"p196.fixed187.root-adoption.v1\"\n    assert union_Root[\"owner\"]==\"/root\" and union_Root[\"status\"]==\"ROOT_ADOPTED_EXACT_FIXED187_RESTORATION_INPUT_UNION\"\n    assert pin_identity158(union_Root[\"registry\"])==pin_identity158(manifest[\"registry\"])\n    assert pin_identity158(union_Root[\"metadata\"])==manifest[\"module_map\"]\n    assert union_Root[\"independent_review\"]==manifest[\"independent_input_union_review\"]\n    assert union_Root[\"canonical_original_Core20_admission\"]==authority[\"root_admission\"]\n    assert union_Root[\"original_closed_raw_seal\"]==authority[\"raw_seal\"]\n    assert union_Root[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert union_Root[\"original_final_join\"]==authority[\"final_join\"]\n    assert union_Root[\"counts\"]==union_peer[\"counts\"]\n    assert union_Root[\"counts\"][\"pairs\"]==187 and union_Root[\"counts\"][\"members\"]==374\n    assert union_Root[\"counts\"][\"raw_member_bytes\"]==141053080\n    added=manifest[\"added_original_pairs\"][49:]\n    assert len(manifest[\"added_original_pairs\"])==51 and len(added)==2\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==union_Root[\"only_appended_modules\"]==[row[\"module\"] for row in admission[\"accepted_pairs\"]]\n    assert registry[\"pairs\"][185:]==[binding[\"registry_pair\"] for binding in added]\n    assert list(metadata[\"modules\"])[185:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert authority[\"complete_pairs\"]==2 and authority[\"printed_endpoints\"]==12\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True and authority[\"canonical_record_body_join_complete\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0 and authority[\"original185_execution_scope_unchanged\"] is True\n    assert authority[\"whole_conclusion\"]==\"failure\" and authority[\"original_prefix_direct_runtime_fetch\"] is True\n    assert authority[\"original_target_bindings_direct_runtime_fetch\"] is False\n    paths={binding[\"record_bindings\"][kind][\"original_path\"] for binding in added for kind in (\"source\",\"object\")}\n    assert len(paths)==4 and set(copied[\"files\"])==paths\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous185_members(previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==370 and len(original_verification)==49\n    assert sum(map(len,bodies.values()))==139085798\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    roles=(\"strict_compile\",\"official_same_object_kernel_replay\",\"imported_endpoint_axiom_audit\")\n    for index,binding in enumerate(added):\n        name=binding[\"module\"];row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        target=validate_core20_original_authority(binding,row,admission,review,final_join,target_bindings,\n            final_bindings,raw,raw_manifest,raw_results,target_receipts[index],stage_receipts[index],previous_metadata,authority)\n        pair=original[\"captured_complete_pairs\"][index]\n        assert binding[\"original_complete_pair\"]==pair and pair[\"module\"]==name and pair[\"index\"]==index\n        assert pair[\"endpoints\"]==row[\"printed_endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==row[\"original_target_receipt\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        receipt_record=original[\"files\"][pair[\"receipt_path\"]]\n        assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"] and receipt_record[\"bytes\"]==row[\"original_target_receipt\"][\"bytes\"]\n        assert len(pair[\"stages\"])==3\n        for stage,role in zip(pair[\"stages\"],roles):\n            evidence=target[\"original_stage_evidence\"][role]\n            assert stage[\"name\"]==evidence[\"complete_original_receipt\"][\"name\"] and stage[\"exit_code\"]==0\n            assert stage[\"receipt_sha256\"]==evidence[\"receipt\"][\"sha256\"] and stage[\"log_sha256\"]==evidence[\"log\"][\"sha256\"]\n            for extension,key in ((\"json\",\"receipt\"),(\"log\",\"log\")):\n                saved=original[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n                assert saved[\"sha256\"]==evidence[key][\"sha256\"] and saved[\"bytes\"]==evidence[key][\"bytes\"]\n        assert row[\"original_encoded_copy_authority\"]==authority[\"encoded_copy\"]\n        assert row[\"original_encoded_bounded_transport\"]==authority[\"bounded_transport\"]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            path=selected[\"original_path\"];encoded=copied[\"files\"][path]\n            assert encoded==original[\"files\"][path]\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n            assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_characters\"]\n            check_pin(encoded[\"data\"].encode(\"ascii\"),selected[\"encoded_data_identity\"])\n            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),selected[\"compact_record\"])\n            lo=selected[\"original_record_start_utf16\"];hi=selected[\"original_record_end_utf16\"]\n            assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_text)\n            exact=original_text[lo:hi]\n            check_pin(exact.encode(\"ascii\"),selected[\"exact_original_record\"])\n            assert json.loads(exact)==encoded\n            selected_transport=next(x for x in transport[\"exact_original_record_locators\"] if x[\"module\"]==name and x[\"kind\"]==kind)\n            assert selected_transport==selected[\"complete_original_locator\"]\n            assert selected_transport in row[\"original_encoded_locators\"]\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==binding[\"raw_source_object_bytes\"]\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":binding[\"original_admission\"],\n            \"original_complete_prefix\":authority[\"original_prefix\"],\"original_complete_pair\":pair,\n            \"original_raw_authority\":binding[\"original_raw_authority\"],\"original_metadata_review\":binding[\"original_metadata_review\"],\n            \"original_target_binding\":binding[\"original_target_binding\"],\"original_final_metadata_raw_join\":binding[\"original_final_metadata_raw_join\"],\n            \"raw_source_object_bytes\":binding[\"raw_source_object_bytes\"],\"both_original_raw_identities_verified\":True,\n            \"encoded_record_streams_preserved\":True,\"original_overall_run_conclusion\":\"failure\",\"original_accepted_input_pairs\":185,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==51\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==295 and edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2296816\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==138756264\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\n\ndef read_core24_previous_manifest(baseline,get):\n    descriptor=baseline[\"manifest_transport\"]\n    transport=json.loads(get(descriptor[\"transport\"]))\n    assert transport==descriptor[\"complete_transport\"]\n    assert transport[\"schema\"]==\"p196.fixed187.bounded-complete-UTF8-control-transport.v1\"\n    assert transport[\"storage\"]==\"TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB\"\n    assert transport[\"encoding\"]==\"UTF8_LITERAL_TEXT\"\n    assert transport[\"logical\"]==baseline[\"manifest\"]==descriptor[\"logical\"]\n    assert transport[\"parts\"]==descriptor[\"parts\"] and len(transport[\"parts\"])==2\n    chunks=[];offset=0\n    for index,part in enumerate(transport[\"parts\"]):\n        assert part[\"index\"]==index and part[\"start_utf16\"]==offset\n        body=get(part[\"pin\"]);text=body.decode(\"utf-8\")\n        assert 0<len(body)<=1200000<=MAX_FETCH_BYTES\n        offset+=len(text.encode(\"utf-16-le\"))//2\n        assert part[\"end_utf16\"]==offset\n        chunks.append(body)\n    return json.loads(check_pin(b\"\".join(chunks),baseline[\"manifest\"]))\n\n\ndef read_core24_original_packets(authority,get):\n    transport=json.loads(get(authority[\"bounded_transport\"]))\n    assert transport[\"schema\"]==\"P196_ACCEPTED_188_ORIGINAL_CORE24_TWO_MEMBER_OPAQUE_TRANSPORT_V1\"\n    assert transport[\"status\"]==\"EXACT_ORIGINAL_ENCODED_RECORDS_ONLY_ROOT_RAW_SEAL_CLOSED\"\n    assert transport[\"logical\"]==authority[\"encoded_copy\"] and transport[\"parts\"]==authority[\"copy_parts\"]\n    assert transport[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert transport[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert transport[\"Root_closed_raw_seal\"]==authority[\"raw_seal\"]\n    assert transport[\"Root_canonical_admission\"]==authority[\"root_admission\"]\n    assert transport[\"Root_canonical_intake\"]==authority[\"canonical_intake\"]\n    assert transport[\"original_identity\"]==authority[\"original_identity\"]\n    assert transport[\"counts\"]=={\"pairs\":1,\"members\":2,\"declared_raw_bytes\":1199899,\n        \"parts\":1,\"copy_bytes\":542274}\n    assert transport[\"raw_decodes\"]==transport[\"object_reads\"]==transport[\"base64_calls\"]==transport[\"zlib_calls\"]==0\n    assert transport[\"accepted_rebuilds\"]==0 and transport[\"original_raw_window_remains_closed\"] is True\n    assert len(authority[\"copy_parts\"])==1\n    chunks=[];offset=0\n    for index,part in enumerate(authority[\"copy_parts\"]):\n        assert part[\"index\"]==index and part[\"start_utf16\"]==offset\n        body=get(part[\"pin\"]);text=body.decode(\"utf-8\")\n        assert 0<len(body)<=MAX_FETCH_BYTES\n        offset+=len(text.encode(\"utf-16-le\"))//2\n        assert part[\"end_utf16\"]==offset\n        chunks.append(body)\n    copied_raw=check_pin(b\"\".join(chunks),authority[\"encoded_copy\"])\n    original_raw=get(authority[\"original_prefix\"])\n    copied_text=copied_raw.decode(\"utf-8\");original_text=original_raw.decode(\"utf-8\")\n    copied=json.loads(copied_raw);original=json.loads(original_raw)\n    assert copied[\"schema\"]==\"P196_CORE24_ORIGINAL_TWO_MEMBER_OPAQUE_COPY_V1\"\n    assert copied[\"status\"]==\"EXACT_ORIGINAL_JSON_RECORD_LEXEMES_ONLY_NO_RAW_DECODE\"\n    assert copied[\"author\"]==\"/root/cap_analysis\"\n    assert copied[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert copied[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert copied[\"original_identity\"]==authority[\"original_identity\"]\n    assert copied[\"source_module\"]==\"P196.Actual196TenNineSixIncomingModes\"\n    assert copied[\"raw_decodes\"]==copied[\"raw_object_reads\"]==0\n    assert original[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n    assert original[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\" and original[\"group\"]==\"core\"\n    assert original[\"source_commit\"]==authority[\"source_commit\"]\n    assert str(original[\"run_id\"])==\"52294454491\" and str(original[\"run_attempt\"])==\"1\"\n    assert original[\"source_plan_sha256\"]==authority[\"original_plan_sha256\"]\n    assert original[\"original_master_status\"]==\"failed\" and original[\"original_process_returncode\"]==1\n    assert original[\"original_completed_targets\"]==original[\"captured_complete_targets\"]==authority[\"modules\"]\n    assert original[\"original_blocked_targets\"]==authority[\"blocked_modules\"]\n    assert len(original[\"captured_complete_pairs\"])==1 and original[\"captured_endpoint_count\"]==12\n    assert original[\"accepted_input_count\"]==187 and original[\"accepted_dependency_payloads_embedded\"] is False\n    assert original[\"acceptance_claimed\"] is False and original[\"original_master_was_not_rewritten\"] is True\n    assert original[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True and original[\"unaccepted_object_inventory\"]=={}\n    assert len(copied[\"files\"])==len(transport[\"exact_original_member_locators\"])==2\n    paths=[]\n    original_utf16=original_text.encode(\"utf-16-le\")\n    for locator in transport[\"exact_original_member_locators\"]:\n        path=locator[\"path\"];safe(path);paths.append(path)\n        assert locator[\"module\"]==\"P196.Actual196TenNineSixIncomingModes\"\n        assert locator[\"member_kind\"] in (\"source\",\"object\")\n        assert locator[\"original_prefix\"]==authority[\"original_prefix\"]\n        assert locator[\"original_source_commit\"]==authority[\"source_commit\"]\n        assert locator[\"original_terminal_commit\"]==authority[\"terminal_report\"]\n        assert locator[\"original_run_id\"]==52294454491 and locator[\"original_run_attempt\"]==1\n        assert locator[\"raw_member_decodes\"]==locator[\"object_bytes_read\"]==locator[\"raw_verification_invocations_by_reviewer\"]==0\n        record=copied[\"files\"][path]\n        assert record==original[\"files\"][path] and set(record)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n        expected=locator[\"declared_clear_identity\"]\n        assert record[\"bytes\"]==expected[\"bytes\"] and record[\"sha256\"]==expected[\"sha256\"]\n        assert record[\"encoding\"]==locator[\"encoding\"]==\"zlib+base64\" and type(record[\"data\"]) is str\n        check_pin(record[\"data\"].encode(\"ascii\"),locator[\"opaque_encoded_text_identity\"])\n        lo=locator[\"value_start_utf16\"];hi=locator[\"value_end_utf16\"]\n        assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_utf16)//2\n        exact=original_utf16[2*lo:2*hi].decode(\"utf-16-le\")\n        check_pin(exact.encode(\"utf-8\"),locator[\"whole_original_JSON_record_identity\"])\n        assert json.loads(exact)==record and copied_text.count(exact)==1\n    assert len(set(paths))==2 and set(paths)==set(copied[\"files\"])\n    assert paths==transport[\"exact_record_paths\"]\n    return copied,original,original_text,copied_text,transport\n\n\ndef validate_core24_original_authority(binding,row,admission,canonical_intake,review,source_peer,\n        raw,raw_intent,raw_manifest,raw_starts,raw_results,target_receipt,stage_receipts,previous_metadata,authority):\n    name=binding[\"module\"]\n    assert name==\"P196.Actual196TenNineSixIncomingModes\" and binding[\"original_target_index\"]==0\n    assert admission[\"schema\"]==\"p196.core24.root-original-one-pair-admission.v1\"\n    assert admission[\"owner\"]==\"/root\" and admission[\"status\"]==\"CLOSED_ONE_ORIGINAL_SOURCE_OBJECT_PAIR_ADMITTED\"\n    assert admission[\"original_execution\"]==dict(authority[\"original_identity\"],conclusion=\"failure\",\n        counts={\"complete\":1,\"failed\":1,\"blocked\":20,\"printed_endpoints\":12})\n    assert set(admission[\"module_records\"])=={name}\n    canonical=admission[\"module_records\"][name]\n    assert binding[\"canonical_record\"]==canonical and binding[\"accepted_metadata_record\"]==row\n    assert all(row[key]==value for key,value in canonical.items())\n    assert admission[\"registry\"][\"schema\"]==\"p196.core24.original-one-pair-registry.v1\"\n    assert admission[\"registry\"][\"count\"]==1 and admission[\"registry\"][\"pairs\"]==[binding[\"registry_pair\"]]\n    assert admission[\"inputs\"][\"metadata_review\"]==authority[\"metadata_review\"]\n    assert admission[\"inputs\"][\"current_source_peer\"]==authority[\"current_source_peer\"]\n    assert admission[\"inputs\"][\"fixed187\"]==authority[\"original_input_metadata\"]\n    assert admission[\"inputs\"][\"raw_seal\"]==admission[\"closed_original_raw_window\"]==authority[\"raw_seal\"]\n    assert admission[\"inputs\"][\"raw_intent\"]==authority[\"raw_intent\"]\n    assert admission[\"inputs\"][\"raw_manifest\"]==authority[\"raw_manifest\"]\n    assert admission[\"metadata_actual_reviewer\"]==\"/root/orbit_route\"\n    assert admission[\"original_failures_and_blocked_targets_preserved\"] is True\n    assert admission[\"prior_accepted_rebuilds\"]==admission[\"raw_redecodes\"]==admission[\"proof_invocations\"]==0\n    assert admission[\"actual196_resolved\"] is False\n    assert canonical_intake[\"schema\"]==\"p196.core24.root-original-canonical-admission-intake.v1\"\n    assert canonical_intake[\"owner\"]==\"/root\" and canonical_intake[\"status\"]==\"CLOSED_ONE_ORIGINAL_PAIR_ADMITTED\"\n    assert canonical_intake[\"admission\"]==authority[\"root_admission\"]\n    assert canonical_intake[\"closed_raw_seal\"]==authority[\"raw_seal\"]\n    assert canonical_intake[\"new_pair\"]==name and canonical_intake[\"original_whole_run_conclusion\"]==\"failure\"\n    assert (canonical_intake[\"completed\"],canonical_intake[\"failed\"],canonical_intake[\"blocked\"],\n        canonical_intake[\"successful_endpoints\"])==(1,1,20,12)\n    assert canonical_intake[\"raw_decodes\"]==canonical_intake[\"proof_invocations\"]==0\n    assert row[\"status\"]==\"ORIGINAL_STRICT_COMPILATION_KERNEL_REPLAY_AND_AXIOM_AUDIT_VERIFIED\"\n    assert row[\"object_standalone_git_publication_claimed\"] is False\n    assert row[\"new_compilation\"] is False and row[\"canonical_at_this_stage\"] is True\n    assert row[\"actual196_resolved\"] is False and row[\"inherited_whole_source_mathematical_authority_unknown\"] is False\n    assert row[\"inherited_mathematical_review\"] is None\n    assert row[\"source_review_scope\"]==\"COMPLETE_CURRENT_SOURCE_API_MATHEMATICS_PEER2247_PRESERVED\"\n    assert row[\"Root_canonical_original_authority\"]==authority[\"root_admission\"]\n    assert row[\"current_input_union_scope\"]==\"RESTORATION_ONLY_ROOT_CANONICAL_ORIGINAL_CORE24\"\n    assert row[\"transport_route\"]==\"original_Core24_complete_prefix_opaque2\"\n    assert row[\"original_encoded_copy_authority\"]==authority[\"encoded_copy\"]\n    assert row[\"original_encoded_bounded_transport\"]==authority[\"bounded_transport\"]\n    assert review[\"reviewer\"]==\"/root/orbit_route\"\n    assert review[\"status\"]==\"COMPLETE_INDEPENDENT_ORIGINAL_METADATA_PASS11129_ROOT_RAW_AND_CANONICAL_PENDING\"\n    assert review[\"counts\"][\"total\"]==11129 and review[\"counts\"][\"failed\"]==0\n    assert review[\"original_identity\"]==authority[\"original_identity\"]\n    assert review[\"original_outcome\"][\"completed_modules\"]==authority[\"modules\"]==[name]\n    assert review[\"original_outcome\"][\"failed_modules\"]==authority[\"failed_modules\"]\n    assert review[\"original_outcome\"][\"blocked_modules\"]==authority[\"blocked_modules\"]\n    assert review[\"eligible_counts\"]=={\"eligible_pairs\":1,\"eligible_members\":2,\"successful_endpoints\":12,\n        \"new_raw_member_bytes\":1199899,\"completed\":1,\"failed\":1,\"blocked\":20}\n    assert review[\"raw_window_opened_by_reviewer\"] is False and review[\"canonical_admission_claimed\"] is False\n    assert len(review[\"eligible_original_completed_pairs\"])==1 and len(review[\"eligible_original_members\"])==2\n    target=review[\"eligible_original_completed_pairs\"][0]\n    assert target[\"module\"]==name and target[\"receipt\"]==authority[\"target_receipt\"]\n    assert target[\"full_original_target_receipt\"]==target_receipt==row[\"original_execution\"][\"full_target_receipt\"]\n    assert row[\"original_execution\"][\"target_receipt\"]==authority[\"target_receipt\"]\n    assert row[\"original_execution\"][\"stages\"]==target[\"complete_original_stage_bindings\"]\n    assert row[\"original_execution\"][\"group\"]==\"core\" and row[\"original_execution\"][\"index\"]==0\n    assert row[\"original_execution\"][\"whole_run_conclusion\"]==\"failure\"\n    assert all(row[\"original_execution\"][key]==value for key,value in authority[\"original_identity\"].items())\n    contract=row[\"original_source_contract\"]\n    check_pin(json.dumps(contract,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),\n        row[\"original_source_contract_identity\"])\n    assert contract[\"module\"]==name and contract[\"imports\"]==row[\"imports\"]\n    assert contract[\"endpoints\"]==row[\"endpoints\"] and contract[\"source_reviews\"]==row[\"source_reviews\"]\n    assert contract[\"current_source_binding\"]==row[\"current_source_binding\"]\n    assert target[\"complete_source_reviews\"]==row[\"source_reviews\"]\n    assert source_peer[\"module\"]==name and source_peer[\"reviewer\"]==\"/root/cap_analysis\"\n    assert source_peer[\"status\"]==\"COMPLETE_INDEPENDENT_PASS2247_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING\"\n    assert source_peer[\"counts\"][\"total\"]==2247 and source_peer[\"counts\"][\"failed\"]==0\n    assert row[\"current_source_binding\"][\"actual_independent_peer\"]==authority[\"current_source_peer\"]\n    assert row[\"current_source_binding\"][\"actual_independent_reviewer\"]==\"/root/cap_analysis\"\n    assert row[\"current_source_binding\"][\"strict_acceptance\"] is False\n    for field,peer_field in ((\"complete_API\",\"complete_API\"),(\"complete_closure\",\"complete_current187_closure\"),\n            (\"complete_contract\",\"complete_contract\")):\n        assert row[\"current_source_binding\"][field]==source_peer[peer_field]\n    assert target_receipt[\"module\"]==name and target_receipt[\"status\"]==\"passed\" and target_receipt[\"stage\"]==\"complete\"\n    assert target_receipt[\"completed_predecessors\"]==[] and target_receipt[\"predecessor_objects\"]=={}\n    assert all(target_receipt[key] is True for key in (\"object_unchanged_after_replay\",\"source_unchanged\",\n        \"object_unchanged\",\"strict_object_and_replayed_object_identical\"))\n    endpoints=row[\"endpoints\"]\n    assert type(endpoints) is list and len(endpoints)==len(set(endpoints))==12\n    assert endpoints==target_receipt[\"endpoints\"]==target[\"complete_original_prefix_pair\"][\"endpoints\"]\n    assert list(row[\"axioms\"])==endpoints\n    assert row[\"axioms\"]==target_receipt[\"axioms\"]==target_receipt[\"build_axioms\"]==target[\"complete_original_prefix_pair\"][\"axioms\"]\n    allowed={\"propext\",\"Classical.choice\",\"Quot.sound\"}\n    for endpoint in endpoints:\n        axioms=row[\"axioms\"][endpoint]\n        assert type(axioms) is list and all(type(item) is str for item in axioms)\n        assert len(axioms)==len(set(axioms)) and set(axioms)<=allowed\n    endpoint_bindings=target[\"complete_original_endpoint_bindings\"]\n    assert [entry[\"endpoint\"] for entry in endpoint_bindings]==endpoints\n    for entry in endpoint_bindings:\n        assert entry[\"original_build_axioms\"]==entry[\"original_imported_axioms\"]==entry[\"original_prefix_axioms\"]==row[\"axioms\"][entry[\"endpoint\"]]\n        assert entry[\"eligible_metadata\"] is True and entry[\"raw_object_verification_pending\"] is True\n    base=\"/home/runner/work/_temp/p196-hosted-actual196-eleven-core24/\"\n    gate=base+\"outputs/hosted_actual196_eleven_core24_core_attempt01/\"\n    lean=base+\"runtime/lean-4.19.0-linux/bin/lean\"\n    checker=base+\"runtime/lean4checker/.lake/build/bin/lean4checker\"\n    stage_names=[\"strict-build-0\",\"official-same-object-replay-0\",\"audit-imported-endpoints-0\"]\n    commands=[[lean,\"-j1\",\"-DwarningAsError=true\",\"-o\",target_receipt[\"object\"],target_receipt[\"source\"]],\n        [checker,name],[lean,\"-j1\",\"-DwarningAsError=true\",gate+\"AuditTarget0.lean\"]]\n    assert len(stage_receipts)==len(target[\"complete_original_stage_bindings\"])==3\n    for i,(field,receipt) in enumerate(zip((\"build\",\"replay\",\"endpoint_audit\"),stage_receipts)):\n        evidence=target[\"complete_original_stage_bindings\"][i]\n        assert receipt==target_receipt[field]==evidence[\"original_receipt\"]\n        assert evidence[\"receipt_pin\"]==authority[\"stage_receipts\"][i]\n        assert receipt[\"name\"]==evidence[\"name\"]==stage_names[i]\n        assert evidence[\"original_execution\"] is True and evidence[\"reexecuted_by_reviewer\"] is False\n        assert receipt[\"command\"]==commands[i] and receipt[\"status\"]==\"passed\"\n        assert receipt[\"exit_code\"]==0 and receipt[\"wall_timeout\"] is False\n        assert receipt[\"cpu_affinity\"]==[0] and receipt[\"LEAN_NUM_THREADS\"]==\"1\"\n        assert receipt[\"cpu_limit_seconds\"]==1200 and receipt[\"wall_limit_seconds\"]==1210\n        assert receipt[\"address_space_limit_bytes\"]==8589934592\n        assert receipt[\"cwd\"]==gate+\"payload/sources\" and receipt[\"LEAN_PATH\"]==gate+\"payload/lib\"\n        assert receipt[\"log\"]==gate+stage_names[i]+\".log\"\n        assert receipt[\"log_sha256\"]==evidence[\"log_pin\"][\"sha256\"]==evidence[\"prefix_stage_record\"][\"log_sha256\"]\n        assert evidence[\"prefix_stage_record\"][\"receipt_sha256\"]==evidence[\"receipt_pin\"][\"sha256\"]\n        assert evidence[\"prefix_stage_record\"][\"name\"]==stage_names[i] and evidence[\"prefix_stage_record\"][\"exit_code\"]==0\n    assert raw[\"schema\"]==\"P196_CORE24_ROOT_NEW_ORIGINAL_RAW_WINDOW_SEAL_V1\"\n    assert raw[\"owner\"]==\"/root\" and raw[\"status\"]==\"CLOSED_TWO_NEW_ORIGINAL_MEMBERS_VERIFIED_ONCE\"\n    assert raw[\"metadata_review\"]==authority[\"metadata_review\"]\n    assert raw[\"intent\"]==authority[\"raw_intent\"] and raw[\"manifest\"]==authority[\"raw_manifest\"]\n    assert raw[\"counts\"]=={\"members\":2,\"source_members\":1,\"object_members\":1,\"raw_bytes\":1199899,\n        \"base64_calls\":2,\"zlib_decodes\":2,\"old_member_redecodes\":0,\"failed_or_blocked_member_decodes\":0,\"full_log_recaptures\":0}\n    assert raw[\"all_original_member_identities_exact\"] is True and raw[\"all_previous_raw_windows_remain_closed\"] is True\n    assert raw[\"canonical_admission_complete\"] is False\n    assert raw[\"proof_invocations\"]==raw[\"source_commits\"]==raw[\"ref_changes\"]==0\n    assert raw_manifest[\"owner\"]==raw_intent[\"owner\"]==\"/root\"\n    assert raw_manifest[\"metadata_review\"]==raw_intent[\"metadata_review\"]==authority[\"metadata_review\"]\n    assert raw_manifest[\"complete_original_prefix\"]==authority[\"original_prefix\"]\n    assert raw_manifest[\"member_count\"]==raw_intent[\"members\"]==2\n    assert raw_manifest[\"raw_bytes_total\"]==raw_intent[\"total_raw_bytes\"]==1199899\n    assert raw_intent[\"member_manifest\"]==authority[\"raw_manifest\"]\n    assert raw_intent[\"original_source_commit\"]==authority[\"source_commit\"]\n    assert raw_intent[\"original_terminal_commit\"]==authority[\"terminal_report\"]\n    assert raw_intent[\"original_run_id\"]==52294454491 and raw_intent[\"original_run_attempt\"]==1\n    assert raw_intent[\"once_only_start_markers_required\"] is True\n    assert raw_intent[\"old_raw_redecodes\"]==raw_intent[\"failed_or_blocked_member_decodes\"]==raw_intent[\"proof_invocations\"]==0\n    assert len(raw[\"members\"])==len(raw_manifest[\"members\"])==len(raw_results)==len(raw_starts)==2\n    assert [member[\"kind\"] for member in raw[\"members\"]]==[\"object\",\"source\"]\n    for i,kind in enumerate((\"object\",\"source\")):\n        expected=binding[\"record_bindings\"][kind][\"raw\"]\n        member=raw_manifest[\"members\"][i];sealed=raw[\"members\"][i]\n        result=raw_results[i];start=raw_starts[i]\n        assert member[\"index\"]==result[\"member_index\"]==start[\"member_index\"]==i\n        assert member==result[\"member\"]==start[\"member\"]\n        assert member[\"module\"]==sealed[\"module\"]==name and member[\"kind\"]==sealed[\"kind\"]==kind\n        assert member[\"member\"]==sealed[\"path\"]==binding[\"record_bindings\"][kind][\"original_path\"]\n        assert member[\"expected_raw\"]==sealed[\"actual\"]==result[\"actual\"]==target[kind]==expected\n        assert sealed[\"result\"]==authority[\"raw_results\"][i] and sealed[\"start\"]==authority[\"raw_starts\"][i]\n        assert admission[\"inputs\"][\"raw_result_\"+str(i)]==authority[\"raw_results\"][i]\n        assert admission[\"inputs\"][\"raw_start_\"+str(i)]==authority[\"raw_starts\"][i]\n        assert result[\"owner\"]==start[\"owner\"]==\"/root\"\n        assert result[\"intent\"]==start[\"intent\"]==authority[\"raw_intent\"]\n        assert result[\"manifest\"]==start[\"manifest\"]==authority[\"raw_manifest\"]\n        assert result[\"start\"]==authority[\"raw_starts\"][i] and result[\"status\"]==\"PASS_EXACT_ORIGINAL_RAW_IDENTITIES\"\n        assert result[\"base64_calls\"]==result[\"zlib_decodes\"]==sealed[\"base64_calls\"]==sealed[\"zlib_decodes\"]==1\n        assert start[\"raw_decode_attempts_intended\"]==1\n        assert result[\"original_record_unchanged\"] is True and result[\"acceptance_claimed\"] is False\n        assert result[\"complete_source_text_equal\"]==(True if kind==\"source\" else None)\n        assert result[\"object_git_blob_computed_without_standalone_publication_claim\"]==(kind==\"object\")\n        assert result[\"prior_accepted_redecodes\"]==result[\"failed_or_blocked_member_decodes\"]==result[\"original_full_log_recaptures\"]==result[\"proof_invocations\"]==0\n        assert start[\"prior_accepted_redecodes\"]==start[\"failed_or_blocked_member_decodes\"]==start[\"original_full_log_recaptures\"]==0\n        assert row[\"raw_authority\"][kind+\"_result\"]==authority[\"raw_results\"][i]\n        assert row[\"raw_authority\"][kind+\"_member\"]==member[\"member\"]\n        assert member[\"whole_original_record\"]==binding[\"record_bindings\"][kind][\"exact_original_record\"]\n        assert member[\"original_compact_record\"]==binding[\"record_bindings\"][kind][\"compact_record\"]\n        assert member[\"base64_ascii\"]==binding[\"record_bindings\"][kind][\"encoded_data_identity\"]\n        assert member[\"original_prefix\"]==authority[\"original_prefix\"]\n        assert member[\"original_receipt\"]==authority[\"target_receipt\"]\n        assert member[\"original_run_id\"]==52294454491 and member[\"original_run_attempt\"]==1\n        assert member[\"original_source_commit\"]==authority[\"source_commit\"] and member[\"original_terminal_commit\"]==authority[\"terminal_report\"]\n        assert row[kind+\"_sha256\"]==target_receipt[kind+\"_sha256\"]==expected[\"sha256\"]\n        assert row[kind+\"_bytes\"]==expected[\"bytes\"] and target_receipt[kind]==gate+\"payload/\"+row[kind]\n        assert row[kind+\"_input_path\"]==\"accepted_inputs/\"+row[kind]\n        assert contract[kind]==row[kind]\n    assert row[\"raw_authority\"][\"seal\"]==authority[\"raw_seal\"]\n    assert row[\"raw_authority\"][\"original_encoded_prefix\"]==authority[\"original_prefix\"]\n    assert source_peer[\"source\"]==row[\"current_source_binding\"][\"source\"]==binding[\"record_bindings\"][\"source\"][\"raw\"]\n    assert contract[\"source_blob\"]==row[\"source_blob\"]==binding[\"record_bindings\"][\"source\"][\"raw\"][\"blob\"]\n    assert contract[\"source_sha256\"]==row[\"source_sha256\"] and contract[\"source_bytes\"]==row[\"source_bytes\"]\n    assert row[\"object_git_blob_sha1_computed\"]==binding[\"record_bindings\"][\"object\"][\"raw\"][\"blob\"]\n    assert row[\"source_bytes\"]+row[\"object_bytes\"]==binding[\"raw_source_object_bytes\"]==1199899\n    assert row[\"imports\"]==target[\"accepted_direct_parent_modules\"]==[\"P196.Actual196BSecondNongrowingRootOneLowFourStepMode\"]\n    assert len(row[\"direct_import_bindings\"])==1\n    for direct in row[\"direct_import_bindings\"]:\n        dependency=direct[\"module\"];prior=previous_metadata[\"modules\"][dependency]\n        assert direct[\"complete_accepted_record\"]==prior and direct[\"accepted_rebuild\"] is False\n        for kind in (\"source\",\"object\"):\n            observed=direct[\"full_original_observation\"][kind]\n            assert observed[\"expected_sha256\"]==prior[kind+\"_sha256\"]\n            assert observed[\"input_path\"]==base+prior[kind+\"_input_path\"]\n            assert observed[\"payload_path\"]==gate+\"payload/\"+prior[kind]\n            for snapshot in (\"original\",\"payload\"):\n                assert observed[snapshot][\"sha256\"]==prior[kind+\"_sha256\"]\n                assert observed[snapshot][\"bytes\"]==prior[kind+\"_bytes\"] and observed[snapshot][\"mode\"]==292\n        gate_object=direct[\"object_gate_observation\"]\n        assert gate_object[\"sha256\"]==prior[\"object_sha256\"] and gate_object[\"bytes\"]==prior[\"object_bytes\"]\n        assert gate_object[\"mode\"]==292 and gate_object[\"role\"]==\"ACCEPTED_INPUT\" and gate_object[\"type\"]==\"regular\"\n        assert gate_object[\"report_bytes_exported\"] is False and gate_object[\"preserved_in_original_artifact\"] is True\n    return target\n\n\ndef collect_previous188_members(manifest,registry,get):\n    INPUT_PAIRS=188\n    INPUT_MEMBERS=376\n    TOTAL_RAW_MEMBER_BYTES=142252979\n    MAX_DECODED_BYTES=142252979\n    baseline=manifest[\"baseline187\"]\n    previous_manifest=read_core24_previous_manifest(baseline,get)\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    previous_review=json.loads(get(baseline[\"complete_independent_hydration_review\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    union_peer=json.loads(get(manifest[\"independent_input_union_review\"]))\n    union_Root=json.loads(get(manifest[\"current_input_union_root_binding\"]))\n    authority=manifest[\"core24_original_authority\"]\n    admission=json.loads(get(authority[\"root_admission\"]))\n    canonical_intake=json.loads(get(authority[\"canonical_intake\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    source_peer=json.loads(get(authority[\"current_source_peer\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    raw_intent=json.loads(get(authority[\"raw_intent\"]))\n    raw_manifest=json.loads(get(authority[\"raw_manifest\"]))\n    raw_starts=[json.loads(get(pin)) for pin in authority[\"raw_starts\"]]\n    raw_results=[json.loads(get(pin)) for pin in authority[\"raw_results\"]]\n    target_receipt=json.loads(get(authority[\"target_receipt\"]))\n    stage_receipts=[json.loads(get(pin)) for pin in authority[\"stage_receipts\"]]\n    copied,original,original_text,copied_text,transport=read_core24_original_packets(authority,get)\n    assert all(baseline[k] is True for k in (\"all187_registry_module_records_and_order_preserved\",\n        \"all610_fetch_identities_and_order_preserved\",\"all_fifty_one_original_pair_bindings_preserved\"))\n    assert previous_review[\"reviewer\"]==\"/root/orbit_route\"\n    assert previous_review[\"status\"]==\"COMPLETE_PASS5499_SOURCE_API_MANIFEST_ORIGINAL_AUTHORITY_NO_EXECUTION\"\n    assert previous_review[\"counts\"]=={\"DATA\":5475,\"source_API_scope\":24,\"total\":5499,\"failed\":0}\n    assert previous_review[\"current_helper\"]==baseline[\"helper\"]\n    assert previous_review[\"current_manifest\"][\"logical\"]==baseline[\"manifest\"]\n    assert previous_review[\"current_manifest\"][\"transport\"]==baseline[\"manifest_transport\"][\"transport\"]\n    assert previous_review[\"current_manifest\"][\"parts\"]==baseline[\"manifest_transport\"][\"parts\"]\n    assert previous_manifest[\"schema\"]==\"p196.actual196-eleven-core187.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==187 and previous_manifest[\"input_members\"]==374\n    assert previous_manifest[\"input_raw_bytes\"]==141053080\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:610]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:51]\n    for field in (\"base136\",\"actual6_catalog\",\"transport_policy\",\"requirements\",\"data_scope\"):\n        assert previous_manifest[field]==manifest[field]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:187]\n    assert previous_registry[\"schema\"]==\"P196_ACCEPTED_187_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert previous_registry[\"status\"]==\"CURRENT187_ROOT_ADMITTED_ORIGINAL_PAIRS_RESTORATION_ONLY\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==187\n    assert pin_identity158(registry[\"base187_registry\"])==pin_identity158(metadata[\"original187_registry\"])==baseline[\"registry\"]\n    assert pin_identity158(registry[\"base187_metadata\"])==pin_identity158(metadata[\"original187_metadata\"])==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:187]==previous_registry[\"pairs\"]\n    assert registry[\"all187_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all187_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all295_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:187]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:295]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"P196_ACCEPTED_188_COMPLETE_MODULE_METADATA_V1\"\n    assert registry[\"schema\"]==\"P196_ACCEPTED_188_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert metadata[\"status\"]==\"ROOT_CANONICAL_ORIGINAL_METADATA_RESTORATION_ONLY_UNION_PEER_PENDING\"\n    assert registry[\"status\"]==\"ROOT_CANONICAL_PAIRS_UNION_AUTHOR_COMPLETE_PENDING_UNION_PEER\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":188,\"members\":376,\"raw_member_bytes\":142252979,\n        \"source_bytes\":2317235,\"object_bytes\":139935744,\"base_pairs\":187,\"base_members\":374,\n        \"base_raw_bytes\":141053080,\"added_pairs\":1,\"added_members\":2,\"added_raw_bytes\":1199899,\n        \"accepted_project_edges\":296}\n    assert authority[\"original_input_registry\"]==baseline[\"registry\"]\n    assert authority[\"original_input_metadata\"]==baseline[\"module_map\"]\n    assert pin_identity158(registry[\"original_admission\"])==pin_identity158(metadata[\"original_admission\"])==authority[\"root_admission\"]\n    assert pin_identity158(registry[\"original_admission_intake\"])==pin_identity158(metadata[\"original_admission_intake\"])==authority[\"canonical_intake\"]\n    assert pin_identity158(registry[\"independent_original_review\"])==pin_identity158(metadata[\"independent_original_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(registry[\"original_raw_authority\"])==pin_identity158(metadata[\"original_raw_authority\"])==authority[\"raw_seal\"]\n    assert pin_identity158(metadata[\"original_encoded_prefix\"])==authority[\"original_prefix\"]\n    assert pin_identity158(metadata[\"original_encoded_copy_authority\"])==authority[\"encoded_copy\"]\n    assert pin_identity158(metadata[\"original_encoded_bounded_transport\"])==authority[\"bounded_transport\"]\n    assert registry[\"frozen_Core24_inputs_changed\"] is False and metadata[\"frozen_Core24_inputs_changed\"] is False\n    assert registry[\"original_Core24_rerun\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    assert registry[\"new_proof_admissions\"]==metadata[\"new_proof_admissions\"]==0\n    assert registry[\"root_prior_admissions_materialized\"]==metadata[\"root_prior_admissions_materialized\"]==1\n    assert registry[\"raw_objects_decoded\"]==metadata[\"raw_objects_decoded\"]==0\n    assert registry[\"accepted_rebuilds\"]==metadata[\"accepted_proofs_rebuilt\"]==0\n    assert registry[\"activation\"] is False and metadata[\"activation\"] is False\n    assert union_peer[\"reviewer\"]==\"/root/orbit_route\" and union_peer[\"counts\"][\"failed\"]==0\n    assert union_Root[\"owner\"]==\"/root\"\n    union_assertions=manifest[\"current188_closed_union_authority_assertions\"]\n    assert union_assertions[\"actual_independent_reviewer\"]==\"/root/orbit_route\"\n    assert union_assertions[\"separate_final_adoption_owner\"]==\"/root\"\n    assert union_assertions[\"review\"]==manifest[\"independent_input_union_review\"]\n    assert union_assertions[\"Root_adoption\"]==manifest[\"current_input_union_root_binding\"]\n    assert union_assertions[\"current_registry\"]==pin_identity158(manifest[\"registry\"])\n    assert union_assertions[\"current_metadata\"]==manifest[\"module_map\"]\n    assert union_assertions[\"counts\"]=={\"pairs\":188,\"members\":376,\"raw_member_bytes\":142252979}\n    for label,document in ((\"review\",union_peer),(\"Root_adoption\",union_Root)):\n        assertions=union_assertions[label+\"_complete_required_field_assertions\"]\n        assert type(assertions) is list and len(assertions)>=8\n        for assertion in assertions:\n            value=document\n            assert type(assertion[\"path\"]) is list and len(assertion[\"path\"])>0\n            for key in assertion[\"path\"]:\n                value=value[key]\n            assert value==assertion[\"expected\"]\n    added=manifest[\"added_original_pairs\"][51:]\n    assert len(manifest[\"added_original_pairs\"])==52 and len(added)==1\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==list(admission[\"module_records\"])==[\"P196.Actual196TenNineSixIncomingModes\"]\n    assert registry[\"pairs\"][187:]==[binding[\"registry_pair\"] for binding in added]==admission[\"registry\"][\"pairs\"]\n    assert list(metadata[\"modules\"])[187:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert authority[\"complete_pairs\"]==1 and authority[\"printed_endpoints\"]==12 and authority[\"raw_member_bytes\"]==1199899\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0 and authority[\"original187_execution_scope_unchanged\"] is True\n    assert authority[\"whole_conclusion\"]==\"failure\" and authority[\"original_prefix_direct_runtime_fetch\"] is True\n    paths={binding[\"record_bindings\"][kind][\"original_path\"] for binding in added for kind in (\"source\",\"object\")}\n    assert len(paths)==2 and set(copied[\"files\"])==paths\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous187_members(previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==374 and len(original_verification)==51\n    assert sum(map(len,bodies.values()))==141053080\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    for binding in added:\n        name=binding[\"module\"];row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        target=validate_core24_original_authority(binding,row,admission,canonical_intake,review,source_peer,\n            raw,raw_intent,raw_manifest,raw_starts,raw_results,target_receipt,stage_receipts,previous_metadata,authority)\n        pair=original[\"captured_complete_pairs\"][0]\n        assert binding[\"original_complete_pair\"]==target[\"complete_original_prefix_pair\"]==pair\n        assert pair[\"module\"]==name and pair[\"index\"]==0\n        assert pair[\"endpoints\"]==row[\"endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==authority[\"target_receipt\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        receipt_record=original[\"files\"][pair[\"receipt_path\"]]\n        assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"] and receipt_record[\"bytes\"]==authority[\"target_receipt\"][\"bytes\"]\n        assert len(pair[\"stages\"])==3\n        for stage,evidence in zip(pair[\"stages\"],target[\"complete_original_stage_bindings\"]):\n            assert stage==evidence[\"prefix_stage_record\"] and stage[\"exit_code\"]==0\n            for extension,key in ((\"json\",\"receipt_pin\"),(\"log\",\"log_pin\")):\n                saved=original[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n                assert saved[\"sha256\"]==evidence[key][\"sha256\"] and saved[\"bytes\"]==evidence[key][\"bytes\"]\n        original_utf16=original_text.encode(\"utf-16-le\")\n        copied_utf16=copied_text.encode(\"utf-16-le\")\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            path=selected[\"original_path\"];encoded=copied[\"files\"][path]\n            assert encoded==original[\"files\"][path]\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n            assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_characters\"]\n            check_pin(encoded[\"data\"].encode(\"ascii\"),selected[\"encoded_data_identity\"])\n            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),selected[\"compact_record\"])\n            lo=selected[\"original_record_start_utf16\"];hi=selected[\"original_record_end_utf16\"]\n            assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_utf16)//2\n            exact=original_utf16[2*lo:2*hi].decode(\"utf-16-le\")\n            check_pin(exact.encode(\"utf-8\"),selected[\"exact_original_record\"])\n            assert json.loads(exact)==encoded\n            clo=selected[\"copy_record_start_utf16\"];chi=selected[\"copy_record_end_utf16\"]\n            assert type(clo) is type(chi) is int and 0<=clo<chi<=len(copied_utf16)//2\n            assert copied_utf16[2*clo:2*chi].decode(\"utf-16-le\")==exact\n            locator=next(x for x in transport[\"exact_original_member_locators\"] if x[\"member_kind\"]==kind)\n            assert locator==selected[\"complete_original_locator\"] and locator in review[\"eligible_original_members\"]\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==1199899\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":authority[\"root_admission\"],\n            \"original_canonical_intake\":authority[\"canonical_intake\"],\"original_complete_prefix\":authority[\"original_prefix\"],\n            \"original_complete_pair\":pair,\"original_raw_authority\":authority[\"raw_seal\"],\n            \"original_metadata_review\":authority[\"metadata_review\"],\"original_target_receipt\":authority[\"target_receipt\"],\n            \"raw_source_object_bytes\":1199899,\"both_original_raw_identities_verified\":True,\n            \"encoded_record_streams_preserved\":True,\"original_overall_run_conclusion\":\"failure\",\"original_accepted_input_pairs\":187,\n            \"historical_current_source_peer_strict_pending_label_preserved\":True,\n            \"canonical_object_standalone_publication_claimed\":False,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==52\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==296 and edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2317235\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==139935744\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\n\ndef read_core26_previous_manifest(baseline,get):\n    descriptor=baseline[\"manifest_transport\"]\n    transport=json.loads(get(descriptor[\"transport\"]))\n    assert transport==descriptor[\"complete_transport\"]\n    assert transport[\"schema\"]==\"p196.fixed188.bounded-complete-UTF8-control-transport.v1\"\n    assert transport[\"storage\"]==\"TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB\"\n    assert transport[\"encoding\"]==\"UTF8_LITERAL_TEXT\"\n    assert transport[\"logical\"]==baseline[\"manifest\"]==descriptor[\"logical\"]\n    assert transport[\"parts\"]==descriptor[\"parts\"] and len(transport[\"parts\"])==3\n    chunks=[];offset=0\n    for index,part in enumerate(transport[\"parts\"]):\n        assert part[\"index\"]==index and part[\"start_utf16\"]==offset\n        body=get(part[\"pin\"]);text=body.decode(\"utf-8\")\n        assert 0<len(body)<=1200000<=MAX_FETCH_BYTES\n        offset+=len(text.encode(\"utf-16-le\"))//2\n        assert part[\"end_utf16\"]==offset\n        chunks.append(body)\n    return json.loads(check_pin(b\"\".join(chunks),baseline[\"manifest\"]))\n\n\ndef read_core26_original_packets(authority,get):\n    transport=json.loads(get(authority[\"bounded_transport\"]))\n    assert transport[\"schema\"]==\"P196_ACCEPTED_189_ORIGINAL_CORE26_TWO_MEMBER_OPAQUE_TRANSPORT_V1\"\n    assert transport[\"status\"]==\"EXACT_ORIGINAL_ENCODED_RECORDS_ONLY_ROOT_RAW_SEAL_CLOSED\"\n    assert transport[\"storage\"]==\"TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB\"\n    assert transport[\"encoding\"]==\"UTF8_LITERAL_TEXT\"\n    assert transport[\"logical\"]==authority[\"encoded_copy\"] and transport[\"parts\"]==authority[\"copy_parts\"]\n    assert transport[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert transport[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert transport[\"Root_closed_raw_seal\"]==authority[\"raw_seal\"]\n    assert transport[\"Root_canonical_admission\"]==authority[\"root_admission\"]\n    assert transport[\"Root_canonical_index\"]==authority[\"canonical_index\"]\n    assert transport[\"Root_current_owned_registry\"]==authority[\"owned_registry\"]\n    assert transport[\"original_identity\"]==authority[\"original_identity\"]\n    assert transport[\"counts\"]=={\"pairs\":1,\"members\":2,\"declared_raw_bytes\":1635967,\n        \"parts\":2,\"copy_bytes\":741388}\n    assert transport[\"raw_decodes\"]==transport[\"object_reads\"]==transport[\"base64_calls\"]==transport[\"zlib_calls\"]==0\n    assert transport[\"accepted_rebuilds\"]==0 and transport[\"original_raw_window_remains_closed\"] is True\n    assert transport[\"whole_standalone_git_blob_publication_claimed\"] is False\n    assert transport[\"maximum_part_bytes\"]==400000 and len(authority[\"copy_parts\"])==2\n    chunks=[];offset=0\n    for index,part in enumerate(authority[\"copy_parts\"]):\n        assert part[\"index\"]==index and part[\"start_utf16\"]==offset\n        body=get(part[\"pin\"]);text=body.decode(\"utf-8\")\n        assert 0<len(body)<=400000<=MAX_FETCH_BYTES\n        offset+=len(text.encode(\"utf-16-le\"))//2\n        assert part[\"end_utf16\"]==offset\n        chunks.append(body)\n    copied_raw=check_pin(b\"\".join(chunks),authority[\"encoded_copy\"])\n    original_raw=get(authority[\"original_prefix\"])\n    copied_text=copied_raw.decode(\"utf-8\");original_text=original_raw.decode(\"utf-8\")\n    copied=json.loads(copied_raw);original=json.loads(original_raw)\n    assert copied[\"schema\"]==\"P196_CORE26_ORIGINAL_TWO_MEMBER_OPAQUE_COPY_V1\"\n    assert copied[\"status\"]==\"EXACT_ORIGINAL_JSON_RECORD_LEXEMES_ONLY_NO_RAW_DECODE\"\n    assert copied[\"author\"]==\"/root/orbit_route\"\n    assert copied[\"original_complete_prefix\"]==authority[\"original_prefix\"]\n    assert copied[\"original_metadata_review\"]==authority[\"metadata_review\"]\n    assert copied[\"original_identity\"]==authority[\"original_identity\"]\n    assert copied[\"source_module\"]==\"P196.Actual196TenNineSixGrowingMode\"\n    assert copied[\"raw_decodes\"]==copied[\"raw_object_reads\"]==0\n    assert original[\"schema\"]==\"p196.hosted-registry-recovery.complete-prefix-capture.v1\"\n    assert original[\"status\"]==\"DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE\" and original[\"group\"]==\"core\"\n    assert original[\"source_commit\"]==authority[\"source_commit\"]\n    assert str(original[\"run_id\"])==\"52349234531\" and str(original[\"run_attempt\"])==\"1\"\n    assert original[\"source_plan_sha256\"]==authority[\"original_plan_sha256\"]\n    assert original[\"original_master_status\"]==\"failed\" and original[\"original_process_returncode\"]==1\n    assert original[\"original_completed_targets\"]==original[\"captured_complete_targets\"]==authority[\"modules\"]\n    assert original[\"original_blocked_targets\"]==authority[\"blocked_modules\"]\n    assert len(original[\"captured_complete_pairs\"])==1 and original[\"captured_endpoint_count\"]==20\n    assert original[\"accepted_input_count\"]==188 and original[\"accepted_dependency_payloads_embedded\"] is False\n    assert original[\"acceptance_claimed\"] is False and original[\"original_master_was_not_rewritten\"] is True\n    assert original[\"terminal_or_missing_outcomes_were_not_synthesized\"] is True and original[\"unaccepted_object_inventory\"]=={}\n    assert len(copied[\"files\"])==len(transport[\"exact_original_member_locators\"])==2\n    paths=[];original_utf16=original_text.encode(\"utf-16-le\")\n    for locator in transport[\"exact_original_member_locators\"]:\n        path=locator[\"path\"];safe(path);paths.append(path)\n        assert locator[\"module\"]==\"P196.Actual196TenNineSixGrowingMode\"\n        assert locator[\"member_kind\"] in (\"source\",\"object\")\n        assert locator[\"original_prefix\"]==authority[\"original_prefix\"]\n        assert locator[\"original_source_commit\"]==authority[\"source_commit\"]\n        assert locator[\"original_terminal_commit\"]==authority[\"terminal_report\"]\n        assert locator[\"original_run_id\"]==52349234531 and locator[\"original_run_attempt\"]==1\n        assert locator[\"raw_member_decodes\"]==locator[\"raw_verification_invocations_by_reviewer\"]==0\n        assert locator[\"object_bytes_read\"] is False\n        record=copied[\"files\"][path]\n        assert record==original[\"files\"][path] and set(record)=={\"bytes\",\"sha256\",\"encoding\",\"data\"}\n        expected=locator[\"declared_clear_identity\"]\n        assert record[\"bytes\"]==expected[\"bytes\"] and record[\"sha256\"]==expected[\"sha256\"]\n        assert record[\"encoding\"]==locator[\"encoding\"]==\"zlib+base64\" and type(record[\"data\"]) is str\n        check_pin(record[\"data\"].encode(\"ascii\"),locator[\"opaque_encoded_text_identity\"])\n        lo=locator[\"value_start_utf16\"];hi=locator[\"value_end_utf16\"]\n        assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_utf16)//2\n        exact=original_utf16[2*lo:2*hi].decode(\"utf-16-le\")\n        check_pin(exact.encode(\"utf-8\"),locator[\"whole_original_JSON_record_identity\"])\n        assert json.loads(exact)==record and copied_text.count(exact)==1\n    assert len(set(paths))==2 and set(paths)==set(copied[\"files\"])\n    assert paths==transport[\"exact_record_paths\"]\n    return copied,original,original_text,copied_text,transport\n\n\ndef validate_core26_original_authority(binding,row,admission,canonical_index,owned,review,eligibility,\n        target_bindings,source_peer,raw,raw_intent,raw_manifest,raw_starts,raw_results,target_receipt,\n        previous_metadata,authority):\n    name=binding[\"module\"]\n    assert name==\"P196.Actual196TenNineSixGrowingMode\" and binding[\"original_target_index\"]==0\n    assert admission[\"schema\"]==\"p196.core26.one-original-pair-canonical-admission.v1\"\n    assert admission[\"owner\"]==\"/root\" and admission[\"status\"]==\"CLOSED_ONE_ORIGINAL_PAIR_ADMITTED\"\n    assert admission[\"module\"]==name and admission[\"prior_count\"]==237 and admission[\"new_count\"]==238\n    assert admission[\"original_run\"]=={\"id\":52349234531,\"attempt\":1,\"source_commit\":authority[\"source_commit\"],\n        \"terminal_commit\":authority[\"terminal_report\"],\"status\":\"failure\",\"completed\":1,\"failed\":1,\"blocked\":19}\n    assert binding[\"canonical_record\"]==row[\"Root_canonical_record\"]==admission\n    assert binding[\"accepted_metadata_record\"]==row\n    assert admission[\"metadata_peer\"]=={\"review\":authority[\"metadata_review\"],\"intake\":authority[\"metadata_intake\"],\n        \"eligibility\":authority[\"eligibility\"]}\n    assert admission[\"complete_target_bindings\"]==authority[\"complete_target_bindings\"]\n    assert admission[\"raw_seal\"]==authority[\"raw_seal\"]\n    assert admission[\"original_receipt\"]==authority[\"target_receipt\"]\n    assert admission[\"original_prefix\"]==authority[\"original_prefix\"]\n    assert admission[\"original_plan\"]==authority[\"original_plan\"]\n    assert admission[\"prior237_records_changed\"] is False and admission[\"new_raw_decodes_in_admission\"]==0\n    assert admission[\"original_rerun\"] is False and admission[\"whole_run_accepted\"] is False\n    assert admission[\"failed_and_blocked_modules_accepted\"] is False\n    assert admission[\"historical_peer_status_labels_preserved\"] is True\n    assert admission[\"inherited_unknown_authority_not_upgraded\"] is True and admission[\"actual196_resolved\"] is False\n    assert canonical_index[\"owner\"]==\"/root\" and canonical_index[\"status\"]==\"CLOSED_OWNED238_ONE_NEW_ORIGINAL_PAIR\"\n    assert canonical_index[\"admission\"]==authority[\"root_admission\"]\n    assert canonical_index[\"registry\"]==authority[\"owned_registry\"]\n    assert canonical_index[\"raw_seal\"]==authority[\"raw_seal\"] and canonical_index[\"raw_manifest\"]==authority[\"raw_manifest\"]\n    assert canonical_index[\"raw_intent\"]==authority[\"raw_intent\"] and canonical_index[\"raw_results\"]==authority[\"raw_results\"]\n    assert canonical_index[\"counts\"]=={\"prior_owned\":237,\"current_owned\":238,\"new_pairs\":1,\"new_members\":2,\n        \"new_raw_bytes\":1635967,\"runtime_prior_inputs\":188,\"runtime_next_inputs\":189,\"endpoints\":20}\n    assert canonical_index[\"no_other_module_promoted\"] is True and canonical_index[\"original_rerun\"] is False\n    assert owned[\"count\"]==len(owned[\"rows\"])==238\n    owned_rows=[entry for entry in owned[\"rows\"] if entry[\"module\"]==name]\n    assert len(owned_rows)==1 and owned_rows[0]==row[\"Root_owned_registry_row\"]==binding[\"owned_registry_row\"]\n    assert row[\"inherited_mathematical_review\"]==owned_rows[0][\"inherited_mathematical_review\"]\n    assert row[\"inherited_whole_source_mathematical_authority_unknown\"]==owned_rows[0][\"inherited_whole_source_mathematical_authority_unknown\"]\n    assert row[\"status\"]==\"ROOT_CANONICAL_ORIGINAL_CORE26_RESTORATION_INPUT_ONLY\"\n    assert row[\"new_compilation\"] is False and row[\"canonical_at_this_stage\"] is True\n    assert row[\"object_standalone_git_publication_claimed\"] is False and row[\"actual196_resolved\"] is False\n    assert row[\"Root_canonical_original_authority\"]==authority[\"root_admission\"]\n    assert row[\"current_input_union_scope\"]==\"RESTORATION_ONLY_ROOT_CANONICAL_ORIGINAL_CORE26\"\n    assert row[\"transport_route\"]==\"original_Core26_complete_prefix_opaque2\"\n    assert row[\"original_encoded_copy_authority\"]==authority[\"encoded_copy\"]\n    assert row[\"original_encoded_bounded_transport\"]==authority[\"bounded_transport\"]\n    assert row[\"source_reviews\"]==admission[\"source_reviews\"]\n    assert row[\"current_source_binding\"]==admission[\"current_source_binding\"]\n    assert review[\"reviewer\"]==\"/root/cap_analysis\"\n    assert review[\"status\"]==\"CLOSED_COMPLETE_INDEPENDENT_PASS12084_ORIGINAL_PARTIAL_SUCCESS_ROOT_RAW_AND_CANONICAL_PENDING\"\n    assert review[\"counts\"][\"total\"]==12084 and review[\"counts\"][\"failed\"]==0\n    assert review[\"original_identity\"]==authority[\"original_identity\"]\n    assert review[\"observed_original_outcome\"][\"completed\"]==authority[\"modules\"]==[name]\n    assert review[\"observed_original_outcome\"][\"failed\"]==authority[\"failed_modules\"]\n    assert review[\"observed_original_outcome\"][\"blocked\"]==authority[\"blocked_modules\"]\n    assert review[\"complete_original_metadata_target_bindings\"]==authority[\"complete_target_bindings\"]\n    assert review[\"complete_original_raw_eligibility\"]==authority[\"eligibility\"]\n    assert review[\"raw_verification_complete\"] is False and review[\"canonical_admission_complete\"] is False\n    assert review[\"whole_run_accepted\"] is False and review[\"actual196_resolved\"] is False\n    assert eligibility[\"counts\"]=={\"eligible_pairs\":1,\"eligible_members\":2,\"successful_endpoints\":20,\n        \"new_raw_member_bytes\":1635967,\"completed\":1,\"failed\":1,\"blocked\":19}\n    assert eligibility[\"raw_verification_complete\"] is False and eligibility[\"canonical_admission_complete\"] is False\n    assert eligibility[\"raw_member_decodes\"]==eligibility[\"proof_object_body_reads\"]==0\n    assert len(eligibility[\"eligible_pairs\"])==1 and len(eligibility[\"eligible_members\"])==2\n    eligible=eligibility[\"eligible_pairs\"][0]\n    target=target_bindings[\"full_completed_pair\"]\n    assert eligible[\"module\"]==name and eligible[\"receipt\"]==authority[\"target_receipt\"]\n    assert target[\"full_original_completed_target\"]==target_receipt==eligible[\"original_full_target_receipt\"]\n    assert row[\"original_execution\"][\"full_target_receipt\"]==target_receipt\n    assert row[\"original_execution\"][\"identity\"]==authority[\"original_identity\"]\n    assert row[\"original_execution\"][\"whole_run_accepted\"] is False\n    assert row[\"original_execution\"][\"full_prefix_pair\"]==target[\"full_original_prefix_pair\"]==eligible[\"full_original_prefix_pair\"]\n    contract=row[\"original_source_contract\"]\n    assert contract==target[\"complete_source_contract\"]\n    check_pin(json.dumps(contract,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),\n        row[\"original_source_contract_identity\"])\n    assert row[\"original_source_contract_identity\"]==admission[\"whole_target_JSON_identity\"]\n    assert contract[\"module\"]==name and contract[\"imports\"]==row[\"imports\"]\n    assert contract[\"endpoints\"]==row[\"endpoints\"] and contract[\"source_reviews\"]==row[\"source_reviews\"]\n    assert contract[\"current_source_binding\"]==row[\"current_source_binding\"]\n    assert source_peer[\"module\"]==name and source_peer[\"reviewer\"]==\"/root\"\n    assert source_peer[\"status\"]==\"COMPLETE_INDEPENDENT_PASS632_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING\"\n    assert source_peer[\"counts\"][\"total\"]==632 and source_peer[\"counts\"][\"failed\"]==0\n    assert row[\"current_source_binding\"][\"actual_independent_peer\"]==authority[\"current_source_peer\"]\n    assert row[\"current_source_binding\"][\"actual_independent_reviewer\"]==\"/root\"\n    assert row[\"current_source_binding\"][\"strict_acceptance\"] is False\n    for field,peer_field in ((\"complete_API\",\"complete_API\"),(\"complete_closure\",\"complete_current187_closure\"),\n            (\"complete_contract\",\"complete_contract\")):\n        assert row[\"current_source_binding\"][field]==source_peer[peer_field]\n    assert target_receipt[\"module\"]==name and target_receipt[\"status\"]==\"passed\" and target_receipt[\"stage\"]==\"complete\"\n    assert target_receipt[\"completed_predecessors\"]==[] and target_receipt[\"predecessor_objects\"]=={}\n    assert row[\"original_execution\"][\"original_completed_predecessors\"]==[]\n    assert row[\"original_execution\"][\"original_predecessor_objects\"]=={}\n    assert all(target_receipt[key] is True for key in (\"object_unchanged_after_replay\",\"source_unchanged\",\n        \"object_unchanged\",\"strict_object_and_replayed_object_identical\"))\n    assert admission[\"same_object\"] is True\n    endpoints=row[\"endpoints\"]\n    assert type(endpoints) is list and len(endpoints)==len(set(endpoints))==20\n    assert endpoints==target_receipt[\"endpoints\"]==target[\"full_original_prefix_pair\"][\"endpoints\"]==admission[\"verified_endpoints\"]\n    assert list(row[\"axioms\"])==endpoints\n    assert row[\"axioms\"]==target_receipt[\"axioms\"]==target_receipt[\"build_axioms\"]==admission[\"verified_axioms\"]\n    assert row[\"axioms\"]==target[\"full_original_prefix_pair\"][\"axioms\"]\n    allowed={\"propext\",\"Classical.choice\",\"Quot.sound\"}\n    for endpoint in endpoints:\n        axioms=row[\"axioms\"][endpoint]\n        assert type(axioms) is list and all(type(item) is str for item in axioms)\n        assert len(axioms)==len(set(axioms)) and set(axioms)<=allowed\n    endpoint_bindings=target[\"complete_original_endpoint_bindings\"]\n    assert endpoint_bindings==eligible[\"full_original_endpoint_bindings\"]\n    assert [entry[\"endpoint\"] for entry in endpoint_bindings]==endpoints\n    stages=target[\"complete_original_stage_bindings\"]\n    assert stages==eligible[\"full_original_successful_stages\"] and len(stages)==3\n    for entry in endpoint_bindings:\n        assert entry[\"original_build_axioms\"]==entry[\"original_imported_axioms\"]==entry[\"original_prefix_axioms\"]==row[\"axioms\"][entry[\"endpoint\"]]\n        assert entry[\"eligible_metadata\"] is True and entry[\"raw_object_verification_pending\"] is True\n        assert entry[\"strict_stage\"]==stages[0][\"receipt_pin\"]\n        assert entry[\"replay_stage\"]==stages[1][\"receipt_pin\"]\n        assert entry[\"imported_audit_stage\"]==stages[2][\"receipt_pin\"]\n    base=\"/home/runner/work/_temp/p196-hosted-actual196-eleven-core26/\"\n    gate=base+\"outputs/hosted_actual196_eleven_core26_core_attempt01/\"\n    lean=base+\"runtime/lean-4.19.0-linux/bin/lean\"\n    checker=base+\"runtime/lean4checker/.lake/build/bin/lean4checker\"\n    stage_names=[\"strict-build-0\",\"official-same-object-replay-0\",\"audit-imported-endpoints-0\"]\n    commands=[[lean,\"-j1\",\"-DwarningAsError=true\",\"-o\",target_receipt[\"object\"],target_receipt[\"source\"]],\n        [checker,name],[lean,\"-j1\",\"-DwarningAsError=true\",gate+\"AuditTarget0.lean\"]]\n    for i,(field,canonical_field) in enumerate(((\"build\",\"strict_compile\"),(\"replay\",\"official_same_object_replay\"),\n            (\"endpoint_audit\",\"imported_endpoint_audit\"))):\n        evidence=stages[i];receipt=evidence[\"original_receipt\"]\n        assert receipt==target_receipt[field]==admission[\"stages\"][canonical_field]\n        assert receipt[\"name\"]==evidence[\"name\"]==stage_names[i]\n        assert evidence[\"original_execution\"] is True and evidence[\"reexecuted_by_reviewer\"] is False\n        assert receipt[\"command\"]==commands[i] and receipt[\"status\"]==\"passed\"\n        assert receipt[\"exit_code\"]==0 and receipt[\"wall_timeout\"] is False\n        assert receipt[\"cpu_affinity\"]==[0] and receipt[\"LEAN_NUM_THREADS\"]==\"1\"\n        assert receipt[\"cpu_limit_seconds\"]==1200 and receipt[\"wall_limit_seconds\"]==1210\n        assert receipt[\"address_space_limit_bytes\"]==8589934592\n        assert receipt[\"cwd\"]==gate+\"payload/sources\" and receipt[\"LEAN_PATH\"]==gate+\"payload/lib\"\n        assert receipt[\"log\"]==gate+stage_names[i]+\".log\"\n        assert receipt[\"log_sha256\"]==evidence[\"log_pin\"][\"sha256\"]==evidence[\"prefix_stage_record\"][\"log_sha256\"]\n        assert evidence[\"prefix_stage_record\"][\"receipt_sha256\"]==evidence[\"receipt_pin\"][\"sha256\"]\n        assert evidence[\"prefix_stage_record\"][\"name\"]==stage_names[i] and evidence[\"prefix_stage_record\"][\"exit_code\"]==0\n    assert raw[\"schema\"]==\"p196.core26.original-raw2-seal.v1\"\n    assert raw[\"owner\"]==\"/root\" and raw[\"status\"]==\"CLOSED_PASS_EXACT_TWO_ORIGINAL_MEMBERS\"\n    assert raw[\"metadata_review\"]==admission[\"metadata_peer\"]\n    assert raw[\"intent\"]==authority[\"raw_intent\"] and raw[\"manifest\"]==authority[\"raw_manifest\"]\n    assert raw[\"counts\"]=={\"pairs\":1,\"members\":2,\"bytes\":1635967,\"base64_calls\":2,\"zlib_decodes\":2,\n        \"prior_decodes\":0,\"failed_or_blocked_decodes\":0,\"full_job_log_requests\":0}\n    assert raw[\"all_original_identities_exact\"] is True and raw[\"source_complete_text_equal\"] is True\n    assert raw[\"all_previous_windows_remain_closed\"] is True and raw[\"canonical_admission_complete\"] is False\n    assert raw[\"proof_invocations\"]==0 and raw[\"actual196_resolved\"] is False\n    assert raw_manifest[\"owner\"]==raw_intent[\"owner\"]==\"/root\"\n    assert raw_manifest[\"complete_original_prefix\"]==authority[\"original_prefix\"]\n    assert raw_manifest[\"member_count\"]==2 and raw_manifest[\"raw_bytes_total\"]==1635967\n    assert raw_intent[\"manifest\"]==authority[\"raw_manifest\"] and raw_intent[\"members\"]==raw_manifest[\"members\"]\n    assert raw_intent[\"metadata_peer\"]==admission[\"metadata_peer\"]\n    assert raw_intent[\"source_commit\"]==raw_manifest[\"source_commit\"]==authority[\"source_commit\"]\n    assert raw_intent[\"terminal_commit\"]==raw_manifest[\"terminal_commit\"]==authority[\"terminal_report\"]\n    assert raw_intent[\"run_id\"]==raw_manifest[\"original_run_id\"]==52349234531\n    assert raw_intent[\"attempt\"]==raw_manifest[\"original_run_attempt\"]==1\n    assert raw_intent[\"status\"]==\"OPEN_EXACTLY_TWO_NEW_ORIGINAL_MEMBERS\"\n    assert raw_intent[\"prior_raw_windows\"]==\"ALL_CLOSED_NO_REDECODES\"\n    assert raw_intent[\"failed_or_blocked_members\"]==\"EXCLUDED\" and raw_intent[\"full_job_logs\"]==\"NOT_REQUESTED\"\n    assert len(raw[\"members\"])==len(raw_manifest[\"members\"])==len(raw_results)==len(raw_starts)==2\n    for i,kind in enumerate((\"object\",\"source\")):\n        expected=binding[\"record_bindings\"][kind][\"raw\"]\n        member=raw_manifest[\"members\"][i];sealed=raw[\"members\"][i]\n        result=raw_results[i];start=raw_starts[i]\n        assert member[\"index\"]==start[\"index\"]==sealed[\"index\"]==i\n        assert member==result[\"member\"]==start[\"member\"] and member[\"module\"]==name and member[\"kind\"]==kind\n        assert member[\"path\"]==binding[\"record_bindings\"][kind][\"original_path\"]\n        assert member[\"expected_raw\"]==sealed[\"actual\"]==result[\"actual\"]==admission[kind]==target[kind]==expected\n        assert sealed[\"result\"]==authority[\"raw_results\"][i] and sealed[\"start\"]==authority[\"raw_starts\"][i]\n        assert result[\"owner\"]==start[\"owner\"]==\"/root\"\n        assert result[\"intent\"]==start[\"intent\"]==authority[\"raw_intent\"]\n        assert result[\"manifest\"]==start[\"manifest\"]==authority[\"raw_manifest\"]\n        assert result[\"start\"]==authority[\"raw_starts\"][i] and result[\"status\"]==\"PASS_EXACT_ORIGINAL_RAW_IDENTITIES\"\n        assert result[\"base64_calls\"]==result[\"zlib_decodes\"]==sealed[\"base64_calls\"]==sealed[\"zlib_decodes\"]==1\n        assert start[\"decode_attempts\"]==1 and result[\"acceptance_claimed\"] is False\n        assert result[\"complete_source_text_equal\"]==(True if kind==\"source\" else None)\n        assert result[\"prior_member_decodes\"]==result[\"failed_or_blocked_decodes\"]==result[\"full_log_reads\"]==result[\"proof_invocations\"]==0\n        assert start[\"prior_member_decodes\"]==start[\"failed_or_blocked_decodes\"]==start[\"full_log_reads\"]==0\n        assert member[\"original_compact_record\"]==binding[\"record_bindings\"][kind][\"compact_record\"]\n        assert member[\"base64_ascii\"]==binding[\"record_bindings\"][kind][\"encoded_data_identity\"]\n        assert row[kind+\"_sha256\"]==target_receipt[kind+\"_sha256\"]==expected[\"sha256\"]\n        assert row[kind+\"_bytes\"]==expected[\"bytes\"] and target_receipt[kind]==gate+\"payload/\"+row[kind]\n        assert row[kind+\"_input_path\"]==\"accepted_inputs/\"+row[kind] and contract[kind]==row[kind]\n    assert row[\"raw_authority\"][\"seal\"]==authority[\"raw_seal\"]\n    assert row[\"raw_authority\"][\"canonical_admission\"]==authority[\"root_admission\"]\n    assert row[\"raw_authority\"][\"canonical_index\"]==authority[\"canonical_index\"]\n    assert row[\"raw_authority\"][\"original_raw_manifest\"]==authority[\"raw_manifest\"]\n    assert row[\"raw_authority\"][\"raw_decodes_by_preparer\"]==0\n    assert source_peer[\"source\"]==row[\"current_source_binding\"][\"source\"]==binding[\"record_bindings\"][\"source\"][\"raw\"]\n    assert contract[\"source_blob\"]==row[\"source_blob\"]==binding[\"record_bindings\"][\"source\"][\"raw\"][\"blob\"]\n    assert contract[\"source_sha256\"]==row[\"source_sha256\"] and contract[\"source_bytes\"]==row[\"source_bytes\"]\n    assert row[\"object_git_blob_sha1_computed\"]==binding[\"record_bindings\"][\"object\"][\"raw\"][\"blob\"]\n    assert row[\"source_bytes\"]+row[\"object_bytes\"]==binding[\"raw_source_object_bytes\"]==1635967\n    assert row[\"imports\"]==admission[\"imports\"]==[\"P196.Actual196TenNineSixIncomingModes\"]\n    direct_bindings=target[\"complete_accepted_direct_parent_bindings\"]\n    assert direct_bindings==eligible[\"full_original_accepted_direct_parents\"] and len(direct_bindings)==1\n    assert row[\"direct_import_bindings\"]==binding[\"direct_import_bindings\"] and len(row[\"direct_import_bindings\"])==1\n    for direct,locator in zip(direct_bindings,row[\"direct_import_bindings\"]):\n        dependency=direct[\"module\"];prior=previous_metadata[\"modules\"][dependency]\n        assert locator[\"module\"]==dependency and direct[\"complete_accepted_record\"]==prior\n        assert direct[\"accepted_rebuild\"] is False and locator[\"accepted_rebuild\"] is False\n        assert locator[\"same_run_predecessor\"] is False\n        assert locator[\"complete_metadata_record_location\"]=={\"document\":authority[\"original_input_metadata\"],\"path\":[\"modules\",dependency]}\n        assert locator[\"complete_original_binding_location\"]=={\"document\":authority[\"complete_target_bindings\"],\n            \"path\":[\"full_completed_pair\",\"complete_accepted_direct_parent_bindings\",0]}\n        for kind in (\"source\",\"object\"):\n            observed=direct[\"full_original_observation\"][kind]\n            assert observed[\"expected_sha256\"]==prior[kind+\"_sha256\"]\n            assert observed[\"input_path\"]==base+prior[kind+\"_input_path\"]\n            assert observed[\"payload_path\"]==gate+\"payload/\"+prior[kind]\n            for snapshot in (\"original\",\"payload\"):\n                assert observed[snapshot][\"sha256\"]==prior[kind+\"_sha256\"]\n                assert observed[snapshot][\"bytes\"]==prior[kind+\"_bytes\"] and observed[snapshot][\"mode\"]==292\n        gate_object=direct[\"object_gate_observation\"]\n        assert gate_object[\"sha256\"]==prior[\"object_sha256\"] and gate_object[\"bytes\"]==prior[\"object_bytes\"]\n        assert gate_object[\"mode\"]==292 and gate_object[\"role\"]==\"ACCEPTED_INPUT\" and gate_object[\"type\"]==\"regular\"\n        assert gate_object[\"report_bytes_exported\"] is False and gate_object[\"preserved_in_original_artifact\"] is True\n    return target\n\n\ndef collect_historical_members(manifest,registry,get):\n    baseline=manifest[\"baseline188\"]\n    previous_manifest=read_core26_previous_manifest(baseline,get)\n    previous_registry=json.loads(get(baseline[\"registry\"]))\n    previous_metadata=json.loads(get(baseline[\"module_map\"]))\n    previous_review=json.loads(get(baseline[\"complete_independent_hydration_review\"]))\n    previous_transport_peer=json.loads(get(baseline[\"current_transport_review\"]))\n    metadata=json.loads(get(manifest[\"module_map\"]))\n    union_peer=json.loads(get(manifest[\"independent_input_union_review\"]))\n    union_Root=json.loads(get(manifest[\"current_input_union_root_binding\"]))\n    authority=manifest[\"core26_original_authority\"]\n    admission=json.loads(get(authority[\"root_admission\"]))\n    canonical_index=json.loads(get(authority[\"canonical_index\"]))\n    owned=json.loads(get(authority[\"owned_registry\"]))\n    review=json.loads(get(authority[\"metadata_review\"]))\n    eligibility=json.loads(get(authority[\"eligibility\"]))\n    target_bindings=json.loads(get(authority[\"complete_target_bindings\"]))\n    source_peer=json.loads(get(authority[\"current_source_peer\"]))\n    raw=json.loads(get(authority[\"raw_seal\"]))\n    raw_intent=json.loads(get(authority[\"raw_intent\"]))\n    raw_manifest=json.loads(get(authority[\"raw_manifest\"]))\n    raw_starts=[json.loads(get(pin)) for pin in authority[\"raw_starts\"]]\n    raw_results=[json.loads(get(pin)) for pin in authority[\"raw_results\"]]\n    target_receipt=json.loads(get(authority[\"target_receipt\"]))\n    copied,original,original_text,copied_text,transport=read_core26_original_packets(authority,get)\n    assert all(baseline[k] is True for k in (\"all188_registry_module_records_and_order_preserved\",\n        \"all636_fetch_identities_and_order_preserved\",\"all_fifty_two_original_pair_bindings_preserved\"))\n    assert previous_review[\"reviewer\"]==\"/root\"\n    assert previous_review[\"status\"]==\"COMPLETE_PASS297_SOURCE_API_MANIFEST_ORIGINAL_AUTHORITY_NO_EXECUTION\"\n    assert previous_review[\"counts\"]=={\"DATA\":285,\"source_API_scope\":12,\"total\":297,\"failed\":0}\n    assert previous_review[\"current_helper\"]==baseline[\"source_before_transport_repair\"]\n    assert previous_review[\"current_manifest\"][\"logical\"]==baseline[\"manifest\"]\n    assert previous_review[\"current_manifest\"][\"transport\"]==baseline[\"manifest_transport\"][\"transport\"]\n    assert previous_review[\"current_manifest\"][\"parts\"]==baseline[\"manifest_transport\"][\"parts\"]\n    assert previous_transport_peer[\"reviewer\"]==\"/root\"\n    assert previous_transport_peer[\"status\"]==\"COMPLETE_INDEPENDENT_TRANSPORT_PASS339_FRESH_INTEGRATION_AND_PYTHON_EXECUTION_PENDING\"\n    assert previous_transport_peer[\"counts\"][\"total\"]==339 and previous_transport_peer[\"counts\"][\"failed\"]==0\n    assert previous_transport_peer[\"source\"]==baseline[\"helper\"]\n    assert previous_transport_peer[\"original_source\"]==baseline[\"source_before_transport_repair\"]\n    assert previous_transport_peer[\"complete_current_API\"]==baseline[\"complete_current_API\"]\n    assert previous_transport_peer[\"complete_current_caller\"]==baseline[\"complete_current_caller\"]\n    assert previous_manifest[\"schema\"]==\"p196.actual196-eleven-core188.restoration-manifest.v1\"\n    assert pin_identity158(previous_manifest[\"registry\"])==baseline[\"registry\"]\n    assert previous_manifest[\"module_map\"]==baseline[\"module_map\"]\n    assert previous_manifest[\"input_pairs\"]==188 and previous_manifest[\"input_members\"]==376\n    assert previous_manifest[\"input_raw_bytes\"]==142252979\n    assert previous_manifest[\"fetch_catalog\"]==manifest[\"fetch_catalog\"][:636]\n    assert previous_manifest[\"added_original_pairs\"]==manifest[\"added_original_pairs\"][:52]\n    for field in (\"base136\",\"actual6_catalog\",\"transport_policy\",\"requirements\",\"data_scope\"):\n        assert previous_manifest[field]==manifest[field]\n    assert previous_manifest[\"topological_order\"]==manifest[\"topological_order\"][:188]\n    assert previous_registry[\"schema\"]==\"P196_ACCEPTED_188_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert previous_registry[\"status\"]==\"ROOT_CANONICAL_PAIRS_UNION_AUTHOR_COMPLETE_PENDING_UNION_PEER\"\n    assert previous_registry[\"count\"]==len(previous_registry[\"pairs\"])==188\n    assert pin_identity158(registry[\"base188_registry\"])==pin_identity158(metadata[\"original188_registry\"])==baseline[\"registry\"]\n    assert pin_identity158(registry[\"base188_metadata\"])==pin_identity158(metadata[\"original188_metadata\"])==baseline[\"module_map\"]\n    assert registry[\"pairs\"][:188]==previous_registry[\"pairs\"]\n    assert registry[\"all188_original_records_and_order_unchanged\"] is True\n    assert metadata[\"all188_original_metadata_records_and_order_unchanged\"] is True\n    assert metadata[\"all296_prior_edges_and_order_unchanged\"] is True\n    assert list(metadata[\"modules\"])[:188]==list(previous_metadata[\"modules\"])\n    assert all(metadata[\"modules\"][name]==row for name,row in previous_metadata[\"modules\"].items())\n    assert metadata[\"accepted_project_edges\"][:296]==previous_metadata[\"accepted_project_edges\"]\n    assert metadata[\"schema\"]==\"P196_ACCEPTED_189_COMPLETE_MODULE_METADATA_V1\"\n    assert registry[\"schema\"]==\"P196_ACCEPTED_189_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert metadata[\"status\"]==\"ROOT_CANONICAL_ORIGINAL_METADATA_RESTORATION_ONLY_UNION_PEER_PENDING\"\n    assert registry[\"status\"]==\"ROOT_CANONICAL_PAIRS_UNION_AUTHOR_COMPLETE_PENDING_UNION_PEER\"\n    assert metadata[\"registry\"]==pin_identity158(manifest[\"registry\"])\n    assert metadata[\"counts\"]=={\"pairs\":189,\"members\":378,\"raw_member_bytes\":143888946,\n        \"source_bytes\":2346922,\"object_bytes\":141542024,\"base_pairs\":188,\"base_members\":376,\n        \"base_raw_bytes\":142252979,\"added_pairs\":1,\"added_members\":2,\"added_raw_bytes\":1635967,\n        \"accepted_project_edges\":297}\n    assert authority[\"original_input_registry\"]==baseline[\"registry\"]\n    assert authority[\"original_input_metadata\"]==baseline[\"module_map\"]\n    assert pin_identity158(registry[\"original_admission\"])==pin_identity158(metadata[\"original_admission\"])==authority[\"root_admission\"]\n    assert pin_identity158(registry[\"original_canonical_index\"])==pin_identity158(metadata[\"original_canonical_index\"])==authority[\"canonical_index\"]\n    assert pin_identity158(registry[\"original_owned_registry\"])==pin_identity158(metadata[\"original_owned_registry\"])==authority[\"owned_registry\"]\n    assert pin_identity158(registry[\"independent_original_review\"])==pin_identity158(metadata[\"independent_original_review\"])==authority[\"metadata_review\"]\n    assert pin_identity158(registry[\"original_raw_authority\"])==pin_identity158(metadata[\"original_raw_authority\"])==authority[\"raw_seal\"]\n    assert pin_identity158(metadata[\"original_encoded_prefix\"])==authority[\"original_prefix\"]\n    assert pin_identity158(metadata[\"original_encoded_copy_authority\"])==authority[\"encoded_copy\"]\n    assert pin_identity158(metadata[\"original_encoded_bounded_transport\"])==authority[\"bounded_transport\"]\n    assert registry[\"frozen_Core26_inputs_changed\"] is False and metadata[\"frozen_Core26_inputs_changed\"] is False\n    assert registry[\"original_Core26_rerun\"] is False\n    assert registry[\"source_batch_parent\"]==metadata[\"source_batch_parent\"]==authority[\"terminal_report\"]\n    assert registry[\"new_proof_admissions\"]==metadata[\"new_proof_admissions\"]==0\n    assert registry[\"root_prior_admissions_materialized\"]==metadata[\"root_prior_admissions_materialized\"]==1\n    assert registry[\"raw_objects_decoded\"]==metadata[\"raw_objects_decoded\"]==0\n    assert registry[\"accepted_rebuilds\"]==metadata[\"accepted_proofs_rebuilt\"]==0\n    assert registry[\"activation\"] is False and metadata[\"activation\"] is False\n    union_assertions=manifest[\"current189_closed_union_authority_assertions\"]\n    assert union_peer[\"reviewer\"]==union_assertions[\"actual_independent_reviewer\"]\n    assert union_peer[\"counts\"][\"failed\"]==0 and union_Root[\"owner\"]==\"/root\"\n    assert union_assertions[\"separate_final_adoption_owner\"]==\"/root\"\n    assert union_assertions[\"review\"]==manifest[\"independent_input_union_review\"]\n    assert union_assertions[\"Root_adoption\"]==manifest[\"current_input_union_root_binding\"]\n    assert union_assertions[\"current_registry\"]==pin_identity158(manifest[\"registry\"])\n    assert union_assertions[\"current_metadata\"]==manifest[\"module_map\"]\n    assert union_assertions[\"counts\"]=={\"pairs\":189,\"members\":378,\"raw_member_bytes\":143888946}\n    for label,document in ((\"review\",union_peer),(\"Root_adoption\",union_Root)):\n        assertions=union_assertions[label+\"_complete_required_field_assertions\"]\n        assert type(assertions) is list and len(assertions)>=8\n        for assertion in assertions:\n            value=document\n            assert type(assertion[\"path\"]) is list and len(assertion[\"path\"])>0\n            for key in assertion[\"path\"]:\n                value=value[key]\n            assert value==assertion[\"expected\"]\n    added=manifest[\"added_original_pairs\"][52:]\n    assert len(manifest[\"added_original_pairs\"])==53 and len(added)==1\n    names=[binding[\"module\"] for binding in added]\n    assert names==registry[\"only_added_modules\"]==metadata[\"only_added_modules\"]==authority[\"modules\"]\n    assert names==[admission[\"module\"]]==[\"P196.Actual196TenNineSixGrowingMode\"]\n    assert registry[\"pairs\"][188:]==[binding[\"registry_pair\"] for binding in added]\n    assert list(metadata[\"modules\"])[188:]==names\n    assert manifest[\"topological_order\"]==metadata[\"topological_order\"]==[pair[\"module\"] for pair in registry[\"pairs\"]]\n    assert authority[\"complete_pairs\"]==1 and authority[\"printed_endpoints\"]==20 and authority[\"raw_member_bytes\"]==1635967\n    assert authority[\"creation_time_pending_labels_are_historical\"] is True\n    assert authority[\"raw_objects_redecoded_by_preparer\"]==0 and authority[\"original188_execution_scope_unchanged\"] is True\n    assert authority[\"whole_conclusion\"]==\"failure\" and authority[\"original_prefix_direct_runtime_fetch\"] is True\n    paths={binding[\"record_bindings\"][kind][\"original_path\"] for binding in added for kind in (\"source\",\"object\")}\n    assert len(paths)==2 and set(copied[\"files\"])==paths\n    bodies,pins,base_expected,fingerprints,archive_evidence,original_verification=collect_previous188_members(previous_manifest,previous_registry,get)\n    assert len(bodies)==len(pins)==len(base_expected)==376 and len(original_verification)==52\n    assert sum(map(len,bodies.values()))==142252979\n    module_bindings,expected=registry_members(registry,INPUT_PAIRS)\n    assert len(expected)==INPUT_MEMBERS and set(base_expected)<=set(expected)\n    assert all(expected[rel]==value for rel,value in base_expected.items())\n    for binding in added:\n        name=binding[\"module\"];row=metadata[\"modules\"][name]\n        assert binding[\"accepted_metadata_record\"]==row\n        target=validate_core26_original_authority(binding,row,admission,canonical_index,owned,review,eligibility,\n            target_bindings,source_peer,raw,raw_intent,raw_manifest,raw_starts,raw_results,target_receipt,\n            previous_metadata,authority)\n        pair=original[\"captured_complete_pairs\"][0]\n        assert binding[\"original_complete_pair\"]==target[\"full_original_prefix_pair\"]==pair\n        assert pair[\"module\"]==name and pair[\"index\"]==0\n        assert pair[\"endpoints\"]==row[\"endpoints\"] and pair[\"axioms\"]==row[\"axioms\"]\n        assert pair[\"receipt_sha256\"]==authority[\"target_receipt\"][\"sha256\"]\n        assert pair[\"source_sha256\"]==row[\"source_sha256\"] and pair[\"object_sha256\"]==row[\"object_sha256\"]\n        receipt_record=original[\"files\"][pair[\"receipt_path\"]]\n        assert receipt_record[\"sha256\"]==pair[\"receipt_sha256\"] and receipt_record[\"bytes\"]==authority[\"target_receipt\"][\"bytes\"]\n        assert len(pair[\"stages\"])==3\n        for stage,evidence in zip(pair[\"stages\"],target[\"complete_original_stage_bindings\"]):\n            assert stage==evidence[\"prefix_stage_record\"] and stage[\"exit_code\"]==0\n            for extension,key in ((\"json\",\"receipt_pin\"),(\"log\",\"log_pin\")):\n                saved=original[\"files\"][\"gate/\"+stage[\"name\"]+\".\"+extension]\n                assert saved[\"sha256\"]==evidence[key][\"sha256\"] and saved[\"bytes\"]==evidence[key][\"bytes\"]\n        original_utf16=original_text.encode(\"utf-16-le\");copied_utf16=copied_text.encode(\"utf-16-le\")\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            selected=binding[\"record_bindings\"][kind]\n            rel=prefix+name.replace(\".\",\"/\")+suffix;safe(rel)\n            assert selected[\"destination\"]==row[kind]==rel\n            assert selected[\"original_path\"]==pair[kind+\"_path\"]==\"gate/payload/\"+rel\n            assert selected[\"raw_decodes_by_preparer\"]==0 and binding[\"preparation_raw_decode\"] is False\n            path=selected[\"original_path\"];encoded=copied[\"files\"][path]\n            assert encoded==original[\"files\"][path]\n            assert encoded[\"bytes\"]==selected[\"raw\"][\"bytes\"] and encoded[\"sha256\"]==selected[\"raw\"][\"sha256\"]\n            assert encoded[\"encoding\"]==selected[\"encoding\"]==\"zlib+base64\"\n            assert type(encoded[\"data\"]) is str and len(encoded[\"data\"])==selected[\"encoded_characters\"]\n            check_pin(encoded[\"data\"].encode(\"ascii\"),selected[\"encoded_data_identity\"])\n            check_pin(json.dumps(encoded,ensure_ascii=False,separators=(\",\",\":\")).encode(\"utf-8\"),selected[\"compact_record\"])\n            lo=selected[\"original_record_start_utf16\"];hi=selected[\"original_record_end_utf16\"]\n            assert type(lo) is type(hi) is int and 0<=lo<hi<=len(original_utf16)//2\n            exact=original_utf16[2*lo:2*hi].decode(\"utf-16-le\")\n            check_pin(exact.encode(\"utf-8\"),selected[\"exact_original_record\"])\n            assert json.loads(exact)==encoded\n            clo=selected[\"copy_record_start_utf16\"];chi=selected[\"copy_record_end_utf16\"]\n            assert type(clo) is type(chi) is int and 0<=clo<chi<=len(copied_utf16)//2\n            assert copied_utf16[2*clo:2*chi].decode(\"utf-16-le\")==exact\n            locator=next(x for x in transport[\"exact_original_member_locators\"] if x[\"member_kind\"]==kind)\n            assert locator==selected[\"complete_original_locator\"] and locator in eligibility[\"eligible_members\"]\n            body=check_pin(bounded_decode(encoded,\"zlib+base64\"),selected[\"raw\"])\n            assert expected[rel]==(name,kind,digest(body)) and rel not in bodies and rel not in pins\n            assert row[kind+\"_sha256\"]==digest(body) and row[kind+\"_bytes\"]==len(body)\n            bodies[rel]=body;pins[rel]=selected[\"raw\"]\n        assert sum(len(bodies[binding[\"record_bindings\"][kind][\"destination\"]]) for kind in (\"source\",\"object\"))==1635967\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==binding[\"imports\"]==row[\"imports\"]\n        original_verification.append({\"module\":name,\"original_admission\":authority[\"root_admission\"],\n            \"original_canonical_index\":authority[\"canonical_index\"],\"original_complete_prefix\":authority[\"original_prefix\"],\n            \"original_complete_pair\":pair,\"original_raw_authority\":authority[\"raw_seal\"],\n            \"original_metadata_review\":authority[\"metadata_review\"],\"original_target_receipt\":authority[\"target_receipt\"],\n            \"raw_source_object_bytes\":1635967,\"both_original_raw_identities_verified\":True,\n            \"encoded_record_streams_preserved\":True,\"original_overall_run_conclusion\":\"failure\",\"original_accepted_input_pairs\":188,\n            \"historical_current_source_peer_strict_pending_label_preserved\":True,\n            \"canonical_object_standalone_publication_claimed\":False,\n            \"new_compilation_or_replay\":False,\"new_admission\":False})\n    assert set(bodies)==set(pins)==set(expected) and len(bodies)==INPUT_MEMBERS\n    assert sum(map(len,bodies.values()))==TOTAL_RAW_MEMBER_BYTES<=MAX_DECODED_BYTES\n    assert len(original_verification)==53\n    modules=metadata[\"modules\"];names=manifest[\"topological_order\"];position={name:i for i,name in enumerate(names)}\n    assert len(modules)==len(position)==INPUT_PAIRS and set(modules)==set(module_bindings)\n    edges=[]\n    for name in names:\n        row=modules[name];pair=module_bindings[name]\n        for kind,prefix,suffix in ((\"source\",\"sources/\",\".lean\"),(\"object\",\"lib/\",\".olean\")):\n            rel=prefix+name.replace(\".\",\"/\")+suffix\n            assert row[kind]==rel and row[kind+\"_input_path\"]==\"accepted_inputs/\"+rel\n            assert row[kind+\"_sha256\"]==pair[kind+\"_sha256\"]==digest(bodies[rel])\n            assert row[kind+\"_bytes\"]==len(bodies[rel])\n        assert row[\"new_compilation\"] is False\n        imports=re.findall(r\"^import\\s+([A-Za-z0-9_.]+)\\s*$\",bodies[row[\"source\"]].decode(\"utf-8\"),re.MULTILINE)\n        assert imports==row[\"imports\"]\n        for dependency in imports:\n            assert dependency==\"Std\" or dependency in position\n            if dependency!=\"Std\":\n                assert position[dependency]<position[name]\n                edges.append({\"from\":name,\"to\":dependency})\n    assert len(edges)==manifest[\"accepted_project_edges\"]==297 and edges==metadata[\"accepted_project_edges\"]\n    assert sum(row[\"source_bytes\"] for row in modules.values())==manifest[\"input_source_bytes\"]==2346922\n    assert sum(row[\"object_bytes\"] for row in modules.values())==manifest[\"input_object_bytes\"]==141542024\n    return bodies,pins,expected,fingerprints,archive_evidence,original_verification\n\n\ndef hydrate(manifest_path,registry_path,destination,receipt_path):\n    \"\"\"Validate the fixed189 accepted union before creating378 fresh readonly files.\"\"\"\n    if not __debug__:\n        raise RuntimeError(\"Assertions must remain enabled\")\n    destination=fresh_path(destination)\n    receipt_path=fresh_path(receipt_path)\n    assert destination!=receipt_path and destination not in receipt_path.parents\n    assert receipt_path not in destination.parents\n    manifest_path=Path(manifest_path).absolute()\n    registry_path=Path(registry_path).absolute()\n    for control in (manifest_path,registry_path):\n        assert control!=destination and destination not in control.parents\n        assert control!=receipt_path\n    mb,manifest_identity=read_control(manifest_path,MANIFEST_SHA,MANIFEST_BYTES)\n    rb,registry_identity=read_control(registry_path,REGISTRY_SHA,REGISTRY_BYTES)\n    assert len(mb)==MANIFEST_BYTES and len(rb)==REGISTRY_BYTES\n    assert git_blob(mb)==MANIFEST_BLOB and git_blob(rb)==REGISTRY_BLOB\n    assert manifest_identity[3]==registry_identity[3]==0o444\n    manifest=json.loads(mb);registry=json.loads(rb)\n    assert manifest[\"schema\"]==\"p196.actual196-eleven-core189.restoration-manifest.v1\"\n    assert manifest[\"status\"]==\"DATA_ONLY_EXACT_EXISTING_ACCEPTED_UNION_NO_REBUILD\"\n    assert registry[\"schema\"]==\"P196_ACCEPTED_189_ORIGINAL_PAIR_REGISTRY_V1\"\n    assert registry[\"status\"]==\"ROOT_CANONICAL_PAIRS_UNION_AUTHOR_COMPLETE_PENDING_UNION_PEER\"\n    assert manifest[\"repository\"]==REPOSITORY and manifest[\"toolchain\"]==TOOLCHAIN\n    assert manifest[\"input_pairs\"]==INPUT_PAIRS and manifest[\"input_members\"]==INPUT_MEMBERS\n    assert manifest[\"input_raw_bytes\"]==TOTAL_RAW_MEMBER_BYTES\n    assert manifest[\"hydration_invoked\"] is False\n    assert all(value is True for value in manifest[\"requirements\"].values())\n    assert manifest[\"data_scope\"][\"historical_keys_replayed\"] is False\n    assert all(value is True for key,value in manifest[\"data_scope\"].items()\n               if key!=\"historical_keys_replayed\")\n    assert manifest[\"transport_partition\"]=={\"existing_exporter04\":6,\"original_recovery01\":61,\"original_recovery02\":69,\"root_admitted_actual196_originals\":53}\n    assert manifest[\"registry\"][\"mode\"]==0o444\n    check_pin(rb,manifest[\"registry\"])\n    catalog=manifest[\"fetch_catalog\"]\n    allowed={git_identity(pin):pin for pin in catalog}\n    assert len(allowed)==len(catalog)==manifest[\"limits\"][\"exact_unique_fetch_blobs\"]==665\n    assert sum(pin[\"bytes\"] for pin in catalog)==MAX_TOTAL_FETCH_BYTES==manifest[\"limits\"][\"total_exact_fetch_bytes\"]\n    assert all(0<pin[\"bytes\"]<=MAX_FETCH_BYTES for pin in catalog)\n    cache={};fetched=[];fetched_bytes=0\n    transport={\"retry_deadline\":None,\"retry_count\":0,\"diagnostics\":[]}\n    def get(pin):\n        nonlocal fetched_bytes\n        key=git_identity(pin)\n        assert key in allowed\n        assert pin[\"bytes\"]==allowed[key][\"bytes\"] and pin[\"sha256\"]==allowed[key][\"sha256\"]\n        if key not in cache:\n            assert fetched_bytes+pin[\"bytes\"]<=MAX_TOTAL_FETCH_BYTES\n            cache[key]=fetch_blob(pin,transport)\n            fetched_bytes+=len(cache[key])\n            fetched.append({\"blob\":key,\"sha256\":pin[\"sha256\"],\"bytes\":len(cache[key])})\n        return check_pin(cache[key],pin)\n    bodies,pins,expected,fingerprints,archive_evidence,added_originals=collect_historical_members(manifest,registry,get)\n    assert set(cache)==set(allowed) and fetched_bytes==MAX_TOTAL_FETCH_BYTES\n    assert read_control(manifest_path,MANIFEST_SHA,MANIFEST_BYTES)==(mb,manifest_identity)\n    assert read_control(registry_path,REGISTRY_SHA,REGISTRY_BYTES)==(rb,registry_identity)\n    assert fresh_path(destination)==destination and fresh_path(receipt_path)==receipt_path\n    destination.mkdir(mode=0o700)\n    root_identity=destination.lstat()\n    assert stat.S_ISDIR(root_identity.st_mode) and not destination.is_symlink()\n    written={}\n    for rel in sorted(expected):\n        path=destination/safe(rel)\n        path.parent.mkdir(mode=0o700,parents=True,exist_ok=True)\n        assert destination in path.parents\n        written[rel]=exclusive_write(path,bodies[rel])\n    bindings,observed,total=input_inventory(destination,expected,pins)\n    assert observed==written\n    current_root=destination.lstat()\n    assert (current_root.st_dev,current_root.st_ino)==(root_identity.st_dev,root_identity.st_ino)\n    assert stat.S_ISDIR(current_root.st_mode) and not destination.is_symlink()\n    assert read_control(manifest_path,MANIFEST_SHA,MANIFEST_BYTES)==(mb,manifest_identity)\n    assert read_control(registry_path,REGISTRY_SHA,REGISTRY_BYTES)==(rb,registry_identity)\n    result={\"schema\":\"p196.actual196-eleven-core189.data-hydration-result.v1\",\n        \"status\":\"EXACT_EXISTING_ACCEPTED_UNION_RESTORED_NO_NEW_ADMISSION\",\n        \"manifest_sha256\":MANIFEST_SHA,\"registry_sha256\":REGISTRY_SHA,\n        \"dependency_pairs\":INPUT_PAIRS,\"members\":bindings,\"member_count\":INPUT_MEMBERS,\n        \"raw_member_bytes\":total,\"proof_invocations\":0,\"accepted_proof_rebuilds\":0,\n        \"acceptance_delta\":0,\"new_mathematical_verification\":False,\"project_code_invoked\":False,\n        \"historical_project_edges\":226,\"accepted_project_edges\":297,\"restoration_partition\":manifest[\"transport_partition\"],\n        \"historical_source_null_size_and_trace_metadata_unchanged\":True,\n        \"exporter04_original_fingerprint_checks\":fingerprints,\n        \"archive_original_verification\":archive_evidence,\n        \"added_original_verification\":added_originals,\"added_original_pairs\":53,\"added_original_members\":106,\n        \"original136_records_and_transport_unchanged\":True,\n        \"archive_source_object_parts_validated\":261,\"archive_source_object_members_validated\":260,\n        \"trace_validation_scope\":\"Six exporter04 traces validated in memory; archive traces remain original receipt metadata and are not restored.\",\n        \"original39_authority\":manifest[\"base136\"][\"original39_restoration_map\"],\n        \"original39_root_terminal_binding\":manifest[\"base136\"][\"original39_root_terminal_binding\"],\n        \"fetched_blobs\":fetched,\"fetched_raw_bytes\":fetched_bytes,\n        \"input_controls_unchanged_before_after\":True,\n        \"final_exact_inventory_and_readonly_modes_checked\":True,\n        \"materialization\":\"378_fresh_distinct_readonly_files_from_immutable_original_bytes\",\n        \"original_files_modified\":False,\"hardlinks_or_original_inodes_claimed\":False,\n        \"standalone_raw_object_git_publication_claimed\":False,\n        \"prior_failed_exports_or_mathematical_statuses_changed\":False,\n        \"global_cap_or_causal_registry_admission_claimed\":False,\n        \"transport_policy\":\"SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_OR_MALFORMED_SUCCESSFUL_ENVELOPE\",\n        \"transport_retry_elapsed_budget_seconds\":300,\"transport_maximum_retries\":3,\n        \"transport_retries_started\":transport[\"retry_count\"],\n        \"transport_diagnostics\":transport[\"diagnostics\"]}\n    assert 0<=transport[\"retry_count\"]<=3 and len(transport[\"diagnostics\"])<=4\n    receipt=json_bytes(result)\n    exclusive_write(receipt_path,receipt)\n    final_bindings,final_identities,final_total=input_inventory(destination,expected,pins)\n    assert final_bindings==bindings and final_identities==written and final_total==total\n    assert read_control(manifest_path,MANIFEST_SHA,MANIFEST_BYTES)==(mb,manifest_identity)\n    assert read_control(registry_path,REGISTRY_SHA,REGISTRY_BYTES)==(rb,registry_identity)\n    return result\n"
    },
    {
      "path": [
        "exposed_hydrator",
        "complete_API"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "93499a3fb6a378c5b0e490db1f4be9488f23848f",
        "sha256": "bc8428491dee6f34e7391b4ff19241a9c27d8d93feab048aa524c36084f72a80",
        "bytes": 1933788
      }
    },
    {
      "path": [
        "exposed_hydrator",
        "actual_peer"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "b276835cf6fbe642f2bb707947c4c3d948ada694",
        "sha256": "79de0b3cd13fbced0295961efbdf499f4ec9934204fa6742d987f68bd9eef385",
        "bytes": 27294
      }
    },
    {
      "path": [
        "exposed_hydrator",
        "separate_Root_adoption"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "437d31ba0297c66b3180739c8db95b8cdfde2581",
        "sha256": "8af538e5cd4d04291b011f2009420a5fa254517ed10d7c7c3ae8a12b4405ecc2",
        "bytes": 7419
      }
    },
    {
      "path": [
        "exposed_hydrator",
        "API"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "signature": "hydrate(manifest_path,registry_path,destination,receipt_path)",
        "call_arguments": [
          "manifest_path",
          "registry_path",
          "destination",
          "receipt_path"
        ],
        "receipt_ordered_fields": [
          "schema",
          "status",
          "manifest_sha256",
          "registry_sha256",
          "dependency_pairs",
          "members",
          "member_count",
          "raw_member_bytes",
          "proof_invocations",
          "accepted_proof_rebuilds",
          "acceptance_delta",
          "new_mathematical_verification",
          "project_code_invoked",
          "historical_project_edges",
          "accepted_project_edges",
          "restoration_partition",
          "historical_source_null_size_and_trace_metadata_unchanged",
          "exporter04_original_fingerprint_checks",
          "archive_original_verification",
          "added_original_verification",
          "added_original_pairs",
          "added_original_members",
          "original136_records_and_transport_unchanged",
          "archive_source_object_parts_validated",
          "archive_source_object_members_validated",
          "trace_validation_scope",
          "original39_authority",
          "original39_root_terminal_binding",
          "fetched_blobs",
          "fetched_raw_bytes",
          "input_controls_unchanged_before_after",
          "final_exact_inventory_and_readonly_modes_checked",
          "materialization",
          "original_files_modified",
          "hardlinks_or_original_inodes_claimed",
          "standalone_raw_object_git_publication_claimed",
          "prior_failed_exports_or_mathematical_statuses_changed",
          "global_cap_or_causal_registry_admission_claimed",
          "transport_policy",
          "transport_retry_elapsed_budget_seconds",
          "transport_maximum_retries",
          "transport_retries_started",
          "transport_diagnostics"
        ],
        "helper_filename": "hydrate_actual196_history189.py",
        "manifest_filename": "actual196_history189_manifest.json",
        "manifest_schema": "p196.actual196-eleven-core189.restoration-manifest.v1",
        "result_schema": "p196.actual196-eleven-core189.data-hydration-result.v1",
        "returned_fetch_fields": [
          "fetched_blobs",
          "fetched_raw_bytes"
        ],
        "fetched_unique_blobs_is_derived_not_a_receipt_field": true,
        "complete_manifest_dictionary_required": true,
        "local_manifest_file_required_complete_UTF8": true,
        "manifest_transport": {
          "logical": {
            "blob": "0c291ef3c3870d3f772a2a4b198b15b29e36b1be",
            "sha256": "34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805",
            "bytes": 3288581
          },
          "storage": "TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB",
          "transport": {
            "blob": "8dcaffd63a1674253cd794b68c8affa9173b40df",
            "sha256": "217ed1c7df0f3809f33a19dfc143d930372173f9be1b1174766824075fcbf437",
            "bytes": 1707
          },
          "parts": [
            {
              "index": 0,
              "start_utf16": 0,
              "end_utf16": 1199939,
              "pin": {
                "blob": "1c2910748210adaa2e9356541f3303cc2122746a",
                "sha256": "1a639fafaa15246b00edca594c8f8edc5727cec3664b5d505bdfe64f7f05de73",
                "bytes": 1200000
              }
            },
            {
              "index": 1,
              "start_utf16": 1199939,
              "end_utf16": 2398855,
              "pin": {
                "blob": "ea0734baf1828ccbf6e6855650fc40c8835eb32f",
                "sha256": "c28f8b544a84cc3ecd4c0c358990fe63de9cf0b71b0115903bf891fa1440da14",
                "bytes": 1200000
              }
            },
            {
              "index": 2,
              "start_utf16": 2398855,
              "end_utf16": 3286448,
              "pin": {
                "blob": "3e3e2b11ea20682cbbf8465de9fdef13194e5029",
                "sha256": "891e5d2653baac595e4c89d3e8bf4941371bb418ed6a17e8a8f187d6d76f5ead",
                "bytes": 888581
              }
            }
          ]
        },
        "returned_transport_policy": "SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_OR_MALFORMED_SUCCESSFUL_ENVELOPE"
      }
    },
    {
      "path": [
        "required_complete_outer_contract",
        "schema"
      ],
      "before_exists": true,
      "before": "p196.hosted-actual196-eleven-core26.wrapper-pins.v1",
      "after_exists": true,
      "after": "p196.hosted-actual196-eleven-core27.wrapper-pins.v1"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "branch"
      ],
      "before_exists": true,
      "before": "research/2fda-hosted-actual196-eleven-core26",
      "after_exists": true,
      "after": "research/2fda-hosted-actual196-eleven-core27"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "dependency_pairs"
      ],
      "before_exists": true,
      "before": 188,
      "after_exists": true,
      "after": 189
    },
    {
      "path": [
        "required_complete_outer_contract",
        "groups",
        "core",
        0
      ],
      "before_exists": true,
      "before": 21,
      "after_exists": true,
      "after": 20
    },
    {
      "path": [
        "required_complete_outer_contract",
        "groups",
        "core",
        1
      ],
      "before_exists": true,
      "before": 220,
      "after_exists": true,
      "after": 200
    },
    {
      "path": [
        "required_complete_outer_contract",
        "new_targets"
      ],
      "before_exists": true,
      "before": 21,
      "after_exists": true,
      "after": 20
    },
    {
      "path": [
        "required_complete_outer_contract",
        "endpoint_symbols"
      ],
      "before_exists": true,
      "before": 220,
      "after_exists": true,
      "after": 200
    },
    {
      "path": [
        "required_complete_outer_contract",
        "target_source_bytes"
      ],
      "before_exists": true,
      "before": 514456,
      "after_exists": true,
      "after": 485042
    },
    {
      "path": [
        "required_complete_outer_contract",
        "controller_sha256"
      ],
      "before_exists": true,
      "before": "f2e8e4cf4e85f42c3859776a35f03a5d5a3baa51d2508fbf53560bfccd5356cb",
      "after_exists": true,
      "after": "1ed5a662f24a6211713a8a2d05b080481ac349ca834da964932dacbf20846d37"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "registry_sha256"
      ],
      "before_exists": true,
      "before": "673afd502164c9d5d36c4c17c754951e63db4efe0df32b61a1922fa75784d91c",
      "after_exists": true,
      "after": "3fa757243145a3f8a50a4c951320270af8d2ca1f84998a61261a0ba474589a76"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "bootstrap_sha256"
      ],
      "before_exists": true,
      "before": "0dfb8fbfc2c275f7bcd9419677b47476f524141cc5152b67969aaf906f44065e",
      "after_exists": true,
      "after": "577b941b3d5f6f6f10380443572e685e4db19728fe315b9281ed5476deab1ebe"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "hydrator_sha256"
      ],
      "before_exists": true,
      "before": "61d797754ff78ac19cccefce23777998f514bd526cb576b0c6b041a5a3404571",
      "after_exists": true,
      "after": "3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "collector_sha256"
      ],
      "before_exists": true,
      "before": "c6ebdf4ef658bd0d9efc219046c0c748f1521a38a348ca0ee7d82a817d989efe",
      "after_exists": true,
      "after": "1f948789057af657317770a3f6489ff027137cc91953687d9b2bfd623dbe47a7"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "report_prefix"
      ],
      "before_exists": true,
      "before": "reports/research/TwoFdaActual196ElevenCore26",
      "after_exists": true,
      "after": "reports/research/TwoFdaActual196ElevenCore27"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_manifest",
        "blob"
      ],
      "before_exists": true,
      "before": "ec28b9d92df6c2f8418459223116ce473ef83e4f",
      "after_exists": true,
      "after": "0c291ef3c3870d3f772a2a4b198b15b29e36b1be"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_manifest",
        "sha256"
      ],
      "before_exists": true,
      "before": "29384f3baae25895f140ca193fa8afc60f5769344e9d84f3c277bed88ee3b622",
      "after_exists": true,
      "after": "34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_manifest",
        "bytes"
      ],
      "before_exists": true,
      "before": 3017457,
      "after_exists": true,
      "after": 3288581
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_manifest_transport",
        "blob"
      ],
      "before_exists": true,
      "before": "dcf10132d99ce665070fcabb4741892bda581353",
      "after_exists": true,
      "after": "8dcaffd63a1674253cd794b68c8affa9173b40df"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_manifest_transport",
        "sha256"
      ],
      "before_exists": true,
      "before": "7f9d345c1d5a8c161cbf88f4810ae9719cd9af7fd28b8a6a699e8ae2f03dccbd",
      "after_exists": true,
      "after": "217ed1c7df0f3809f33a19dfc143d930372173f9be1b1174766824075fcbf437"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_manifest_transport",
        "bytes"
      ],
      "before_exists": true,
      "before": 1708,
      "after_exists": true,
      "after": 1707
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_helper",
        "blob"
      ],
      "before_exists": true,
      "before": "ece92ad849a660d0550ff9a92fd66fb0af1dbc69",
      "after_exists": true,
      "after": "588cdf231f5d1a40d09224c5d64fa790b183ac43"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_helper",
        "sha256"
      ],
      "before_exists": true,
      "before": "61d797754ff78ac19cccefce23777998f514bd526cb576b0c6b041a5a3404571",
      "after_exists": true,
      "after": "3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_helper",
        "bytes"
      ],
      "before_exists": true,
      "before": 534638,
      "after_exists": true,
      "after": 577736
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_tests",
        "blob"
      ],
      "before_exists": true,
      "before": "48441d5ae78483119cc0bda87e04b905f249bba3",
      "after_exists": true,
      "after": "c11460d97eae881816f378e2691acf26e86a1d9e"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_tests",
        "sha256"
      ],
      "before_exists": true,
      "before": "547db0c5c73856d5ab5c2432633099244e342b8d75e8bc9d8b2386e200ed9455",
      "after_exists": true,
      "after": "f84274623672d09ebb1ac2122b134acea5700c66658070dd6e583a73c43b4952"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract",
        "source",
        "blob"
      ],
      "before_exists": true,
      "before": "48441d5ae78483119cc0bda87e04b905f249bba3",
      "after_exists": true,
      "after": "c11460d97eae881816f378e2691acf26e86a1d9e"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract",
        "source",
        "sha256"
      ],
      "before_exists": true,
      "before": "547db0c5c73856d5ab5c2432633099244e342b8d75e8bc9d8b2386e200ed9455",
      "after_exists": true,
      "after": "f84274623672d09ebb1ac2122b134acea5700c66658070dd6e583a73c43b4952"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract",
        "execution_status"
      ],
      "before_exists": true,
      "before": "REQUIRED_FUTURE_FRESH_WORKFLOW_NOT_EXECUTED_DURING_AUTHORING",
      "after_exists": true,
      "after": "REQUIRED_NEW_ORIGINAL_RUN_NOT_EXECUTED_DURING_AUTHORING"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract",
        "required_before"
      ],
      "before_exists": true,
      "before": "Real hydrate invocation in fresh Core26 bootstrap after readonly control copying and complete literal manifest assembly.",
      "after_exists": true,
      "after": "Real hydrate invocation in the fresh Core27 bootstrap after readonly control copying and complete literal manifest assembly."
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract",
        "required_result",
        "actual_helper",
        "blob"
      ],
      "before_exists": true,
      "before": "ece92ad849a660d0550ff9a92fd66fb0af1dbc69",
      "after_exists": true,
      "after": "588cdf231f5d1a40d09224c5d64fa790b183ac43"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract",
        "required_result",
        "actual_helper",
        "sha256"
      ],
      "before_exists": true,
      "before": "61d797754ff78ac19cccefce23777998f514bd526cb576b0c6b041a5a3404571",
      "after_exists": true,
      "after": "3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract",
        "required_result",
        "actual_helper",
        "bytes"
      ],
      "before_exists": true,
      "before": 534638,
      "after_exists": true,
      "after": 577736
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract",
        "original_fixture_schema_and_benign_labels_are_preserved"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract",
        "baseline_twelve_case_bodies_unchanged"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract",
        "baseline_fixture"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "48441d5ae78483119cc0bda87e04b905f249bba3",
        "sha256": "547db0c5c73856d5ab5c2432633099244e342b8d75e8bc9d8b2386e200ed9455",
        "bytes": 14587
      }
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_schema"
      ],
      "before_exists": true,
      "before": "p196.actual196-eleven-core188.restoration-manifest.v1",
      "after_exists": true,
      "after": "p196.actual196-eleven-core189.restoration-manifest.v1"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "receipt_schema"
      ],
      "before_exists": true,
      "before": "p196.actual196-eleven-core188.data-hydration-result.v1",
      "after_exists": true,
      "after": "p196.actual196-eleven-core189.data-hydration-result.v1"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "dependency_pairs"
      ],
      "before_exists": true,
      "before": 188,
      "after_exists": true,
      "after": 189
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "member_count"
      ],
      "before_exists": true,
      "before": 376,
      "after_exists": true,
      "after": 378
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "raw_member_bytes"
      ],
      "before_exists": true,
      "before": 142252979,
      "after_exists": true,
      "after": 143888946
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "raw_source_bytes"
      ],
      "before_exists": true,
      "before": 2317235,
      "after_exists": true,
      "after": 2346922
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "raw_object_bytes"
      ],
      "before_exists": true,
      "before": 139935744,
      "after_exists": true,
      "after": 141542024
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "preserved_pairs"
      ],
      "before_exists": true,
      "before": 187,
      "after_exists": true,
      "after": 188
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "preserved_members"
      ],
      "before_exists": true,
      "before": 374,
      "after_exists": true,
      "after": 376
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "preserved_raw_bytes"
      ],
      "before_exists": true,
      "before": 141053080,
      "after_exists": true,
      "after": 142252979
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "added_raw_bytes"
      ],
      "before_exists": true,
      "before": 1199899,
      "after_exists": true,
      "after": 1635967
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "exact_fetch_identities"
      ],
      "before_exists": true,
      "before": 636,
      "after_exists": true,
      "after": 665
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "total_exact_fetch_bytes"
      ],
      "before_exists": true,
      "before": 121378642,
      "after_exists": true,
      "after": 130996640
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "preserved_fetch_identities"
      ],
      "before_exists": true,
      "before": 610,
      "after_exists": true,
      "after": 636
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "added_fetch_identities"
      ],
      "before_exists": true,
      "before": 26,
      "after_exists": true,
      "after": 29
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "exact_original_pair_bindings"
      ],
      "before_exists": true,
      "before": 52,
      "after_exists": true,
      "after": 53
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "maximum_decoded_bytes"
      ],
      "before_exists": true,
      "before": 142252979,
      "after_exists": true,
      "after": 143888946
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "fresh_distinct_readonly_input_files"
      ],
      "before_exists": true,
      "before": 376,
      "after_exists": true,
      "after": 378
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "derived_unique_fetch_count"
      ],
      "before_exists": true,
      "before": 636,
      "after_exists": true,
      "after": 665
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "logical",
        "blob"
      ],
      "before_exists": true,
      "before": "ec28b9d92df6c2f8418459223116ce473ef83e4f",
      "after_exists": true,
      "after": "0c291ef3c3870d3f772a2a4b198b15b29e36b1be"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "logical",
        "sha256"
      ],
      "before_exists": true,
      "before": "29384f3baae25895f140ca193fa8afc60f5769344e9d84f3c277bed88ee3b622",
      "after_exists": true,
      "after": "34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "logical",
        "bytes"
      ],
      "before_exists": true,
      "before": 3017457,
      "after_exists": true,
      "after": 3288581
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "transport",
        "blob"
      ],
      "before_exists": true,
      "before": "dcf10132d99ce665070fcabb4741892bda581353",
      "after_exists": true,
      "after": "8dcaffd63a1674253cd794b68c8affa9173b40df"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "transport",
        "sha256"
      ],
      "before_exists": true,
      "before": "7f9d345c1d5a8c161cbf88f4810ae9719cd9af7fd28b8a6a699e8ae2f03dccbd",
      "after_exists": true,
      "after": "217ed1c7df0f3809f33a19dfc143d930372173f9be1b1174766824075fcbf437"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "transport",
        "bytes"
      ],
      "before_exists": true,
      "before": 1708,
      "after_exists": true,
      "after": 1707
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "parts",
        0,
        "pin",
        "blob"
      ],
      "before_exists": true,
      "before": "66aeaa63486fcb089ab17c3dc47ccae3592a3fec",
      "after_exists": true,
      "after": "1c2910748210adaa2e9356541f3303cc2122746a"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "parts",
        0,
        "pin",
        "sha256"
      ],
      "before_exists": true,
      "before": "fd3df9960026db2adf454e8aae66eca5d841a5b9ddf15c8e3a92240deac7766e",
      "after_exists": true,
      "after": "1a639fafaa15246b00edca594c8f8edc5727cec3664b5d505bdfe64f7f05de73"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "parts",
        1,
        "pin",
        "blob"
      ],
      "before_exists": true,
      "before": "2fabbd8dae94d0842c1feba019b9b77163fa6f02",
      "after_exists": true,
      "after": "ea0734baf1828ccbf6e6855650fc40c8835eb32f"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "parts",
        1,
        "pin",
        "sha256"
      ],
      "before_exists": true,
      "before": "6d0a3a1db004fc2aeb6d047366fbbd72ca4801fcb60157407787856f47af0423",
      "after_exists": true,
      "after": "c28f8b544a84cc3ecd4c0c358990fe63de9cf0b71b0115903bf891fa1440da14"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "parts",
        2,
        "end_utf16"
      ],
      "before_exists": true,
      "before": 3016312,
      "after_exists": true,
      "after": 3286448
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "parts",
        2,
        "pin",
        "blob"
      ],
      "before_exists": true,
      "before": "2fe1e4a776a5837bed7bb216888eea98a8e4b758",
      "after_exists": true,
      "after": "3e3e2b11ea20682cbbf8465de9fdef13194e5029"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "parts",
        2,
        "pin",
        "sha256"
      ],
      "before_exists": true,
      "before": "6ebe0afaa0858985d5e320e68680fb4bd88bc27c85991a215103fd0a28838bb0",
      "after_exists": true,
      "after": "891e5d2653baac595e4c89d3e8bf4941371bb418ed6a17e8a8f187d6d76f5ead"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "manifest_storage",
        "parts",
        2,
        "pin",
        "bytes"
      ],
      "before_exists": true,
      "before": 617457,
      "after_exists": true,
      "after": 888581
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "canonical_axiom_policy",
        "new_endpoint_count"
      ],
      "before_exists": true,
      "before": 12,
      "after_exists": true,
      "after": 20
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "canonical_axiom_policy",
        "proper_nonempty_allowed_subset_endpoint_count"
      ],
      "before_exists": true,
      "before": 7,
      "after_exists": true,
      "after": 11
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "publication_qualifications",
        "accepted_direct_import_modules",
        0
      ],
      "before_exists": true,
      "before": "P196.Actual196BSecondNongrowingRootOneLowFourStepMode",
      "after_exists": true,
      "after": "P196.Actual196TenNineSixIncomingModes"
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract",
        "inherited188_collector_maximum_decoded_bytes"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 142252979
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        0,
        "path"
      ],
      "before_exists": true,
      "before": "actual196_history188_manifest_transport.json",
      "after_exists": true,
      "after": "actual196_history189_manifest_transport.json"
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        0,
        "blob"
      ],
      "before_exists": true,
      "before": "dcf10132d99ce665070fcabb4741892bda581353",
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        0,
        "sha256"
      ],
      "before_exists": true,
      "before": "7f9d345c1d5a8c161cbf88f4810ae9719cd9af7fd28b8a6a699e8ae2f03dccbd",
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        0,
        "bytes"
      ],
      "before_exists": true,
      "before": 1708,
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        0,
        "pin"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "8dcaffd63a1674253cd794b68c8affa9173b40df",
        "sha256": "217ed1c7df0f3809f33a19dfc143d930372173f9be1b1174766824075fcbf437",
        "bytes": 1707
      }
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        1,
        "path"
      ],
      "before_exists": true,
      "before": "actual196_history188_manifest_part00.utf8.txt",
      "after_exists": true,
      "after": "actual196_history189_manifest_part00.utf8.txt"
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        1,
        "blob"
      ],
      "before_exists": true,
      "before": "66aeaa63486fcb089ab17c3dc47ccae3592a3fec",
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        1,
        "sha256"
      ],
      "before_exists": true,
      "before": "fd3df9960026db2adf454e8aae66eca5d841a5b9ddf15c8e3a92240deac7766e",
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        1,
        "bytes"
      ],
      "before_exists": true,
      "before": 1200000,
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        1,
        "pin"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "1c2910748210adaa2e9356541f3303cc2122746a",
        "sha256": "1a639fafaa15246b00edca594c8f8edc5727cec3664b5d505bdfe64f7f05de73",
        "bytes": 1200000
      }
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        2,
        "path"
      ],
      "before_exists": true,
      "before": "actual196_history188_manifest_part01.utf8.txt",
      "after_exists": true,
      "after": "actual196_history189_manifest_part01.utf8.txt"
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        2,
        "blob"
      ],
      "before_exists": true,
      "before": "2fabbd8dae94d0842c1feba019b9b77163fa6f02",
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        2,
        "sha256"
      ],
      "before_exists": true,
      "before": "6d0a3a1db004fc2aeb6d047366fbbd72ca4801fcb60157407787856f47af0423",
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        2,
        "bytes"
      ],
      "before_exists": true,
      "before": 1200000,
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        2,
        "pin"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "ea0734baf1828ccbf6e6855650fc40c8835eb32f",
        "sha256": "c28f8b544a84cc3ecd4c0c358990fe63de9cf0b71b0115903bf891fa1440da14",
        "bytes": 1200000
      }
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        3,
        "path"
      ],
      "before_exists": true,
      "before": "actual196_history188_manifest_part02.utf8.txt",
      "after_exists": true,
      "after": "actual196_history189_manifest_part02.utf8.txt"
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        3,
        "blob"
      ],
      "before_exists": true,
      "before": "2fe1e4a776a5837bed7bb216888eea98a8e4b758",
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        3,
        "sha256"
      ],
      "before_exists": true,
      "before": "6ebe0afaa0858985d5e320e68680fb4bd88bc27c85991a215103fd0a28838bb0",
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        3,
        "bytes"
      ],
      "before_exists": true,
      "before": 617457,
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        3,
        "pin"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "3e3e2b11ea20682cbbf8465de9fdef13194e5029",
        "sha256": "891e5d2653baac595e4c89d3e8bf4941371bb418ed6a17e8a8f187d6d76f5ead",
        "bytes": 888581
      }
    },
    {
      "path": [
        "derived_control_contract",
        "logical_full_control",
        "path"
      ],
      "before_exists": true,
      "before": "actual196_history188_manifest.json",
      "after_exists": true,
      "after": "actual196_history189_manifest.json"
    },
    {
      "path": [
        "derived_control_contract",
        "logical_full_control",
        "blob"
      ],
      "before_exists": true,
      "before": "ec28b9d92df6c2f8418459223116ce473ef83e4f",
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "logical_full_control",
        "sha256"
      ],
      "before_exists": true,
      "before": "29384f3baae25895f140ca193fa8afc60f5769344e9d84f3c277bed88ee3b622",
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "logical_full_control",
        "bytes"
      ],
      "before_exists": true,
      "before": 3017457,
      "after_exists": false
    },
    {
      "path": [
        "derived_control_contract",
        "logical_full_control",
        "pin"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "0c291ef3c3870d3f772a2a4b198b15b29e36b1be",
        "sha256": "34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805",
        "bytes": 3288581
      }
    },
    {
      "path": [
        "derived_control_contract",
        "runtime_controls_exact_inventory"
      ],
      "before_exists": true,
      "before": "set(wrapper.controls) UNION {actual196_history188_manifest.json}",
      "after_exists": true,
      "after": "set(wrapper.controls) UNION {actual196_history189_manifest.json}"
    },
    {
      "path": [
        "derived_control_contract",
        "new_complete_assembler_function"
      ],
      "before_exists": true,
      "before": {
        "name": "assemble_restoration_manifest",
        "start_offset": 1639,
        "end_offset": 5782,
        "body": "def assemble_restoration_manifest(pins,controls,plan):\n    \"\"\"Assemble the exact readonly UTF8 manifest from its three physical controls.\"\"\"\n    manifest_name=\"actual196_history188_manifest.json\"\n    transport_name=\"actual196_history188_manifest_transport.json\"\n    wanted=pins[\"restoration_manifest\"]\n    transport_pin=pins[\"restoration_manifest_transport\"]\n    assert manifest_name not in pins[\"controls\"]\n    assert wanted[\"bytes\"]==3017457 and len(wanted[\"sha256\"])==64\n    assert transport_pin=={k:pins[\"controls\"][transport_name][k] for k in (\"blob\",\"sha256\",\"bytes\")}\n    def checked_control(name,pin):\n        path=controls/safe(name)\n        assert name in pins[\"controls\"]\n        assert pin=={k:pins[\"controls\"][name][k] for k in (\"blob\",\"sha256\",\"bytes\")}\n        before=path.lstat()\n        assert stat.S_ISREG(before.st_mode) and not path.is_symlink()\n        assert stat.S_IMODE(before.st_mode)==0o444 and before.st_nlink==1\n        data=path.read_bytes();after=path.lstat()\n        assert (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_mode)==(\n            after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_mode)\n        assert len(data)==pin[\"bytes\"] and hashlib.sha256(data).hexdigest()==pin[\"sha256\"]\n        assert hashlib.sha1(b\"blob \"+str(len(data)).encode()+b\"\\0\"+data).hexdigest()==pin[\"blob\"]\n        assert plan[\"control_hashes\"][name]==pin[\"sha256\"]\n        return data\n    transport_raw=checked_control(transport_name,transport_pin)\n    transport=json.loads(transport_raw)\n    assert transport[\"schema\"]==\"p196.fixed188.bounded-complete-UTF8-control-transport.v1\"\n    assert transport[\"role\"]==\"current188_complete_manifest\" and transport[\"logical\"]==wanted\n    assert transport[\"storage\"]==\"TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB\"\n    assert transport[\"encoding\"]==\"UTF8_LITERAL_TEXT\" and transport[\"no_member_decodes\"] is True\n    assert type(transport[\"parts\"]) is list and len(transport[\"parts\"])==3\n    chunks=[];source_controls=[transport_name];end_utf16=0\n    for index,item in enumerate(transport[\"parts\"]):\n        assert type(item[\"index\"]) is int and item[\"index\"]==index\n        assert item[\"start_utf16\"]==end_utf16 and item[\"end_utf16\"]>end_utf16\n        name=\"actual196_history188_manifest_part\"+str(index).zfill(2)+\".utf8.txt\"\n        data=checked_control(name,item[\"pin\"])\n        assert 0<len(data)<=transport[\"maximum_part_bytes\"]==1200000\n        assert len(data.decode(\"utf-8\").encode(\"utf-16-le\"))//2==item[\"end_utf16\"]-end_utf16\n        end_utf16=item[\"end_utf16\"];chunks.append(data);source_controls.append(name)\n    raw=b\"\".join(chunks)\n    assert len(raw)==wanted[\"bytes\"] and hashlib.sha256(raw).hexdigest()==wanted[\"sha256\"]\n    assert hashlib.sha1(b\"blob \"+str(len(raw)).encode()+b\"\\0\"+raw).hexdigest()==wanted[\"blob\"]\n    manifest=json.loads(raw)\n    assert type(manifest) is dict\n    assert manifest[\"schema\"]==\"p196.actual196-eleven-core188.restoration-manifest.v1\"\n    assert manifest[\"input_pairs\"]==188 and manifest[\"input_members\"]==376\n    assert manifest[\"input_raw_bytes\"]==142252979\n    assert plan[\"control_hashes\"][manifest_name]==wanted[\"sha256\"]\n    target=controls/manifest_name\n    assert not target.exists() and not target.is_symlink()\n    with target.open(\"xb\") as stream:stream.write(raw)\n    target.chmod(0o444);current=target.lstat()\n    assert stat.S_ISREG(current.st_mode) and not target.is_symlink()\n    assert stat.S_IMODE(current.st_mode)==0o444 and current.st_nlink==1\n    assert target.read_bytes()==raw and sha(target)==wanted[\"sha256\"]\n    assert checked_control(transport_name,transport_pin)==transport_raw\n    for index,item in enumerate(transport[\"parts\"]):\n        assert checked_control(source_controls[index+1],item[\"pin\"])==chunks[index]\n    actual={p.relative_to(controls).as_posix() for p in controls.rglob(\"*\") if p.is_file()}\n    assert actual==set(pins[\"controls\"])|{manifest_name}\n    return {\"status\":\"EXACT_READONLY_MANIFEST_ASSEMBLED_FROM_PHYSICAL_UTF8_CONTROLS\",\n            \"manifest\":wanted,\"source_controls\":source_controls,\"parts\":3,\n            \"member_decodes\":0,\"proof_invocations\":0}\n\n",
        "span": {
          "blob": "ad397153327ca9d9138ded40a3d1bfca11ba3feb",
          "sha256": "f007f8e35eb6e2e1b24eb7b4b027b1a79b70422bcce1917c8b3a4516fa9b5e1d",
          "bytes": 4143
        }
      },
      "after_exists": true,
      "after": false
    },
    {
      "path": [
        "derived_control_contract",
        "transport_role"
      ],
      "before_exists": true,
      "before": "current188_complete_manifest",
      "after_exists": true,
      "after": "current189_complete_manifest"
    },
    {
      "path": [
        "derived_control_contract",
        "transport_schema"
      ],
      "before_exists": true,
      "before": "p196.fixed188.bounded-complete-UTF8-control-transport.v1",
      "after_exists": true,
      "after": "p196.fixed189.bounded-complete-UTF8-control-transport.v1"
    },
    {
      "path": [
        "derived_control_contract",
        "full_logical_dictionary_key_count"
      ],
      "before_exists": true,
      "before": 114,
      "after_exists": true,
      "after": 126
    },
    {
      "path": [
        "derived_control_contract",
        "existing_assembler_full_body_bound"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "counts",
        "input_pairs"
      ],
      "before_exists": true,
      "before": 188,
      "after_exists": true,
      "after": 189
    },
    {
      "path": [
        "counts",
        "input_members"
      ],
      "before_exists": true,
      "before": 376,
      "after_exists": true,
      "after": 378
    },
    {
      "path": [
        "counts",
        "input_raw_bytes"
      ],
      "before_exists": true,
      "before": 142252979,
      "after_exists": true,
      "after": 143888946
    },
    {
      "path": [
        "counts",
        "targets"
      ],
      "before_exists": true,
      "before": 21,
      "after_exists": true,
      "after": 20
    },
    {
      "path": [
        "counts",
        "prints"
      ],
      "before_exists": true,
      "before": 220,
      "after_exists": true,
      "after": 200
    },
    {
      "path": [
        "counts",
        "source_bytes"
      ],
      "before_exists": true,
      "before": 514456,
      "after_exists": true,
      "after": 485042
    },
    {
      "path": [
        "counts",
        "accepted_project_edges"
      ],
      "before_exists": true,
      "before": 296,
      "after_exists": true,
      "after": 297
    },
    {
      "path": [
        "counts",
        "manifest_bytes"
      ],
      "before_exists": true,
      "before": 3017457,
      "after_exists": true,
      "after": 3288581
    },
    {
      "path": [
        "counts",
        "source_edit_groups"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 29
    },
    {
      "path": [
        "counts",
        "source_literal_substitutions"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 69
    },
    {
      "path": [
        "counts",
        "whole_runtime_functions"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 28
    },
    {
      "path": [
        "counts",
        "unchanged_runtime_functions"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 23
    },
    {
      "path": [
        "counts",
        "changed_runtime_functions"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 5
    },
    {
      "path": [
        "counts",
        "nonfunction_regions"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 7
    },
    {
      "path": [
        "counts",
        "assertion_occurrences_in_top_level_function_bodies"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 281
    },
    {
      "path": [
        "counts",
        "Python_fixture_cases"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 12
    },
    {
      "path": [
        "placement",
        "branch"
      ],
      "before_exists": true,
      "before": "research/2fda-hosted-actual196-eleven-core26",
      "after_exists": true,
      "after": "research/2fda-hosted-actual196-eleven-core27"
    },
    {
      "path": [
        "placement",
        "application"
      ],
      "before_exists": true,
      "before": "research/ci/2fda_actual196_eleven_core26",
      "after_exists": true,
      "after": "research/ci/2fda_actual196_eleven_core27"
    },
    {
      "path": [
        "placement",
        "workflow"
      ],
      "before_exists": true,
      "before": ".github/workflows/2fda-hosted-actual196-eleven-core26.yml",
      "after_exists": true,
      "after": ".github/workflows/2fda-hosted-actual196-eleven-core27.yml"
    },
    {
      "path": [
        "placement",
        "report_prefix"
      ],
      "before_exists": true,
      "before": "reports/research/TwoFdaActual196ElevenCore26",
      "after_exists": true,
      "after": "reports/research/TwoFdaActual196ElevenCore27"
    },
    {
      "path": [
        "placement",
        "plan_schema"
      ],
      "before_exists": true,
      "before": "p196.hosted-actual196-eleven-core26.plan.v1",
      "after_exists": true,
      "after": "p196.hosted-actual196-eleven-core27.plan.v1"
    },
    {
      "path": [
        "placement",
        "wrapper_schema"
      ],
      "before_exists": true,
      "before": "p196.hosted-actual196-eleven-core26.wrapper-pins.v1",
      "after_exists": true,
      "after": "p196.hosted-actual196-eleven-core27.wrapper-pins.v1"
    },
    {
      "path": [
        "placement",
        "runtime_root"
      ],
      "before_exists": true,
      "before": "p196-hosted-actual196-eleven-core26",
      "after_exists": true,
      "after": "p196-hosted-actual196-eleven-core27"
    },
    {
      "path": [
        "placement",
        "output_path"
      ],
      "before_exists": true,
      "before": "outputs/hosted_actual196_eleven_core26_core_attempt01",
      "after_exists": true,
      "after": "outputs/hosted_actual196_eleven_core27_core_attempt01"
    },
    {
      "path": [
        "original_strict_run_parent"
      ],
      "before_exists": true,
      "before": "0a2db01623001269c5a3ad7be996c71efb40945d",
      "after_exists": false
    },
    {
      "path": [
        "derivative_scope"
      ],
      "before_exists": true,
      "before": {
        "groups": 6,
        "literal_substitutions": 15,
        "top_level_functions": 28,
        "unchanged_complete_functions": 25,
        "adapted_complete_functions": 3,
        "new_top_level_functions": 0,
        "new_separate_fixture_tests": 12,
        "fixture_source": {
          "blob": "48441d5ae78483119cc0bda87e04b905f249bba3",
          "sha256": "547db0c5c73856d5ab5c2432633099244e342b8d75e8bc9d8b2386e200ed9455",
          "bytes": 14587
        },
        "mathematical_source_edits": 0,
        "accepted_input_changes": 0,
        "limits_changed": false,
        "full_manifest_assembler_unchanged": true
      },
      "after_exists": true,
      "after": "Only exact current counts,logical manifest/schema/size,Core27 isolated namespace and digests; fixture changes only helper identity. All generic guards,28 function boundaries and existing assembly behavior are retained."
    },
    {
      "path": [
        "original_Core20_outcome_preserved"
      ],
      "before_exists": true,
      "before": true,
      "after_exists": false
    },
    {
      "path": [
        "source_targets_and_reviews_are_separately_closed_or_pending_as_recorded"
      ],
      "before_exists": true,
      "before": true,
      "after_exists": false
    },
    {
      "path": [
        "proof_invocations"
      ],
      "before_exists": true,
      "before": 0,
      "after_exists": false
    },
    {
      "path": [
        "raw_decodes"
      ],
      "before_exists": true,
      "before": 0,
      "after_exists": false
    },
    {
      "path": [
        "hydration_invocations"
      ],
      "before_exists": true,
      "before": 0,
      "after_exists": false
    },
    {
      "path": [
        "runtime_invocations"
      ],
      "before_exists": true,
      "before": 0,
      "after_exists": false
    },
    {
      "path": [
        "ref_mutations"
      ],
      "before_exists": true,
      "before": 0,
      "after_exists": false
    },
    {
      "path": [
        "activation"
      ],
      "before_exists": true,
      "before": false,
      "after_exists": false
    },
    {
      "path": [
        "original_Core21_complete_metadata"
      ],
      "before_exists": true,
      "before": {
        "blob": "c66123079dacd7682ffd514087cc9a99b5f7eaeb",
        "sha256": "93fcd1b23e8e0df5c95833d1e6ac609f59a0a189a17e8f75803f26ac64ca21ae",
        "bytes": 19838
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core21_outcome_preserved"
      ],
      "before_exists": true,
      "before": true,
      "after_exists": false
    },
    {
      "path": [
        "historical_Core21_sourcecut_authority"
      ],
      "before_exists": true,
      "before": {
        "intake": {
          "blob": "89283e8988ec140fd35ed5f34c85be629ae08276",
          "sha256": "9862140ce72c58b841e1b2b17e8421f18a4b2c93016ec2e92688e0232fe08eed",
          "bytes": 26538
        },
        "consumer": {
          "blob": "dffb1bf637aa7c1460ba8c6fbe171722012893b8",
          "sha256": "26f00d52560cbde904cb236c0f1b85e88c1446b42e2f5e8405a77bddf331082d",
          "bytes": 38380
        },
        "API_creation_time_peer": null,
        "actual_completed_peer": {
          "blob": "425e810f7d685d64630c9cf49ce009c1136bad7f",
          "sha256": "74ffce1db1cdd8c1245f86b35e417bb50c28c807b0eae63be6842e32a1e57116",
          "bytes": 75808
        }
      },
      "after_exists": false
    },
    {
      "path": [
        "actual_current_observed_repair_peer"
      ],
      "before_exists": true,
      "before": {
        "blob": "85d4896d8300e54b8781be654a981ea6e90b5d45",
        "sha256": "00373c1f8300cfdebdea05eda6110fc218e71cfc189052074631f219f1d70452",
        "bytes": 10616
      },
      "after_exists": false
    },
    {
      "path": [
        "current_sourcecut_peer_binding_qualification"
      ],
      "before_exists": true,
      "before": "Root894 is the unchanged complete mathematical/source/closure authority. Exact current Core26 parent/path/transport metadata is separately reversible and remains under the current combined Root integration gate.",
      "after_exists": false
    },
    {
      "path": [
        "immutable_previous_Core22_runtime"
      ],
      "before_exists": true,
      "before": {
        "author_intake": {
          "blob": "e97bdad0769baba93d791727da72722562c59b14",
          "sha256": "31abd98a78b54bf1ef9362feb33f132f25ce0b14fa12bd0c46d529f8f2708e8d",
          "bytes": 32954
        },
        "author_index": {
          "blob": "3a0d690a89bfeb6db93d707def23ca47aa25e4ea",
          "sha256": "61849480834e1c8d76aa167273267889cbe722dc35b0da1c6b3258b02e0c4209",
          "bytes": 10530
        },
        "helpers": {
          "blob": "ad5e6518e0bfa661e9e2022b5ebe402b39a06d34",
          "sha256": "9a3a46eafec6a2cb7ada4cecda6c8b3adfc69a6ab533f6b66bc513010414cb05",
          "bytes": 115844
        },
        "reproduction": {
          "blob": "4201a5be2d54199346d3003f90042505432a2663",
          "sha256": "5113b67e0577478e8d0c6a1cd1fc160181ff3b4956a99172cbb3d1d06b5c270d",
          "bytes": 3355
        },
        "complete_API": {
          "blob": "83255c62b7a58b891233bc45a0bfadd2b23d0ba4",
          "sha256": "dbafeb3de59aa486d231635fe0192b54ecbb51802a16fbbcf1ef6cf58d98d9f0",
          "bytes": 827836
        },
        "complete_contract": {
          "blob": "eaa19d1252dba1719fc4209ca14abe3c51a81758",
          "sha256": "03d7427a0b2bf16efe81746a843dec5624902efa42ded81f79662085a4a011f4",
          "bytes": 18320
        },
        "complete_sourcecut_consumer": {
          "blob": "86301a20e9c3f16b6cbf9e9dacea22d784b29eb9",
          "sha256": "78bd57081eab6db8059f5b55ebe4601320b9d6e107eb575739af507163e91b0c",
          "bytes": 41558
        }
      },
      "after_exists": false
    },
    {
      "path": [
        "complete_nonfunction_regions",
        0,
        "after_pin",
        "blob"
      ],
      "before_exists": true,
      "before": "b6cae56de1f46e61df17f295f0615900c07598b3",
      "after_exists": true,
      "after": "e254e8ed148580f51c6f5139fd09ce63793c2c92"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        0,
        "after_pin",
        "sha256"
      ],
      "before_exists": true,
      "before": "81030acd4371ffdfcd7dba2be3a5d67696ab945033894d147004912b99258a3c",
      "after_exists": true,
      "after": "1a121c702cf442d17ca2d500ada36fd43459cd9c2449c994370435aad5676d1e"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        0,
        "after_body"
      ],
      "before_exists": true,
      "before": "#!/usr/bin/env python3\n\"\"\"Fresh hosted strict gate over 188 exact accepted source/object dependency pairs.\n\nOnly new targets are compiled, replayed, and audited. The existing strict\nstage utility is reused byte-for-byte. All original source/object inputs,\nsource reviews, control files, and runtime binaries remain hash-pinned.\n\"\"\"\nfrom pathlib import Path, PurePosixPath\nimport hashlib, importlib.util, json, os, re, shutil, stat, sys, traceback\nsys.dont_write_bytecode=True\n\nROOT=Path(__file__).resolve().parent\nUS='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'\nCS='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'\nKS='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'\nCHECKER_COMMIT='e11f65c651edd58d68ba260015d2bfde5102cd7f'\nMIN_FREE_BYTES=64*1024**2\nGROUPS={'core':(21,220)}\n\n",
      "after_exists": true,
      "after": "#!/usr/bin/env python3\n\"\"\"Fresh hosted strict gate over 189 exact accepted source/object dependency pairs.\n\nOnly new targets are compiled, replayed, and audited. The existing strict\nstage utility is reused byte-for-byte. All original source/object inputs,\nsource reviews, control files, and runtime binaries remain hash-pinned.\n\"\"\"\nfrom pathlib import Path, PurePosixPath\nimport hashlib, importlib.util, json, os, re, shutil, stat, sys, traceback\nsys.dont_write_bytecode=True\n\nROOT=Path(__file__).resolve().parent\nUS='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'\nCS='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'\nKS='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'\nCHECKER_COMMIT='e11f65c651edd58d68ba260015d2bfde5102cd7f'\nMIN_FREE_BYTES=64*1024**2\nGROUPS={'core':(20,200)}\n\n"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        0,
        "classification"
      ],
      "before_exists": true,
      "before": "BYTE_IDENTICAL_FULL_NONFUNCTION_REGION",
      "after_exists": true,
      "after": "EXACT_CORE27_CURRENT_COUNT_OR_DIGEST_LITERAL_DERIVATIVE"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        2,
        "after_pin",
        "blob"
      ],
      "before_exists": true,
      "before": "bfbdc3418010fcb27a012fc04779613e215006a9",
      "after_exists": true,
      "after": "f684fefe0459201ec4b2e4b94f7bb45b553b6d45"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        2,
        "after_pin",
        "sha256"
      ],
      "before_exists": true,
      "before": "1599c52ace84d3ea038206cbe1d915995e8178eb4451618a148c927343c2aafa",
      "after_exists": true,
      "after": "78183aa1aaa18c9c7d3cf97def7490808b6677c4ccfcc8de529692f6f8d79539"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        2,
        "after_body"
      ],
      "before_exists": true,
      "before": "#!/usr/bin/env python3\n\"\"\"Capture original hosted registry-gate evidence without executing proof tools.\n\nThis collector only reads and exports data. It never edits a gate receipt,\nimports project code, starts a subprocess, or infers a missing stage result.\nThe full original output remains the upload-artifact source.\n\"\"\"\nfrom pathlib import Path, PurePosixPath\nimport base64\nimport gzip\nimport hashlib\nimport json\nimport os\nimport re\nimport stat\nimport sys\nimport traceback\nimport zlib\n\nROOT = Path(__file__).resolve().parent\nGROUPS = {\"core\": (21, 220)}\nUTILITY_SHA256 = \"3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9\"\nCOMPILER_SHA256 = \"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\"\nCHECKER_SHA256 = \"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\"\nCHECKER_COMMIT = \"e11f65c651edd58d68ba260015d2bfde5102cd7f\"\nLIMITS = {\"cpu_seconds\": 1200, \"wall_seconds\": 1210,\n          \"address_space_bytes\": 8589934592, \"threads\": 1,\n          \"min_free_output_bytes\": 64 * 1024**2}\nALLOWED_AXIOMS = {\"propext\", \"Classical.choice\", \"Quot.sound\"}\nCAPTURED = {}\nCAPTURE_META = {}\n\n\n",
      "after_exists": true,
      "after": "#!/usr/bin/env python3\n\"\"\"Capture original hosted registry-gate evidence without executing proof tools.\n\nThis collector only reads and exports data. It never edits a gate receipt,\nimports project code, starts a subprocess, or infers a missing stage result.\nThe full original output remains the upload-artifact source.\n\"\"\"\nfrom pathlib import Path, PurePosixPath\nimport base64\nimport gzip\nimport hashlib\nimport json\nimport os\nimport re\nimport stat\nimport sys\nimport traceback\nimport zlib\n\nROOT = Path(__file__).resolve().parent\nGROUPS = {\"core\": (20, 200)}\nUTILITY_SHA256 = \"3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9\"\nCOMPILER_SHA256 = \"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\"\nCHECKER_SHA256 = \"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\"\nCHECKER_COMMIT = \"e11f65c651edd58d68ba260015d2bfde5102cd7f\"\nLIMITS = {\"cpu_seconds\": 1200, \"wall_seconds\": 1210,\n          \"address_space_bytes\": 8589934592, \"threads\": 1,\n          \"min_free_output_bytes\": 64 * 1024**2}\nALLOWED_AXIOMS = {\"propext\", \"Classical.choice\", \"Quot.sound\"}\nCAPTURED = {}\nCAPTURE_META = {}\n\n\n"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        2,
        "classification"
      ],
      "before_exists": true,
      "before": "BYTE_IDENTICAL_FULL_NONFUNCTION_REGION",
      "after_exists": true,
      "after": "EXACT_CORE27_CURRENT_COUNT_OR_DIGEST_LITERAL_DERIVATIVE"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        5,
        "before_pin",
        "blob"
      ],
      "before_exists": true,
      "before": "2389b13bea11094a2c17b03da9432dd0bca1f8a3",
      "after_exists": true,
      "after": "984c7b61c82b1d400ef67b9a06692ab93272c0c3"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        5,
        "before_pin",
        "sha256"
      ],
      "before_exists": true,
      "before": "862c9c13fcfbb0c40b839f211a04cf8d80d1ca2d3c5f8fd48a829f77e151b66b",
      "after_exists": true,
      "after": "e025a9d3635bc992dd679aaf09abeea2b3f828e7e03454aabe923b551210c7e8"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        5,
        "after_pin",
        "blob"
      ],
      "before_exists": true,
      "before": "984c7b61c82b1d400ef67b9a06692ab93272c0c3",
      "after_exists": true,
      "after": "c0c7fd3e963285583a9c9ddf925ab68eac237eda"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        5,
        "after_pin",
        "sha256"
      ],
      "before_exists": true,
      "before": "e025a9d3635bc992dd679aaf09abeea2b3f828e7e03454aabe923b551210c7e8",
      "after_exists": true,
      "after": "f8570f4f51da0622f874f04d4151edef02b57bd9003f8ee266c5e0b96c684c5a"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        5,
        "before_body"
      ],
      "before_exists": true,
      "before": "#!/usr/bin/env python3\n\"\"\"Restore 188 exact accepted pairs and invoke one fresh actual196 eleven-core group once.\"\"\"\nfrom pathlib import Path, PurePosixPath\nimport hashlib, importlib.util, json, os, shutil, stat, subprocess, sys, time, traceback\nsys.dont_write_bytecode=True\nROOT=Path(__file__).resolve().parent\nBRANCH=\"research/2fda-hosted-actual196-eleven-core25\"\nGROUPS={\"core\":(21,220)}\nCS=\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\"\nKS=\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\"\nKC=\"e11f65c651edd58d68ba260015d2bfde5102cd7f\"\nUS=\"3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9\"\nCONTROLLER=\"ba1f0fcd32174b7168c4175a989e12dc2c33e0ee0b18067819749ad2245b972d\"\nREGISTRY=\"673afd502164c9d5d36c4c17c754951e63db4efe0df32b61a1922fa75784d91c\"\nMIN_INITIAL_FREE=4*1024**3\n\n",
      "after_exists": true,
      "after": "#!/usr/bin/env python3\n\"\"\"Restore 188 exact accepted pairs and invoke one fresh actual196 eleven-core group once.\"\"\"\nfrom pathlib import Path, PurePosixPath\nimport hashlib, importlib.util, json, os, shutil, stat, subprocess, sys, time, traceback\nsys.dont_write_bytecode=True\nROOT=Path(__file__).resolve().parent\nBRANCH=\"research/2fda-hosted-actual196-eleven-core26\"\nGROUPS={\"core\":(21,220)}\nCS=\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\"\nKS=\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\"\nKC=\"e11f65c651edd58d68ba260015d2bfde5102cd7f\"\nUS=\"3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9\"\nCONTROLLER=\"f2e8e4cf4e85f42c3859776a35f03a5d5a3baa51d2508fbf53560bfccd5356cb\"\nREGISTRY=\"673afd502164c9d5d36c4c17c754951e63db4efe0df32b61a1922fa75784d91c\"\nMIN_INITIAL_FREE=4*1024**3\n\n"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        5,
        "after_body"
      ],
      "before_exists": true,
      "before": "#!/usr/bin/env python3\n\"\"\"Restore 188 exact accepted pairs and invoke one fresh actual196 eleven-core group once.\"\"\"\nfrom pathlib import Path, PurePosixPath\nimport hashlib, importlib.util, json, os, shutil, stat, subprocess, sys, time, traceback\nsys.dont_write_bytecode=True\nROOT=Path(__file__).resolve().parent\nBRANCH=\"research/2fda-hosted-actual196-eleven-core26\"\nGROUPS={\"core\":(21,220)}\nCS=\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\"\nKS=\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\"\nKC=\"e11f65c651edd58d68ba260015d2bfde5102cd7f\"\nUS=\"3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9\"\nCONTROLLER=\"f2e8e4cf4e85f42c3859776a35f03a5d5a3baa51d2508fbf53560bfccd5356cb\"\nREGISTRY=\"673afd502164c9d5d36c4c17c754951e63db4efe0df32b61a1922fa75784d91c\"\nMIN_INITIAL_FREE=4*1024**3\n\n",
      "after_exists": true,
      "after": "#!/usr/bin/env python3\n\"\"\"Restore 189 exact accepted pairs and invoke one fresh actual196 eleven-core group once.\"\"\"\nfrom pathlib import Path, PurePosixPath\nimport hashlib, importlib.util, json, os, shutil, stat, subprocess, sys, time, traceback\nsys.dont_write_bytecode=True\nROOT=Path(__file__).resolve().parent\nBRANCH=\"research/2fda-hosted-actual196-eleven-core27\"\nGROUPS={\"core\":(20,200)}\nCS=\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\"\nKS=\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\"\nKC=\"e11f65c651edd58d68ba260015d2bfde5102cd7f\"\nUS=\"3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9\"\nCONTROLLER=\"1ed5a662f24a6211713a8a2d05b080481ac349ca834da964932dacbf20846d37\"\nREGISTRY=\"3fa757243145a3f8a50a4c951320270af8d2ca1f84998a61261a0ba474589a76\"\nMIN_INITIAL_FREE=4*1024**3\n\n"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        5,
        "classification"
      ],
      "before_exists": true,
      "before": "EXACT_CORE26_NAMESPACE_OR_CONTROLLER_DIGEST_DERIVATIVE",
      "after_exists": true,
      "after": "EXACT_CORE27_CURRENT_COUNT_OR_DIGEST_LITERAL_DERIVATIVE"
    },
    {
      "path": [
        "complete_nonfunction_regions",
        6,
        "before_start_offset"
      ],
      "before_exists": true,
      "before": 17187,
      "after_exists": true,
      "after": 18613
    },
    {
      "path": [
        "complete_nonfunction_regions",
        6,
        "before_end_offset"
      ],
      "before_exists": true,
      "before": 17223,
      "after_exists": true,
      "after": 18649
    },
    {
      "path": [
        "baseline_complete_runtime_metadata_review"
      ],
      "before_exists": true,
      "before": {
        "blob": "ed9e231353443ff48c9ef1faa468f0f79c88206a",
        "sha256": "52c2a23c69fff0a575b1cea998656841c9cce9f7c7e51b54e48723d5207cef89",
        "bytes": 98807
      },
      "after_exists": false
    },
    {
      "path": [
        "current_sourcecut_author_consumer_contract"
      ],
      "before_exists": true,
      "before": {
        "blob": "dbabc2668ebeef958de5e2df5febe2047ba6cf27",
        "sha256": "3a914d43193d5210739baa5cd269885a60c92942a6e3830a6d18c198db2b6466",
        "bytes": 10906
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core22_complete_metadata"
      ],
      "before_exists": true,
      "before": {
        "blob": "ed6e7a80792b3c46beb9d50917486edfd60b8638",
        "sha256": "46b8457d30e462dbd7dd02a5a8226648c28bbd068fcc19b3568ea6c02094fdde",
        "bytes": 13253
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core22_outcome_preserved"
      ],
      "before_exists": true,
      "before": true,
      "after_exists": false
    },
    {
      "path": [
        "current_runtime_baseline_authority"
      ],
      "before_exists": true,
      "before": {
        "reviewer": "/root",
        "review": {
          "blob": "36420c833e63bac0cfee37971aaa03545a89404b",
          "sha256": "c2297ba4e902925eb3c8430d3d66036e1523cd4cd1a8e1925f228298abe91933",
          "bytes": 608911
        },
        "scope": "Exact closed Core25 runtime. New namespace, policy assertion and complete fixture-gate derivative require current combined review."
      },
      "after_exists": false
    },
    {
      "path": [
        "exact_execution_review_adapter",
        "blob"
      ],
      "before_exists": true,
      "before": "ccf338bd9f88e72fdc9006164b31aca8344d6939",
      "after_exists": true,
      "after": "2e33e63ded0a1f86add2fb83f5330b55ad50e3e8"
    },
    {
      "path": [
        "exact_execution_review_adapter",
        "sha256"
      ],
      "before_exists": true,
      "before": "36386b298ab916815c4d943177be0f805f0073bd4e982a4918e8d8dda7ae586a",
      "after_exists": true,
      "after": "6f2cdf5065208c6eefe5168c6de5bcd70f0d014999d8e013cc0242502c5a666d"
    },
    {
      "path": [
        "exact_execution_review_adapter",
        "bytes"
      ],
      "before_exists": true,
      "before": 19386,
      "after_exists": true,
      "after": 48841
    },
    {
      "path": [
        "historical_Core22_current_runtime_derivative_peer"
      ],
      "before_exists": true,
      "before": {
        "blob": "aeb9633ff07d1c97fde18ae56f8dd3f2852fb2a0",
        "sha256": "88bbfe7f73c75cd1d73a6323462f984723fc2c1cdd55f3e3a3b1ff47f32af009",
        "bytes": 3745
      },
      "after_exists": false
    },
    {
      "path": [
        "historical_Core22_actual_current_sourcecut_peer_intake"
      ],
      "before_exists": true,
      "before": {
        "blob": "2079558550c67c32dfe157fa0bf09db849a8c330",
        "sha256": "585d840d9631310068cb45f0e20585be345918c13b60542015b4f92de695fcfb",
        "bytes": 6428
      },
      "after_exists": false
    },
    {
      "path": [
        "historical_Core22_actual_current_sourcecut_peer_index"
      ],
      "before_exists": true,
      "before": {
        "blob": "625bda301bd8dfb28895ad42f64e4bce3f614ece",
        "sha256": "8d0203782cad708e9933f06cc7e7388d061e5b7f859b5d2139b2658a6caaa089",
        "bytes": 21710
      },
      "after_exists": false
    },
    {
      "path": [
        "historical_Core22_complete_current_cut_review_contract"
      ],
      "before_exists": true,
      "before": {
        "blob": "9849543008421eca69f5db94d82841879b95bd36",
        "sha256": "b527a7d089e970c6cff3699c52e67fef27ecb8ed04b6fca2c41525988ea89ba0",
        "bytes": 140705
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core23_complete_metadata"
      ],
      "before_exists": true,
      "before": {
        "blob": "7ce7819582f26639a1139f88cd09f15ee94a9278",
        "sha256": "fabb45c137e014a01f216d0750d268106dde525f601069c8b9925f72d182076a",
        "bytes": 23740
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core23_outcome_preserved"
      ],
      "before_exists": true,
      "before": true,
      "after_exists": false
    },
    {
      "path": [
        "historical_Core23_current_runtime_derivative_peer"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "historical_Core23_actual_current_sourcecut_peer_intake"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "historical_Core23_actual_current_sourcecut_peer_index"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "historical_Core23_complete_current_cut_review_contract"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "current_plan_serialization_contract",
        "current188_manifest_requires_three_physical_literal_parts"
      ],
      "before_exists": true,
      "before": true,
      "after_exists": false
    },
    {
      "path": [
        "current_plan_serialization_contract",
        "staged_size_preparation"
      ],
      "before_exists": true,
      "before": {
        "blob": "d696f9baf2fa23410c1e1063c7630fd966c0d718",
        "sha256": "ec4dee5c51c8a1dab961d017e47a30beecbd4c68dd8a7d7931347a1816638f39",
        "bytes": 1719
      },
      "after_exists": false
    },
    {
      "path": [
        "current_plan_serialization_contract",
        "current189_manifest_requires_three_physical_literal_parts"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "current_plan_serialization_contract",
        "baseline_complete_plan_and_serialization_closed_in"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "efd9691387ad19397c35f77610c1fc66941dc9ac",
        "sha256": "7038b3042892b883b67147aae9783e0299a401584c62f2054876c97c2db89752",
        "bytes": 156811
      }
    },
    {
      "path": [
        "current_plan_serialization_contract",
        "full_current_plan_identity_pending_INNER"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "historical_Core24_current_runtime_derivative_peer"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "historical_Core24_actual_current_sourcecut_peer_intake"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "historical_Core24_actual_current_sourcecut_peer_index"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "historical_Core24_complete_current_cut_review_contract"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "historical_Core24_current_cut_metadata_correction"
      ],
      "before_exists": true,
      "before": {
        "finding": {
          "blob": "6986c8c24e6e551f18137fcbeb49f699294afc34",
          "sha256": "6d04a44687dbdc17807da1210dc23f776b9812e3eb9a7f256e2e3672742be764",
          "bytes": 23910
        },
        "history": {
          "blob": "9d571d051c7bc59000c67bd53a544dae20d41f89",
          "sha256": "8a69da7bc1eabe1eeadc5909237846d1442a403a41e1b3ebf442487ae67503a2",
          "bytes": 69057
        },
        "current_complete_contract": {
          "blob": "0d620552c1587220caa89b02a676b550cac60bd2",
          "sha256": "d43d628bf874a5e39c64ab5daf736693e49704aa31538705dc8e1d274b0f4952",
          "bytes": 40021
        },
        "previous_runtime_author_intake": {
          "blob": "e97bdad0769baba93d791727da72722562c59b14",
          "sha256": "31abd98a78b54bf1ef9362feb33f132f25ce0b14fa12bd0c46d529f8f2708e8d",
          "bytes": 32954
        },
        "classification": "CONTRACT_ONLY_CORRECTION_NO_LEAN_OR_EXECUTABLE_SOURCE_CHANGE"
      },
      "after_exists": false
    },
    {
      "path": [
        "historical_Core24_actual_current_static_source_peer"
      ],
      "before_exists": true,
      "before": {
        "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
        "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
        "bytes": 12293
      },
      "after_exists": false
    },
    {
      "path": [
        "complete_source_stage_author_intake"
      ],
      "before_exists": true,
      "before": {
        "blob": "3660e04722f485513a8fe97023a2eec56b7f9946",
        "sha256": "fa3b6200fa40218a9a0fd081b80e0eaed93c60328b1167d2b77e7d0a464bfb93",
        "bytes": 59434
      },
      "after_exists": false
    },
    {
      "path": [
        "complete_source_stage_author_helpers"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "complete_source_stage_author_audit"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "blob"
      ],
      "before_exists": true,
      "before": "1d95782bdfe2e27c024236e3983c4401bccfd7da",
      "after_exists": false
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "sha256"
      ],
      "before_exists": true,
      "before": "a578549d9ec9e2473f3283d3e65c96dac4ac3cfd2332c2370aae07b50d308f36",
      "after_exists": false
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "bytes"
      ],
      "before_exists": true,
      "before": 52808,
      "after_exists": false
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "schema"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": "p196.fixed189.complete-restoration-caller-contract.v1"
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "author"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": "/root/orbit_route"
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "status"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": "COMPLETE_AUTHOR_CANDIDATE_RESTORATION_PEER_PENDING_NOT_INVOKED"
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "current_helper"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "588cdf231f5d1a40d09224c5d64fa790b183ac43",
        "sha256": "3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af",
        "bytes": 577736
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "current_manifest"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "logical": {
          "blob": "0c291ef3c3870d3f772a2a4b198b15b29e36b1be",
          "sha256": "34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805",
          "bytes": 3288581
        },
        "storage": "TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB",
        "transport": {
          "blob": "8dcaffd63a1674253cd794b68c8affa9173b40df",
          "sha256": "217ed1c7df0f3809f33a19dfc143d930372173f9be1b1174766824075fcbf437",
          "bytes": 1707
        },
        "parts": [
          {
            "index": 0,
            "start_utf16": 0,
            "end_utf16": 1199939,
            "pin": {
              "blob": "1c2910748210adaa2e9356541f3303cc2122746a",
              "sha256": "1a639fafaa15246b00edca594c8f8edc5727cec3664b5d505bdfe64f7f05de73",
              "bytes": 1200000
            }
          },
          {
            "index": 1,
            "start_utf16": 1199939,
            "end_utf16": 2398855,
            "pin": {
              "blob": "ea0734baf1828ccbf6e6855650fc40c8835eb32f",
              "sha256": "c28f8b544a84cc3ecd4c0c358990fe63de9cf0b71b0115903bf891fa1440da14",
              "bytes": 1200000
            }
          },
          {
            "index": 2,
            "start_utf16": 2398855,
            "end_utf16": 3286448,
            "pin": {
              "blob": "3e3e2b11ea20682cbbf8465de9fdef13194e5029",
              "sha256": "891e5d2653baac595e4c89d3e8bf4941371bb418ed6a17e8a8f187d6d76f5ead",
              "bytes": 888581
            }
          }
        ]
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "current_registry"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "1dd5d1a0990e5843ee896f7f3817b4762c66815b",
        "sha256": "3fa757243145a3f8a50a4c951320270af8d2ca1f84998a61261a0ba474589a76",
        "bytes": 75518
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "current_metadata"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "a136d213c759cb554c2d6ecd493b92d4c1f94a75",
        "sha256": "9c969ae975a0bdea9d00d8000858d8619be5b3d3660c0271bd944590bf1ab493",
        "bytes": 1947262
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "current_union_peer"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "99d4f9066a034423fc64bc1240b8184f21b0a9f7",
        "sha256": "4e8c4e0141782e8fd029f98a317d251041138d248d74037f350b86c00de1cb3c",
        "bytes": 94037
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "actual_union_reviewer"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": "/root"
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "separate_Root_union_adoption"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "97fd00d293fc09b31a376aee4266ef7cc6dfecd0",
        "sha256": "a696f4bec8d7d9516d108e499c6d4baccb1931e6ce1eb11a4f9f76e4b7be094a",
        "bytes": 2634
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "baseline_complete_restoration_peer"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "6eb3468f20ed480488c4c1604993fc7d535705b7",
        "sha256": "3b1ab1421c824ebe1cb07e96ff23bc349bc5cae6465f0ff93ddc022f1d5d584e",
        "bytes": 54969
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "baseline_successful_transport_peer"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "3a849afa8422867fbc6da565beb5ce826c10f559",
        "sha256": "fb116998b98d80e694ce911a401373044a70e789f1d6b4b0c42e36a42bb35265",
        "bytes": 6781
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "baseline_complete_current_API"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "1d3a64b41c84abe77d008f990da7b7e331553ea2",
        "sha256": "0783862e3050077b0a17804a28d21d8af12f92c8333ca266083878e0e1417739",
        "bytes": 1333335
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "baseline_complete_current_caller"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "1d95782bdfe2e27c024236e3983c4401bccfd7da",
        "sha256": "a578549d9ec9e2473f3283d3e65c96dac4ac3cfd2332c2370aae07b50d308f36",
        "bytes": 52808
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "baseline_original_source_before_transport_repair"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "8cb888ed7f29a52232bfa3f34b08ffa2ca80d9d4",
        "sha256": "6afcbc6d799dbbb8b21ce9a802fd36ea48a0699e23dc4e16297469a2f1550769",
        "bytes": 530220
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "current_restoration_independent_peer"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": null
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "current_restoration_independent_review_status"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": "REQUIRED_SEPARATE_ROOT_REVIEW"
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "public_API"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "signature": "hydrate(manifest_path,registry_path,destination,receipt_path)",
        "call_arguments": [
          "manifest_path",
          "registry_path",
          "destination",
          "receipt_path"
        ],
        "receipt_ordered_fields": [
          "schema",
          "status",
          "manifest_sha256",
          "registry_sha256",
          "dependency_pairs",
          "members",
          "member_count",
          "raw_member_bytes",
          "proof_invocations",
          "accepted_proof_rebuilds",
          "acceptance_delta",
          "new_mathematical_verification",
          "project_code_invoked",
          "historical_project_edges",
          "accepted_project_edges",
          "restoration_partition",
          "historical_source_null_size_and_trace_metadata_unchanged",
          "exporter04_original_fingerprint_checks",
          "archive_original_verification",
          "added_original_verification",
          "added_original_pairs",
          "added_original_members",
          "original136_records_and_transport_unchanged",
          "archive_source_object_parts_validated",
          "archive_source_object_members_validated",
          "trace_validation_scope",
          "original39_authority",
          "original39_root_terminal_binding",
          "fetched_blobs",
          "fetched_raw_bytes",
          "input_controls_unchanged_before_after",
          "final_exact_inventory_and_readonly_modes_checked",
          "materialization",
          "original_files_modified",
          "hardlinks_or_original_inodes_claimed",
          "standalone_raw_object_git_publication_claimed",
          "prior_failed_exports_or_mathematical_statuses_changed",
          "global_cap_or_causal_registry_admission_claimed",
          "transport_policy",
          "transport_retry_elapsed_budget_seconds",
          "transport_maximum_retries",
          "transport_retries_started",
          "transport_diagnostics"
        ],
        "helper_filename": "hydrate_actual196_history189.py",
        "manifest_filename": "actual196_history189_manifest.json",
        "manifest_schema": "p196.actual196-eleven-core189.restoration-manifest.v1",
        "result_schema": "p196.actual196-eleven-core189.data-hydration-result.v1",
        "returned_fetch_fields": [
          "fetched_blobs",
          "fetched_raw_bytes"
        ],
        "fetched_unique_blobs_is_derived_not_a_receipt_field": true,
        "complete_manifest_dictionary_required": true,
        "local_manifest_file_required_complete_UTF8": true,
        "manifest_transport": {
          "logical": {
            "blob": "0c291ef3c3870d3f772a2a4b198b15b29e36b1be",
            "sha256": "34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805",
            "bytes": 3288581
          },
          "storage": "TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB",
          "transport": {
            "blob": "8dcaffd63a1674253cd794b68c8affa9173b40df",
            "sha256": "217ed1c7df0f3809f33a19dfc143d930372173f9be1b1174766824075fcbf437",
            "bytes": 1707
          },
          "parts": [
            {
              "index": 0,
              "start_utf16": 0,
              "end_utf16": 1199939,
              "pin": {
                "blob": "1c2910748210adaa2e9356541f3303cc2122746a",
                "sha256": "1a639fafaa15246b00edca594c8f8edc5727cec3664b5d505bdfe64f7f05de73",
                "bytes": 1200000
              }
            },
            {
              "index": 1,
              "start_utf16": 1199939,
              "end_utf16": 2398855,
              "pin": {
                "blob": "ea0734baf1828ccbf6e6855650fc40c8835eb32f",
                "sha256": "c28f8b544a84cc3ecd4c0c358990fe63de9cf0b71b0115903bf891fa1440da14",
                "bytes": 1200000
              }
            },
            {
              "index": 2,
              "start_utf16": 2398855,
              "end_utf16": 3286448,
              "pin": {
                "blob": "3e3e2b11ea20682cbbf8465de9fdef13194e5029",
                "sha256": "891e5d2653baac595e4c89d3e8bf4941371bb418ed6a17e8a8f187d6d76f5ead",
                "bytes": 888581
              }
            }
          ]
        },
        "returned_transport_policy": "SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_OR_MALFORMED_SUCCESSFUL_ENVELOPE"
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "counts"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "pairs": 189,
        "members": 378,
        "source_bytes": 2346922,
        "object_bytes": 141542024,
        "raw_member_bytes": 143888946,
        "project_edges": 297,
        "original_pair_bindings": 53,
        "unique_fetches": 665,
        "transport_bytes": 130996640,
        "prior_fetches_preserved_in_catalog_order": 636,
        "new_ordered_get_sites": 30,
        "new_unique_fetches": 29,
        "prior_pair_bindings_preserved": 52,
        "receipt_fields": 43
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "transport_policy"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "direct_fetch_bytes": 2097152,
        "maximum_record_decoded_bytes": 67108864,
        "aggregate_decoded_limit": 143888946,
        "shared_retry_seconds": 300,
        "shared_maximum_retries": 3,
        "baseline188_manifest_physical_parts": 3,
        "baseline188_manifest_logical_bytes": 3017457,
        "current_manifest_physical_parts": 3,
        "maximum_current_manifest_part_bytes": 1200000,
        "logical_manifest_never_direct_fetched": true,
        "consumer_must_supply_complete_dictionary": true,
        "do_not_substitute_transport_descriptor_for_manifest": true,
        "current_returned_receipt_policy": "SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_OR_MALFORMED_SUCCESSFUL_ENVELOPE",
        "current_fetch_semantics_equal_to_successful_Core26": true,
        "complete_fetch_function_before": {
          "blob": "a6edf638cb790993d09e0535f17215f30665e3ed",
          "sha256": "4666999cbec158963cdea8fb8db0949368cdbbcf16ab9424f6c5a4c223a96c74",
          "bytes": 9650
        },
        "complete_fetch_function_after": {
          "blob": "a6edf638cb790993d09e0535f17215f30665e3ed",
          "sha256": "4666999cbec158963cdea8fb8db0949368cdbbcf16ab9424f6c5a4c223a96c74",
          "bytes": 9650
        },
        "baseline_successful_envelope_repair": {
          "current_helper": {
            "blob": "ece92ad849a660d0550ff9a92fd66fb0af1dbc69",
            "sha256": "61d797754ff78ac19cccefce23777998f514bd526cb576b0c6b041a5a3404571",
            "bytes": 534638
          },
          "original_helper": {
            "blob": "8cb888ed7f29a52232bfa3f34b08ffa2ca80d9d4",
            "sha256": "6afcbc6d799dbbb8b21ce9a802fd36ea48a0699e23dc4e16297469a2f1550769",
            "bytes": 530220
          },
          "malformed_success_retries_per_blob": 1,
          "shared_retry_count_maximum": 3,
          "shared_elapsed_seconds": 300,
          "read_chunk_maximum": 65536,
          "envelope_limit": "2 * expected decoded blob bytes + 65536",
          "read_oversize_sentinel_bytes": 1,
          "malformed_success_delay_seconds": 1,
          "successful_parse_failures_only": [
            "json.JSONDecodeError",
            "UnicodeDecodeError"
          ],
          "Content_Length": "Single bounded decimal value is diagnostic only; absent, invalid or repeated values never override parsed-envelope acceptance checks.",
          "valid_envelope_identity_size_encoding_content_hash_failures": "STOP_WITHOUT_RETRY",
          "HTTPError_policy": "Complete original classification, authorization, delay, redaction and budget block remains byte-identical, apart from the necessary continue after its retry.",
          "same_request_endpoint_token_required": true,
          "per_blob_cache_guard": "Unchanged hydrate get() cache invokes fetch_blob once per successful blob identity; any terminal fetch error aborts hydration.",
          "safe_success_diagnostic_fields": [
            "blob",
            "part_index",
            "http_status",
            "expected_blob_bytes",
            "wire_bytes",
            "wire_byte_limit",
            "content_length",
            "content_length_status",
            "read_to_eof",
            "parse_character_offset",
            "parse_byte_offset",
            "parse_line",
            "parse_column",
            "parse_error_type",
            "retries_already_started",
            "malformed_success_retries_for_blob",
            "classification",
            "retry_eligible",
            "decision",
            "required_delay_seconds"
          ],
          "successful_response_body_or_token_logged": false,
          "original_network_cause_certified": false
        },
        "historical_manifest_transport_policy_dictionary": {
          "name": "SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_ONLY",
          "elapsed_retry_budget_seconds": 300,
          "maximum_retries": 3,
          "shared_across_one_hydrate_invocation": true,
          "diagnostics_maximum": 4
        },
        "historical_manifest_policy_is_not_current_receipt_policy": true
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "axiom_policy"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "policy": "EACH_EXACT_CANONICAL_AXIOM_LIST_IS_A_SUBSET_OF_ALLOWED_STANDARD_AXIOMS",
        "allowed": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "exact_canonical_metadata_target_and_original_receipt_maps_equal": true,
        "all_three_or_empty_required": false,
        "new_endpoint_count": 20,
        "proper_nonempty_allowed_subset_endpoint_count": 11,
        "old_target_specific_exact_authority_checks_preserved": true
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "publication_qualifications"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "canonical_object_standalone_git_publication_claimed": false,
        "no_original_target_object_flag_invented": true,
        "full_original_target_receipt_and_canonical_record_preserved": true,
        "original_same_run_predecessors": [],
        "accepted_direct_import_modules": [
          "P196.Actual196TenNineSixIncomingModes"
        ],
        "same_run_maps_are_not_direct_import_sets": true,
        "original_windows_closed": true
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "complete_current_union_authority_assertions"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "schema": "P196_FIXED189_ACTUAL_CLOSED_UNION_AUTHORITY_ASSERTIONS_V1",
        "actual_independent_reviewer": "/root",
        "separate_final_adoption_owner": "/root",
        "review": {
          "blob": "99d4f9066a034423fc64bc1240b8184f21b0a9f7",
          "sha256": "4e8c4e0141782e8fd029f98a317d251041138d248d74037f350b86c00de1cb3c",
          "bytes": 94037
        },
        "Root_adoption": {
          "blob": "97fd00d293fc09b31a376aee4266ef7cc6dfecd0",
          "sha256": "a696f4bec8d7d9516d108e499c6d4baccb1931e6ce1eb11a4f9f76e4b7be094a",
          "bytes": 2634
        },
        "current_registry": {
          "blob": "1dd5d1a0990e5843ee896f7f3817b4762c66815b",
          "sha256": "3fa757243145a3f8a50a4c951320270af8d2ca1f84998a61261a0ba474589a76",
          "bytes": 75518
        },
        "current_metadata": {
          "blob": "a136d213c759cb554c2d6ecd493b92d4c1f94a75",
          "sha256": "9c969ae975a0bdea9d00d8000858d8619be5b3d3660c0271bd944590bf1ab493",
          "bytes": 1947262
        },
        "counts": {
          "pairs": 189,
          "members": 378,
          "raw_member_bytes": 143888946
        },
        "review_complete_required_field_assertions": [
          {
            "path": [
              "schema"
            ],
            "expected": "p196.core27.fixed189.root-review.v1"
          },
          {
            "path": [
              "reviewer"
            ],
            "expected": "/root"
          },
          {
            "path": [
              "status"
            ],
            "expected": "CLOSED_COMPLETE_INDEPENDENT_FIXED189_PASS637"
          },
          {
            "path": [
              "counts"
            ],
            "expected": {
              "independent_DATA": 625,
              "scope": 12,
              "total": 637,
              "failed": 0,
              "author_reproduction_inputs": 27,
              "author_reproduction_whole_outputs": 22,
              "author_reproduction_directions": 8,
              "author_reproduction_checks": 57,
              "complete_physical_output_readbacks": 20,
              "logical_only_outputs_reconstructed": 2,
              "pairs": 189,
              "members": 378,
              "raw_member_bytes": 143888946
            }
          },
          {
            "path": [
              "current_registry"
            ],
            "expected": {
              "blob": "1dd5d1a0990e5843ee896f7f3817b4762c66815b",
              "sha256": "3fa757243145a3f8a50a4c951320270af8d2ca1f84998a61261a0ba474589a76",
              "bytes": 75518
            }
          },
          {
            "path": [
              "current_metadata"
            ],
            "expected": {
              "blob": "a136d213c759cb554c2d6ecd493b92d4c1f94a75",
              "sha256": "9c969ae975a0bdea9d00d8000858d8619be5b3d3660c0271bd944590bf1ab493",
              "bytes": 1947262
            }
          },
          {
            "path": [
              "complete_API"
            ],
            "expected": {
              "blob": "374c271652ffbbf111777cbe6341ce342ff678cc",
              "sha256": "dc4d892cdcd93df4efcc9525159938141ef922b0c7325ab52fdf6854f2e180c4",
              "bytes": 2060409
            }
          },
          {
            "path": [
              "complete_dependency_closure"
            ],
            "expected": {
              "blob": "eb42a243977cf2bb3a79f7957614fc08e1260bee",
              "sha256": "a433a475b090e869680a7501c1ad24c8079cdebf742a95a5703ba0466e3c7eec",
              "bytes": 530607
            }
          },
          {
            "path": [
              "complete_required_restoration_input_contract"
            ],
            "expected": {
              "blob": "4dea110fa1c15a7c5e8376399a37308a38552a01",
              "sha256": "1357c5297772253a1fb3eae8137bc81360c7e3df35d52aa478a3714650fea616",
              "bytes": 250772
            }
          },
          {
            "path": [
              "canonical_admission"
            ],
            "expected": {
              "blob": "12bc6084efc9a6123bc024b1e95ab6cce7b9483e",
              "sha256": "6ab5a8d6d15c6cfb21d548a64a8a63c5bd30899e792f33d74742953e65157f76",
              "bytes": 16232
            }
          },
          {
            "path": [
              "owned_registry"
            ],
            "expected": {
              "blob": "83bbafbcf9a5fc543f26e2ef39d58191f26c90d6",
              "sha256": "cc52772079ec2ebff818e2b8f6b81baf65237bbaf69847f7723d7ea29a79d8fc",
              "bytes": 247084
            }
          },
          {
            "path": [
              "candidate_findings"
            ],
            "expected": []
          },
          {
            "path": [
              "candidate_changes"
            ],
            "expected": []
          },
          {
            "path": [
              "operations"
            ],
            "expected": {
              "raw_decodes": 0,
              "raw_object_reads": 0,
              "accepted_rebuilds": 0,
              "original_reruns": 0,
              "native_probes": 0,
              "proof_invocations": 0,
              "activation": false
            }
          },
          {
            "path": [
              "actual196_resolved"
            ],
            "expected": false
          }
        ],
        "Root_adoption_complete_required_field_assertions": [
          {
            "path": [
              "schema"
            ],
            "expected": "p196.core27.fixed189.root-adoption.v1"
          },
          {
            "path": [
              "owner"
            ],
            "expected": "/root"
          },
          {
            "path": [
              "status"
            ],
            "expected": "ADOPTED_FIXED189_ORIGINAL_CANONICAL_INPUT_UNION_ONLY"
          },
          {
            "path": [
              "actual_independent_review"
            ],
            "expected": {
              "blob": "99d4f9066a034423fc64bc1240b8184f21b0a9f7",
              "sha256": "4e8c4e0141782e8fd029f98a317d251041138d248d74037f350b86c00de1cb3c",
              "bytes": 94037
            }
          },
          {
            "path": [
              "author_intake"
            ],
            "expected": {
              "blob": "8dc541c650556a160a641230a65c8203e35170ae",
              "sha256": "2941e38f334f2f5348b1fa70b45476df6c36967d02436fb8a95d4967e4e9daa6",
              "bytes": 20969
            }
          },
          {
            "path": [
              "author_index"
            ],
            "expected": {
              "blob": "5b6d863e2297dc9195b50ad9bce1e3aedbbc2bc1",
              "sha256": "af1fffe43463578404dbaaa188af091bb95af239990bfa119c0356eb6e2fefd0",
              "bytes": 15654
            }
          },
          {
            "path": [
              "current_registry"
            ],
            "expected": {
              "blob": "1dd5d1a0990e5843ee896f7f3817b4762c66815b",
              "sha256": "3fa757243145a3f8a50a4c951320270af8d2ca1f84998a61261a0ba474589a76",
              "bytes": 75518
            }
          },
          {
            "path": [
              "current_metadata"
            ],
            "expected": {
              "blob": "a136d213c759cb554c2d6ecd493b92d4c1f94a75",
              "sha256": "9c969ae975a0bdea9d00d8000858d8619be5b3d3660c0271bd944590bf1ab493",
              "bytes": 1947262
            }
          },
          {
            "path": [
              "complete_API"
            ],
            "expected": {
              "blob": "374c271652ffbbf111777cbe6341ce342ff678cc",
              "sha256": "dc4d892cdcd93df4efcc9525159938141ef922b0c7325ab52fdf6854f2e180c4",
              "bytes": 2060409
            }
          },
          {
            "path": [
              "complete_dependency_closure"
            ],
            "expected": {
              "blob": "eb42a243977cf2bb3a79f7957614fc08e1260bee",
              "sha256": "a433a475b090e869680a7501c1ad24c8079cdebf742a95a5703ba0466e3c7eec",
              "bytes": 530607
            }
          },
          {
            "path": [
              "complete_required_restoration_input_contract"
            ],
            "expected": {
              "blob": "4dea110fa1c15a7c5e8376399a37308a38552a01",
              "sha256": "1357c5297772253a1fb3eae8137bc81360c7e3df35d52aa478a3714650fea616",
              "bytes": 250772
            }
          },
          {
            "path": [
              "canonical_admission"
            ],
            "expected": {
              "blob": "12bc6084efc9a6123bc024b1e95ab6cce7b9483e",
              "sha256": "6ab5a8d6d15c6cfb21d548a64a8a63c5bd30899e792f33d74742953e65157f76",
              "bytes": 16232
            }
          },
          {
            "path": [
              "owned_registry"
            ],
            "expected": {
              "blob": "83bbafbcf9a5fc543f26e2ef39d58191f26c90d6",
              "sha256": "cc52772079ec2ebff818e2b8f6b81baf65237bbaf69847f7723d7ea29a79d8fc",
              "bytes": 247084
            }
          },
          {
            "path": [
              "scope"
            ],
            "expected": {
              "pairs": 189,
              "members": 378,
              "raw_member_bytes": 143888946,
              "old_records_retained": 188,
              "one_original_completed_pair_added": true,
              "failed_targets_added": 0,
              "blocked_targets_added": 0,
              "new_proof_admissions": 0,
              "owned_registry_count": 238
            }
          },
          {
            "path": [
              "new_restoration_pending"
            ],
            "expected": true
          },
          {
            "path": [
              "new_source_cut_pending"
            ],
            "expected": true
          },
          {
            "path": [
              "new_runtime_pending"
            ],
            "expected": true
          },
          {
            "path": [
              "source_commit_created"
            ],
            "expected": false
          },
          {
            "path": [
              "ref_created"
            ],
            "expected": false
          },
          {
            "path": [
              "activation"
            ],
            "expected": false
          },
          {
            "path": [
              "original_Core26_immutable"
            ],
            "expected": true
          },
          {
            "path": [
              "original_raw_windows_closed"
            ],
            "expected": true
          },
          {
            "path": [
              "actual196_resolved"
            ],
            "expected": false
          }
        ],
        "historical_author_null_review_fields_preserved": true,
        "original_review_pending_adoption_field_preserved": true,
        "current_adoption_bound_separately": true
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "complete_required_restoration_input_contract"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "4dea110fa1c15a7c5e8376399a37308a38552a01",
        "sha256": "1357c5297772253a1fb3eae8137bc81360c7e3df35d52aa478a3714650fea616",
        "bytes": 250772
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "new_original_pair"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "module": "P196.Actual196TenNineSixGrowingMode",
        "canonical_admission": {
          "blob": "12bc6084efc9a6123bc024b1e95ab6cce7b9483e",
          "sha256": "6ab5a8d6d15c6cfb21d548a64a8a63c5bd30899e792f33d74742953e65157f76",
          "bytes": 16232
        },
        "source": {
          "blob": "9e6566ece742b893ad1879a9cd80d059ce6f12f7",
          "sha256": "b98556ef4b82d2195462a91d4fccf379ed118317ba3902d7f7492251b2934b07",
          "bytes": 29687
        },
        "object": {
          "blob": "5f4b52cec9113c0e069904231cbea3b38b3766af",
          "sha256": "9b749309baefefdf5dd62e8a1246b3814e4cc5991698c38bab8a177b854017d0",
          "bytes": 1606280
        },
        "actual_original_metadata_review": {
          "blob": "a3929cf945dc4083b988a482a48d38ed8a92deb6",
          "sha256": "0cfb5e531b212f9702dcb95808a668ed1ec940d400d035373232db21adeefb64",
          "bytes": 450165
        },
        "actual_original_metadata_reviewer": "/root/cap_analysis",
        "closed_Root_raw_seal": {
          "blob": "085180469541f7dee75eaa2ac535df320c77629d",
          "sha256": "ae3f7056e5e56665365856ddfb322a52a8e8ad084d94bc538802da035ecf1ff4",
          "bytes": 3116
        },
        "canonical_owned_registry": {
          "blob": "83bbafbcf9a5fc543f26e2ef39d58191f26c90d6",
          "sha256": "cc52772079ec2ebff818e2b8f6b81baf65237bbaf69847f7723d7ea29a79d8fc",
          "bytes": 247084
        },
        "whole_original_outcome": {
          "completed": 1,
          "failed": 1,
          "blocked": 19,
          "successful_endpoints": 20
        },
        "source_math_review": {
          "blob": "85d4896d8300e54b8781be654a981ea6e90b5d45",
          "sha256": "00373c1f8300cfdebdea05eda6110fc218e71cfc189052074631f219f1d70452",
          "bytes": 10616
        },
        "source_review_creation_strict_pending_label_preserved": true,
        "new_canonical_admission_bound_separately": true
      }
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "original_source_parent_boundary"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": "01d0af122348e0050fa785a0341275687aecaed6"
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "creation_time_pending_labels_preserved_in_registry_metadata_source_peer_raw_seal_and_baseline_caller"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "current_final_union_adoption_supplied_separately"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "no_proof_or_object_operations_during_authoring"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "sourcecut_runtime_inner_outer_and_activation_separate"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "complete_readonly_output_expected"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "accepted_proof_rebuilds"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 0
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "actual196_resolved"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": false
    },
    {
      "path": [
        "complete_current_restoration_caller_contract",
        "required_fresh_integration"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "manifest_assembly": {
          "required": true,
          "complete_logical_dictionary": {
            "blob": "0c291ef3c3870d3f772a2a4b198b15b29e36b1be",
            "sha256": "34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805",
            "bytes": 3288581
          },
          "physical_transport": {
            "blob": "8dcaffd63a1674253cd794b68c8affa9173b40df",
            "sha256": "217ed1c7df0f3809f33a19dfc143d930372173f9be1b1174766824075fcbf437",
            "bytes": 1707
          },
          "parts": [
            {
              "index": 0,
              "start_utf16": 0,
              "end_utf16": 1199939,
              "pin": {
                "blob": "1c2910748210adaa2e9356541f3303cc2122746a",
                "sha256": "1a639fafaa15246b00edca594c8f8edc5727cec3664b5d505bdfe64f7f05de73",
                "bytes": 1200000
              }
            },
            {
              "index": 1,
              "start_utf16": 1199939,
              "end_utf16": 2398855,
              "pin": {
                "blob": "ea0734baf1828ccbf6e6855650fc40c8835eb32f",
                "sha256": "c28f8b544a84cc3ecd4c0c358990fe63de9cf0b71b0115903bf891fa1440da14",
                "bytes": 1200000
              }
            },
            {
              "index": 2,
              "start_utf16": 2398855,
              "end_utf16": 3286448,
              "pin": {
                "blob": "3e3e2b11ea20682cbbf8465de9fdef13194e5029",
                "sha256": "891e5d2653baac595e4c89d3e8bf4941371bb418ed6a17e8a8f187d6d76f5ead",
                "bytes": 888581
              }
            }
          ],
          "reconstruct_UTF8_in_order_without_separator": true,
          "hash_check_full_object_before_JSON_parse": true,
          "readonly_local_file": true,
          "physical_controls_exclude_logical_blob": true,
          "runtime_inventory_includes_derived_manifest": true
        },
        "fixture": {
          "baseline_exact_fixture": {
            "blob": "48441d5ae78483119cc0bda87e04b905f249bba3",
            "sha256": "547db0c5c73856d5ab5c2432633099244e342b8d75e8bc9d8b2386e200ed9455",
            "bytes": 14587
          },
          "required_helper_identity": {
            "blob": "588cdf231f5d1a40d09224c5d64fa790b183ac43",
            "sha256": "3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af",
            "bytes": 577736
          },
          "unchanged_test_count": 12,
          "requirement": "The fresh Core27 integration must substitute only the exact helper identity in the already-reviewed fixture, preserve all twelve test bodies, and execute that fixture before actual hydration.",
          "current_execution_claimed": false
        },
        "current_receipt_policy": "SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_OR_MALFORMED_SUCCESSFUL_ENVELOPE",
        "retain_all43_ordered_fields": true,
        "call_arguments": [
          "manifest_path",
          "registry_path",
          "destination",
          "receipt_path"
        ],
        "accepted_input_counts": {
          "pairs": 189,
          "members": 378,
          "source_bytes": 2346922,
          "object_bytes": 141542024,
          "raw_member_bytes": 143888946,
          "project_edges": 297,
          "original_pair_bindings": 53,
          "unique_fetches": 665,
          "transport_bytes": 130996640,
          "prior_fetches_preserved_in_catalog_order": 636,
          "new_ordered_get_sites": 30,
          "new_unique_fetches": 29,
          "prior_pair_bindings_preserved": 52,
          "receipt_fields": 43
        },
        "separate_sourcecut_scope": {
          "separate": true,
          "targets": 20,
          "prints": 200,
          "source_bytes": 485042,
          "only_repair": "ada78b40f1f49b6fe06191d216e44d5c801a3916"
        }
      }
    },
    {
      "path": [
        "current_runtime_derivative_peer"
      ],
      "before_exists": true,
      "before": null,
      "after_exists": false
    },
    {
      "path": [
        "original_Core24_complete_metadata"
      ],
      "before_exists": true,
      "before": {
        "blob": "d8925a0aae3daaca51047a898de3e523cc8f2d69",
        "sha256": "e98d2b5974e966a5fba9b9b55f9f7cc4483c61639c86da06dd2af20924419edb",
        "bytes": 72435
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core24_identity"
      ],
      "before_exists": true,
      "before": {
        "repository": "taco-jpg/p196-algorithm",
        "run_id": 52294454491,
        "run_attempt": 1,
        "job_id": 161725740839,
        "event": "push",
        "branch": "research/2fda-hosted-actual196-eleven-core24",
        "source_commit": "c7b4bb68b923992984773e33fa57d52d5a2f5272",
        "source_parent": "51f787ad9bcda9a1941af2c9f6676eec870b8b70",
        "terminal_commit": "b64c6acc87146e53eef42c2e05fdb9cdb1301448",
        "terminal_parent": "c7b4bb68b923992984773e33fa57d52d5a2f5272",
        "report_root_tree": "734a3e4032125e9a6afc45c55a9ba692840cf562",
        "status": "FAILURE",
        "report_prefix": "reports/research/TwoFdaActual196ElevenCore24/52294454491_1/core"
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core24_outcome"
      ],
      "before_exists": true,
      "before": {
        "status": "FAILURE",
        "completed": 1,
        "failed": 1,
        "blocked": 20,
        "successful_endpoints": 12,
        "completed_modules": [
          "P196.Actual196TenNineSixIncomingModes"
        ],
        "failed_modules": [
          "P196.Actual196TenNineSixGrowingMode"
        ],
        "blocked_modules": [
          "P196.Actual196NineNineSixteenIncomingModes",
          "P196.Actual196TenNineSixExclusion",
          "P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch",
          "P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion",
          "P196.Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch",
          "P196.Actual196BSecondNongrowingRootOneLowSixthTen",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenTransport",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen"
        ]
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core24_outcome_preserved"
      ],
      "before_exists": true,
      "before": true,
      "after_exists": false
    },
    {
      "path": [
        "current_canonical_IncomingModes_admission"
      ],
      "before_exists": true,
      "before": {
        "blob": "37ea60d34443cbee43ab09c1b8e17bfbc833d4b9",
        "sha256": "2f2b0e7413c5bfafacb933af4371a2332c306e27a5edfa46a27919def2afd267",
        "bytes": 327876
      },
      "after_exists": false
    },
    {
      "path": [
        "current_closed_original_raw_seal"
      ],
      "before_exists": true,
      "before": {
        "blob": "bccde111bb4095ff102a285d3f716823782a118f",
        "sha256": "e17e8b87277e15cedc333884f7e2a6eb48443835fea9525e1a529355a6d6307d",
        "bytes": 3083
      },
      "after_exists": false
    },
    {
      "path": [
        "operations",
        "raw_member_decodes"
      ],
      "before_exists": true,
      "before": 0,
      "after_exists": false
    },
    {
      "path": [
        "operations",
        "accepted_rebuilds"
      ],
      "before_exists": true,
      "before": 0,
      "after_exists": false
    },
    {
      "path": [
        "operations",
        "inverse_queries"
      ],
      "before_exists": true,
      "before": 0,
      "after_exists": false
    },
    {
      "path": [
        "operations",
        "native_probes"
      ],
      "before_exists": true,
      "before": 0,
      "after_exists": false
    },
    {
      "path": [
        "operations",
        "source_commit_mutations"
      ],
      "before_exists": true,
      "before": 0,
      "after_exists": false
    },
    {
      "path": [
        "operations",
        "runtime_invocations"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 0
    },
    {
      "path": [
        "operations",
        "Python_fixture_invocations"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 0
    },
    {
      "path": [
        "operations",
        "raw_decodes"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 0
    },
    {
      "path": [
        "operations",
        "original_log_recaptures"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": 0
    },
    {
      "path": [
        "actual_current_sourcecut_peer_intake"
      ],
      "before_exists": true,
      "before": {
        "blob": "bec82d63018e377e784524564c6a488e0f75e6ed",
        "sha256": "9abd140b99992cd615a7f999a740ff962ec03e60b10711d322637bc19104ce8a",
        "bytes": 4289
      },
      "after_exists": false
    },
    {
      "path": [
        "actual_current_sourcecut_peer_index"
      ],
      "before_exists": true,
      "before": {
        "blob": "7e617a104d3c3c159f01d1b307faff5ba7c3dd10",
        "sha256": "54357f7a0d560b57943f3b8d04951ed423f88956db5c7654d2365d84376e7708",
        "bytes": 17149
      },
      "after_exists": false
    },
    {
      "path": [
        "complete_current_cut_review_contract"
      ],
      "before_exists": true,
      "before": {
        "baseline_actual_peer": {
          "blob": "2ff1187900abb5dc7cb5e6c0ab9b7954030dacf3",
          "sha256": "e3753a536c493824a3ba6c1d49844da47ece2bac08d5d6853afca1e8b6af6439",
          "bytes": 176470
        },
        "mathematical_targets_and_contracts_unchanged": true,
        "current_metadata_derivative": {
          "blob": "dbabc2668ebeef958de5e2df5febe2047ba6cf27",
          "sha256": "3a914d43193d5210739baa5cd269885a60c92942a6e3830a6d18c198db2b6466",
          "bytes": 10906
        },
        "current_full_selection": {
          "blob": "cc27d08d1a891eac4d0babb9553e7cc1d9354be4",
          "sha256": "572801f7b5bc302b90aeac234d3f688a3be8db8eeae0d9f64426d15b75f8e76d",
          "bytes": 1298268
        },
        "current_full_cut": {
          "blob": "f1eb2897716bd1838fab4fc2c8e012a745016a06",
          "sha256": "66ff7e46e33594bdbc55e50b337defb44e652032306baff823eaaf27d243fb78",
          "bytes": 2036088
        },
        "current_combined_review_pending": true
      },
      "after_exists": false
    },
    {
      "path": [
        "historical_Core25_complete_current_cut_review_contract"
      ],
      "before_exists": true,
      "before": {
        "schema": "p196.core25.complete-sourcecut-consumer-contract.v1",
        "author": "/root/cap_analysis",
        "requested_independent_reviewer": "/root/orbit_route",
        "Root_activation_owner": "/root",
        "status": "COMPLETE_AUTHOR_CONSUMER_REQUIRES_INDEPENDENT_SOURCECUT_RESTORATION_RUNTIME_AND_INTEGRATION_GATES",
        "sourcecut": {
          "blob": "ff4a853239a7a10301a0a1f7d80172482074d198",
          "sha256": "654c167e1864089c97d4d0ebe278480dc874305a4963186613fbc6db03430b3e",
          "bytes": 2028279
        },
        "selection": {
          "blob": "0698a7ce43bae34708bd5f9fc571828bfbf37e8d",
          "sha256": "bfe0191175b66a9e9140c025b99bcb803341f4b62efb3ce721c8654f558957f8",
          "bytes": 1288568
        },
        "full_source_recovery": {
          "blob": "18d27c67f4cd74a8b6d5a654194c23337c7e641b",
          "sha256": "28f041ee0d4e2e8be725d90340a7e6bd7ff0dfc361af5d14b8121bccf7708e50",
          "bytes": 582518
        },
        "complete_current_API": {
          "blob": "091db07c957a321f8b067b34764d045d60d8fb61",
          "sha256": "60b498574dee0b47163b74831a03232e507fb51817adb3f5ebfa526be88244cd",
          "bytes": 527969
        },
        "complete_current_closure": {
          "blob": "5809a3c544f2e9a3b7fefe8a460f6c93e4f603aa",
          "sha256": "a732ed24ebb87ad4e86440af07184510dc684621545fcb4135cb2d5841db7aed",
          "bytes": 1409686
        },
        "complete_source_successor_history": {
          "blob": "3f6c0d77af4827724b3f0e6baa7b6ef3dd950531",
          "sha256": "d42f4d7a521932b589537887c860e95af0be074f8e9073686d6442c5820c2144",
          "bytes": 183876
        },
        "complete_first_target_contract": {
          "blob": "0c78d05fd0bf098ae55727e73845904b1921a84c",
          "sha256": "9e279ae592266f9bdf8fbe3cfc8596116dd0089c6a8ea2717e379059311a70c0",
          "bytes": 108645
        },
        "complete_current_restoration_peer_qualification": {
          "blob": "4cd0e00a0fa6e79db60ec5b0ae34afbeda54dc06",
          "sha256": "a6437b7177615034c3fc396c69eb74a2b45db2678e388e7770927d0803b4a220",
          "bytes": 58262
        },
        "parent": "b64c6acc87146e53eef42c2e05fdb9cdb1301448",
        "parent_identity": {
          "commit": "b64c6acc87146e53eef42c2e05fdb9cdb1301448",
          "tree": "093c07c8ed585e81fe6b4d54e41711ffb73b0511",
          "sole_parent": "c7b4bb68b923992984773e33fa57d52d5a2f5272"
        },
        "placement": {
          "branch": "research/2fda-hosted-actual196-eleven-core25",
          "application": "research/ci/2fda_actual196_eleven_core25",
          "workflow": ".github/workflows/2fda-hosted-actual196-eleven-core25.yml",
          "report_prefix": "reports/research/TwoFdaActual196ElevenCore25",
          "plan_schema": "p196.hosted-actual196-eleven-core25.plan.v1",
          "wrapper_schema": "p196.hosted-actual196-eleven-core25.wrapper-pins.v1",
          "runtime_root": "p196-hosted-actual196-eleven-core25",
          "output_path": "outputs/hosted_actual196_eleven_core25_core_attempt01"
        },
        "counts": {
          "targets": 21,
          "prints": 220,
          "source_bytes": 514456,
          "input_pairs": 188,
          "input_members": 376,
          "input_raw_bytes": 142252979,
          "consumed_accepted_modules": 94,
          "restored_unused_accepted_modules": 94,
          "pending_history_dependencies": 0,
          "closure_nodes": 115,
          "project_edges": 183,
          "external_edges": 3,
          "direct_target_imports": 26,
          "direct_target_to_target_edges": 20,
          "direct_target_to_accepted_edges": 6
        },
        "input_authority": {
          "registry": {
            "blob": "775c82f3ff4313d3a6bda10fee93701c967ead76",
            "sha256": "673afd502164c9d5d36c4c17c754951e63db4efe0df32b61a1922fa75784d91c",
            "bytes": 74826
          },
          "metadata": {
            "blob": "87d66eb39d72789024f7a1f829467520d4014694",
            "sha256": "f1ce6eea7b82b36897765fa61f15338d12e05ae186d5e5d752636756450f023f",
            "bytes": 1770052
          },
          "complete_union_API": {
            "blob": "9fc7beea004db0fe4f70e9c78734ca7cf052ddb6",
            "sha256": "5ddcdaed37b208b94c090271fd62c48e21530c2325894cac59ea28ca2ad219b2",
            "bytes": 1743921
          },
          "complete_union_closure": {
            "blob": "2a5c0d653d7bb501a5b50bdf6fb65d62c21ff67b",
            "sha256": "b985b50fde4ebf100cbe283385cdd6753d0d14c55862c4e9b106747bdee16449",
            "bytes": 513588
          },
          "union_intake": {
            "blob": "86fd7f77646404f160b66e48464c5f5d6dc0eeac",
            "sha256": "fb7a6d6e42cea292e26850bdf1c2281283c40bb0e03d7802750a178db67df304",
            "bytes": 13041
          },
          "independent_union_review": {
            "blob": "f0823e3fb6c20bcaa16ca0a866041e4e68d6da4d",
            "sha256": "da38e406c860467729bce1ce562376f006c054029a9a2fba2074b74e0cdeed5f",
            "bytes": 26901
          },
          "actual_independent_union_reviewer": "/root/orbit_route",
          "independent_union_review_status": "CLOSED_COMPLETE_INDEPENDENT_PASS5475_ROOT_ADOPTION_SEPARATE",
          "separate_Root_adoption": {
            "blob": "a0308a9b90d4c39a84fef1ee16c8f81b9a712597",
            "sha256": "96db18330f834b76fc351f819828fff536c6e5193088a9833643852f849cba48",
            "bytes": 15509
          },
          "separate_Root_adoption_status": "ADOPTED_FIXED188_ORIGINAL_CANONICAL_INPUT_UNION_ONLY",
          "canonical_Core24_admission": {
            "blob": "37ea60d34443cbee43ab09c1b8e17bfbc833d4b9",
            "sha256": "2f2b0e7413c5bfafacb933af4371a2332c306e27a5edfa46a27919def2afd267",
            "bytes": 327876
          },
          "canonical_Core24_intake": {
            "blob": "739c42f5e18ce45fcead46ff03b4f48e1d2298ad",
            "sha256": "cecdb24507fc5696c06cb382ff3011d537e4826e4ee2288912e1e583eb7cfab5",
            "bytes": 2084
          },
          "original_once_only_raw_seal": {
            "blob": "bccde111bb4095ff102a285d3f716823782a118f",
            "sha256": "e17e8b87277e15cedc333884f7e2a6eb48443835fea9525e1a529355a6d6307d",
            "bytes": 3083
          },
          "original_complete_metadata_review": {
            "blob": "d8925a0aae3daaca51047a898de3e523cc8f2d69",
            "sha256": "e98d2b5974e966a5fba9b9b55f9f7cc4483c61639c86da06dd2af20924419edb",
            "bytes": 72435
          },
          "original_encoded_copy": {
            "blob": "830eab5e32a828805ca651214ed0f837842b6ee2",
            "sha256": "9f9d68790a7f33c5e14d360c6d50834e6ca1900511ec7b6d09593d2356412679",
            "bytes": 542274
          },
          "original_encoded_transport": {
            "blob": "a5fb949d830b0d4d69c57c72db044b479f43da31",
            "sha256": "a18148e059b7927de26776848ee130b300782d3b59cc69f2e56fad13994529cc",
            "bytes": 7154
          },
          "baseline187_authority": {
            "registry": {
              "blob": "f64f2e60c28b651e603477d7dbc455a328c56951",
              "sha256": "9c4d2daa09df52b85f2eeb10dac87f58ef7e24e6472dca43585972f352c4ab3f",
              "bytes": 73947
            },
            "metadata": {
              "blob": "cf2effab20a6c64480f880d9e225309202cd6874",
              "sha256": "ff85602b87051f2ba1e07ab637f28631503e8a6d4248c4d07055718be853610b",
              "bytes": 1447551
            },
            "union_intake": {
              "blob": "9fa7f1d163d0b292a2724ddc3031b155c81d002c",
              "sha256": "114e1dc638608f0056199d1f52eb697ba9b88f952375d954a94f0610b4e5cd10",
              "bytes": 10176
            },
            "independent_union_review": {
              "blob": "196b22104247b1bff9e79261f6787156a0eae483",
              "sha256": "3364becc56d94a6f9f4fe6da8256a410b319075caccc369eee36edd7e8a705ad",
              "bytes": 9232
            },
            "independent_union_review_status": "COMPLETE_ROOT2737_AND_SEPARATE_ADOPTION",
            "separate_Root_adoption": {
              "blob": "509569f4b3e1807044e507dac5a2a481c6f0d12e",
              "sha256": "20b99046a11ca3f5a62e63301470383beaee24793621ec3acdac53c182c1e7b6",
              "bytes": 5151
            },
            "canonical_Core20_admission": {
              "blob": "895c841e2b926afc9ad252b26b1522dd51fb8ed9",
              "sha256": "d9c7e52a782f3b4d173a7bf325689654ad990c0918391d923dce1b1f7b741fd1",
              "bytes": 197465
            },
            "original_once_only_raw_seal": {
              "blob": "27181449fbcee3c7e21ac0607ceef9a518eda7df",
              "sha256": "66dee3b7120384eb0f1b6f9cf2e8822d556b4d79982f2c9ad80a0c13c276d01c",
              "bytes": 6484
            },
            "original_complete_metadata_review": {
              "blob": "3536fdb7bda29f3890361d667d0ad5361b56d730",
              "sha256": "60b3dc3dc82bd709da3fc01cfad3c823498797484e5269c2ad459a8a4fe80263",
              "bytes": 26172
            },
            "final_original_metadata_raw_join": {
              "blob": "50bf4158bd81269c7e0a2055a36b3d6da481bdf8",
              "sha256": "f39e07d5e8e7233b2c26cd3d57c1906e655e9862590425f862604f543566bbde",
              "bytes": 8832
            },
            "original_encoded_copy": {
              "blob": "3e9b63271c72bc901ff5cd96458b772584e5e9df",
              "sha256": "1c09d20523f71f41bb076a7479786e1600d297cb586a37a6b61365b2a0418ade",
              "bytes": 883283
            },
            "original_encoded_transport": {
              "blob": "0b5773ccc011db5ae750c498a7ded513b95433d3",
              "sha256": "03b56fb0da168a5d057bef91047b886b7da3b98c729a803fab1a1718d4159291",
              "bytes": 12032
            },
            "baseline185_authority": {
              "registry": {
                "blob": "450da3cfefde947f8e5b159c468d937b18ee8d04",
                "sha256": "68dcbbac74f49c884b76d2a90fe93c238a529b1d1d527d16a13becc0d6b238fa",
                "bytes": 71734
              },
              "metadata": {
                "blob": "321c3e5bd385f585ce5839fd1180d8929dcb364b",
                "sha256": "4fc78f91107e05f1d2fbb535057d25aa79337b55a7130037d5bd2bcb582a0494",
                "bytes": 1355321
              },
              "union_intake": {
                "blob": "504ee28afca41093ae0ed90591e4fd23b90733f9",
                "sha256": "5163966a165d12479ee033406cac84e0fa0b60d3bc0481e07ddf4781ded826f5",
                "bytes": 15586
              },
              "independent_union_review": {
                "blob": "811f03b9e5f9d28c8df153bd0c78dc9f6bc50ae5",
                "sha256": "e5dc4fe649cdf2fe4d75962a26092e7b6486c08deccbeb282e9ea3d78c927264",
                "bytes": 12523
              },
              "independent_union_review_status": "COMPLETE_INDEPENDENT_REVIEW_AND_SEPARATE_ROOT_ADOPTION",
              "canonical_Core18_admission": {
                "blob": "c4519d934b789d53fb2af83c5789aeec51f55c87",
                "sha256": "a4658c90a949d243667ee2f90246d480c251949874cf162613e307951280704f",
                "bytes": 461292
              },
              "original_once_only_raw_seal": {
                "blob": "bc8d665e977abadeba286108668f16f81fa308cd",
                "sha256": "a113238791af5a3c1688c35405b844679969b38490981c20129efa502284f66e",
                "bytes": 11622
              },
              "original_complete_metadata_review": {
                "blob": "201df0cf1ca7a3c52c9f648c5f3cdb1ac7a2f35b",
                "sha256": "ae836199bd38f81180edcdf2355a3684d173f1085efaf7d6ef0811da0da2232f",
                "bytes": 11913
              },
              "final_original_metadata_raw_join": {
                "blob": "29eb32663249147148567567959893e7bee5df2e",
                "sha256": "a8d22fd7efc916ee06efe9c7a66f40b5cf53ced5d83b7b59fc2c74194b06811e",
                "bytes": 10586
              },
              "original_encoded_copy": {
                "blob": "af944ab30e6f963dd4b16422d869d4ad151b4847",
                "sha256": "2995d5e14927baecd9542b55bb41c6078166d60938b1b7cf6433f5693d9d2b4e",
                "bytes": 1725563
              },
              "original_encoded_transport": {
                "blob": "1f7d27c8011b1fad019e344ac8b55470fc7a8efb",
                "sha256": "40e55ad6df00ff209bac1f749d5f35a9bb33160ab2922f3bc9638c2a007a10cc",
                "bytes": 25365
              },
              "baseline181_authority": {
                "registry": {
                  "blob": "cfd953313c941731ec0efdbd245e0a94c79bd61b",
                  "sha256": "6f6e6176664f91d8973f899afaf239db6de834d313447d10ad458449ae5ac9ca",
                  "bytes": 69064
                },
                "metadata": {
                  "blob": "2561eb6c130e9505d940b5839a30fb8327d7b201",
                  "sha256": "a31369795273e414ff33ac7dc787de3e8eac2fb7c519e67901ada3b14856d62d",
                  "bytes": 1243227
                },
                "union_intake": {
                  "blob": "e797a386cbfd3d9dcee797c83fb206b96c1460ea",
                  "sha256": "8f3547f745b75c7096dc728714b3417640522902e30b6460ce94f7752b7a28ae",
                  "bytes": 15820
                },
                "independent_union_review": {
                  "blob": "d9b6deb76b51882452975739dc85a1dda9c24431",
                  "sha256": "3f5f5c7d21cb6aa230fa84cde9b94af4745d1dccadb7aae483ac58c158f08942",
                  "bytes": 4917
                },
                "independent_union_review_status": "COMPLETE_EXACT_CURRENT_UNION_ROOT2299",
                "canonical_Core17_admission": {
                  "blob": "47e089bdf76c6f994ce178d0279981476cb48441",
                  "sha256": "9592d41355f820d3475bfb466986aae3dc56866c844b838a77faf52a94d3eda2",
                  "bytes": 241979
                },
                "original_once_only_raw_seal": {
                  "blob": "92865501d3db25ef8913d4961a8b3eebb9df1254",
                  "sha256": "333dc7ab1e5a178f65a36dc2b0930374382f2b03f5bf5d74e2235f39eab6ccb9",
                  "bytes": 7055
                },
                "original_complete_metadata_review": {
                  "blob": "5e0abbba4cbad0f8eb8c9716c964d316c10d317a",
                  "sha256": "4aeba8ba3642977a95fd158cecdbbf3c6ab3a1491e106d15aa8ea5a1bb69e262",
                  "bytes": 32638
                },
                "original_encoded_copy": {
                  "blob": "72c5c295293610d3e62c8e14f28ee1068a6da216",
                  "sha256": "d7822f68d340dd5d20c7ed5fa098c4a7dacf00648d5adf72fb0e28531a38cca7",
                  "bytes": 1059631
                },
                "original_encoded_transport": {
                  "blob": "bebba64a638cd15ea85c8879b9adfda1926ab3c7",
                  "sha256": "081ed2e1086db4aeef70759ac937d13b26649a1d8659ce90ff0c753402104feb",
                  "bytes": 16479
                },
                "baseline179_authority": {
                  "registry": {
                    "blob": "c7f190c7852079399b37447690269950f4a931ea",
                    "sha256": "44e8ea73ec49dd3d6d6430e0263883ae5c5d38ebcff849894deac454c52cc3e3",
                    "bytes": 68936
                  },
                  "metadata": {
                    "blob": "6b47a052fc4166f2109a5fe6e66f5c1985201487",
                    "sha256": "cb6c5362cac3891e6d75b632f683f9c508991d8eb70b30bf8a08750ea2c49833",
                    "bytes": 780153
                  },
                  "union_intake": {
                    "blob": "d62db85f19c8154550c94a1589221c6c72472e68",
                    "sha256": "4113a4448e6d3a9882f954a27f964f55cb04b899188d8eefc5ab4b6e74b53d7f",
                    "bytes": 10560
                  },
                  "independent_union_review": {
                    "blob": "9197ee537362454a5b7368d543f5090500147393",
                    "sha256": "fdad6ac20b543a7a21e92ba5db52034f0f254fb2181ebc97feb5bf45ff2c6d3b",
                    "bytes": 4711
                  },
                  "independent_union_review_status": "COMPLETE_EXACT_CURRENT_UNION_ROOT1330",
                  "canonical_Core15_admission": {
                    "blob": "63a863ba9c124c0f74bca48aef64015055b8b0fe",
                    "sha256": "a9d225dd348fd7e5b27e31d0047dbb38420968aedc391c71af3b00a26eab9a17",
                    "bytes": 89852
                  },
                  "original_once_only_raw_seal": {
                    "blob": "c4ac5592a0e2f8af2eb3025e68e59fb9c5e47f6b",
                    "sha256": "8f483d5e297188bb246ba1c63b3e8bae730efe22f9674f3c7e905f9e70dfb34f",
                    "bytes": 10168
                  },
                  "original_complete_metadata_review": {
                    "blob": "c484bd2c6afab1d1b14b386e7fd81cd064098bfe",
                    "sha256": "1357b32d0d138b02fce220bed2204f613e65d6a9a6c0321e511174eb71c4f6cb",
                    "bytes": 9014
                  },
                  "baseline176_authority": {
                    "registry": {
                      "blob": "cf838a8c224ea07aa52834f0ebfec0fc242e5d52",
                      "sha256": "3525419260a77ade2241c16ff5ce48d86abb2d62d2957ae3d98840fdb24e128e",
                      "bytes": 66362
                    },
                    "metadata": {
                      "blob": "c32cbbc32f2b03744e0a0ece037212895cb97944",
                      "sha256": "415f1b58df266faa87cd26bb948a5ca8c2e57c1e7594660b5aa6ba679b9b6c48",
                      "bytes": 713464
                    },
                    "union_intake": {
                      "blob": "b1ed2b164f4f8dce5934c41e7737392fdd7454bb",
                      "sha256": "34b4691a10c28627f9dda86a4d8404340d1ad4dc3bfcb5bd35aa26d4aaaf9e81",
                      "bytes": 6902
                    },
                    "independent_union_review": {
                      "blob": "13ffe129b920dc7acc2991ecf6c27b125a7b2162",
                      "sha256": "fd093c7e0c851eb346311a72cf35b0b44ba3dd943cd1e7d57b18f0ab2b6934f3",
                      "bytes": 133014
                    },
                    "independent_union_review_status": "COMPLETE_1096_ROOT_CHECKS_EXACT_BODY_RECOVERED",
                    "canonical_Core12_admission": {
                      "blob": "f61845423995fb1f7b0a57b7cd81cff51f2161a1",
                      "sha256": "0a2febd6a36dde219d3ff8bec3d9a9f803bfda8394b1e4ed21c8de8fdf0dde44",
                      "bytes": 40677
                    },
                    "original_once_only_raw_seal": {
                      "blob": "92b845792adc49df86923052588037d99a22f7d1",
                      "sha256": "de7b8d8480e86e85a38db67d9ad818406f74029bd4f95fbb036797ec62ffd74d",
                      "bytes": 7415
                    },
                    "original_complete_metadata_review": {
                      "blob": "0fcc7fa651247d12eb7a8bbfb1a78d18c6cb50fb",
                      "sha256": "10bff53cfbab554a8cac13a5466b49835cc7a00abbf78b97de65257b149ad595",
                      "bytes": 29739
                    },
                    "scope": "Exactly fixed174 plus the two Root-admitted original Core12 completed pairs. No Core10, R14 or later batch outputs."
                  },
                  "scope": "Exact fixed179 from Core16, unchanged. The zero completed original Core16 execution adds no pair."
                },
                "scope": "Exactly the prior fixed179 plus the two Root-admitted original Core17 completed pairs. All179 prior whole records and order are unchanged. ThreeStepMode and LowFourStepMode are restore-only."
              },
              "scope": "Exact prior181 plus only the four Root-admitted original Core18 completed pairs. All181 prior whole records/order and289 prior edges remain exact. All four additions are restore-only. Fixed195 remains separate.",
              "separate_Root_adoption": {
                "blob": "9c23cc59774096b3c18f6bfff6f4ea68fe2fa6a1",
                "sha256": "287fb9303c304809d086d7a0c146d6e4c0b6538811a7bcaea4daf1bcfef82294",
                "bytes": 121719
              },
              "original_Core19_no_admission_review": {
                "blob": "957297596317b11be506f38d0729ca71b15cd440",
                "sha256": "4722393dffa675a2e8decffe799606b7b14db74e23ebe13c9f915e04e89b0855",
                "bytes": 18204
              }
            },
            "scope": "Exactly the original fixed185 plus the two Root-canonically admitted original Core20 completions. All187 accepted pairs are restoration-only; no current target is accepted or rebuilt."
          },
          "frozen_registry_status": "ROOT_CANONICAL_PAIRS_UNION_AUTHOR_COMPLETE_PENDING_UNION_PEER",
          "frozen_metadata_status": "ROOT_CANONICAL_ORIGINAL_METADATA_RESTORATION_ONLY_UNION_PEER_PENDING",
          "scope": "All188 exact adopted source/object pairs are restoration-only. The sole appended original IncomingModes pair has separate metadata, closed raw and Root canonical authority; frozen creation-time statuses are preserved. No accepted proof rebuild/replay or new raw verification occurs here."
        },
        "restoration": {
          "status": "COMPLETE_ROOT297_INDEPENDENT_CURRENT188_RESTORATION_PEER",
          "hydrator": {
            "blob": "8cb888ed7f29a52232bfa3f34b08ffa2ca80d9d4",
            "sha256": "6afcbc6d799dbbb8b21ce9a802fd36ea48a0699e23dc4e16297469a2f1550769",
            "bytes": 530220
          },
          "manifest": {
            "blob": "ec28b9d92df6c2f8418459223116ce473ef83e4f",
            "sha256": "29384f3baae25895f140ca193fa8afc60f5769344e9d84f3c277bed88ee3b622",
            "bytes": 3017457
          },
          "manifest_storage": "TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB",
          "manifest_transport": {
            "logical": {
              "blob": "ec28b9d92df6c2f8418459223116ce473ef83e4f",
              "sha256": "29384f3baae25895f140ca193fa8afc60f5769344e9d84f3c277bed88ee3b622",
              "bytes": 3017457
            },
            "storage": "TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB",
            "transport": {
              "blob": "dcf10132d99ce665070fcabb4741892bda581353",
              "sha256": "7f9d345c1d5a8c161cbf88f4810ae9719cd9af7fd28b8a6a699e8ae2f03dccbd",
              "bytes": 1708
            },
            "parts": [
              {
                "index": 0,
                "start_utf16": 0,
                "end_utf16": 1199939,
                "pin": {
                  "blob": "66aeaa63486fcb089ab17c3dc47ccae3592a3fec",
                  "sha256": "fd3df9960026db2adf454e8aae66eca5d841a5b9ddf15c8e3a92240deac7766e",
                  "bytes": 1200000
                }
              },
              {
                "index": 1,
                "start_utf16": 1199939,
                "end_utf16": 2398855,
                "pin": {
                  "blob": "2fabbd8dae94d0842c1feba019b9b77163fa6f02",
                  "sha256": "6d0a3a1db004fc2aeb6d047366fbbd72ca4801fcb60157407787856f47af0423",
                  "bytes": 1200000
                }
              },
              {
                "index": 2,
                "start_utf16": 2398855,
                "end_utf16": 3016312,
                "pin": {
                  "blob": "2fe1e4a776a5837bed7bb216888eea98a8e4b758",
                  "sha256": "6ebe0afaa0858985d5e320e68680fb4bd88bc27c85991a215103fd0a28838bb0",
                  "bytes": 617457
                }
              }
            ]
          },
          "author_intake": {
            "blob": "2b6379c407398244edf9efff356f127d3d1154a6",
            "sha256": "6c535293f4748fcc4b89f577fb70d85d8b6bb9a180e89ca2f78f8ea46e726a35",
            "bytes": 83131
          },
          "complete_independent_review": {
            "blob": "6eb3468f20ed480488c4c1604993fc7d535705b7",
            "sha256": "3b1ab1421c824ebe1cb07e96ff23bc349bc5cae6465f0ff93ddc022f1d5d584e",
            "bytes": 54969
          },
          "actual_independent_reviewer": "/root",
          "complete_API": {
            "blob": "29ac1938624c7fe83ec04fefeafd23145f6e1e50",
            "sha256": "8b41d77d8aa6cd4ee363dc13edc7586674b0dc010a8cd9d9abe3f6890e98dc1d",
            "bytes": 1796897
          },
          "current_contract": {
            "blob": "b3827ef9f4b2b21e5620262cfd5d136ee7e33781",
            "sha256": "e6c906e34effee8cc26437eccbc6a127270b6a383265dcd6f4ef5cc2cfbe6f8f",
            "bytes": 46596
          },
          "accepted_pairs": 188,
          "members": 376,
          "raw_bytes": 142252979,
          "public_API": "hydrate(manifest_path,registry_path,destination,receipt_path)",
          "helper_filename": "hydrate_actual196_history188.py",
          "manifest_filename": "actual196_history188_manifest.json",
          "result_schema": "p196.actual196-eleven-core188.data-hydration-result.v1",
          "complete_manifest_dictionary_required": true,
          "no_accepted_proof_rebuild": true,
          "creation_time_requested_Root_labels_are_historical": true,
          "pending_binding_is_not_execution_authorization": true,
          "complete_independent_intake": {
            "blob": "42d7bedd19d251cc20f3c0e6208d4f40a0876b65",
            "sha256": "de472353a69e41068c7d3828b1b12d61bdfeccb9e071a75ad3ea27982e82d520",
            "bytes": 4079
          },
          "complete_independent_index": {
            "blob": "908a7ac635136823c11bfc68b631ff081c812c4e",
            "sha256": "aeda7cc86497c3d43d02e24a8513bf167c5f907c950b0df73f542e4da1faef6b",
            "bytes": 14987
          },
          "complete_current_consumer_contract": {
            "blob": "b3827ef9f4b2b21e5620262cfd5d136ee7e33781",
            "sha256": "e6c906e34effee8cc26437eccbc6a127270b6a383265dcd6f4ef5cc2cfbe6f8f",
            "bytes": 46596
          },
          "independent_peer_status": "COMPLETE_PASS297_SOURCE_API_MANIFEST_ORIGINAL_AUTHORITY_NO_EXECUTION"
        },
        "strict_components": {
          "utility": {
            "blob": "deed45c8ca9bcf6ae7815250c20e8e7b1945c673",
            "sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
            "bytes": 20996,
            "mode": 292
          },
          "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
          "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
          "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
          "compiler_path": "runtime/lean-4.19.0-linux/bin/lean",
          "checker_path": "runtime/lean4checker/.lake/build/bin/lean4checker",
          "strict_limits": {
            "cpu_seconds": 1200,
            "wall_seconds": 1210,
            "address_space_bytes": 8589934592,
            "threads": 1,
            "min_free_output_bytes": 67108864
          },
          "allowed_endpoint_axioms": [
            "propext",
            "Classical.choice",
            "Quot.sound"
          ],
          "resource_label_corrigendum": {
            "blob": "699c2e7807017ed13dee571a6af2c194eeb99a00",
            "sha256": "16abaa8926197541b0c3d480fc9a3bfde2bbc1f9574f9c80bced89ede6cbec72",
            "bytes": 1180,
            "mode": 292
          }
        },
        "target_order": [
          "P196.Actual196TenNineSixGrowingMode",
          "P196.Actual196NineNineSixteenIncomingModes",
          "P196.Actual196TenNineSixExclusion",
          "P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch",
          "P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion",
          "P196.Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch",
          "P196.Actual196BSecondNongrowingRootOneLowSixthTen",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenTransport",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen"
        ],
        "targets": [
          {
            "module": "P196.Actual196TenNineSixGrowingMode",
            "source": {
              "blob": "9e6566ece742b893ad1879a9cd80d059ce6f12f7",
              "sha256": "b98556ef4b82d2195462a91d4fccf379ed118317ba3902d7f7492251b2934b07",
              "bytes": 29687
            },
            "imports": [
              "P196.Actual196TenNineSixIncomingModes"
            ],
            "endpoints": [
              "Actual196TenNineSixGrowingMode.one_sixteen_two_growing_impossible",
              "Actual196TenNineSixGrowingMode.actual_one_sixteen_two_impossible",
              "Actual196TenNineSixGrowingMode.three_twelve_five_growing_impossible",
              "Actual196TenNineSixGrowingMode.seven_four_eleven_growing_impossible",
              "Actual196TenNineSixGrowingMode.two_twelve_six_growing_impossible",
              "Actual196TenNineSixGrowingMode.three_twelve_five_nongrowing_source",
              "Actual196TenNineSixGrowingMode.seven_four_eleven_nongrowing_source",
              "Actual196TenNineSixGrowingMode.fourteen_nine_three_nongrowing_source",
              "Actual196TenNineSixGrowingMode.two_twelve_six_nongrowing_source",
              "Actual196TenNineSixGrowingMode.five_four_thirteen_nongrowing_source",
              "Actual196TenNineSixGrowingMode.ten_nine_six_nongrowing_source",
              "Actual196TenNineSixGrowingMode.actual_three_twelve_five_impossible",
              "Actual196TenNineSixGrowingMode.actual_seven_four_eleven_impossible",
              "Actual196TenNineSixGrowingMode.actual_fourteen_nine_three_impossible",
              "Actual196TenNineSixGrowingMode.actual_two_twelve_six_impossible",
              "Actual196TenNineSixGrowingMode.five_four_thirteen_growing_source",
              "Actual196TenNineSixGrowingMode.actual_five_four_thirteen_impossible",
              "Actual196TenNineSixGrowingMode.ten_nine_six_growing_source",
              "Actual196TenNineSixGrowingMode.ten_nine_six_forward_growing_source",
              "Actual196TenNineSixGrowingMode.actual_ten_nine_six_growing_predecessor"
            ],
            "complete_source_reviews": [
              {
                "blob": "b9786a20ce23baf9b9a6751106ff8a2e075818e9",
                "sha256": "501f470b58bad3861d6e40145530f2b3a698c116f3d1c23c54e4b92e64d7d95d",
                "bytes": 5202,
                "mode": 292,
                "control_path": "provenance/core21/source_reviews/b9786a20ce23baf9b9a6751106ff8a2e075818e9.json",
                "reviewer": "/root/cap_analysis",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_PASS_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "b9786a20ce23baf9b9a6751106ff8a2e075818e9",
                  "sha256": "501f470b58bad3861d6e40145530f2b3a698c116f3d1c23c54e4b92e64d7d95d",
                  "bytes": 5202,
                  "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                },
                "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              },
              {
                "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
                "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
                "bytes": 12293,
                "mode": 292,
                "control_path": "provenance/core22/source_reviews/c6044b5322dc67273a943a2ef69fe50cbf29cbdf.json",
                "reviewer": "/root/orbit_route",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_PASS9346_STATIC_COMPATIBILITY_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
                  "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
                  "bytes": 12293,
                  "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                },
                "scope_qualification": "Complete actual independent peer for this exact static preventive successor; no later original compiler failure is claimed.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              },
              {
                "blob": "85d4896d8300e54b8781be654a981ea6e90b5d45",
                "sha256": "00373c1f8300cfdebdea05eda6110fc218e71cfc189052074631f219f1d70452",
                "bytes": 10616,
                "mode": 292,
                "control_path": "provenance/core25/source_reviews/85d4896d8300e54b8781be654a981ea6e90b5d45.json",
                "reviewer": "/root",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_PASS632_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "85d4896d8300e54b8781be654a981ea6e90b5d45",
                  "sha256": "00373c1f8300cfdebdea05eda6110fc218e71cfc189052074631f219f1d70452",
                  "bytes": 10616,
                  "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                },
                "scope_qualification": "Complete current Root632 review of the original Core24 GrowingMode repair: one mathematical proof and one orphan-comment marker; all31 headers,20 prints and other proof bodies retained. Earlier mathematical and static peers remain immutable history. Current source is strict pending.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              }
            ],
            "whole_contract": {
              "blob": "0c78d05fd0bf098ae55727e73845904b1921a84c",
              "sha256": "9e279ae592266f9bdf8fbe3cfc8596116dd0089c6a8ea2717e379059311a70c0",
              "bytes": 108645
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196NineNineSixteenIncomingModes",
            "source": {
              "blob": "00bda46ab5a553d85b31d8e8e6ee47aebb843113",
              "sha256": "4baaac064ec69ff802b961717c3a85d70ec872af666b6e3ba1b5d579af4de774",
              "bytes": 33504
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowFourStepMode"
            ],
            "endpoints": [
              "Actual196NineNineSixteenIncomingModes.nine_zero_one_sources",
              "Actual196NineNineSixteenIncomingModes.forward_nine_nine_sixteen_nongrowing",
              "Actual196NineNineSixteenIncomingModes.four_nine_eighteen_impossible",
              "Actual196NineNineSixteenIncomingModes.actual_four_nine_eighteen_impossible",
              "Actual196NineNineSixteenIncomingModes.one_three_fourteen_impossible",
              "Actual196NineNineSixteenIncomingModes.actual_one_three_fourteen_impossible",
              "Actual196NineNineSixteenIncomingModes.nine_nine_sixteen_nongrowing_source",
              "Actual196NineNineSixteenIncomingModes.actual_nine_nine_sixteen_previous",
              "Actual196NineNineSixteenIncomingModes.forward_four_fourteen_nongrowing",
              "Actual196NineNineSixteenIncomingModes.four_fourteen_seventeen_nongrowing_source",
              "Actual196NineNineSixteenIncomingModes.actual_four_fourteen_seventeen_previous",
              "Actual196NineNineSixteenIncomingModes.actual_two_seven_eight_growing_predecessor",
              "Actual196NineNineSixteenIncomingModes.two_seven_eight_growing_fourth_bound",
              "Actual196NineNineSixteenIncomingModes.two_seven_eight_nine_forward_shape",
              "Actual196NineNineSixteenIncomingModes.actual_nine_nine_sixteen_three_step_transport",
              "Actual196NineNineSixteenIncomingModes.actual_nine_nine_sixteen_fourth_zero",
              "Actual196NineNineSixteenIncomingModes.actual_nine_nine_sixteen_positive_impossible"
            ],
            "complete_source_reviews": [
              {
                "blob": "bfe4feb1de80e6517f0103bce7bc673676a0f15a",
                "sha256": "78a1db43619a5e000eaf8374c2469d309b9aad3fa2f3a56a6f68c1ac74fe6739",
                "bytes": 2933,
                "mode": 292,
                "control_path": "provenance/core21/source_reviews/bfe4feb1de80e6517f0103bce7bc673676a0f15a.json",
                "reviewer": "/root",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "CLOSED_SOURCE_API_CLOSURE_MATHEMATICS_PEER_REVIEW_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "bfe4feb1de80e6517f0103bce7bc673676a0f15a",
                  "sha256": "78a1db43619a5e000eaf8374c2469d309b9aad3fa2f3a56a6f68c1ac74fe6739",
                  "bytes": 2933,
                  "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                },
                "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              }
            ],
            "whole_contract": {
              "blob": "c3f997d99f22fac7e3d820bbf5efd7b307f1beed",
              "sha256": "9896c88eca8909e89b218400441ddc2fd7be606ea4affd862f326093389db82f",
              "bytes": 4533
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196TenNineSixExclusion",
            "source": {
              "blob": "4fbf7ed7466673b622284e03d22d887026993f81",
              "sha256": "ce3ed8753df0d3b805e80e02d1c9dcfb745089ab56640c65b6143d8881c406d6",
              "bytes": 1361
            },
            "imports": [
              "P196.Actual196TenNineSixGrowingMode",
              "P196.Actual196NineNineSixteenIncomingModes"
            ],
            "endpoints": [
              "Actual196TenNineSixExclusion.actual_ten_nine_six_impossible"
            ],
            "complete_source_reviews": [
              {
                "blob": "cf1c870e6e229d1fcb15c3d4a02884738304cb15",
                "sha256": "9f405f9b084044efa304a65a6a385e688cbc952a49145ebe86c2d4493d3bd84b",
                "bytes": 4176,
                "mode": 292,
                "control_path": "provenance/core21/source_reviews/cf1c870e6e229d1fcb15c3d4a02884738304cb15.json",
                "reviewer": "/root/cap_analysis",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_PASS_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "cf1c870e6e229d1fcb15c3d4a02884738304cb15",
                  "sha256": "9f405f9b084044efa304a65a6a385e688cbc952a49145ebe86c2d4493d3bd84b",
                  "bytes": 4176,
                  "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                },
                "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              }
            ],
            "whole_contract": {
              "blob": "6018c79c0c8f25b8e71091493bc171343da35dbf",
              "sha256": "523fb628353a64047f1b10ea0041be7e677a476da50bbebb2f67c9bfdf03f755",
              "bytes": 2477
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch",
            "source": {
              "blob": "4f08b0bd62555910a30863fa2ec46fc9665b6d86",
              "sha256": "48073af2f3903542c27642a61c405a1d0f7b33e357f3b986dc657530cf923fc6",
              "bytes": 30798
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowFifthContinuation"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowFifthZeroBranch.one_eight_ten_fourteen_impossible",
              "Actual196BSecondNongrowingRootOneLowFifthZeroBranch.actual_five_fourteen_four_one_impossible",
              "Actual196BSecondNongrowingRootOneLowFifthZeroBranch.eleven_eight_nine_two_nongrowing_sources",
              "Actual196BSecondNongrowingRootOneLowFifthZeroBranch.two_seventeen_four_zero_impossible",
              "Actual196BSecondNongrowingRootOneLowFifthZeroBranch.actual_five_fourteen_nine_zero_growing_predecessor",
              "Actual196BSecondNongrowingRootOneLowFifthZeroBranch.five_fourteen_nine_zero_forward_shape",
              "Actual196BSecondNongrowingRootOneLowFifthZeroBranch.actual_eleven_eight_nine_two_transport",
              "Actual196BSecondNongrowingRootOneLowFifthZeroBranch.actual_low_fifth_zero_branch_transport"
            ],
            "complete_source_reviews": [
              {
                "blob": "e89ec6e8e9e47b453151fe47dc70163c20b3ee03",
                "sha256": "ee0abc88c1d01fa1b473cb02b6e037df1a1346b4b06aadb3dbe7bd92a40396ec",
                "bytes": 9762,
                "mode": 292,
                "control_path": "provenance/core13/source_reviews/e89ec6e8e9e47b453151fe47dc70163c20b3ee03.json",
                "reviewer": "/root",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_PASS833_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "e89ec6e8e9e47b453151fe47dc70163c20b3ee03",
                  "sha256": "ee0abc88c1d01fa1b473cb02b6e037df1a1346b4b06aadb3dbe7bd92a40396ec",
                  "bytes": 9762,
                  "checks": 833,
                  "publication": "PUBLISHED_HISTORICAL_FULL_REVIEW"
                },
                "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              },
              {
                "blob": "342b24216f96c0889b59907460687b350013d122",
                "sha256": "75a2e345769e7915cefa90703b5f0c5b22e9ba915fe8bf9c9289cf35edca406a",
                "bytes": 2216,
                "mode": 292,
                "control_path": "provenance/core13/source_reviews/342b24216f96c0889b59907460687b350013d122.json",
                "reviewer": "/root",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_EXACT_SOURCE_SCAN_CORRECTION_PASS_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "342b24216f96c0889b59907460687b350013d122",
                  "sha256": "75a2e345769e7915cefa90703b5f0c5b22e9ba915fe8bf9c9289cf35edca406a",
                  "bytes": 2216,
                  "publication": "PUBLISHED_CURRENT_ALIAS_REVIEW"
                },
                "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              },
              {
                "blob": "46f41052a8108009921e972a53854d939d29e308",
                "sha256": "7dd2c19e8eb14e06caf58d9751b37b7e455ce6e2a3933a3bd4465ea7e4a87128",
                "bytes": 8875,
                "mode": 292,
                "control_path": "provenance/core21/source_reviews/46f41052a8108009921e972a53854d939d29e308.json",
                "reviewer": "/root/cap_analysis",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_PASS2016_SOURCE_API_MATHEMATICS_REPAIR_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "46f41052a8108009921e972a53854d939d29e308",
                  "sha256": "7dd2c19e8eb14e06caf58d9751b37b7e455ce6e2a3933a3bd4465ea7e4a87128",
                  "bytes": 8875,
                  "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                },
                "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              }
            ],
            "whole_contract": {
              "blob": "18a066aa3243a83b752b5fd967c8b127225bf7a0",
              "sha256": "f974f673db9df1ad9ced4fa0160a3b4ca6468b43f5d7d91fa73570af7d70128d",
              "bytes": 5851
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion",
            "source": {
              "blob": "40977033dcaae175858acecbdf52ab82cfbe15e8",
              "sha256": "fde5df47ecefec5ae3b8ab70999dc01ee5dfad93b2b8cac90dd4808d4d8f8a59",
              "bytes": 20823
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion.one_seventeen_impossible",
              "Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion.actual_three_fourteen_impossible",
              "Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion.actual_seven_nine_zero_zero_impossible",
              "Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion.actual_fourteen_eighteen_zero_zero_impossible",
              "Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion.fourteen_eighteen_nine_nine_nongrowing_sources",
              "Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion.actual_fourteen_eighteen_nine_nine_previous",
              "Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion.actual_eleven_eight_nine_two_three_modes"
            ],
            "complete_source_reviews": [
              {
                "blob": "40893853cc75d0f83ac7d48de1ed3da515c1c7ca",
                "sha256": "8883c30e7583b0ccc26ffa7f58253ac5f26f51e5928c9dd2a7391879dc9f668d",
                "bytes": 7641,
                "mode": 292,
                "control_path": "provenance/core13/source_reviews/40893853cc75d0f83ac7d48de1ed3da515c1c7ca.json",
                "reviewer": "/root",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_PASS936_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "40893853cc75d0f83ac7d48de1ed3da515c1c7ca",
                  "sha256": "8883c30e7583b0ccc26ffa7f58253ac5f26f51e5928c9dd2a7391879dc9f668d",
                  "bytes": 7641,
                  "checks": 936,
                  "publication": "PUBLISHED_COMPLETE_REVIEW"
                },
                "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              },
              {
                "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
                "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
                "bytes": 12293,
                "mode": 292,
                "control_path": "provenance/core22/source_reviews/c6044b5322dc67273a943a2ef69fe50cbf29cbdf.json",
                "reviewer": "/root/orbit_route",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_PASS9346_STATIC_COMPATIBILITY_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
                  "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
                  "bytes": 12293,
                  "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                },
                "scope_qualification": "Complete actual independent peer for this exact static preventive successor; no later original compiler failure is claimed.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              }
            ],
            "whole_contract": {
              "blob": "6d7cb21ca52752dd5c472c24d0232ecc29f735d5",
              "sha256": "b7b254a2821f6400ddf48ed71a695dc867b7f88b09452e3a0592c7fcbeaaa824",
              "bytes": 7103
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch",
            "source": {
              "blob": "414712e6ed3e0b93ccc1da48d2c63db3240e2559",
              "sha256": "cba72d803ffa9ae955ba342778a18cc99e8ceca1ef114135e18026642f23c8e7",
              "bytes": 22473
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort",
              "P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch.one_eight_eleven_large_impossible",
              "Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch.actual_two_seventeen_three_high_impossible",
              "Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch.eleven_eight_eighteen_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch.actual_five_fourteen_eight_growing_predecessor",
              "Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch.five_fourteen_eight_forward_shape",
              "Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch.fourteen_eighteen_nine_low_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch.actual_fourteen_eighteen_nine_low_previous",
              "Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch.actual_low_fifth_nonzero_branch_transport"
            ],
            "complete_source_reviews": [
              {
                "blob": "b5847fc73d06a64fb292b2188f27d3ad2344265c",
                "sha256": "b0b386f2753a2895485273b5b871bc03f7e161660239a6cee75bae89a4a21489",
                "bytes": 13502,
                "mode": 292,
                "control_path": "provenance/core13/source_reviews/b5847fc73d06a64fb292b2188f27d3ad2344265c.json",
                "reviewer": "/root/construction",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "PASS1467_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT174_CLOSURE_176_BINDING_PENDING_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "b5847fc73d06a64fb292b2188f27d3ad2344265c",
                  "sha256": "b0b386f2753a2895485273b5b871bc03f7e161660239a6cee75bae89a4a21489",
                  "bytes": 13502,
                  "checks": 1467,
                  "publication": "COMPUTED_ONLY_NOT_PUBLISHED"
                },
                "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              }
            ],
            "whole_contract": {
              "blob": "ae7cc3c573d8f2996da59b136e0ccd14524b17bb",
              "sha256": "605478debba61fe09898cf214bdef9430c8a629864423007986553697c097788",
              "bytes": 3838
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowSixthTen",
            "source": {
              "blob": "0a82def6f360370c4f3f48d8a5991c3dd9d883cb",
              "sha256": "f3b9af4ead2d8f01eac3a6aae3f69b98befd94b230d1ec084a156c9adcf10b05",
              "bytes": 21001
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch",
              "P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowSixthTen.one_nine_sixteen_small_impossible",
              "Actual196BSecondNongrowingRootOneLowSixthTen.one_fourteen_four_impossible",
              "Actual196BSecondNongrowingRootOneLowSixthTen.three_nine_twelve_four_nongrowing_sources",
              "Actual196BSecondNongrowingRootOneLowSixthTen.three_nine_twelve_four_forward_nongrowing",
              "Actual196BSecondNongrowingRootOneLowSixthTen.actual_three_nine_twelve_four_impossible",
              "Actual196BSecondNongrowingRootOneLowSixthTen.seven_nine_four_ten_nongrowing_sources",
              "Actual196BSecondNongrowingRootOneLowSixthTen.actual_seven_nine_four_ten_growing_predecessor",
              "Actual196BSecondNongrowingRootOneLowSixthTen.seven_nine_four_ten_forward_shape",
              "Actual196BSecondNongrowingRootOneLowSixthTen.actual_seven_nine_four_ten_transport"
            ],
            "complete_source_reviews": [
              {
                "blob": "ec6b0aabc642f95803ff9759ca2a7aea5e8bf973",
                "sha256": "510f9008b1dd9f23f156ff8bf4c2601249d5b7168757fb1cc953fed3f86ff841",
                "bytes": 12341,
                "mode": 292,
                "control_path": "provenance/core13/source_reviews/ec6b0aabc642f95803ff9759ca2a7aea5e8bf973.json",
                "reviewer": "/root/construction",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "PASS1638_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT174_CLOSURE_176_BINDING_PENDING_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "ec6b0aabc642f95803ff9759ca2a7aea5e8bf973",
                  "sha256": "510f9008b1dd9f23f156ff8bf4c2601249d5b7168757fb1cc953fed3f86ff841",
                  "bytes": 12341,
                  "checks": 1638,
                  "publication": "COMPUTED_ONLY_NOT_PUBLISHED"
                },
                "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              }
            ],
            "whole_contract": {
              "blob": "8a4ebcc0ac709a0a10dd66588514a1a736d7b462",
              "sha256": "5b1b5c0ba2b980d156b73b056812281c4cf11c64d06478ea403512aa37b812e5",
              "bytes": 3804
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenTransport",
            "source": {
              "blob": "4f4628ea85e9cd8627ee6a15153bd5e4454208fa",
              "sha256": "5a82ebd25f3e13afc685f7e940e8af7917c4571dee7dfd9c9f98ac491c98d986",
              "bytes": 22390
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenTransport.nine_thirteen_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenTransport.nine_thirteen_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenTransport.nine_thirteen_forward_source_shape",
              "Actual196BSecondNongrowingRootOneLowNineThirteenTransport.actual_nine_thirteen_fifth_predecessor",
              "Actual196BSecondNongrowingRootOneLowNineThirteenTransport.four_sixteen_forward_nongrowing",
              "Actual196BSecondNongrowingRootOneLowNineThirteenTransport.four_sixteen_nongrowing_cases",
              "Actual196BSecondNongrowingRootOneLowNineThirteenTransport.actual_four_sixteen_source_predecessor",
              "Actual196BSecondNongrowingRootOneLowNineThirteenTransport.actual_nine_thirteen_fifth_history"
            ],
            "complete_source_reviews": [
              {
                "blob": "e81efc2e134218bb54c9b8906cf9fccabbec5f68",
                "sha256": "ec6fd81c74c838559b652aad7cb90d982727e4195d0e1a1950b65a79acc77f4a",
                "bytes": 10224,
                "reviewer": "/root/construction",
                "status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICAL_REVIEW_PASS_STRICT_PENDING",
                "control_path": "provenance/core18/source_reviews/e81efc2e134218bb54c9b8906cf9fccabbec5f68.json"
              }
            ],
            "whole_contract": {
              "blob": "2baa8576f06c1786d0f1be77dc872cc3e1a86371",
              "sha256": "bc930fac2d6ed393dbea433147819d30955ca5ddfca4478019f752ea3978180b",
              "bytes": 26360
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation",
            "source": {
              "blob": "5a13357eb33ca2af48a9f0de2852a4c12aec2d88",
              "sha256": "9fdc61d3b25ad83901b3ee75761a5296fa15853cb1e18621e3210cbda7572f04",
              "bytes": 17370
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenTransport"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation.growing_equal_balance",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation.two_eight_six_seventeen_growing_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation.two_eight_six_seventeen_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation.one_four_three_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation.actual_two_eight_six_seventeen_previous",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation.actual_one_four_three_previous",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation.actual_two_eight_six_seventeen_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation.actual_nine_thirteen_bzero_history"
            ],
            "complete_source_reviews": [
              {
                "blob": "626ad5fa11a82c29ce8c73c7c2584f2f2af248d6",
                "sha256": "35677355a7ce21f49201461cb98bb0206ca7c64892bcd358fd7fd04bb956d68d",
                "bytes": 8554,
                "reviewer": "/root/construction",
                "status": "PASS_COMPLETE_SOURCE_API_MATHEMATICS_CLOSURE_STRICT_PENDING",
                "control_path": "provenance/core18/source_reviews/626ad5fa11a82c29ce8c73c7c2584f2f2af248d6.json"
              }
            ],
            "whole_contract": {
              "blob": "4f2c8b55b4703c6a4a8a8e5c456fc4d94238ea70",
              "sha256": "db526fac7a41668944019beb4dd339f7249b3a1287c0cbffc9450cf964374768",
              "bytes": 23128
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction",
            "source": {
              "blob": "11bd90f385354145778c9cf8e130a513bf6f50e7",
              "sha256": "24337f00416791c3ca920f67d9a2dcb1f42eb0e761c0188412c9f145da827f9d",
              "bytes": 15717
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction.five_six_four_eighteen_growing_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction.five_six_four_eighteen_nongrowing_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction.actual_five_six_four_eighteen_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction.ten_twelve_nine_seventeen_forward_nongrowing",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction.ten_twelve_nine_seventeen_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction.actual_ten_twelve_nine_seventeen_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction.actual_next_growing_bit_restriction",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction.actual_nine_thirteen_bzero_restricted_history"
            ],
            "complete_source_reviews": [
              {
                "blob": "8c473a75c02b15e66a1138d9bfce88b9251db2e4",
                "sha256": "80966bd1747abcb5cf784ff72f87ae4c2f730fde347abe534c9718fd281acaa1",
                "bytes": 8326,
                "reviewer": "/root/cap_analysis",
                "status": "PASS_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT176_CLOSURE_STRICT_PENDING",
                "control_path": "provenance/core18/source_reviews/8c473a75c02b15e66a1138d9bfce88b9251db2e4.json"
              }
            ],
            "whole_contract": {
              "blob": "891a328cc81ca4405b3e839ab6db1737734a34b4",
              "sha256": "46d8ea16eee54accc7b90919dd149f1bec86752aae4e0732bf44006a34a40cc1",
              "bytes": 23089
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts",
            "source": {
              "blob": "1d7a2205c9cce5c3bf9b7f3b92edc447f9ff0708",
              "sha256": "1c6c59dd405663827c4c904751c83e26c70b7052967c6a33a860fa690b860380",
              "bytes": 27401
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.ten_twelve_forward_nongrowing",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.one_six_ten_eighteen_growing_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.actual_one_six_ten_eighteen_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.two_thirteen_one_seventeen_growing_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.five_six_four_fourteen_growing_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.two_thirteen_one_seventeen_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.five_six_four_fourteen_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.ten_twelve_nine_eight_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.actual_two_thirteen_one_seventeen_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.actual_five_six_four_fourteen_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.actual_ten_twelve_nine_eight_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.five_six_zero_small_growing_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.five_six_zero_nongrowing_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.actual_five_six_zero_small_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.ten_twelve_zero_bit_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.actual_ten_twelve_zero_bit_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.actual_next_growing_zero_ports",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts.actual_nine_thirteen_bzero_zero_ports_history"
            ],
            "complete_source_reviews": [
              {
                "blob": "ef60059aff4c799391a0f817564fb31ba0b76b79",
                "sha256": "b1861696fdbf262fc28676f1222f54b34cdb2359215fd58a89412eadec7decaf",
                "bytes": 7810,
                "reviewer": "/root/orbit_route",
                "status": "PASS2032_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT176_CLOSURE_STRICT_PENDING",
                "control_path": "provenance/core18/source_reviews/ef60059aff4c799391a0f817564fb31ba0b76b79.json"
              },
              {
                "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
                "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
                "bytes": 12293,
                "mode": 292,
                "control_path": "provenance/core22/source_reviews/c6044b5322dc67273a943a2ef69fe50cbf29cbdf.json",
                "reviewer": "/root/orbit_route",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_PASS9346_STATIC_COMPATIBILITY_STRICT_PENDING",
                "immutable_sourcecut_review_binding": {
                  "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
                  "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
                  "bytes": 12293,
                  "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                },
                "scope_qualification": "Complete actual independent peer for this exact static preventive successor; no later original compiler failure is claimed.",
                "current_whole_review_text_identity_verified": true,
                "creation_time_status_labels_are_historical": true
              }
            ],
            "whole_contract": {
              "blob": "0d620552c1587220caa89b02a676b550cac60bd2",
              "sha256": "d43d628bf874a5e39c64ab5daf736693e49704aa31538705dc8e1d274b0f4952",
              "bytes": 40021
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes",
            "source": {
              "blob": "8be92faf1a0b4072280868b1466447be43d1d47d",
              "sha256": "d574d450f87f369b632f321bbc712f10f4923c9845221a33bec28df25095f9dc",
              "bytes": 27005
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.ten_three_zero_forward_nongrowing",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.five_one_growing_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.zero_ports_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.five_one_ten_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.two_ten_fourteen_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.one_five_seven_growing_bits",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.actual_one_five_seven_bits",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.actual_zero_ports_nongrowing_predecessor",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.actual_five_one_ten_nongrowing_predecessor",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.actual_two_ten_fourteen_predecessor_choice",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.actual_zero_ports_three_predecessors",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.actual_nine_thirteen_bzero_tail_modes_history"
            ],
            "complete_source_reviews": [
              {
                "blob": "a4f1647666b1853ebc69f6691c703852303cfe51",
                "sha256": "3ada1241c56530d19224306b867f055accb5e4bdbf85e73c9880c617b7ae7e0f",
                "bytes": 13348,
                "reviewer": "/root/cap_analysis",
                "status": "PASS2069_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT179_CLOSURE_STRICT_PENDING",
                "control_path": "provenance/core18/source_reviews/a4f1647666b1853ebc69f6691c703852303cfe51.json"
              }
            ],
            "whole_contract": {
              "blob": "a19a5d9e5e131938b8fa72e2fb25bf8137a7d592",
              "sha256": "019680887d307a058057ee8513f6261d1278a1e666fdb1ba8f8de0a399ee9621",
              "bytes": 32301
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing",
            "source": {
              "blob": "125940c0786fb3d3295012e48ff56ad7af49e79a",
              "sha256": "7cfc42bfca0ca7a07cff91083163d2dacb1da26ae2d5c3f89b6de848dc3b83df",
              "bytes": 15511
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes",
              "P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing.two_ten_fourteen_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing.two_ten_fourteen_growing_five_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing.eleven_image_nongrowing",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing.actual_two_ten_fourteen_growing_shape",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing.actual_zero_ports_refined_predecessors",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing.actual_nine_thirteen_bzero_refined_tail_history"
            ],
            "complete_source_reviews": [
              {
                "blob": "658eddb37d9a84ed0bee05ee08c1286313259ae2",
                "sha256": "f98d4b9c78dc54e2e15aef5e889cdab59ffbcfa8993f23c345164cfa8d120a75",
                "bytes": 21464,
                "reviewer": "/root/cap_analysis",
                "status": "COMPLETE_INDEPENDENT_PASS2997_CURRENT_PARENT_BINDING_QUALIFIED_STRICT_PENDING",
                "control_path": "provenance/core18/source_reviews/658eddb37d9a84ed0bee05ee08c1286313259ae2.json"
              }
            ],
            "whole_contract": {
              "blob": "f0c52ed9abf2b3ba253f9bdeb9640c9fcd721e53",
              "sha256": "e795a39f067aa23b180c60e468aa21d15fb72cb4c756c875b028fa88c58a264c",
              "bytes": 19341
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail",
            "source": {
              "blob": "04e1bd9d542d11a8aa3836e4aaf0a5a4cf6e9c5e",
              "sha256": "e9dfc7898b3bfec29ee5a7c53fc7cfbb0ba6b8dbf1399d5e94b34fa29bd04982",
              "bytes": 48087
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.actual_one_five_seven_five_twelve_width",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.one_five_seven_five_twelve_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.one_five_ten_small_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.one_six_twelve_twelve_three_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.actual_two_eleven_small_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.actual_five_two_four_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.actual_two_thirteen_five_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.actual_five_six_eleven_ten_fourteen_impossible",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.ten_two_bits_forward_nongrowing",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.actual_ten_two_bits_previous",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.actual_one_five_seven_five_twelve_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.refine_zero_port_tail_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.actual_zero_ports_refined_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail.actual_nine_thirteen_bzero_refined_nongrowing_tail"
            ],
            "complete_source_reviews": [
              {
                "blob": "d49678e0917bd5dc87c83f63a89f0a045d98c65e",
                "sha256": "66dc3101ab15b7f4de2a13981ad7305686b6f867f104910495814b8e0c828883",
                "bytes": 5500,
                "reviewer": "/root",
                "status": "COMPLETE_INDEPENDENT_PASS2759_SOURCE_REVIEW_STRICT_PENDING",
                "control_path": "provenance/core18/source_reviews/d49678e0917bd5dc87c83f63a89f0a045d98c65e.json"
              }
            ],
            "whole_contract": {
              "blob": "9b9d436b662250681dc6e41755c835b8d782c3e0",
              "sha256": "349f99f41d7b3543423ae347530f32824ffb5763cb1e2853b6b526e4795c5919",
              "bytes": 51267
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation",
            "source": {
              "blob": "f6c419d15eafa041739429ed11af6d3f11280cab",
              "sha256": "1d2dd47f07627bb0afcdc03f9ea9270c9e916822562342192c03eb025615b72e",
              "bytes": 32193
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.actual_five_six_sixteen_zero_width",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.actual_five_six_sixteen_zero_nine_width",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.five_six_sixteen_forward_nongrowing",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.five_six_sixteen_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.two_thirteen_seven_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.actual_five_six_sixteen_zero_previous",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.actual_two_thirteen_seven_previous",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.one_six_thirteen_fourteen_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.actual_one_six_thirteen_fourteen_previous",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.actual_five_six_sixteen_zero_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.refine_terminal_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.actual_one_five_seven_five_twelve_extended_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.extended_terminal_history_width",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.actual_one_five_seven_five_twelve_extended_width",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.refine_refined_zero_port_tail_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.actual_zero_ports_extended_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation.actual_nine_thirteen_bzero_extended_nongrowing_tail"
            ],
            "complete_source_reviews": [
              {
                "blob": "2bc42ff392acc5b178b6ee6222d87a103ebdfef3",
                "sha256": "9c87ddd642fffcad71ac52c72b67ef9ee533ea120254477c8a21efdc9693494b",
                "bytes": 10364,
                "reviewer": "/root/construction",
                "status": "COMPLETE_INDEPENDENT_PASS2137_SOURCE_API_MATHEMATICS_STRICT_PENDING",
                "control_path": "provenance/core18/source_reviews/2bc42ff392acc5b178b6ee6222d87a103ebdfef3.json"
              }
            ],
            "whole_contract": {
              "blob": "fb4dab5b7693aeb87cb98d2d8b436c9a3abd1a89",
              "sha256": "40e2522b46d92ff1656bc2e0b5d80948001dc8904d48dd98660bf92d3f0f2d1d",
              "bytes": 41098
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour",
            "source": {
              "blob": "990751bdb746657d4d3db976f9f0529b5baf5d48",
              "sha256": "2ba08228d69f8466995ea2ea2790bf16065097253b09924cc5cd85a6c5f2668f",
              "bytes": 22249
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour.eleven_eight_four_forward_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour.five_fourteen_small_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour.actual_five_fourteen_small_previous",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour.actual_eleven_eight_two_nongrowing",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour.refine_third_growing_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour.actual_zero_ports_second_nongrowing_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour.actual_nine_thirteen_bzero_second_nongrowing_history"
            ],
            "complete_source_reviews": [
              {
                "blob": "43df324cc576f4296754cc26469218e54f752ecb",
                "sha256": "2ecd388da7c9ee0853bc68d8cdc66561b7ef4b88f4888e98fac0648f13f5503d",
                "bytes": 48968,
                "reviewer": "/root/cap_analysis",
                "status": "COMPLETE_PASS_NO_SOURCE_API_MATHEMATICAL_FINDINGS_STRICT_PENDING",
                "control_path": "provenance/core18/source_reviews/43df324cc576f4296754cc26469218e54f752ecb.json"
              }
            ],
            "whole_contract": {
              "blob": "d5ff06dc9178c507a61bcfb09dff8036d2f3eafe",
              "sha256": "40481cf47de2046eec45f99411a394bedb751d5b2484bacf9fbbccd6291b3402",
              "bytes": 28194
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation",
            "source": {
              "blob": "7760aea4c33482af038e1a620cc16dcdaedd6004",
              "sha256": "48e4e17166a740be30882f1715d1d64e9253f48f7f639baeeebdcfda4f0c1285",
              "bytes": 21024
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour",
              "P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation.two_seventeen_zero_three_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation.actual_two_seventeen_zero_three_previous",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation.one_eight_ten_plus_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation.one_eight_ten_plus_forward_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation.actual_two_seventeen_zero_three_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation.refine_third_growing_continuation_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation.actual_zero_ports_third_growing_continuation_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation.actual_nine_thirteen_bzero_third_growing_continuation_history"
            ],
            "complete_source_reviews": [
              {
                "blob": "c6b2241ef6ef9f0ab3ffe2f0586c44e4a4f64b22",
                "sha256": "5f5fdbe4c94c0797a39354ace59db11652b42a2adf18dd98eea6e49a7d86af53",
                "bytes": 42450,
                "reviewer": "/root/construction",
                "status": "COMPLETE_SOURCE_API_MATHEMATICS_STRICT_PENDING",
                "control_path": "provenance/core18/source_reviews/c6b2241ef6ef9f0ab3ffe2f0586c44e4a4f64b22.json"
              }
            ],
            "whole_contract": {
              "blob": "b7951c81806649368b08d955a5df7e7685bf5a8f",
              "sha256": "8ee699f6bef5d002deb1d8f522a11bac3e5c1c506bcf9d142e7752b4b127082d",
              "bytes": 20459
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext",
            "source": {
              "blob": "b02c9b92d517fb769ea9bf71f7261c612f8d9bd6",
              "sha256": "ef62f27ae129fcfebfee7cec8838699ec3bffd63b326d6f2045c1ced539d69d9",
              "bytes": 22331
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext.ten_five_eight_six_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext.ten_five_eight_six_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext.actual_ten_five_eight_six_previous",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext.refine_nongrowing_continuation",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext.actual_five_six_sixteen_zero_next_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext.refine_extended_terminal_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext.actual_one_five_seven_five_twelve_next_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext.refine_extended_zero_port_tail_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext.actual_zero_ports_next_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext.actual_nine_thirteen_bzero_next_nongrowing_tail"
            ],
            "complete_source_reviews": [
              {
                "blob": "9c63f652360a03e6f9c001e78b4ce113343c85ec",
                "sha256": "86b9a673ce382efd92ba3183c227d064ae4428786df69cb6b55ec58c810f398b",
                "bytes": 14041,
                "mode": 292,
                "reviewer": "/root/orbit_route",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_PASS2681_SOURCE_API_MATHEMATICS_STRICT_PENDING",
                "control_path": "provenance/core19/source_reviews/9c63f652360a03e6f9c001e78b4ce113343c85ec.json",
                "scope_qualification": "The complete independent source/API/mathematical review is reused at its exact original conditional scope; this source-cut stage does not repeat or expand that review."
              }
            ],
            "whole_contract": {
              "blob": "994dd09b4b5dd150e76b9825247611eef00b46d2",
              "sha256": "1801f0f88863afc69970397a02b1c2a533bae0f2539358965549bedea6e172a9",
              "bytes": 5561
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext",
            "source": {
              "blob": "ab197eb60f549ea2b96cfc8185581327f2165072",
              "sha256": "4fa012741232793444b7ab523fec69080301fc0802d3f50e408b939efa2b5c2a",
              "bytes": 21140
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext.ten_seven_plus_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext.ten_seven_plus_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext.ten_seven_plus_growing_forward_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext.ten_seven_plus_width",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext.actual_ten_seven_plus_next_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext.refine_third_growing_next_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext.actual_zero_ports_third_growing_next_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext.actual_nine_thirteen_bzero_third_growing_next_history"
            ],
            "complete_source_reviews": [
              {
                "blob": "940a23f86adfa0120f1e7d6d213e3de411f77a3b",
                "sha256": "1e26d47d6a00946a474eb67048120d3080835ffe50f6a0386669e58c33339dc6",
                "bytes": 24155,
                "mode": 292,
                "reviewer": "/root/construction",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_REVIEW_STRICT_PENDING",
                "control_path": "provenance/core19/source_reviews/940a23f86adfa0120f1e7d6d213e3de411f77a3b.json",
                "scope_qualification": "The complete independent source/API/mathematical review is reused at its exact original conditional scope; this source-cut stage does not repeat or expand that review."
              }
            ],
            "whole_contract": {
              "blob": "7ceabb32a030aef6f9f774b9e572b3c820f768d1",
              "sha256": "64a5159c6e2dbbb44ed4a0c5745298bf38f503b07d7a624183e883ec34c14234",
              "bytes": 4780
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation",
            "source": {
              "blob": "23cf49431473866b57567a7a650d99a7f5c20fa2",
              "sha256": "3778a23e569e678725be8dc5231844140eaab6fb1ff257bf76db1eb1f58668fb",
              "bytes": 34718
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.nine_fifteen_regular_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.nine_fifteen_exceptional_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.nine_fifteen_regular_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.nine_fifteen_exceptional_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.actual_nine_fifteen_regular_two_step",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.actual_nine_fifteen_exceptional_two_step",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.refine_growing_source_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.refine_next_modes",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.refine_next_nongrowing_continuation",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.actual_five_six_sixteen_zero_continued_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.refine_next_terminal_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.actual_one_five_seven_five_twelve_continued_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.refine_next_zero_port_tail_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.actual_zero_ports_continued_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation.actual_nine_thirteen_bzero_continued_nongrowing_tail"
            ],
            "complete_source_reviews": [
              {
                "blob": "5b5f2b6caa9da25c64e5d234bfe54def1b1dc3bb",
                "sha256": "a2cc36c5e8964317be094c64d14f19c6bc390dc68b1e05198294bc3380a576ef",
                "bytes": 11544,
                "mode": 292,
                "reviewer": "/root/cap_analysis",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_PASS4608_SOURCE_API_MATHEMATICS_CURRENT181_CLOSURE_STRICT_PENDING",
                "control_path": "provenance/core19/source_reviews/5b5f2b6caa9da25c64e5d234bfe54def1b1dc3bb.json",
                "scope_qualification": "The complete independent source/API/mathematical review is reused at its exact original conditional scope; this source-cut stage does not repeat or expand that review."
              }
            ],
            "whole_contract": {
              "blob": "fb3822be8e468f6c32d870c130d9b32ec6f36666",
              "sha256": "af00c78f3353ddff7132ab8dc5539228286ead497a4495ab25ae8b548b33e157",
              "bytes": 6202
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          },
          {
            "module": "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen",
            "source": {
              "blob": "f04f39f7cce6a69f0914096dcea703ca05c1b97c",
              "sha256": "c55248ddc88ef81e0dce83e49a17183fc5bd0c9e10d935d34fb3429810087126",
              "bytes": 27673
            },
            "imports": [
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext"
            ],
            "endpoints": [
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.nongrowing_low_one_boundary",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.nine_seventeen_nongrowing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.nine_seventeen_growing_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.nine_seventeen_growing_forward_source",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.nine_seventeen_width",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.actual_nine_seventeen_next_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.actual_nine_seventeen_two_step_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.refine_next_predecessor_nine_seventeen_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.refine_third_growing_nine_seventeen_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.actual_zero_ports_third_growing_nine_seventeen_history",
              "Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen.actual_nine_thirteen_bzero_third_growing_nine_seventeen_history"
            ],
            "complete_source_reviews": [
              {
                "blob": "dedfed5d0c703f8806ae9366144281950a72fe82",
                "sha256": "99c9b9ec7d007d7d5d456e4c36d49d8cb56d9f44605facaf3686757afb4643a1",
                "bytes": 14835,
                "mode": 292,
                "reviewer": "/root/cap_analysis",
                "status": "SOURCE_REVIEWED_STRICT_PENDING",
                "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_REVIEW_STRICT_PENDING",
                "control_path": "provenance/core19/source_reviews/dedfed5d0c703f8806ae9366144281950a72fe82.json",
                "scope_qualification": "The complete independent source/API/mathematical review is reused at its exact original conditional scope; this source-cut stage does not repeat or expand that review."
              }
            ],
            "whole_contract": {
              "blob": "8ad06928bfb8face549046ae7fdc45f6373e23de",
              "sha256": "2bbe6e6b27102dba05ff7ce79c0b3c0f71d3f2de2fb13a2bf7dd5dbfc76dba23",
              "bytes": 5465
            },
            "whole_contract_storage": "COMPLETE_OBJECT_EMBEDDED_IN_SOURCECUT_TARGETS_NOT_A_STANDALONE_BLOB_CLAIM"
          }
        ],
        "complete_source_reviews": [
          {
            "blob": "96e8d268038efb4d23eb12e3ccb728a4b5995149",
            "sha256": "cc2fb67fc60e4b7b8b19cb2a72687baf9387b4562eda01b1ad1fa381591d77a6",
            "bytes": 6857,
            "mode": 292,
            "control_path": "provenance/core21/source_reviews/96e8d268038efb4d23eb12e3ccb728a4b5995149.json",
            "reviewer": "/root/construction",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_PASS_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "96e8d268038efb4d23eb12e3ccb728a4b5995149",
              "sha256": "cc2fb67fc60e4b7b8b19cb2a72687baf9387b4562eda01b1ad1fa381591d77a6",
              "bytes": 6857,
              "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
            },
            "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "5a4c09da9dbec149683e0544e366962a00b2f134",
            "sha256": "91b44344c4df920212c1af87db97dee077de1f29ee1d9eb5a68736705f90366f",
            "bytes": 14628,
            "mode": 292,
            "control_path": "provenance/core22/source_reviews/5a4c09da9dbec149683e0544e366962a00b2f134.json",
            "reviewer": "/root/cap_analysis",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_PASS1288_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "5a4c09da9dbec149683e0544e366962a00b2f134",
              "sha256": "91b44344c4df920212c1af87db97dee077de1f29ee1d9eb5a68736705f90366f",
              "bytes": 14628,
              "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
            },
            "scope_qualification": "Complete observed seven-error compatibility repair peer; original mathematical review and failed original source remain immutable history.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "b9786a20ce23baf9b9a6751106ff8a2e075818e9",
            "sha256": "501f470b58bad3861d6e40145530f2b3a698c116f3d1c23c54e4b92e64d7d95d",
            "bytes": 5202,
            "mode": 292,
            "control_path": "provenance/core21/source_reviews/b9786a20ce23baf9b9a6751106ff8a2e075818e9.json",
            "reviewer": "/root/cap_analysis",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_PASS_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "b9786a20ce23baf9b9a6751106ff8a2e075818e9",
              "sha256": "501f470b58bad3861d6e40145530f2b3a698c116f3d1c23c54e4b92e64d7d95d",
              "bytes": 5202,
              "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
            },
            "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
            "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
            "bytes": 12293,
            "mode": 292,
            "control_path": "provenance/core22/source_reviews/c6044b5322dc67273a943a2ef69fe50cbf29cbdf.json",
            "reviewer": "/root/orbit_route",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_PASS9346_STATIC_COMPATIBILITY_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
              "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
              "bytes": 12293,
              "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
            },
            "scope_qualification": "Complete actual independent peer for this exact static preventive successor; no later original compiler failure is claimed.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "bfe4feb1de80e6517f0103bce7bc673676a0f15a",
            "sha256": "78a1db43619a5e000eaf8374c2469d309b9aad3fa2f3a56a6f68c1ac74fe6739",
            "bytes": 2933,
            "mode": 292,
            "control_path": "provenance/core21/source_reviews/bfe4feb1de80e6517f0103bce7bc673676a0f15a.json",
            "reviewer": "/root",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "CLOSED_SOURCE_API_CLOSURE_MATHEMATICS_PEER_REVIEW_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "bfe4feb1de80e6517f0103bce7bc673676a0f15a",
              "sha256": "78a1db43619a5e000eaf8374c2469d309b9aad3fa2f3a56a6f68c1ac74fe6739",
              "bytes": 2933,
              "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
            },
            "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "cf1c870e6e229d1fcb15c3d4a02884738304cb15",
            "sha256": "9f405f9b084044efa304a65a6a385e688cbc952a49145ebe86c2d4493d3bd84b",
            "bytes": 4176,
            "mode": 292,
            "control_path": "provenance/core21/source_reviews/cf1c870e6e229d1fcb15c3d4a02884738304cb15.json",
            "reviewer": "/root/cap_analysis",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_PASS_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "cf1c870e6e229d1fcb15c3d4a02884738304cb15",
              "sha256": "9f405f9b084044efa304a65a6a385e688cbc952a49145ebe86c2d4493d3bd84b",
              "bytes": 4176,
              "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
            },
            "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "e89ec6e8e9e47b453151fe47dc70163c20b3ee03",
            "sha256": "ee0abc88c1d01fa1b473cb02b6e037df1a1346b4b06aadb3dbe7bd92a40396ec",
            "bytes": 9762,
            "mode": 292,
            "control_path": "provenance/core13/source_reviews/e89ec6e8e9e47b453151fe47dc70163c20b3ee03.json",
            "reviewer": "/root",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_PASS833_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "e89ec6e8e9e47b453151fe47dc70163c20b3ee03",
              "sha256": "ee0abc88c1d01fa1b473cb02b6e037df1a1346b4b06aadb3dbe7bd92a40396ec",
              "bytes": 9762,
              "checks": 833,
              "publication": "PUBLISHED_HISTORICAL_FULL_REVIEW"
            },
            "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "342b24216f96c0889b59907460687b350013d122",
            "sha256": "75a2e345769e7915cefa90703b5f0c5b22e9ba915fe8bf9c9289cf35edca406a",
            "bytes": 2216,
            "mode": 292,
            "control_path": "provenance/core13/source_reviews/342b24216f96c0889b59907460687b350013d122.json",
            "reviewer": "/root",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_EXACT_SOURCE_SCAN_CORRECTION_PASS_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "342b24216f96c0889b59907460687b350013d122",
              "sha256": "75a2e345769e7915cefa90703b5f0c5b22e9ba915fe8bf9c9289cf35edca406a",
              "bytes": 2216,
              "publication": "PUBLISHED_CURRENT_ALIAS_REVIEW"
            },
            "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "46f41052a8108009921e972a53854d939d29e308",
            "sha256": "7dd2c19e8eb14e06caf58d9751b37b7e455ce6e2a3933a3bd4465ea7e4a87128",
            "bytes": 8875,
            "mode": 292,
            "control_path": "provenance/core21/source_reviews/46f41052a8108009921e972a53854d939d29e308.json",
            "reviewer": "/root/cap_analysis",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_PASS2016_SOURCE_API_MATHEMATICS_REPAIR_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "46f41052a8108009921e972a53854d939d29e308",
              "sha256": "7dd2c19e8eb14e06caf58d9751b37b7e455ce6e2a3933a3bd4465ea7e4a87128",
              "bytes": 8875,
              "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
            },
            "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "40893853cc75d0f83ac7d48de1ed3da515c1c7ca",
            "sha256": "8883c30e7583b0ccc26ffa7f58253ac5f26f51e5928c9dd2a7391879dc9f668d",
            "bytes": 7641,
            "mode": 292,
            "control_path": "provenance/core13/source_reviews/40893853cc75d0f83ac7d48de1ed3da515c1c7ca.json",
            "reviewer": "/root",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_PASS936_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "40893853cc75d0f83ac7d48de1ed3da515c1c7ca",
              "sha256": "8883c30e7583b0ccc26ffa7f58253ac5f26f51e5928c9dd2a7391879dc9f668d",
              "bytes": 7641,
              "checks": 936,
              "publication": "PUBLISHED_COMPLETE_REVIEW"
            },
            "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "b5847fc73d06a64fb292b2188f27d3ad2344265c",
            "sha256": "b0b386f2753a2895485273b5b871bc03f7e161660239a6cee75bae89a4a21489",
            "bytes": 13502,
            "mode": 292,
            "control_path": "provenance/core13/source_reviews/b5847fc73d06a64fb292b2188f27d3ad2344265c.json",
            "reviewer": "/root/construction",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "PASS1467_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT174_CLOSURE_176_BINDING_PENDING_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "b5847fc73d06a64fb292b2188f27d3ad2344265c",
              "sha256": "b0b386f2753a2895485273b5b871bc03f7e161660239a6cee75bae89a4a21489",
              "bytes": 13502,
              "checks": 1467,
              "publication": "COMPUTED_ONLY_NOT_PUBLISHED"
            },
            "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "ec6b0aabc642f95803ff9759ca2a7aea5e8bf973",
            "sha256": "510f9008b1dd9f23f156ff8bf4c2601249d5b7168757fb1cc953fed3f86ff841",
            "bytes": 12341,
            "mode": 292,
            "control_path": "provenance/core13/source_reviews/ec6b0aabc642f95803ff9759ca2a7aea5e8bf973.json",
            "reviewer": "/root/construction",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "PASS1638_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT174_CLOSURE_176_BINDING_PENDING_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "ec6b0aabc642f95803ff9759ca2a7aea5e8bf973",
              "sha256": "510f9008b1dd9f23f156ff8bf4c2601249d5b7168757fb1cc953fed3f86ff841",
              "bytes": 12341,
              "checks": 1638,
              "publication": "COMPUTED_ONLY_NOT_PUBLISHED"
            },
            "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "e81efc2e134218bb54c9b8906cf9fccabbec5f68",
            "sha256": "ec6fd81c74c838559b652aad7cb90d982727e4195d0e1a1950b65a79acc77f4a",
            "bytes": 10224,
            "reviewer": "/root/construction",
            "status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICAL_REVIEW_PASS_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/e81efc2e134218bb54c9b8906cf9fccabbec5f68.json"
          },
          {
            "blob": "626ad5fa11a82c29ce8c73c7c2584f2f2af248d6",
            "sha256": "35677355a7ce21f49201461cb98bb0206ca7c64892bcd358fd7fd04bb956d68d",
            "bytes": 8554,
            "reviewer": "/root/construction",
            "status": "PASS_COMPLETE_SOURCE_API_MATHEMATICS_CLOSURE_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/626ad5fa11a82c29ce8c73c7c2584f2f2af248d6.json"
          },
          {
            "blob": "8c473a75c02b15e66a1138d9bfce88b9251db2e4",
            "sha256": "80966bd1747abcb5cf784ff72f87ae4c2f730fde347abe534c9718fd281acaa1",
            "bytes": 8326,
            "reviewer": "/root/cap_analysis",
            "status": "PASS_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT176_CLOSURE_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/8c473a75c02b15e66a1138d9bfce88b9251db2e4.json"
          },
          {
            "blob": "ef60059aff4c799391a0f817564fb31ba0b76b79",
            "sha256": "b1861696fdbf262fc28676f1222f54b34cdb2359215fd58a89412eadec7decaf",
            "bytes": 7810,
            "reviewer": "/root/orbit_route",
            "status": "PASS2032_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT176_CLOSURE_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/ef60059aff4c799391a0f817564fb31ba0b76b79.json"
          },
          {
            "blob": "a4f1647666b1853ebc69f6691c703852303cfe51",
            "sha256": "3ada1241c56530d19224306b867f055accb5e4bdbf85e73c9880c617b7ae7e0f",
            "bytes": 13348,
            "reviewer": "/root/cap_analysis",
            "status": "PASS2069_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT179_CLOSURE_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/a4f1647666b1853ebc69f6691c703852303cfe51.json"
          },
          {
            "blob": "658eddb37d9a84ed0bee05ee08c1286313259ae2",
            "sha256": "f98d4b9c78dc54e2e15aef5e889cdab59ffbcfa8993f23c345164cfa8d120a75",
            "bytes": 21464,
            "reviewer": "/root/cap_analysis",
            "status": "COMPLETE_INDEPENDENT_PASS2997_CURRENT_PARENT_BINDING_QUALIFIED_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/658eddb37d9a84ed0bee05ee08c1286313259ae2.json"
          },
          {
            "blob": "d49678e0917bd5dc87c83f63a89f0a045d98c65e",
            "sha256": "66dc3101ab15b7f4de2a13981ad7305686b6f867f104910495814b8e0c828883",
            "bytes": 5500,
            "reviewer": "/root",
            "status": "COMPLETE_INDEPENDENT_PASS2759_SOURCE_REVIEW_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/d49678e0917bd5dc87c83f63a89f0a045d98c65e.json"
          },
          {
            "blob": "2bc42ff392acc5b178b6ee6222d87a103ebdfef3",
            "sha256": "9c87ddd642fffcad71ac52c72b67ef9ee533ea120254477c8a21efdc9693494b",
            "bytes": 10364,
            "reviewer": "/root/construction",
            "status": "COMPLETE_INDEPENDENT_PASS2137_SOURCE_API_MATHEMATICS_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/2bc42ff392acc5b178b6ee6222d87a103ebdfef3.json"
          },
          {
            "blob": "43df324cc576f4296754cc26469218e54f752ecb",
            "sha256": "2ecd388da7c9ee0853bc68d8cdc66561b7ef4b88f4888e98fac0648f13f5503d",
            "bytes": 48968,
            "reviewer": "/root/cap_analysis",
            "status": "COMPLETE_PASS_NO_SOURCE_API_MATHEMATICAL_FINDINGS_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/43df324cc576f4296754cc26469218e54f752ecb.json"
          },
          {
            "blob": "c6b2241ef6ef9f0ab3ffe2f0586c44e4a4f64b22",
            "sha256": "5f5fdbe4c94c0797a39354ace59db11652b42a2adf18dd98eea6e49a7d86af53",
            "bytes": 42450,
            "reviewer": "/root/construction",
            "status": "COMPLETE_SOURCE_API_MATHEMATICS_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/c6b2241ef6ef9f0ab3ffe2f0586c44e4a4f64b22.json"
          },
          {
            "blob": "9c63f652360a03e6f9c001e78b4ce113343c85ec",
            "sha256": "86b9a673ce382efd92ba3183c227d064ae4428786df69cb6b55ec58c810f398b",
            "bytes": 14041,
            "mode": 292,
            "reviewer": "/root/orbit_route",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_PASS2681_SOURCE_API_MATHEMATICS_STRICT_PENDING",
            "control_path": "provenance/core19/source_reviews/9c63f652360a03e6f9c001e78b4ce113343c85ec.json",
            "scope_qualification": "The complete independent source/API/mathematical review is reused at its exact original conditional scope; this source-cut stage does not repeat or expand that review."
          },
          {
            "blob": "940a23f86adfa0120f1e7d6d213e3de411f77a3b",
            "sha256": "1e26d47d6a00946a474eb67048120d3080835ffe50f6a0386669e58c33339dc6",
            "bytes": 24155,
            "mode": 292,
            "reviewer": "/root/construction",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_REVIEW_STRICT_PENDING",
            "control_path": "provenance/core19/source_reviews/940a23f86adfa0120f1e7d6d213e3de411f77a3b.json",
            "scope_qualification": "The complete independent source/API/mathematical review is reused at its exact original conditional scope; this source-cut stage does not repeat or expand that review."
          },
          {
            "blob": "5b5f2b6caa9da25c64e5d234bfe54def1b1dc3bb",
            "sha256": "a2cc36c5e8964317be094c64d14f19c6bc390dc68b1e05198294bc3380a576ef",
            "bytes": 11544,
            "mode": 292,
            "reviewer": "/root/cap_analysis",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_PASS4608_SOURCE_API_MATHEMATICS_CURRENT181_CLOSURE_STRICT_PENDING",
            "control_path": "provenance/core19/source_reviews/5b5f2b6caa9da25c64e5d234bfe54def1b1dc3bb.json",
            "scope_qualification": "The complete independent source/API/mathematical review is reused at its exact original conditional scope; this source-cut stage does not repeat or expand that review."
          },
          {
            "blob": "dedfed5d0c703f8806ae9366144281950a72fe82",
            "sha256": "99c9b9ec7d007d7d5d456e4c36d49d8cb56d9f44605facaf3686757afb4643a1",
            "bytes": 14835,
            "mode": 292,
            "reviewer": "/root/cap_analysis",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_REVIEW_STRICT_PENDING",
            "control_path": "provenance/core19/source_reviews/dedfed5d0c703f8806ae9366144281950a72fe82.json",
            "scope_qualification": "The complete independent source/API/mathematical review is reused at its exact original conditional scope; this source-cut stage does not repeat or expand that review."
          },
          {
            "blob": "671faaa7d1968a0ee94f8dcb1cf0fa708f4e755d",
            "sha256": "2f20e65743025e0ddb2e107393a7da45392026cd20f33c7d09f2a1bc062cb40f",
            "bytes": 16297,
            "mode": 292,
            "control_path": "provenance/core23/source_reviews/671faaa7d1968a0ee94f8dcb1cf0fa708f4e755d.json",
            "reviewer": "/root/cap_analysis",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_PASS2194_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "671faaa7d1968a0ee94f8dcb1cf0fa708f4e755d",
              "sha256": "2f20e65743025e0ddb2e107393a7da45392026cd20f33c7d09f2a1bc062cb40f",
              "bytes": 16297,
              "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
            },
            "scope_qualification": "Complete Cap2194 review of the observed Core22 one-proof repair. All24 headers,23 other whole declaration bodies and12 prints remain exact. Earlier source reviews are retained as immutable history; this new source remains strict pending.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "db63026a3c2ba8c0bc0b08108cecd47e9567a617",
            "sha256": "e83c52e165186bbc83a31810f3183dc4dd9d19a793fc2078b2d51a22f4ac547f",
            "bytes": 13994,
            "mode": 292,
            "control_path": "provenance/core24/source_reviews/db63026a3c2ba8c0bc0b08108cecd47e9567a617.json",
            "reviewer": "/root/cap_analysis",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_PASS2247_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "db63026a3c2ba8c0bc0b08108cecd47e9567a617",
              "sha256": "e83c52e165186bbc83a31810f3183dc4dd9d19a793fc2078b2d51a22f4ac547f",
              "bytes": 13994,
              "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
            },
            "scope_qualification": "Complete current independent source/API review of the observed Core23 two-line hypothesis-scope repair. All24 headers,23 other whole declaration bodies and12 prints remain exact. Earlier source reviews are retained as immutable history; this new source remains strict pending.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          },
          {
            "blob": "85d4896d8300e54b8781be654a981ea6e90b5d45",
            "sha256": "00373c1f8300cfdebdea05eda6110fc218e71cfc189052074631f219f1d70452",
            "bytes": 10616,
            "mode": 292,
            "control_path": "provenance/core25/source_reviews/85d4896d8300e54b8781be654a981ea6e90b5d45.json",
            "reviewer": "/root",
            "status": "SOURCE_REVIEWED_STRICT_PENDING",
            "original_review_status": "COMPLETE_INDEPENDENT_PASS632_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING",
            "immutable_sourcecut_review_binding": {
              "blob": "85d4896d8300e54b8781be654a981ea6e90b5d45",
              "sha256": "00373c1f8300cfdebdea05eda6110fc218e71cfc189052074631f219f1d70452",
              "bytes": 10616,
              "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
            },
            "scope_qualification": "Complete current Root632 review of the original Core24 GrowingMode repair: one mathematical proof and one orphan-comment marker; all31 headers,20 prints and other proof bodies retained. Earlier mathematical and static peers remain immutable history. Current source is strict pending.",
            "current_whole_review_text_identity_verified": true,
            "creation_time_status_labels_are_historical": true
          }
        ],
        "original_Core24": {
          "selection": {
            "blob": "0faf59ad42186be71d14d9cf942862cabb7249f3",
            "sha256": "c9bd82634bbf794691324efb1a9bd77ae8c0213957af96792df7d9a12f35e6ba",
            "bytes": 1021741
          },
          "sourcecut": {
            "blob": "0a9a02e2dc3f4ff3efc167e4cfb023275ef73409",
            "sha256": "709dc0d7893447bb45f9a47a6fc59083d97f66c569b6be739df98e665dd2e938",
            "bytes": 1577470
          },
          "full_source_recovery": {
            "blob": "cba7d1cbc5e4cc4b3bc3c961c2fa2c9f00f6fd94",
            "sha256": "facfcf8f5ea3ea4d7246f2e547a593c05f021a3403fc8d9cfe394dd5522ea67f",
            "bytes": 562718
          },
          "full_API": {
            "blob": "2b4f4db2c8a81f04eddcd22efa400cb35aadf479",
            "sha256": "5c440ba8a5aa09f426e815df6e1c3c6143d8dcbc0e80e34a1ff72ddee28c9033",
            "bytes": 389654
          },
          "full_closure": {
            "blob": "73ac8fdee8e852b7d745792f122523c013c3df7d",
            "sha256": "6fd2fc3b618f1e217338fd2a475049407a0c6a430dc2a7ed720675f0c5ca5066",
            "bytes": 1091229
          },
          "sourcecut_peer": {
            "blob": "f3cba500f38ad566253bae6f57846601664464a8",
            "sha256": "2e68d0ed728e83c601aec47cb41f433a4472d16b85fee00fb3bc1f12b9749d11",
            "bytes": 134879
          },
          "sourcecut_required_contract": {
            "blob": "c3296a3c8d3b84e435f80803a37d7fc0b147b41e",
            "sha256": "34b55d6500f5d78b7f9c012ca7978540c9f872ca2ec005f1f33b0fd7dba90267",
            "bytes": 117586
          },
          "complete_original_metadata_peer": {
            "blob": "d8925a0aae3daaca51047a898de3e523cc8f2d69",
            "sha256": "e98d2b5974e966a5fba9b9b55f9f7cc4483c61639c86da06dd2af20924419edb",
            "bytes": 72435
          },
          "complete_original_metadata_intake": {
            "blob": "15b0f52ec7d5d32a950c83ceb5d4080f9a28630e",
            "sha256": "f8f80f51a0cac8cd57bdbc3b00e042ce4d99c99cb3399a06a29a49cd2caf625c",
            "bytes": 10709
          },
          "complete_original_metadata_index": {
            "blob": "4bd5cb02049f44b062c794ab80a8388c0a7c7832",
            "sha256": "86ec74f437968bfe7d2c42f5d627ca6db3932c902198382ea27026e537381e2c",
            "bytes": 24567
          },
          "complete_original_observations": {
            "blob": "ca14290aebe8528b2af6e56e33cb076d18281fbe",
            "sha256": "7262bdf82336c65267f303c944ae78b9fc92f85dcdc19d43a82b81ab53c23e8d",
            "bytes": 648776
          },
          "repository": "taco-jpg/p196-algorithm",
          "run_id": 52294454491,
          "run_attempt": 1,
          "job_id": 161725740839,
          "event": "push",
          "branch": "research/2fda-hosted-actual196-eleven-core24",
          "source_commit": "c7b4bb68b923992984773e33fa57d52d5a2f5272",
          "source_parent": "51f787ad9bcda9a1941af2c9f6676eec870b8b70",
          "terminal_commit": "b64c6acc87146e53eef42c2e05fdb9cdb1301448",
          "terminal_parent": "c7b4bb68b923992984773e33fa57d52d5a2f5272",
          "report_root_tree": "734a3e4032125e9a6afc45c55a9ba692840cf562",
          "status": "FAILURE",
          "report_prefix": "reports/research/TwoFdaActual196ElevenCore24/52294454491_1/core",
          "original_outcome": {
            "status": "FAILURE",
            "completed": 1,
            "failed": 1,
            "blocked": 20,
            "successful_endpoints": 12,
            "completed_modules": [
              "P196.Actual196TenNineSixIncomingModes"
            ],
            "failed_modules": [
              "P196.Actual196TenNineSixGrowingMode"
            ],
            "blocked_modules": [
              "P196.Actual196NineNineSixteenIncomingModes",
              "P196.Actual196TenNineSixExclusion",
              "P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch",
              "P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion",
              "P196.Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch",
              "P196.Actual196BSecondNongrowingRootOneLowSixthTen",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenTransport",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation",
              "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen"
            ]
          },
          "completed": 1,
          "failed": 1,
          "blocked": 20,
          "successful_endpoints": 12,
          "original_eligible_pairs": 1,
          "original_eligible_members": 2,
          "original_new_raw_bytes": 1199899,
          "raw_window": "ROOT_CLOSED_NO_FURTHER_DECODING",
          "closed_raw_seal": {
            "blob": "bccde111bb4095ff102a285d3f716823782a118f",
            "sha256": "e17e8b87277e15cedc333884f7e2a6eb48443835fea9525e1a529355a6d6307d",
            "bytes": 3083
          },
          "canonical_admission": {
            "blob": "37ea60d34443cbee43ab09c1b8e17bfbc833d4b9",
            "sha256": "2f2b0e7413c5bfafacb933af4371a2332c306e27a5edfa46a27919def2afd267",
            "bytes": 327876
          },
          "canonical_intake": {
            "blob": "739c42f5e18ce45fcead46ff03b4f48e1d2298ad",
            "sha256": "cecdb24507fc5696c06cb382ff3011d537e4826e4ee2288912e1e583eb7cfab5",
            "bytes": 2084
          },
          "all_original_reports_preserved": true,
          "original_reruns": 0
        },
        "current_source_binding_qualifications": {
          "scope": "Exactly the21 original remaining Core24 targets in their original order: only the observed GrowingMode source repair9e6566 is changed, all20 other whole sources/contracts remain exact. The one canonically admitted IncomingModes pair is a fixed188 restoration input only.",
          "complete_current_source_and_API_binding": {
            "blob": "091db07c957a321f8b067b34764d045d60d8fb61",
            "sha256": "60b498574dee0b47163b74831a03232e507fb51817adb3f5ebfa526be88244cd",
            "bytes": 527969
          },
          "complete_current_closure": {
            "blob": "5809a3c544f2e9a3b7fefe8a460f6c93e4f603aa",
            "sha256": "a732ed24ebb87ad4e86440af07184510dc684621545fcb4135cb2d5841db7aed",
            "bytes": 1409686
          },
          "complete_source_recovery": {
            "blob": "18d27c67f4cd74a8b6d5a654194c23337c7e641b",
            "sha256": "28f041ee0d4e2e8be725d90340a7e6bd7ff0dfc361af5d14b8121bccf7708e50",
            "bytes": 582518
          },
          "observed_GrowingMode_repair_review": {
            "blob": "85d4896d8300e54b8781be654a981ea6e90b5d45",
            "sha256": "00373c1f8300cfdebdea05eda6110fc218e71cfc189052074631f219f1d70452",
            "bytes": 10616
          },
          "unchanged_static_three_source_review": {
            "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
            "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
            "bytes": 12293
          },
          "all_twenty_other_original_Core24_whole_sources_and_contracts_exact": true,
          "all21_current_whole_UTF8_bodies_available_and_exact": true,
          "original_peer_descriptors_preserved": true,
          "current_parent_source_and_object_identity_controls_execution": true,
          "complete_source_successor_history": {
            "blob": "3f6c0d77af4827724b3f0e6baa7b6ef3dd950531",
            "sha256": "d42f4d7a521932b589537887c860e95af0be074f8e9073686d6442c5820c2144",
            "bytes": 183876
          },
          "completed_IncomingModes_accepted_pair": {
            "module": "P196.Actual196TenNineSixIncomingModes",
            "original_position": 0,
            "original_target_contract": {
              "module": "P196.Actual196TenNineSixIncomingModes",
              "group": "core",
              "source": "sources/P196/Actual196TenNineSixIncomingModes.lean",
              "object": "lib/P196/Actual196TenNineSixIncomingModes.olean",
              "control_source": "sources/P196/Actual196TenNineSixIncomingModes.lean",
              "source_blob": "d34a999dbfb54a2337beaa62668c834c0208f7d3",
              "source_sha256": "6a3cc4de8ac67a14573c0c97dc5cbfe2648f43c13cc7967f821ba4f979d8b661",
              "source_bytes": 20419,
              "imports": [
                "P196.Actual196BSecondNongrowingRootOneLowFourStepMode"
              ],
              "namespace": "Actual196TenNineSixIncomingModes",
              "namespace_declarations": [
                "Actual196TenNineSixIncomingModes"
              ],
              "resource_options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxRecDepth 20000",
                "set_option maxHeartbeats 4000000"
              ],
              "printed_endpoint_literals": [
                "one_six_three_growing_impossible",
                "actual_one_six_three_impossible",
                "two_twelve_six_zero_growing_impossible",
                "five_four_thirteen_zero_growing_impossible",
                "ten_nine_six_two_growing_impossible",
                "two_twelve_six_zero_nongrowing_source",
                "five_four_thirteen_zero_nongrowing_source",
                "ten_nine_six_two_nongrowing_source",
                "actual_two_twelve_six_zero_impossible",
                "actual_five_four_thirteen_zero_impossible",
                "actual_ten_nine_six_two_impossible",
                "actual_ten_nine_six_port_one"
              ],
              "endpoints": [
                "Actual196TenNineSixIncomingModes.one_six_three_growing_impossible",
                "Actual196TenNineSixIncomingModes.actual_one_six_three_impossible",
                "Actual196TenNineSixIncomingModes.two_twelve_six_zero_growing_impossible",
                "Actual196TenNineSixIncomingModes.five_four_thirteen_zero_growing_impossible",
                "Actual196TenNineSixIncomingModes.ten_nine_six_two_growing_impossible",
                "Actual196TenNineSixIncomingModes.two_twelve_six_zero_nongrowing_source",
                "Actual196TenNineSixIncomingModes.five_four_thirteen_zero_nongrowing_source",
                "Actual196TenNineSixIncomingModes.ten_nine_six_two_nongrowing_source",
                "Actual196TenNineSixIncomingModes.actual_two_twelve_six_zero_impossible",
                "Actual196TenNineSixIncomingModes.actual_five_four_thirteen_zero_impossible",
                "Actual196TenNineSixIncomingModes.actual_ten_nine_six_two_impossible",
                "Actual196TenNineSixIncomingModes.actual_ten_nine_six_port_one"
              ],
              "source_reviews": [
                {
                  "blob": "96e8d268038efb4d23eb12e3ccb728a4b5995149",
                  "sha256": "cc2fb67fc60e4b7b8b19cb2a72687baf9387b4562eda01b1ad1fa381591d77a6",
                  "bytes": 6857,
                  "mode": 292,
                  "control_path": "provenance/core21/source_reviews/96e8d268038efb4d23eb12e3ccb728a4b5995149.json",
                  "reviewer": "/root/construction",
                  "status": "SOURCE_REVIEWED_STRICT_PENDING",
                  "original_review_status": "COMPLETE_INDEPENDENT_PASS_STRICT_PENDING",
                  "immutable_sourcecut_review_binding": {
                    "blob": "96e8d268038efb4d23eb12e3ccb728a4b5995149",
                    "sha256": "cc2fb67fc60e4b7b8b19cb2a72687baf9387b4562eda01b1ad1fa381591d77a6",
                    "bytes": 6857,
                    "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                  },
                  "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
                  "current_whole_review_text_identity_verified": true,
                  "creation_time_status_labels_are_historical": true
                },
                {
                  "blob": "5a4c09da9dbec149683e0544e366962a00b2f134",
                  "sha256": "91b44344c4df920212c1af87db97dee077de1f29ee1d9eb5a68736705f90366f",
                  "bytes": 14628,
                  "mode": 292,
                  "control_path": "provenance/core22/source_reviews/5a4c09da9dbec149683e0544e366962a00b2f134.json",
                  "reviewer": "/root/cap_analysis",
                  "status": "SOURCE_REVIEWED_STRICT_PENDING",
                  "original_review_status": "COMPLETE_INDEPENDENT_PASS1288_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING",
                  "immutable_sourcecut_review_binding": {
                    "blob": "5a4c09da9dbec149683e0544e366962a00b2f134",
                    "sha256": "91b44344c4df920212c1af87db97dee077de1f29ee1d9eb5a68736705f90366f",
                    "bytes": 14628,
                    "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                  },
                  "scope_qualification": "Complete observed seven-error compatibility repair peer; original mathematical review and failed original source remain immutable history.",
                  "current_whole_review_text_identity_verified": true,
                  "creation_time_status_labels_are_historical": true
                },
                {
                  "blob": "671faaa7d1968a0ee94f8dcb1cf0fa708f4e755d",
                  "sha256": "2f20e65743025e0ddb2e107393a7da45392026cd20f33c7d09f2a1bc062cb40f",
                  "bytes": 16297,
                  "mode": 292,
                  "control_path": "provenance/core23/source_reviews/671faaa7d1968a0ee94f8dcb1cf0fa708f4e755d.json",
                  "reviewer": "/root/cap_analysis",
                  "status": "SOURCE_REVIEWED_STRICT_PENDING",
                  "original_review_status": "COMPLETE_INDEPENDENT_PASS2194_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING",
                  "immutable_sourcecut_review_binding": {
                    "blob": "671faaa7d1968a0ee94f8dcb1cf0fa708f4e755d",
                    "sha256": "2f20e65743025e0ddb2e107393a7da45392026cd20f33c7d09f2a1bc062cb40f",
                    "bytes": 16297,
                    "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                  },
                  "scope_qualification": "Complete Cap2194 review of the observed Core22 one-proof repair. All24 headers,23 other whole declaration bodies and12 prints remain exact. Earlier source reviews are retained as immutable history; this new source remains strict pending.",
                  "current_whole_review_text_identity_verified": true,
                  "creation_time_status_labels_are_historical": true
                },
                {
                  "blob": "db63026a3c2ba8c0bc0b08108cecd47e9567a617",
                  "sha256": "e83c52e165186bbc83a31810f3183dc4dd9d19a793fc2078b2d51a22f4ac547f",
                  "bytes": 13994,
                  "mode": 292,
                  "control_path": "provenance/core24/source_reviews/db63026a3c2ba8c0bc0b08108cecd47e9567a617.json",
                  "reviewer": "/root/cap_analysis",
                  "status": "SOURCE_REVIEWED_STRICT_PENDING",
                  "original_review_status": "COMPLETE_INDEPENDENT_PASS2247_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING",
                  "immutable_sourcecut_review_binding": {
                    "blob": "db63026a3c2ba8c0bc0b08108cecd47e9567a617",
                    "sha256": "e83c52e165186bbc83a31810f3183dc4dd9d19a793fc2078b2d51a22f4ac547f",
                    "bytes": 13994,
                    "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                  },
                  "scope_qualification": "Complete current independent source/API review of the observed Core23 two-line hypothesis-scope repair. All24 headers,23 other whole declaration bodies and12 prints remain exact. Earlier source reviews are retained as immutable history; this new source remains strict pending.",
                  "current_whole_review_text_identity_verified": true,
                  "creation_time_status_labels_are_historical": true
                }
              ],
              "source_body_locally_available": true,
              "source_binding_qualification": "Only original Core23 IncomingModes04a54b66 is replaced by currentd34a999d. Current complete defining API,24 declaration spans and the actual complete independent repair peer control this source. All original bodies and earlier source peers remain immutable history.",
              "peer_standalone_readback_retained": true,
              "status": "SOURCE_REVIEWED_STRICT_PENDING",
              "accepted": false,
              "new_strict_execution": "NOT_INVOKED",
              "compatibility_successor": {
                "classification": "OBSERVED_ORIGINAL_CORE23_TWO_LINE_HYPOTHESIS_SCOPE_REPAIR",
                "original_source": {
                  "blob": "04a54b66173f2eb0d1b28bac7fd64b6ba2597115",
                  "sha256": "6c915f6842ce5beb78da1f32df5ccc977e9f313a96cb23e47a352d2d31d20608",
                  "bytes": 20397
                },
                "current_source": {
                  "blob": "d34a999dbfb54a2337beaa62668c834c0208f7d3",
                  "sha256": "6a3cc4de8ac67a14573c0c97dc5cbfe2648f43c13cc7967f821ba4f979d8b661",
                  "bytes": 20419
                },
                "current_independent_peer": {
                  "blob": "db63026a3c2ba8c0bc0b08108cecd47e9567a617",
                  "sha256": "e83c52e165186bbc83a31810f3183dc4dd9d19a793fc2078b2d51a22f4ac547f",
                  "bytes": 13994
                },
                "current_peer_status": "COMPLETE_CURRENT_SOURCE_PEER_STRICT_PENDING",
                "original_complete_metadata_review": {
                  "blob": "7ce7819582f26639a1139f88cd09f15ee94a9278",
                  "sha256": "fabb45c137e014a01f216d0750d268106dde525f601069c8b9925f72d182076a",
                  "bytes": 23740
                },
                "original_Core23_position": 0,
                "original_Core23_status": "FAILED_STRICT_COMPILE",
                "original_Core23_strict_log": {
                  "blob": "414d180f8fe527faa55904e3699bc06ef6d45c60",
                  "sha256": "116d8cd421998d8bec02b5c40fd232d59ad22c720003d7d18c4966f9a7ee273c",
                  "bytes": 1939
                },
                "exact_reversible_source_delta": {
                  "blob": "7599cad41fb6f877c053ce3e636e6d6bf43af3d7",
                  "sha256": "54d3f83ea8c1b1f0bdc45cb854fe792b3904f9f0a54f281a84842b6deba600a4",
                  "bytes": 2038
                },
                "current_complete_author_contract": {
                  "blob": "3b758cb10c0dee8341b2b9cf2302bb47fabf6094",
                  "sha256": "7f979e77b30f99e5e078bdd4d6b1931a0c4b0f0b610e0d766b05abc6558aca8b",
                  "bytes": 21939
                },
                "current_complete_API": {
                  "blob": "dc3d652d7dbbad9e41e65a9c93ba0ca379af222f",
                  "sha256": "df702a23e899b944a714a8ec51cacdd47c64c570a2a9cda919fb9b9127086aaf",
                  "bytes": 989983
                },
                "current_complete_closure": {
                  "blob": "8ba01e9ce8243546e4d926b1f8af756851efbd07",
                  "sha256": "13ba26e2e1b72973bb2c8c689cd551017ecb53de3b147c753c42922c7f682bb5",
                  "bytes": 128962
                },
                "statement_headers_preserved": 24,
                "unchanged_other_proof_bodies": 23,
                "imports_options_endpoints_preserved": true,
                "original_run_rerun": false
              },
              "historical_Core22_compatibility_successor": {
                "classification": "OBSERVED_ORIGINAL_CORE21_SEVEN_ERROR_REPAIR",
                "original_source": {
                  "blob": "d5eed6e3397b487369dcf6428eaa3b05716aa89b",
                  "sha256": "23d577c1b40e3bdc0e6c87529edb2e6fa2fcf7860fa40c5e6f4202788d99f074",
                  "bytes": 19832
                },
                "current_source": {
                  "blob": "d2dff05a5cc2e1003a07d57b3799a8298ca7e05f",
                  "sha256": "1768948f13690145d9611a7e19edb98427090189fa545a0ec9f33a9797433870",
                  "bytes": 19926
                },
                "current_independent_peer": {
                  "blob": "5a4c09da9dbec149683e0544e366962a00b2f134",
                  "sha256": "91b44344c4df920212c1af87db97dee077de1f29ee1d9eb5a68736705f90366f",
                  "bytes": 14628
                },
                "current_peer_status": "COMPLETE_CURRENT_SOURCE_PEER_STRICT_PENDING",
                "original_full_source_review_descriptors": [
                  {
                    "blob": "96e8d268038efb4d23eb12e3ccb728a4b5995149",
                    "sha256": "cc2fb67fc60e4b7b8b19cb2a72687baf9387b4562eda01b1ad1fa381591d77a6",
                    "bytes": 6857,
                    "mode": 292,
                    "control_path": "provenance/core21/source_reviews/96e8d268038efb4d23eb12e3ccb728a4b5995149.json",
                    "reviewer": "/root/construction",
                    "status": "SOURCE_REVIEWED_STRICT_PENDING",
                    "original_review_status": "COMPLETE_INDEPENDENT_PASS_STRICT_PENDING",
                    "immutable_sourcecut_review_binding": {
                      "blob": "96e8d268038efb4d23eb12e3ccb728a4b5995149",
                      "sha256": "cc2fb67fc60e4b7b8b19cb2a72687baf9387b4562eda01b1ad1fa381591d77a6",
                      "bytes": 6857,
                      "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
                    },
                    "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
                    "current_whole_review_text_identity_verified": true,
                    "creation_time_status_labels_are_historical": true
                  }
                ],
                "statement_headers_preserved": true,
                "imports_options_endpoints_preserved": true,
                "original_Core21_position": 0,
                "original_Core21_status": "FAILED_STRICT_BUILD",
                "DoubleZero_qualification": null
              },
              "current_author_contract": {
                "blob": "3b758cb10c0dee8341b2b9cf2302bb47fabf6094",
                "sha256": "7f979e77b30f99e5e078bdd4d6b1931a0c4b0f0b610e0d766b05abc6558aca8b",
                "bytes": 21939
              },
              "current_author_declarations": [
                {
                  "name": "nongrowing_uncons",
                  "visibility": "private",
                  "header": "private theorem nongrowing_uncons\n    {v x y : Nat} {p s : List Nat}\n    (h : NoOverflow (v :: p) s x y) :\n    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧\n      SevenColumn.carry a z = y ∧\n      v = lowDigit a x + lowDigit a z ∧\n      NoOverflow p r (SevenColumn.carry a x) z",
                  "complete_span": {
                    "blob": "094b89237df26cf2e7aec596bf2b838461d7c0c1",
                    "sha256": "04413b0a30fd668a1a33eb7a8dabd99757e096e449dd21ab1c3287a3b647b7ed",
                    "bytes": 371
                  }
                },
                {
                  "name": "overflow_uncons",
                  "visibility": "private",
                  "header": "private theorem overflow_uncons\n    {v prev x y : Nat} {p s : List Nat}\n    (h : OverflowTail (v :: p) s prev x y) :\n    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧\n      SevenColumn.carry prev z = y ∧\n      v = lowDigit a x + lowDigit prev z ∧\n      OverflowTail p r a (SevenColumn.carry a x) z",
                  "complete_span": {
                    "blob": "b49124d41f29b9f817f756255f83b525d135d60b",
                    "sha256": "712242f411f801a08f8804d320e185630716784d01575edfd9d554fef1b29791",
                    "bytes": 391
                  }
                },
                {
                  "name": "prefix_three",
                  "visibility": "private",
                  "header": "private theorem prefix_three (q : Nat → Nat) :\n    wordPrefix q 3 = [q 0,q 1,q 2]",
                  "complete_span": {
                    "blob": "8919bd122318e29795afa71c1c9ca6468da5a9ef",
                    "sha256": "1c4d105cd0474cb0566af0f7f8f78078e981c089eef0298d5fa81033dd1c63a1",
                    "bytes": 126
                  }
                },
                {
                  "name": "image_three",
                  "visibility": "private",
                  "header": "private theorem image_three\n    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)\n    (hL : 3 ≤ L)\n    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :\n    wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3",
                  "complete_span": {
                    "blob": "6fbae132fddddd7d771bb8eeec2c3a46254ab631",
                    "sha256": "02d5628a7b61ec151a08ebe40f17c4c323a8a6dbf4faddead9dbd6a9f269d020",
                    "bytes": 334
                  }
                },
                {
                  "name": "nongrowing_prefix",
                  "visibility": "private",
                  "header": "private theorem nongrowing_prefix\n    (q : Nat → Nat) (K n : Nat) (p : List Nat)\n    (ha : Admissible K q) (hK : n ≤ K)\n    (ho : DecimalDigits.carry q K = 0)\n    (hp : wordPrefix (nextColumns q K) n = p) :\n    NoOverflow p (wordPrefix q n) 0 0",
                  "complete_span": {
                    "blob": "c5248efa1bc2514081f15e84b9f00803b28a1c24",
                    "sha256": "df89c1c2644e8a7cec87d8579aae0fdc90288c2a98e6164d393101d946434062",
                    "bytes": 460
                  }
                },
                {
                  "name": "short_forward_nongrowing",
                  "visibility": "private",
                  "header": "private theorem short_forward_nongrowing\n    (v : Nat) (p : List Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)\n    (hdead : ∀ s, OverflowTail p s (v+9) 1 1 → False)\n    (q : Nat → Nat) (K : Nat)\n    (ha : Admissible K q) (hK : p.length+1 ≤ K)\n    (hp : wordPrefix (nextColumns q K) (p.length+1) = v :: p) :\n    DecimalDigits.carry q K = 0",
                  "complete_span": {
                    "blob": "d52e818a039192057728838851132529ef10fd52",
                    "sha256": "a55eefe78b8a40c27ed940050b16643f9b233be53b1a108434feb2f8166381dc",
                    "bytes": 1837
                  }
                },
                {
                  "name": "zero_zero_ports",
                  "visibility": "private",
                  "header": "private theorem zero_zero_ports\n    (a z : Nat) (_ha : a < 19) (hz : z < 2)\n    (hy : SevenColumn.carry a z = 0)\n    (hv : 0 = lowDigit a 0 + lowDigit a z) :\n    a = 0 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0",
                  "complete_span": {
                    "blob": "67a8423ee9fb34068421e88c50760b7e55921980",
                    "sha256": "703d7e79b20ee7dd02bacbd8c841d44f95074dc62158d1ec2e2dd5d13d40184f",
                    "bytes": 491
                  }
                },
                {
                  "name": "prefix_four",
                  "visibility": "private",
                  "header": "private theorem prefix_four (q : Nat → Nat) :\n    wordPrefix q 4 = [q 0,q 1,q 2,q 3]",
                  "complete_span": {
                    "blob": "aed01209875ddbd4c4154022170240d344ad4b8d",
                    "sha256": "097cc61ce690e8ce366c88942382bbfc0fba78a0cf39e8baba725462fea92f0e",
                    "bytes": 129
                  }
                },
                {
                  "name": "image_four",
                  "visibility": "private",
                  "header": "private theorem image_four\n    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)\n    (hL : 4 ≤ L)\n    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :\n    wordPrefix (nextColumns q K) 4 = wordPrefix (columnSum d L) 4",
                  "complete_span": {
                    "blob": "70fd5039cf2a2eb2172ea0625e50401d165edf7b",
                    "sha256": "01c9f91021c3f2b3abd563d50da3658a5bb855bf87158ea98566c26789504b5f",
                    "bytes": 432
                  }
                },
                {
                  "name": "one_six_three_growing_impossible",
                  "visibility": "public",
                  "header": "theorem one_six_three_growing_impossible\n    (s : List Nat) (h : OverflowTail [6,3] s 10 1 1) : False",
                  "complete_span": {
                    "blob": "b38666a7d96e84abc10ac238ba7ed707c4c5c9ef",
                    "sha256": "3967d0d7c0c1b33858895cf8b2f7ccbeb072bf6ba95356242993a6c042d36680",
                    "bytes": 945
                  }
                },
                {
                  "name": "actual_one_six_three_impossible",
                  "visibility": "public",
                  "header": "theorem actual_one_six_three_impossible\n    (t L : Nat) (d : Nat → Nat)\n    (ht : 0 < t) (hL : 4 ≤ L)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 3 = [1,6,3]) : False",
                  "complete_span": {
                    "blob": "29399afb1475ee1456398397a79156538389011a",
                    "sha256": "d2a9792ce8588c4ce1901a234f603e4084235c89c6cb05594f91b786e048c564",
                    "bytes": 936
                  }
                },
                {
                  "name": "two_twelve_six_zero_growing_impossible",
                  "visibility": "public",
                  "header": "theorem two_twelve_six_zero_growing_impossible\n    (s : List Nat) (h : OverflowTail [12,6,0] s 11 1 1) : False",
                  "complete_span": {
                    "blob": "da361ec7e10336906aa758f45c6fafec15015c80",
                    "sha256": "89e5372fa57464cce4965ed3b98573328f6c2ee982693d0789afb2858f262d57",
                    "bytes": 361
                  }
                },
                {
                  "name": "five_four_thirteen_zero_growing_impossible",
                  "visibility": "public",
                  "header": "theorem five_four_thirteen_zero_growing_impossible\n    (s : List Nat) (h : OverflowTail [4,13,0] s 14 1 1) : False",
                  "complete_span": {
                    "blob": "415d730f37ac690193e700d5ab63e2d271ced8b2",
                    "sha256": "fed4bd28d60d165f824a72424e19ca4022160db017fe658790775a5f6fd5dc4d",
                    "bytes": 663
                  }
                },
                {
                  "name": "ten_nine_six_two_growing_impossible",
                  "visibility": "public",
                  "header": "theorem ten_nine_six_two_growing_impossible\n    (s : List Nat) (h : OverflowTail [9,6,2] s 9 0 1) : False",
                  "complete_span": {
                    "blob": "a26b9968f4eecbf4d827569315358b12e3b4d159",
                    "sha256": "27bb39ed9cc9db4352562b916efb44be93e23d1351e2606a362b60059d63900e",
                    "bytes": 533
                  }
                },
                {
                  "name": "ten_forward_nongrowing",
                  "visibility": "private",
                  "header": "private theorem ten_forward_nongrowing\n    (q : Nat → Nat) (K : Nat)\n    (ha : Admissible K q) (hK : 4 ≤ K)\n    (hp : wordPrefix (nextColumns q K) 4 = [10,9,6,2]) :\n    DecimalDigits.carry q K = 0",
                  "complete_span": {
                    "blob": "01b2ad68c75b71a0ff2eccd14e628aed36722438",
                    "sha256": "e72f3349e6538430e2e1e27b3e2f56b56bd500ba0bf7ea262394e7b4fa746abe",
                    "bytes": 1656
                  }
                },
                {
                  "name": "two_twelve_six_zero_nongrowing_source",
                  "visibility": "public",
                  "header": "theorem two_twelve_six_zero_nongrowing_source\n    (s : List Nat) (h : NoOverflow [2,12,6,0] s 0 0) :\n    s = [1,6,3,0]",
                  "complete_span": {
                    "blob": "d84c88587dca3edb82e0aebc3c8e7fa9576f50d9",
                    "sha256": "140aa8dcc1e71f9037d3064d5cd9562e35211b30af8afccb527dbacedd5f4e3c",
                    "bytes": 1345
                  }
                },
                {
                  "name": "five_four_thirteen_zero_nongrowing_source",
                  "visibility": "public",
                  "header": "theorem five_four_thirteen_zero_nongrowing_source\n    (s : List Nat) (h : NoOverflow [5,4,13,0] s 0 0) :\n    s = [2,12,6,0]",
                  "complete_span": {
                    "blob": "703b6a09276a2cc82230f4ca81d8539de5cf118b",
                    "sha256": "bcaea6a350be93be936490f8c6536ac28f7838ed1cdcf0e1a6b436cac52361c0",
                    "bytes": 1351
                  }
                },
                {
                  "name": "ten_nine_six_two_nongrowing_source",
                  "visibility": "public",
                  "header": "theorem ten_nine_six_two_nongrowing_source\n    (s : List Nat) (h : NoOverflow [10,9,6,2] s 0 0) :\n    s = [5,4,13,0]",
                  "complete_span": {
                    "blob": "997d8267c0bfd5cf0b0eb746a0f648450437ae06",
                    "sha256": "79002a9f49a26055aa7262725fd6221a1eafd24461ac238c18f58395933bb8fa",
                    "bytes": 1295
                  }
                },
                {
                  "name": "first_three_of_four",
                  "visibility": "private",
                  "header": "private theorem first_three_of_four\n    (q : Nat → Nat) (a b c v : Nat)\n    (hp : wordPrefix q 4 = [a,b,c,v]) :\n    wordPrefix q 3 = [a,b,c]",
                  "complete_span": {
                    "blob": "96a5c9a4ff88a7dd3e9180ca01dd6c1d5450c5ca",
                    "sha256": "d8e89058fb80eacc77cc8da3139f1c7e900ef13de4235fdbdd3d3aeda60a8820",
                    "bytes": 505
                  }
                },
                {
                  "name": "width_five_of_unequal_outer_four",
                  "visibility": "private",
                  "header": "private theorem width_five_of_unequal_outer_four\n    (q : Nat → Nat) (L a b c v : Nat)\n    (ha : Admissible L q) (hL : 4 ≤ L)\n    (hp : wordPrefix q 4 = [a,b,c,v]) (hne : a ≠ v) : 5 ≤ L",
                  "complete_span": {
                    "blob": "abc390eec88b67c7d8cd0c0d6eb21ac55511a154",
                    "sha256": "5ef8c3bd66c90660e6c76aad90b2b7ae76d743e952d50a16b1799474ea478dde",
                    "bytes": 500
                  }
                },
                {
                  "name": "actual_two_twelve_six_zero_impossible",
                  "visibility": "public",
                  "header": "theorem actual_two_twelve_six_zero_impossible\n    (t L : Nat) (d : Nat → Nat)\n    (ht : 2 ≤ t) (hL : 4 ≤ L)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 4 = [2,12,6,0]) : False",
                  "complete_span": {
                    "blob": "189423c13f7d0a3c71bdb5418539f0738bb60ada",
                    "sha256": "f8077a0b5a9d79ee1b0395127cea1dea178e2d9f03c9aa8110f0e6213c275c09",
                    "bytes": 1212
                  }
                },
                {
                  "name": "actual_five_four_thirteen_zero_impossible",
                  "visibility": "public",
                  "header": "theorem actual_five_four_thirteen_zero_impossible\n    (t L : Nat) (d : Nat → Nat)\n    (ht : 3 ≤ t) (hL : 4 ≤ L)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 4 = [5,4,13,0]) : False",
                  "complete_span": {
                    "blob": "98b632a36bb7594bf2fe2df71c136131d175b972",
                    "sha256": "85d40d0def1d1e03457e18097b08c1b6f496ee8bf4fef5d5e088f1c751b2aaa6",
                    "bytes": 1176
                  }
                },
                {
                  "name": "actual_ten_nine_six_two_impossible",
                  "visibility": "public",
                  "header": "theorem actual_ten_nine_six_two_impossible\n    (t L : Nat) (d : Nat → Nat)\n    (ht : 4 ≤ t) (hL : 4 ≤ L)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 4 = [10,9,6,2]) : False",
                  "complete_span": {
                    "blob": "9cab56240d80bf5654f9ba3b83555b9d3dfe7609",
                    "sha256": "0d35a3fd20b1b8c27fbd83de5286b9f9f7d78d20211113090362de6364546aac",
                    "bytes": 1117
                  }
                },
                {
                  "name": "actual_ten_nine_six_port_one",
                  "visibility": "public",
                  "header": "theorem actual_ten_nine_six_port_one\n    (t L r : Nat) (d : Nat → Nat)\n    (ht : 4 ≤ t) (hL : 4 ≤ L) (hr : r < 2)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 4 = [10,9,6,2+9*r]) :\n    r = 1",
                  "complete_span": {
                    "blob": "58650fdd6f67530d9d48911dafeec1ff6f8d71c3",
                    "sha256": "eede5b0f8a924335d38a825c875967a6bc6fb556e55c3d83b8465303783f58ca",
                    "bytes": 478
                  }
                }
              ],
              "current_declaration_spans": [
                {
                  "name": "nongrowing_uncons",
                  "start": 1080,
                  "end": 1435,
                  "span_pin": {
                    "blob": "094b89237df26cf2e7aec596bf2b838461d7c0c1",
                    "sha256": "04413b0a30fd668a1a33eb7a8dabd99757e096e449dd21ab1c3287a3b647b7ed",
                    "bytes": 371
                  }
                },
                {
                  "name": "overflow_uncons",
                  "start": 1438,
                  "end": 1813,
                  "span_pin": {
                    "blob": "b49124d41f29b9f817f756255f83b525d135d60b",
                    "sha256": "712242f411f801a08f8804d320e185630716784d01575edfd9d554fef1b29791",
                    "bytes": 391
                  }
                },
                {
                  "name": "prefix_three",
                  "start": 1816,
                  "end": 1940,
                  "span_pin": {
                    "blob": "8919bd122318e29795afa71c1c9ca6468da5a9ef",
                    "sha256": "1c4d105cd0474cb0566af0f7f8f78078e981c089eef0298d5fa81033dd1c63a1",
                    "bytes": 126
                  }
                },
                {
                  "name": "image_three",
                  "start": 1943,
                  "end": 2267,
                  "span_pin": {
                    "blob": "6fbae132fddddd7d771bb8eeec2c3a46254ab631",
                    "sha256": "02d5628a7b61ec151a08ebe40f17c4c323a8a6dbf4faddead9dbd6a9f269d020",
                    "bytes": 334
                  }
                },
                {
                  "name": "nongrowing_prefix",
                  "start": 2270,
                  "end": 2726,
                  "span_pin": {
                    "blob": "c5248efa1bc2514081f15e84b9f00803b28a1c24",
                    "sha256": "df89c1c2644e8a7cec87d8579aae0fdc90288c2a98e6164d393101d946434062",
                    "bytes": 460
                  }
                },
                {
                  "name": "short_forward_nongrowing",
                  "start": 2729,
                  "end": 4544,
                  "span_pin": {
                    "blob": "d52e818a039192057728838851132529ef10fd52",
                    "sha256": "a55eefe78b8a40c27ed940050b16643f9b233be53b1a108434feb2f8166381dc",
                    "bytes": 1837
                  }
                },
                {
                  "name": "zero_zero_ports",
                  "start": 4547,
                  "end": 5030,
                  "span_pin": {
                    "blob": "67a8423ee9fb34068421e88c50760b7e55921980",
                    "sha256": "703d7e79b20ee7dd02bacbd8c841d44f95074dc62158d1ec2e2dd5d13d40184f",
                    "bytes": 491
                  }
                },
                {
                  "name": "prefix_four",
                  "start": 5033,
                  "end": 5160,
                  "span_pin": {
                    "blob": "aed01209875ddbd4c4154022170240d344ad4b8d",
                    "sha256": "097cc61ce690e8ce366c88942382bbfc0fba78a0cf39e8baba725462fea92f0e",
                    "bytes": 129
                  }
                },
                {
                  "name": "image_four",
                  "start": 5162,
                  "end": 5584,
                  "span_pin": {
                    "blob": "70fd5039cf2a2eb2172ea0625e50401d165edf7b",
                    "sha256": "01c9f91021c3f2b3abd563d50da3658a5bb855bf87158ea98566c26789504b5f",
                    "bytes": 432
                  }
                },
                {
                  "name": "one_six_three_growing_impossible",
                  "start": 5585,
                  "end": 6510,
                  "span_pin": {
                    "blob": "b38666a7d96e84abc10ac238ba7ed707c4c5c9ef",
                    "sha256": "3967d0d7c0c1b33858895cf8b2f7ccbeb072bf6ba95356242993a6c042d36680",
                    "bytes": 945
                  }
                },
                {
                  "name": "actual_one_six_three_impossible",
                  "start": 6511,
                  "end": 7437,
                  "span_pin": {
                    "blob": "29399afb1475ee1456398397a79156538389011a",
                    "sha256": "d2a9792ce8588c4ce1901a234f603e4084235c89c6cb05594f91b786e048c564",
                    "bytes": 936
                  }
                },
                {
                  "name": "two_twelve_six_zero_growing_impossible",
                  "start": 7438,
                  "end": 7795,
                  "span_pin": {
                    "blob": "da361ec7e10336906aa758f45c6fafec15015c80",
                    "sha256": "89e5372fa57464cce4965ed3b98573328f6c2ee982693d0789afb2858f262d57",
                    "bytes": 361
                  }
                },
                {
                  "name": "five_four_thirteen_zero_growing_impossible",
                  "start": 7796,
                  "end": 8443,
                  "span_pin": {
                    "blob": "415d730f37ac690193e700d5ab63e2d271ced8b2",
                    "sha256": "fed4bd28d60d165f824a72424e19ca4022160db017fe658790775a5f6fd5dc4d",
                    "bytes": 663
                  }
                },
                {
                  "name": "ten_nine_six_two_growing_impossible",
                  "start": 8444,
                  "end": 8965,
                  "span_pin": {
                    "blob": "a26b9968f4eecbf4d827569315358b12e3b4d159",
                    "sha256": "27bb39ed9cc9db4352562b916efb44be93e23d1351e2606a362b60059d63900e",
                    "bytes": 533
                  }
                },
                {
                  "name": "ten_forward_nongrowing",
                  "start": 8966,
                  "end": 10608,
                  "span_pin": {
                    "blob": "01b2ad68c75b71a0ff2eccd14e628aed36722438",
                    "sha256": "e72f3349e6538430e2e1e27b3e2f56b56bd500ba0bf7ea262394e7b4fa746abe",
                    "bytes": 1656
                  }
                },
                {
                  "name": "two_twelve_six_zero_nongrowing_source",
                  "start": 10610,
                  "end": 11923,
                  "span_pin": {
                    "blob": "d84c88587dca3edb82e0aebc3c8e7fa9576f50d9",
                    "sha256": "140aa8dcc1e71f9037d3064d5cd9562e35211b30af8afccb527dbacedd5f4e3c",
                    "bytes": 1345
                  }
                },
                {
                  "name": "five_four_thirteen_zero_nongrowing_source",
                  "start": 11925,
                  "end": 13244,
                  "span_pin": {
                    "blob": "703b6a09276a2cc82230f4ca81d8539de5cf118b",
                    "sha256": "bcaea6a350be93be936490f8c6536ac28f7838ed1cdcf0e1a6b436cac52361c0",
                    "bytes": 1351
                  }
                },
                {
                  "name": "ten_nine_six_two_nongrowing_source",
                  "start": 13246,
                  "end": 14509,
                  "span_pin": {
                    "blob": "997d8267c0bfd5cf0b0eb746a0f648450437ae06",
                    "sha256": "79002a9f49a26055aa7262725fd6221a1eafd24461ac238c18f58395933bb8fa",
                    "bytes": 1295
                  }
                },
                {
                  "name": "first_three_of_four",
                  "start": 14511,
                  "end": 15014,
                  "span_pin": {
                    "blob": "96a5c9a4ff88a7dd3e9180ca01dd6c1d5450c5ca",
                    "sha256": "d8e89058fb80eacc77cc8da3139f1c7e900ef13de4235fdbdd3d3aeda60a8820",
                    "bytes": 505
                  }
                },
                {
                  "name": "width_five_of_unequal_outer_four",
                  "start": 15015,
                  "end": 15505,
                  "span_pin": {
                    "blob": "abc390eec88b67c7d8cd0c0d6eb21ac55511a154",
                    "sha256": "5ef8c3bd66c90660e6c76aad90b2b7ae76d743e952d50a16b1799474ea478dde",
                    "bytes": 500
                  }
                },
                {
                  "name": "actual_two_twelve_six_zero_impossible",
                  "start": 15507,
                  "end": 16703,
                  "span_pin": {
                    "blob": "189423c13f7d0a3c71bdb5418539f0738bb60ada",
                    "sha256": "f8077a0b5a9d79ee1b0395127cea1dea178e2d9f03c9aa8110f0e6213c275c09",
                    "bytes": 1212
                  }
                },
                {
                  "name": "actual_five_four_thirteen_zero_impossible",
                  "start": 16705,
                  "end": 17865,
                  "span_pin": {
                    "blob": "98b632a36bb7594bf2fe2df71c136131d175b972",
                    "sha256": "85d40d0def1d1e03457e18097b08c1b6f496ee8bf4fef5d5e088f1c751b2aaa6",
                    "bytes": 1176
                  }
                },
                {
                  "name": "actual_ten_nine_six_two_impossible",
                  "start": 17867,
                  "end": 18970,
                  "span_pin": {
                    "blob": "9cab56240d80bf5654f9ba3b83555b9d3dfe7609",
                    "sha256": "0d35a3fd20b1b8c27fbd83de5286b9f9f7d78d20211113090362de6364546aac",
                    "bytes": 1117
                  }
                },
                {
                  "name": "actual_ten_nine_six_port_one",
                  "start": 18971,
                  "end": 19441,
                  "span_pin": {
                    "blob": "58650fdd6f67530d9d48911dafeec1ff6f8d71c3",
                    "sha256": "eede5b0f8a924335d38a825c875967a6bc6fb556e55c3d83b8465303783f58ca",
                    "bytes": 478
                  }
                }
              ],
              "current_source_binding": {
                "source": {
                  "blob": "d34a999dbfb54a2337beaa62668c834c0208f7d3",
                  "sha256": "6a3cc4de8ac67a14573c0c97dc5cbfe2648f43c13cc7967f821ba4f979d8b661",
                  "bytes": 20419
                },
                "complete_API": {
                  "blob": "dc3d652d7dbbad9e41e65a9c93ba0ca379af222f",
                  "sha256": "df702a23e899b944a714a8ec51cacdd47c64c570a2a9cda919fb9b9127086aaf",
                  "bytes": 989983
                },
                "complete_closure": {
                  "blob": "8ba01e9ce8243546e4d926b1f8af756851efbd07",
                  "sha256": "13ba26e2e1b72973bb2c8c689cd551017ecb53de3b147c753c42922c7f682bb5",
                  "bytes": 128962
                },
                "complete_contract": {
                  "blob": "3b758cb10c0dee8341b2b9cf2302bb47fabf6094",
                  "sha256": "7f979e77b30f99e5e078bdd4d6b1931a0c4b0f0b610e0d766b05abc6558aca8b",
                  "bytes": 21939
                },
                "actual_independent_peer": {
                  "blob": "db63026a3c2ba8c0bc0b08108cecd47e9567a617",
                  "sha256": "e83c52e165186bbc83a31810f3183dc4dd9d19a793fc2078b2d51a22f4ac547f",
                  "bytes": 13994
                },
                "actual_independent_reviewer": "/root/cap_analysis",
                "strict_acceptance": false
              },
              "current_source_history": {
                "blob": "d0b56e5df7cbb13ca1a0aa0dbc94b3f673680309",
                "sha256": "e29b6ce5c3779f5906d8060c20c2c1d1b10393a696cac3a7cc7a744c810af936",
                "bytes": 62990
              },
              "historical_Core23_compatibility_successor": {
                "classification": "OBSERVED_ORIGINAL_CORE22_ONE_PROOF_COMPILER_REPAIR",
                "original_source": {
                  "blob": "d2dff05a5cc2e1003a07d57b3799a8298ca7e05f",
                  "sha256": "1768948f13690145d9611a7e19edb98427090189fa545a0ec9f33a9797433870",
                  "bytes": 19926
                },
                "current_source": {
                  "blob": "04a54b66173f2eb0d1b28bac7fd64b6ba2597115",
                  "sha256": "6c915f6842ce5beb78da1f32df5ccc977e9f313a96cb23e47a352d2d31d20608",
                  "bytes": 20397
                },
                "current_independent_peer": {
                  "blob": "671faaa7d1968a0ee94f8dcb1cf0fa708f4e755d",
                  "sha256": "2f20e65743025e0ddb2e107393a7da45392026cd20f33c7d09f2a1bc062cb40f",
                  "bytes": 16297
                },
                "current_peer_status": "COMPLETE_CURRENT_SOURCE_PEER2194_STRICT_PENDING",
                "original_complete_metadata_review": {
                  "blob": "ed6e7a80792b3c46beb9d50917486edfd60b8638",
                  "sha256": "46b8457d30e462dbd7dd02a5a8226648c28bbd068fcc19b3568ea6c02094fdde",
                  "bytes": 13253
                },
                "original_Core22_position": 0,
                "original_Core22_status": "FAILED_STRICT_COMPILE",
                "original_Core22_strict_log": {
                  "blob": "f286f2f544d5bb9b5f3a7cfff9bc4891ad2dd510",
                  "sha256": "99c4e7695895c28cabf7a89a5f24a2b413fe49b565a537bce98381cfb7709960",
                  "bytes": 2092
                },
                "exact_reversible_source_delta": {
                  "blob": "f1636753e2fe636b2fa07d9c57a536af3baccdef",
                  "sha256": "25c9c5f1d3fd3aad671fcf53bc7d1cba2b30ad62bb1f22dcbe06b0fce58c7a18",
                  "bytes": 4436
                },
                "current_complete_author_contract": {
                  "blob": "c86f4a958bf96e2535bed18253603babee0fc2af",
                  "sha256": "5b5448489533ee5ab5efd176caf2737da5fa3a9dec4a69c9709c6c09894e92a0",
                  "bytes": 16992
                },
                "current_complete_API": {
                  "blob": "ae998db93d9d58e0c224ccae2a899a1ea434c52a",
                  "sha256": "1f6cfb8f0cc615a8da6fd4f092ba74a3f11115124f8027ac87522a13d689437d",
                  "bytes": 984992
                },
                "current_complete_closure": {
                  "blob": "82cd145058e90d21ed165779c1cec3b3f660562a",
                  "sha256": "c02a8f97ab9f858118b7380ec8228d979a62433d2cb467ab0ae142ffa73fa53a",
                  "bytes": 124015
                },
                "statement_headers_preserved": 24,
                "unchanged_other_proof_bodies": 23,
                "imports_options_endpoints_preserved": true,
                "original_run_rerun": false
              }
            },
            "original_source": {
              "blob": "d34a999dbfb54a2337beaa62668c834c0208f7d3",
              "sha256": "6a3cc4de8ac67a14573c0c97dc5cbfe2648f43c13cc7967f821ba4f979d8b661",
              "bytes": 20419
            },
            "original_metadata_peer": {
              "blob": "d8925a0aae3daaca51047a898de3e523cc8f2d69",
              "sha256": "e98d2b5974e966a5fba9b9b55f9f7cc4483c61639c86da06dd2af20924419edb",
              "bytes": 72435
            },
            "canonical_admission": {
              "blob": "37ea60d34443cbee43ab09c1b8e17bfbc833d4b9",
              "sha256": "2f2b0e7413c5bfafacb933af4371a2332c306e27a5edfa46a27919def2afd267",
              "bytes": 327876
            },
            "closed_original_raw_seal": {
              "blob": "bccde111bb4095ff102a285d3f716823782a118f",
              "sha256": "e17e8b87277e15cedc333884f7e2a6eb48443835fea9525e1a529355a6d6307d",
              "bytes": 3083
            },
            "current_registry": {
              "blob": "775c82f3ff4313d3a6bda10fee93701c967ead76",
              "sha256": "673afd502164c9d5d36c4c17c754951e63db4efe0df32b61a1922fa75784d91c",
              "bytes": 74826
            },
            "current_metadata": {
              "blob": "87d66eb39d72789024f7a1f829467520d4014694",
              "sha256": "f1ce6eea7b82b36897765fa61f15338d12e05ae186d5e5d752636756450f023f",
              "bytes": 1770052
            },
            "current_union_peer": {
              "blob": "f0823e3fb6c20bcaa16ca0a866041e4e68d6da4d",
              "sha256": "da38e406c860467729bce1ce562376f006c054029a9a2fba2074b74e0cdeed5f",
              "bytes": 26901
            },
            "separate_Root_adoption": {
              "blob": "a0308a9b90d4c39a84fef1ee16c8f81b9a712597",
              "sha256": "96db18330f834b76fc351f819828fff536c6e5193088a9833643852f849cba48",
              "bytes": 15509
            },
            "current_source": {
              "blob": "d34a999dbfb54a2337beaa62668c834c0208f7d3",
              "sha256": "6a3cc4de8ac67a14573c0c97dc5cbfe2648f43c13cc7967f821ba4f979d8b661",
              "bytes": 20419
            },
            "current_object": {
              "blob": "120a13e4fc1869abb72bc1f1796d32ad20c9d83b",
              "sha256": "8edb5d3393cef49fb768c5c3f54d5d3cf52700d06dab36f9009d037292e714b8",
              "bytes": 1179480
            },
            "complete_current_record_identity": {
              "blob": "25792696eedf268022a40f5c5f9f2925aa79d677",
              "sha256": "616d6f802d5d7f8fb56b3206c163069da0fe7b5fee0a6400a6a5fc5eb36bd01f",
              "bytes": 224307
            },
            "object_standalone_git_publication_claimed": false,
            "accepted_rebuild": false,
            "accepted_replay": false,
            "raw_decode": false,
            "removed_from_new_targets": true
          }
        },
        "separate_required_execution_gates": [],
        "requirements": [
          "Use every selected source as the exact full body in source recovery.",
          "Keep exactly21 targets in the original remaining order and220 printed endpoints; only GrowingMode is repaired.",
          "All188 adopted pairs are restoration-only. IncomingModes must use its exact original completed source/object and is never recompiled or replayed.",
          "Reconstruct the full114-key3017457-byte manifest from its transport and three literal parts before the four-argument hydrate call.",
          "Retain actual Root297 restoration authority and all earlier pending creation labels as history; sourcecut/runtime/INNER/OUTER gates remain separate.",
          "Preserve all current source/API/closure/peer identities and complete original histories.",
          "All original raw windows remain closed and the original Core24 run is never rerun.",
          "A complete independent sourcecut peer, runtime/INNER/OUTER reviews and Root-only activation are required."
        ]
      },
      "after_exists": false
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "source",
        "blob"
      ],
      "before_exists": true,
      "before": "48441d5ae78483119cc0bda87e04b905f249bba3",
      "after_exists": true,
      "after": "c11460d97eae881816f378e2691acf26e86a1d9e"
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "source",
        "sha256"
      ],
      "before_exists": true,
      "before": "547db0c5c73856d5ab5c2432633099244e342b8d75e8bc9d8b2386e200ed9455",
      "after_exists": true,
      "after": "f84274623672d09ebb1ac2122b134acea5700c66658070dd6e583a73c43b4952"
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "raw"
      ],
      "before_exists": true,
      "before": "#!/usr/bin/env python3\n\"\"\"Network-free functional fixtures for the exact Core26 downloader successor.\n\nOnly fixed benign bytes are encoded and decoded. No historical payload, proof,\nrepository endpoint or original workflow is read or invoked by these fixtures.\nActual execution is reserved for the fresh Core26 workflow before hydration.\n\"\"\"\nimport base64\nimport contextlib\nimport email.message\nimport hashlib\nimport io\nimport json\nimport pathlib\nimport stat\nimport sys\nimport types\nimport unittest\nimport urllib.error\nimport urllib.request\nfrom unittest import mock\n\nEXPECTED_HELPER = {\n    \"blob\": \"ece92ad849a660d0550ff9a92fd66fb0af1dbc69\",\n    \"sha256\": \"61d797754ff78ac19cccefce23777998f514bd526cb576b0c6b041a5a3404571\",\n    \"bytes\": 534638,\n}\nFIXTURE = b\"Core26 fixed benign downloader fixture.\\n\"\nSYNTHETIC_TOKEN = \"core26-fixture-token-not-a-credential\"\n\n\ndef fixed_pin(body):\n    return {\n        \"blob\": hashlib.sha1(b\"blob \" + str(len(body)).encode(\"ascii\") + b\"\\0\" + body).hexdigest(),\n        \"sha256\": hashlib.sha256(body).hexdigest(),\n        \"bytes\": len(body),\n    }\n\n\ndef envelope(pin, body=FIXTURE, **overrides):\n    value = {\"sha\": pin[\"blob\"], \"size\": pin[\"bytes\"], \"encoding\": \"base64\",\n             \"content\": base64.b64encode(body).decode(\"ascii\")}\n    value.update(overrides)\n    return json.dumps(value, separators=(\",\", \":\")).encode(\"utf-8\")\n\n\ndef headers(values=()):\n    result = email.message.Message()\n    for key, value in values:\n        result[key] = str(value)\n    return result\n\n\nclass FakeClock:\n    def __init__(self):\n        self.elapsed = 0.0\n        self.sleeps = []\n\n    def monotonic(self):\n        return 1000.0 + self.elapsed\n\n    def time(self):\n        return 1700000000.0 + self.elapsed\n\n    def sleep(self, seconds):\n        assert 0.0 <= seconds <= 1.0\n        self.sleeps.append(seconds)\n        self.elapsed += seconds\n\n\nclass FakeResponse:\n    status = 200\n\n    def __init__(self, wire, url, fragments=(), header_values=()):\n        self.wire = wire\n        self.url = url\n        self.fragments = tuple(fragments)\n        self.headers = headers(header_values)\n        self.position = 0\n        self.reads = []\n        self.closed = False\n\n    def geturl(self):\n        return self.url\n\n    def read(self, count):\n        assert 0 < count <= 65536\n        self.reads.append(count)\n        width = count\n        if self.fragments:\n            width = min(width, self.fragments[(len(self.reads) - 1) % len(self.fragments)])\n        piece = self.wire[self.position:self.position + width]\n        self.position += len(piece)\n        return piece\n\n    def __enter__(self):\n        return self\n\n    def __exit__(self, exc_type, exc, tb):\n        self.closed = True\n        return False\n\n\nclass FakeOpener:\n    def __init__(self, events, expected_url):\n        self.events = list(events)\n        self.expected_url = expected_url\n        self.requests = []\n        self.timeouts = []\n\n    def open(self, request, timeout):\n        assert request.full_url == self.expected_url\n        assert request.get_method() == \"GET\"\n        assert request.get_header(\"Authorization\") == \"Bearer \" + SYNTHETIC_TOKEN\n        assert 0.0 < timeout <= 60.0\n        if self.requests:\n            assert request is self.requests[0]\n        self.requests.append(request)\n        self.timeouts.append(timeout)\n        if not self.events:\n            raise AssertionError(\"Unexpected additional request\")\n        event = self.events.pop(0)\n        if isinstance(event, BaseException):\n            raise event\n        return event\n\n\ndef run_tests(hydrator):\n    \"\"\"Exercise the actual supplied module; all external transport is stubbed.\"\"\"\n    class DownloaderTests(unittest.TestCase):\n        def setUp(self):\n            self.pin = fixed_pin(FIXTURE)\n            self.url = \"https://api.github.com/repos/\" + hydrator.REPOSITORY + \"/git/blobs/\" + self.pin[\"blob\"]\n\n        def response(self, wire=None, fragments=(), header_values=()):\n            return FakeResponse(envelope(self.pin) if wire is None else wire,\n                                self.url, fragments, header_values)\n\n        def http_error(self, status, message, header_values=()):\n            body = json.dumps({\"message\": message}).encode(\"utf-8\")\n            return urllib.error.HTTPError(self.url, status, \"synthetic fixture\",\n                                          headers(header_values), io.BytesIO(body))\n\n        def invoke(self, events, retry_count=0, elapsed_budget=None):\n            clock = FakeClock()\n            opener = FakeOpener(events, self.url)\n            transport = {\"retry_deadline\": None if elapsed_budget is None else clock.monotonic() + elapsed_budget,\n                         \"retry_count\": retry_count, \"diagnostics\": []}\n            def build_opener(handler):\n                self.assertIsInstance(handler, hydrator.SameEndpointOnly)\n                return opener\n            urllib_stub = types.SimpleNamespace(\n                request=types.SimpleNamespace(Request=urllib.request.Request, build_opener=build_opener),\n                error=types.SimpleNamespace(HTTPError=urllib.error.HTTPError))\n            captured = io.StringIO()\n            body = None\n            error = None\n            with mock.patch.object(hydrator, \"urllib\", urllib_stub), \\\n                 mock.patch.object(hydrator, \"time\", clock), \\\n                 mock.patch.object(hydrator, \"os\", types.SimpleNamespace(environ={\"GH_TOKEN\": SYNTHETIC_TOKEN})), \\\n                 contextlib.redirect_stderr(captured):\n                try:\n                    body = hydrator.fetch_blob(self.pin, transport)\n                except Exception as exc:\n                    error = exc\n            self.assertLessEqual(transport[\"retry_count\"], 3)\n            self.assertLessEqual(len(transport[\"diagnostics\"]), 4)\n            self.assertNotIn(SYNTHETIC_TOKEN, json.dumps(transport[\"diagnostics\"]))\n            self.assertNotIn(SYNTHETIC_TOKEN, captured.getvalue())\n            self.assertIsNot(hydrator.urllib, urllib_stub)\n            self.assertIsNot(hydrator.time, clock)\n            return body, error, transport, opener, clock\n\n        def test_partial_reads_continue_to_eof(self):\n            response = self.response(fragments=(1, 2, 3, 5, 8))\n            body, error, transport, opener, clock = self.invoke([response])\n            self.assertIsNone(error)\n            self.assertEqual(body, FIXTURE)\n            self.assertGreater(len(response.reads), 10)\n            self.assertEqual(response.position, len(response.wire))\n            self.assertTrue(response.closed)\n            self.assertEqual(transport[\"retry_count\"], 0)\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(clock.elapsed, 0.0)\n\n        def test_oversize_stops_at_cap_plus_one(self):\n            limit = 2 * self.pin[\"bytes\"] + 65536\n            response = self.response(b\" \" * (limit + 20))\n            body, error, transport, opener, clock = self.invoke([response])\n            self.assertIsNone(body)\n            self.assertIsInstance(error, RuntimeError)\n            self.assertIn(\"successful_envelope_size_limit_exceeded\", str(error))\n            self.assertEqual(response.position, limit + 1)\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(transport[\"retry_count\"], 0)\n\n        def test_malformed_then_valid_retries_same_request_once(self):\n            response = self.response(b'{\"sha\":\"unterminated')\n            body, error, transport, opener, clock = self.invoke([response, self.response()])\n            self.assertIsNone(error)\n            self.assertEqual(body, FIXTURE)\n            self.assertEqual(len(opener.requests), 2)\n            self.assertEqual(transport[\"retry_count\"], 1)\n            self.assertEqual(clock.elapsed, 1.0)\n            diagnostic = transport[\"diagnostics\"][0]\n            self.assertEqual(diagnostic[\"parse_error_type\"], \"JSONDecodeError\")\n            self.assertIsInstance(diagnostic[\"parse_character_offset\"], int)\n            self.assertNotIn(\"message\", diagnostic)\n            self.assertNotIn(\"body\", diagnostic)\n\n        def test_short_content_length_is_diagnostic_only(self):\n            response = self.response(b'{\"sha\":', header_values=((\"Content-Length\", 500),))\n            body, error, transport, opener, clock = self.invoke([response, self.response()])\n            self.assertIsNone(error)\n            self.assertEqual(body, FIXTURE)\n            diagnostic = transport[\"diagnostics\"][0]\n            self.assertEqual(diagnostic[\"classification\"], \"short_successful_json_envelope\")\n            self.assertEqual(diagnostic[\"wire_bytes\"], 7)\n            self.assertEqual(diagnostic[\"content_length\"], 500)\n            self.assertTrue(diagnostic[\"read_to_eof\"])\n\n        def test_persistent_malformed_stops_after_one_retry(self):\n            body, error, transport, opener, clock = self.invoke([\n                self.response(b'{\"sha\":'), self.response(b'{\"sha\":')])\n            self.assertIsNone(body)\n            self.assertIsInstance(error, RuntimeError)\n            self.assertIn(\"malformed_success_retry_count_exhausted\", str(error))\n            self.assertEqual(len(opener.requests), 2)\n            self.assertEqual(transport[\"retry_count\"], 1)\n            self.assertEqual(len(transport[\"diagnostics\"]), 2)\n\n        def test_valid_pin_mismatch_never_retries(self):\n            wrong = envelope(self.pin, sha=\"0\" * 40)\n            response = self.response(wrong, header_values=((\"Content-Length\", len(wrong) + 100),))\n            body, error, transport, opener, clock = self.invoke([response])\n            self.assertIsNone(body)\n            self.assertIsInstance(error, AssertionError)\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(transport[\"retry_count\"], 0)\n            self.assertEqual(transport[\"diagnostics\"], [])\n\n        def test_valid_decoded_hash_mismatch_never_retries(self):\n            response = self.response(envelope(self.pin, b\"x\" * len(FIXTURE)))\n            body, error, transport, opener, clock = self.invoke([response])\n            self.assertIsNone(body)\n            self.assertIsInstance(error, AssertionError)\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(transport[\"retry_count\"], 0)\n\n        def test_authorization_denial_never_retries(self):\n            event = self.http_error(403, \"Bad credentials \" + SYNTHETIC_TOKEN)\n            body, error, transport, opener, clock = self.invoke([event])\n            self.assertIsNone(body)\n            self.assertIsInstance(error, RuntimeError)\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(transport[\"retry_count\"], 0)\n            self.assertEqual(transport[\"diagnostics\"][0][\"classification\"], \"authorization_or_permission_denial\")\n\n        def test_identified_primary_rate_limit_keeps_old_delay(self):\n            event = self.http_error(403, \"API rate limit exceeded\",\n                ((\"X-RateLimit-Remaining\", \"0\"), (\"X-RateLimit-Reset\", \"1700000005\")))\n            body, error, transport, opener, clock = self.invoke([event, self.response()])\n            self.assertIsNone(error)\n            self.assertEqual(body, FIXTURE)\n            self.assertEqual(len(opener.requests), 2)\n            self.assertEqual(transport[\"retry_count\"], 1)\n            self.assertEqual(clock.elapsed, 6.0)\n            self.assertEqual(transport[\"diagnostics\"][0][\"classification\"], \"primary_rate_limit\")\n\n        def test_rate_limit_and_malformed_share_retry_budget(self):\n            event = self.http_error(429, \"synthetic rate limit\", ((\"Retry-After\", \"2\"),))\n            body, error, transport, opener, clock = self.invoke([\n                event, self.response(b'{\"sha\":'), self.response()])\n            self.assertIsNone(error)\n            self.assertEqual(body, FIXTURE)\n            self.assertEqual(len(opener.requests), 3)\n            self.assertEqual(transport[\"retry_count\"], 2)\n            self.assertEqual(clock.elapsed, 61.0)\n\n        def test_shared_retry_budget_exhaustion(self):\n            body, error, transport, opener, clock = self.invoke([self.response(b'{\"sha\":')], retry_count=3)\n            self.assertIsNone(body)\n            self.assertIsInstance(error, RuntimeError)\n            self.assertIn(\"shared_transport_retry_count_exhausted\", str(error))\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(transport[\"retry_count\"], 3)\n            self.assertEqual(clock.elapsed, 0.0)\n\n        def test_existing_deadline_is_not_extended(self):\n            body, error, transport, opener, clock = self.invoke(\n                [self.response(b'{\"sha\":')], elapsed_budget=1.0)\n            self.assertIsNone(body)\n            self.assertIsInstance(error, RuntimeError)\n            self.assertIn(\"malformed_success_elapsed_budget_exhausted\", str(error))\n            self.assertEqual(transport[\"retry_deadline\"], 1001.0)\n            self.assertEqual(transport[\"retry_count\"], 0)\n            self.assertEqual(clock.elapsed, 0.0)\n\n    suite = unittest.defaultTestLoader.loadTestsFromTestCase(DownloaderTests)\n    stream = io.StringIO()\n    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)\n    report = {\n        \"schema\": \"p196.core26.downloader-functional-mock-result.v1\",\n        \"status\": \"PASS\" if result.wasSuccessful() else \"FAIL\",\n        \"actual_helper\": EXPECTED_HELPER,\n        \"tests_run\": result.testsRun,\n        \"failures\": len(result.failures),\n        \"errors\": len(result.errors),\n        \"skipped\": len(result.skipped),\n        \"network_requests\": 0,\n        \"historical_payload_reads\": 0,\n        \"proof_invocations\": 0,\n        \"accepted_proof_rebuilds\": 0,\n        \"fixture_only\": True,\n    }\n    if not result.wasSuccessful():\n        raise AssertionError(stream.getvalue())\n    assert result.testsRun == 12 and not result.skipped\n    return report\n\n\ndef load_exact_helper(path):\n    path = pathlib.Path(path)\n    info = path.lstat()\n    assert stat.S_ISREG(info.st_mode) and not path.is_symlink()\n    assert stat.S_IMODE(info.st_mode) == 0o444\n    with path.open(\"rb\") as source:\n        body = source.read(EXPECTED_HELPER[\"bytes\"] + 1)\n    assert fixed_pin(body) == EXPECTED_HELPER\n    module = types.ModuleType(\"core26_exact_downloader_under_test\")\n    module.__file__ = str(path)\n    exec(compile(body, str(path), \"exec\"), module.__dict__)\n    return module\n\n\ndef main():\n    assert len(sys.argv) == 2\n    helper = load_exact_helper(sys.argv[1])\n    print(json.dumps(run_tests(helper), sort_keys=True))\n\n\nif __name__ == \"__main__\":\n    main()\n",
      "after_exists": true,
      "after": "#!/usr/bin/env python3\n\"\"\"Network-free functional fixtures for the exact Core26 downloader successor.\n\nOnly fixed benign bytes are encoded and decoded. No historical payload, proof,\nrepository endpoint or original workflow is read or invoked by these fixtures.\nActual execution is reserved for the fresh Core26 workflow before hydration.\n\"\"\"\nimport base64\nimport contextlib\nimport email.message\nimport hashlib\nimport io\nimport json\nimport pathlib\nimport stat\nimport sys\nimport types\nimport unittest\nimport urllib.error\nimport urllib.request\nfrom unittest import mock\n\nEXPECTED_HELPER = {\n    \"blob\": \"588cdf231f5d1a40d09224c5d64fa790b183ac43\",\n    \"sha256\": \"3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af\",\n    \"bytes\": 577736,\n}\nFIXTURE = b\"Core26 fixed benign downloader fixture.\\n\"\nSYNTHETIC_TOKEN = \"core26-fixture-token-not-a-credential\"\n\n\ndef fixed_pin(body):\n    return {\n        \"blob\": hashlib.sha1(b\"blob \" + str(len(body)).encode(\"ascii\") + b\"\\0\" + body).hexdigest(),\n        \"sha256\": hashlib.sha256(body).hexdigest(),\n        \"bytes\": len(body),\n    }\n\n\ndef envelope(pin, body=FIXTURE, **overrides):\n    value = {\"sha\": pin[\"blob\"], \"size\": pin[\"bytes\"], \"encoding\": \"base64\",\n             \"content\": base64.b64encode(body).decode(\"ascii\")}\n    value.update(overrides)\n    return json.dumps(value, separators=(\",\", \":\")).encode(\"utf-8\")\n\n\ndef headers(values=()):\n    result = email.message.Message()\n    for key, value in values:\n        result[key] = str(value)\n    return result\n\n\nclass FakeClock:\n    def __init__(self):\n        self.elapsed = 0.0\n        self.sleeps = []\n\n    def monotonic(self):\n        return 1000.0 + self.elapsed\n\n    def time(self):\n        return 1700000000.0 + self.elapsed\n\n    def sleep(self, seconds):\n        assert 0.0 <= seconds <= 1.0\n        self.sleeps.append(seconds)\n        self.elapsed += seconds\n\n\nclass FakeResponse:\n    status = 200\n\n    def __init__(self, wire, url, fragments=(), header_values=()):\n        self.wire = wire\n        self.url = url\n        self.fragments = tuple(fragments)\n        self.headers = headers(header_values)\n        self.position = 0\n        self.reads = []\n        self.closed = False\n\n    def geturl(self):\n        return self.url\n\n    def read(self, count):\n        assert 0 < count <= 65536\n        self.reads.append(count)\n        width = count\n        if self.fragments:\n            width = min(width, self.fragments[(len(self.reads) - 1) % len(self.fragments)])\n        piece = self.wire[self.position:self.position + width]\n        self.position += len(piece)\n        return piece\n\n    def __enter__(self):\n        return self\n\n    def __exit__(self, exc_type, exc, tb):\n        self.closed = True\n        return False\n\n\nclass FakeOpener:\n    def __init__(self, events, expected_url):\n        self.events = list(events)\n        self.expected_url = expected_url\n        self.requests = []\n        self.timeouts = []\n\n    def open(self, request, timeout):\n        assert request.full_url == self.expected_url\n        assert request.get_method() == \"GET\"\n        assert request.get_header(\"Authorization\") == \"Bearer \" + SYNTHETIC_TOKEN\n        assert 0.0 < timeout <= 60.0\n        if self.requests:\n            assert request is self.requests[0]\n        self.requests.append(request)\n        self.timeouts.append(timeout)\n        if not self.events:\n            raise AssertionError(\"Unexpected additional request\")\n        event = self.events.pop(0)\n        if isinstance(event, BaseException):\n            raise event\n        return event\n\n\ndef run_tests(hydrator):\n    \"\"\"Exercise the actual supplied module; all external transport is stubbed.\"\"\"\n    class DownloaderTests(unittest.TestCase):\n        def setUp(self):\n            self.pin = fixed_pin(FIXTURE)\n            self.url = \"https://api.github.com/repos/\" + hydrator.REPOSITORY + \"/git/blobs/\" + self.pin[\"blob\"]\n\n        def response(self, wire=None, fragments=(), header_values=()):\n            return FakeResponse(envelope(self.pin) if wire is None else wire,\n                                self.url, fragments, header_values)\n\n        def http_error(self, status, message, header_values=()):\n            body = json.dumps({\"message\": message}).encode(\"utf-8\")\n            return urllib.error.HTTPError(self.url, status, \"synthetic fixture\",\n                                          headers(header_values), io.BytesIO(body))\n\n        def invoke(self, events, retry_count=0, elapsed_budget=None):\n            clock = FakeClock()\n            opener = FakeOpener(events, self.url)\n            transport = {\"retry_deadline\": None if elapsed_budget is None else clock.monotonic() + elapsed_budget,\n                         \"retry_count\": retry_count, \"diagnostics\": []}\n            def build_opener(handler):\n                self.assertIsInstance(handler, hydrator.SameEndpointOnly)\n                return opener\n            urllib_stub = types.SimpleNamespace(\n                request=types.SimpleNamespace(Request=urllib.request.Request, build_opener=build_opener),\n                error=types.SimpleNamespace(HTTPError=urllib.error.HTTPError))\n            captured = io.StringIO()\n            body = None\n            error = None\n            with mock.patch.object(hydrator, \"urllib\", urllib_stub), \\\n                 mock.patch.object(hydrator, \"time\", clock), \\\n                 mock.patch.object(hydrator, \"os\", types.SimpleNamespace(environ={\"GH_TOKEN\": SYNTHETIC_TOKEN})), \\\n                 contextlib.redirect_stderr(captured):\n                try:\n                    body = hydrator.fetch_blob(self.pin, transport)\n                except Exception as exc:\n                    error = exc\n            self.assertLessEqual(transport[\"retry_count\"], 3)\n            self.assertLessEqual(len(transport[\"diagnostics\"]), 4)\n            self.assertNotIn(SYNTHETIC_TOKEN, json.dumps(transport[\"diagnostics\"]))\n            self.assertNotIn(SYNTHETIC_TOKEN, captured.getvalue())\n            self.assertIsNot(hydrator.urllib, urllib_stub)\n            self.assertIsNot(hydrator.time, clock)\n            return body, error, transport, opener, clock\n\n        def test_partial_reads_continue_to_eof(self):\n            response = self.response(fragments=(1, 2, 3, 5, 8))\n            body, error, transport, opener, clock = self.invoke([response])\n            self.assertIsNone(error)\n            self.assertEqual(body, FIXTURE)\n            self.assertGreater(len(response.reads), 10)\n            self.assertEqual(response.position, len(response.wire))\n            self.assertTrue(response.closed)\n            self.assertEqual(transport[\"retry_count\"], 0)\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(clock.elapsed, 0.0)\n\n        def test_oversize_stops_at_cap_plus_one(self):\n            limit = 2 * self.pin[\"bytes\"] + 65536\n            response = self.response(b\" \" * (limit + 20))\n            body, error, transport, opener, clock = self.invoke([response])\n            self.assertIsNone(body)\n            self.assertIsInstance(error, RuntimeError)\n            self.assertIn(\"successful_envelope_size_limit_exceeded\", str(error))\n            self.assertEqual(response.position, limit + 1)\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(transport[\"retry_count\"], 0)\n\n        def test_malformed_then_valid_retries_same_request_once(self):\n            response = self.response(b'{\"sha\":\"unterminated')\n            body, error, transport, opener, clock = self.invoke([response, self.response()])\n            self.assertIsNone(error)\n            self.assertEqual(body, FIXTURE)\n            self.assertEqual(len(opener.requests), 2)\n            self.assertEqual(transport[\"retry_count\"], 1)\n            self.assertEqual(clock.elapsed, 1.0)\n            diagnostic = transport[\"diagnostics\"][0]\n            self.assertEqual(diagnostic[\"parse_error_type\"], \"JSONDecodeError\")\n            self.assertIsInstance(diagnostic[\"parse_character_offset\"], int)\n            self.assertNotIn(\"message\", diagnostic)\n            self.assertNotIn(\"body\", diagnostic)\n\n        def test_short_content_length_is_diagnostic_only(self):\n            response = self.response(b'{\"sha\":', header_values=((\"Content-Length\", 500),))\n            body, error, transport, opener, clock = self.invoke([response, self.response()])\n            self.assertIsNone(error)\n            self.assertEqual(body, FIXTURE)\n            diagnostic = transport[\"diagnostics\"][0]\n            self.assertEqual(diagnostic[\"classification\"], \"short_successful_json_envelope\")\n            self.assertEqual(diagnostic[\"wire_bytes\"], 7)\n            self.assertEqual(diagnostic[\"content_length\"], 500)\n            self.assertTrue(diagnostic[\"read_to_eof\"])\n\n        def test_persistent_malformed_stops_after_one_retry(self):\n            body, error, transport, opener, clock = self.invoke([\n                self.response(b'{\"sha\":'), self.response(b'{\"sha\":')])\n            self.assertIsNone(body)\n            self.assertIsInstance(error, RuntimeError)\n            self.assertIn(\"malformed_success_retry_count_exhausted\", str(error))\n            self.assertEqual(len(opener.requests), 2)\n            self.assertEqual(transport[\"retry_count\"], 1)\n            self.assertEqual(len(transport[\"diagnostics\"]), 2)\n\n        def test_valid_pin_mismatch_never_retries(self):\n            wrong = envelope(self.pin, sha=\"0\" * 40)\n            response = self.response(wrong, header_values=((\"Content-Length\", len(wrong) + 100),))\n            body, error, transport, opener, clock = self.invoke([response])\n            self.assertIsNone(body)\n            self.assertIsInstance(error, AssertionError)\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(transport[\"retry_count\"], 0)\n            self.assertEqual(transport[\"diagnostics\"], [])\n\n        def test_valid_decoded_hash_mismatch_never_retries(self):\n            response = self.response(envelope(self.pin, b\"x\" * len(FIXTURE)))\n            body, error, transport, opener, clock = self.invoke([response])\n            self.assertIsNone(body)\n            self.assertIsInstance(error, AssertionError)\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(transport[\"retry_count\"], 0)\n\n        def test_authorization_denial_never_retries(self):\n            event = self.http_error(403, \"Bad credentials \" + SYNTHETIC_TOKEN)\n            body, error, transport, opener, clock = self.invoke([event])\n            self.assertIsNone(body)\n            self.assertIsInstance(error, RuntimeError)\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(transport[\"retry_count\"], 0)\n            self.assertEqual(transport[\"diagnostics\"][0][\"classification\"], \"authorization_or_permission_denial\")\n\n        def test_identified_primary_rate_limit_keeps_old_delay(self):\n            event = self.http_error(403, \"API rate limit exceeded\",\n                ((\"X-RateLimit-Remaining\", \"0\"), (\"X-RateLimit-Reset\", \"1700000005\")))\n            body, error, transport, opener, clock = self.invoke([event, self.response()])\n            self.assertIsNone(error)\n            self.assertEqual(body, FIXTURE)\n            self.assertEqual(len(opener.requests), 2)\n            self.assertEqual(transport[\"retry_count\"], 1)\n            self.assertEqual(clock.elapsed, 6.0)\n            self.assertEqual(transport[\"diagnostics\"][0][\"classification\"], \"primary_rate_limit\")\n\n        def test_rate_limit_and_malformed_share_retry_budget(self):\n            event = self.http_error(429, \"synthetic rate limit\", ((\"Retry-After\", \"2\"),))\n            body, error, transport, opener, clock = self.invoke([\n                event, self.response(b'{\"sha\":'), self.response()])\n            self.assertIsNone(error)\n            self.assertEqual(body, FIXTURE)\n            self.assertEqual(len(opener.requests), 3)\n            self.assertEqual(transport[\"retry_count\"], 2)\n            self.assertEqual(clock.elapsed, 61.0)\n\n        def test_shared_retry_budget_exhaustion(self):\n            body, error, transport, opener, clock = self.invoke([self.response(b'{\"sha\":')], retry_count=3)\n            self.assertIsNone(body)\n            self.assertIsInstance(error, RuntimeError)\n            self.assertIn(\"shared_transport_retry_count_exhausted\", str(error))\n            self.assertEqual(len(opener.requests), 1)\n            self.assertEqual(transport[\"retry_count\"], 3)\n            self.assertEqual(clock.elapsed, 0.0)\n\n        def test_existing_deadline_is_not_extended(self):\n            body, error, transport, opener, clock = self.invoke(\n                [self.response(b'{\"sha\":')], elapsed_budget=1.0)\n            self.assertIsNone(body)\n            self.assertIsInstance(error, RuntimeError)\n            self.assertIn(\"malformed_success_elapsed_budget_exhausted\", str(error))\n            self.assertEqual(transport[\"retry_deadline\"], 1001.0)\n            self.assertEqual(transport[\"retry_count\"], 0)\n            self.assertEqual(clock.elapsed, 0.0)\n\n    suite = unittest.defaultTestLoader.loadTestsFromTestCase(DownloaderTests)\n    stream = io.StringIO()\n    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)\n    report = {\n        \"schema\": \"p196.core26.downloader-functional-mock-result.v1\",\n        \"status\": \"PASS\" if result.wasSuccessful() else \"FAIL\",\n        \"actual_helper\": EXPECTED_HELPER,\n        \"tests_run\": result.testsRun,\n        \"failures\": len(result.failures),\n        \"errors\": len(result.errors),\n        \"skipped\": len(result.skipped),\n        \"network_requests\": 0,\n        \"historical_payload_reads\": 0,\n        \"proof_invocations\": 0,\n        \"accepted_proof_rebuilds\": 0,\n        \"fixture_only\": True,\n    }\n    if not result.wasSuccessful():\n        raise AssertionError(stream.getvalue())\n    assert result.testsRun == 12 and not result.skipped\n    return report\n\n\ndef load_exact_helper(path):\n    path = pathlib.Path(path)\n    info = path.lstat()\n    assert stat.S_ISREG(info.st_mode) and not path.is_symlink()\n    assert stat.S_IMODE(info.st_mode) == 0o444\n    with path.open(\"rb\") as source:\n        body = source.read(EXPECTED_HELPER[\"bytes\"] + 1)\n    assert fixed_pin(body) == EXPECTED_HELPER\n    module = types.ModuleType(\"core26_exact_downloader_under_test\")\n    module.__file__ = str(path)\n    exec(compile(body, str(path), \"exec\"), module.__dict__)\n    return module\n\n\ndef main():\n    assert len(sys.argv) == 2\n    helper = load_exact_helper(sys.argv[1])\n    print(json.dumps(run_tests(helper), sort_keys=True))\n\n\nif __name__ == \"__main__\":\n    main()\n"
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract",
        "source",
        "blob"
      ],
      "before_exists": true,
      "before": "48441d5ae78483119cc0bda87e04b905f249bba3",
      "after_exists": true,
      "after": "c11460d97eae881816f378e2691acf26e86a1d9e"
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract",
        "source",
        "sha256"
      ],
      "before_exists": true,
      "before": "547db0c5c73856d5ab5c2432633099244e342b8d75e8bc9d8b2386e200ed9455",
      "after_exists": true,
      "after": "f84274623672d09ebb1ac2122b134acea5700c66658070dd6e583a73c43b4952"
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract",
        "execution_status"
      ],
      "before_exists": true,
      "before": "REQUIRED_FUTURE_FRESH_WORKFLOW_NOT_EXECUTED_DURING_AUTHORING",
      "after_exists": true,
      "after": "REQUIRED_NEW_ORIGINAL_RUN_NOT_EXECUTED_DURING_AUTHORING"
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract",
        "required_before"
      ],
      "before_exists": true,
      "before": "Real hydrate invocation in fresh Core26 bootstrap after readonly control copying and complete literal manifest assembly.",
      "after_exists": true,
      "after": "Real hydrate invocation in the fresh Core27 bootstrap after readonly control copying and complete literal manifest assembly."
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract",
        "required_result",
        "actual_helper",
        "blob"
      ],
      "before_exists": true,
      "before": "ece92ad849a660d0550ff9a92fd66fb0af1dbc69",
      "after_exists": true,
      "after": "588cdf231f5d1a40d09224c5d64fa790b183ac43"
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract",
        "required_result",
        "actual_helper",
        "sha256"
      ],
      "before_exists": true,
      "before": "61d797754ff78ac19cccefce23777998f514bd526cb576b0c6b041a5a3404571",
      "after_exists": true,
      "after": "3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af"
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract",
        "required_result",
        "actual_helper",
        "bytes"
      ],
      "before_exists": true,
      "before": 534638,
      "after_exists": true,
      "after": 577736
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract",
        "original_fixture_schema_and_benign_labels_are_preserved"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract",
        "baseline_twelve_case_bodies_unchanged"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract",
        "baseline_fixture"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "48441d5ae78483119cc0bda87e04b905f249bba3",
        "sha256": "547db0c5c73856d5ab5c2432633099244e342b8d75e8bc9d8b2386e200ed9455",
        "bytes": 14587
      }
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "source_model_is_not_actual_Python_execution"
      ],
      "before_exists": true,
      "before": true,
      "after_exists": false
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "all_twelve_case_bodies_unchanged"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    },
    {
      "path": [
        "current_transport_authority"
      ],
      "before_exists": true,
      "before": {
        "reviewer": "/root",
        "review": {
          "blob": "3a849afa8422867fbc6da565beb5ce826c10f559",
          "sha256": "fb116998b98d80e694ce911a401373044a70e789f1d6b4b0c42e36a42bb35265",
          "bytes": 6781
        },
        "intake": {
          "blob": "8f9ec3ef960c9938bd20606f96a9080d7b163850",
          "sha256": "e5fc16c38f4f9003d9329d6d955c2620c3d888967afb73db74deb7f200f636d7",
          "bytes": 4829
        },
        "index": {
          "blob": "fcabe755b7bde3d5c3d0a740ce5659b2e90f7d12",
          "sha256": "96be90e91265ec1ee381d35554fc5ff93216f923c39f72f6e53c1cec51fe6327",
          "bytes": 10602
        },
        "status": "COMPLETE_INDEPENDENT_TRANSPORT_PASS339_FRESH_INTEGRATION_AND_PYTHON_EXECUTION_PENDING",
        "baseline_complete_restoration_review": {
          "blob": "6eb3468f20ed480488c4c1604993fc7d535705b7",
          "sha256": "3b1ab1421c824ebe1cb07e96ff23bc349bc5cae6465f0ff93ddc022f1d5d584e",
          "bytes": 54969
        },
        "current_complete_caller": {
          "blob": "1d95782bdfe2e27c024236e3983c4401bccfd7da",
          "sha256": "a578549d9ec9e2473f3283d3e65c96dac4ac3cfd2332c2370aae07b50d308f36",
          "bytes": 52808
        },
        "creation_time_pending_labels_retained_as_history": true
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core25_complete_metadata"
      ],
      "before_exists": true,
      "before": {
        "blob": "2ced46a33d37ddf663986f622d8102f607a87c54",
        "sha256": "dcb5852729d5ba85a7f9f15d10609abd6a243d6060d757df3feba960288f8cfc",
        "bytes": 17789
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core25_identity"
      ],
      "before_exists": true,
      "before": {
        "repository": "taco-jpg/p196-algorithm",
        "run": 52329817781,
        "attempt": 1,
        "event": "push",
        "source_commit": "e6dddccd3681f7d159c175970c94be5504eff189",
        "source_parent": "b64c6acc87146e53eef42c2e05fdb9cdb1301448",
        "source_tree": "9926f540cd6c68f2503e99057d698a007159ee72",
        "source_branch": "research/2fda-hosted-actual196-eleven-core25",
        "workflow": ".github/workflows/2fda-hosted-actual196-eleven-core25.yml",
        "job": 161845681689,
        "report_prefix": "reports/research/TwoFdaActual196ElevenCore25/52329817781_1/core",
        "frozen_scope": {
          "accepted_pairs": 188,
          "accepted_members": 376,
          "accepted_raw_bytes": 142252979,
          "targets": 21,
          "prints": 220,
          "source_bytes": 514456
        },
        "terminal_commit": "0a2db01623001269c5a3ad7be996c71efb40945d",
        "terminal_tree": "469c7213e25bac32306e7f770ca12aacee4a67a7"
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core25_outcome"
      ],
      "before_exists": true,
      "before": {
        "workflow_conclusion": "failure",
        "failure_phase": "RESTORATION_BEFORE_GATE",
        "gate_invoked": false,
        "controller_invoked": false,
        "original_master": null,
        "driver_result": null,
        "hydration_completion_receipt": null,
        "gate_input_inventory": null,
        "original_completed_targets": [],
        "original_failed_Lean_targets": [],
        "original_controller_blocked_targets": null,
        "ordered_unattempted_targets": [
          "P196.Actual196TenNineSixGrowingMode",
          "P196.Actual196NineNineSixteenIncomingModes",
          "P196.Actual196TenNineSixExclusion",
          "P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch",
          "P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion",
          "P196.Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch",
          "P196.Actual196BSecondNongrowingRootOneLowSixthTen",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenTransport",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen"
        ],
        "unattempted_status": "NOT_ATTEMPTED_GATE_NOT_INVOKED",
        "successful_endpoints": [],
        "new_source_object_pairs": []
      },
      "after_exists": false
    },
    {
      "path": [
        "original_Core25_outcome_preserved"
      ],
      "before_exists": true,
      "before": true,
      "after_exists": false
    },
    {
      "path": [
        "complete_assertion_inventory"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": [
        {
          "role": "controller",
          "function": "safe",
          "start_offset": 1253,
          "body": "assert name and not p.is_absolute() and '..' not in p.parts and '\\\\' not in name",
          "span": {
            "blob": "b87da6753efaf1b93bbb458be72ef4965a221654",
            "sha256": "dfe044bc1bedab6ff79d4a9e9219299ccaa7015f953e664a6eca1d4f98ab4427",
            "bytes": 80
          }
        },
        {
          "role": "controller",
          "function": "safe",
          "start_offset": 1338,
          "body": "assert p.as_posix()==name",
          "span": {
            "blob": "b5430e5fdca9bd6c992234818b72835f5170e8e3",
            "sha256": "1d3880944e29122ddcb767017766df58b4d7e6f0c9e5247c44a5b7800c5779fd",
            "bytes": 25
          }
        },
        {
          "role": "controller",
          "function": "readonly",
          "start_offset": 1542,
          "body": "assert path.is_file() and not path.is_symlink()",
          "span": {
            "blob": "e98b02327a60aee5279e240936cae6b94f113c5a",
            "sha256": "a59685e340e0f7d55c6a242dd2fe887ee40f8459afe40fc1cbcbdfe846d9c0a9",
            "bytes": 47
          }
        },
        {
          "role": "controller",
          "function": "readonly",
          "start_offset": 1608,
          "body": "assert stat.S_ISREG(s.st_mode) and not s.st_mode&0o222",
          "span": {
            "blob": "976d79d0b863ad7778e9aec1d2ffb505bbeb9981",
            "sha256": "e36b98eb22fd3104c176409c50e027870d31dce389476d33e0142e9ba9eac5ca",
            "bytes": 54
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 1857,
          "body": "assert ROOT==host_root/'controls'",
          "span": {
            "blob": "76f50c9bfca6a5898eb84f884141ea63267db97a",
            "sha256": "ecea66eaa06ebac54cef613f3ebcd6f7befed7a1d5ad87b772c4a905276fb29a",
            "bytes": 33
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 1895,
          "body": "assert not host_root.is_relative_to(Path('/dev/shm'))",
          "span": {
            "blob": "7e7c74370c2b4ca5951698b7e84e86c559eaad56",
            "sha256": "0db32aaff340b73d52295b982b0330912212a95e2cc85c27efea8daeb5f53c57",
            "bytes": 53
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 1953,
          "body": "assert len(sys.argv)==2 and sys.argv[1] in GROUPS",
          "span": {
            "blob": "2e00d1bdb3b04ba4138ec2b9e564fcbcf85cd246",
            "sha256": "46d342b23d944602d6cabfbf044e5b1fb37a79f30c559effa85cd09d5d8cb7f7",
            "bytes": 49
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2072,
          "body": "assert sha(plan_path)==os.environ['PINS_SHA256']",
          "span": {
            "blob": "6ff89333ba7be4184b21c76fd1a4c4851deb6915",
            "sha256": "de4de7f4c79475ea7d649347ddddf9739510114167c821cfba3702019746d17a",
            "bytes": 48
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2169,
          "body": "assert plan['group']==group and plan['controller_sha256']==sha(__file__)",
          "span": {
            "blob": "f3fb1c9f1d656ad028c704178a7e28353513c269",
            "sha256": "0e5fd7a74aa3f8c2c8aabc2a1d4e732229a1fb1ff1d7daf819171ea666a46fc8",
            "bytes": 72
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2246,
          "body": "assert plan['utility_sha256']==US and sha(ROOT/'utility.py')==US",
          "span": {
            "blob": "03ffaa88d4b9f0a9e6b395bd3605a9ac3d02b06c",
            "sha256": "d5fb6d178c7f36e68f53bd65c0b21a19cbd1a5a9cbca3f15bb6542f214a138b1",
            "bytes": 64
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2315,
          "body": "assert len(plan['modules'])==189",
          "span": {
            "blob": "b9a1c521b77851c80b2b5b491d0e5607702f45a9",
            "sha256": "3cd13f863da1aa703d107ad9bd1d021951658aa7e86419d123b25d9d6dd7b29d",
            "bytes": 32
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2380,
          "body": "assert len(plan['target_order'])==len(plan['targets'])==count",
          "span": {
            "blob": "7533c4f7e1476d2d7299fdebaf201444c45a2599",
            "sha256": "942443c651f2617c9263e635bf2f8450eafddfb47fa430c64863854c69784272",
            "bytes": 61
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2446,
          "body": "assert sum(len(v['endpoints']) for v in plan['targets'].values())==eps",
          "span": {
            "blob": "d398ab4e7ef2ca3335d8763374dfd06643da5375",
            "sha256": "5156462c37b907dee55faeae14773b16b44fd9ccebbe3ccdae4941e2da236ecc",
            "bytes": 70
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2521,
          "body": "assert not set(plan['targets'])&set(plan['modules'])",
          "span": {
            "blob": "ab9ee9179c9ae3bda3bfa4bd56a6c7810ededbc3",
            "sha256": "c3d407f058d357ac389311981af21705101ac8a47934081aefa2bf218f1350c5",
            "bytes": 52
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2578,
          "body": "assert set(plan['target_order'])==set(plan['targets'])",
          "span": {
            "blob": "7cf20ea73432a87ff69674a784e33059fb1fdcdf",
            "sha256": "36b57e126d33de8f4447efa1d3bd5943c2dd86e4765caffdf3b010d45144da48",
            "bytes": 54
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2637,
          "body": "assert plan['strict_limits']=={'cpu_seconds':1200,'wall_seconds':1210,",
          "span": {
            "blob": "4b4bf62a7334711649b8141b8020ccb2b3501c56",
            "sha256": "6f032a4fdadf406b14bb4fd3be02c9b7e257476384d0f726accc7405db4c7900",
            "bytes": 70
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2805,
          "body": "assert len(os.sched_getaffinity(0))==1 and os.environ['LEAN_NUM_THREADS']=='1'",
          "span": {
            "blob": "850d32b783ef262fc2f6b3d7a689c1d6eb558b0a",
            "sha256": "1ff21a85f35e29233464c60e5c5877973d37da587154aeb744ceda2137b0401c",
            "bytes": 78
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 2946,
          "body": "assert out.parent==ROOT.parent/'outputs' and out.name=='hosted_actual196_eleven_core27_'+group+'_attempt01'",
          "span": {
            "blob": "db496c25722737341d8fcd728e8ba39631aedddd",
            "sha256": "57c290f3a706c5c664e40849b23414282a9443b4cc1e422028b63336543929e5",
            "bytes": 107
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 3058,
          "body": "assert not out.exists() and shutil.disk_usage(out.parent).free>=MIN_FREE_BYTES",
          "span": {
            "blob": "0869736b28d6343051d5142d51f16ef7f0b1fdc1",
            "sha256": "dea2109483d499306dd1d39ee1d8458fa5ca1fd897a54539ece710db6c5864cd",
            "bytes": 78
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 3998,
          "body": "assert sha(registry_path)==plan['registry_sha256']",
          "span": {
            "blob": "28d5a53e486673e782f75455830c5d4a888c046d",
            "sha256": "cad76f0846a6d360510a53ee1614a980bd5002e7ae37bb4d51b7ca64a4de7b6f",
            "bytes": 50
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 4305,
          "body": "assert registry['count']==189 and len(expected)==189 and expected==actual",
          "span": {
            "blob": "56641edcf675e2128268a2d32ed4d16301ae8a76",
            "sha256": "619be489d0833616a1040ca213ec37a2b9cb64dd183cc1ecd98c612f3040f633",
            "bytes": 73
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 4478,
          "body": "assert sha(p)==wanted",
          "span": {
            "blob": "f28207c6cf7e9009e4e48b0473182ebd99bb9dab",
            "sha256": "49095cdf6febfd730f0d666cd55ae51228cd266dcfaf90437be1245ca12ac7ee",
            "bytes": 21
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 4602,
          "body": "assert sha(p)==wanted",
          "span": {
            "blob": "f28207c6cf7e9009e4e48b0473182ebd99bb9dab",
            "sha256": "49095cdf6febfd730f0d666cd55ae51228cd266dcfaf90437be1245ca12ac7ee",
            "bytes": 21
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 4898,
          "body": "assert shutil.disk_usage(out).free>=input_bytes+MIN_FREE_BYTES",
          "span": {
            "blob": "283930b4bf9163161db8c908291f88d39c077e0b",
            "sha256": "47147918122988af589f6d0e80394b28f7c50bbe4304b432eb4db57fea55a2b9",
            "bytes": 62
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 5107,
          "body": "assert binding['source']=='sources/'+rel+'.lean'",
          "span": {
            "blob": "f2081112018d6d0130cc24b99d506ef46302a1eb",
            "sha256": "16dbb3acd2974a1939d7041126c9b81bb4174c3574e006a4cc73bfd9953cff58",
            "bytes": 48
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 5168,
          "body": "assert binding['object']=='lib/'+rel+'.olean'",
          "span": {
            "blob": "d3be992b37b357f0fa3bbe9d45217d29623135a3",
            "sha256": "55739b778b8554e10c55991f024c15031bb42bcaf47f33c937f5029866559acd",
            "bytes": 45
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 5365,
          "body": "assert original.resolve().is_relative_to(ROOT.parent/'accepted_inputs')",
          "span": {
            "blob": "c96d5cbd0b80b381c7ba83ec957eef328823c66b",
            "sha256": "c7cd4c887df4bbc30224ce91da528a002d20f2f0070c9b9c2ac9f8f95cfcf277",
            "bytes": 71
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 5453,
          "body": "assert sha(original)==binding[kind+'_sha256']",
          "span": {
            "blob": "fb6a3e885a64b4d7ff6fdcc4e4345c9087fa428e",
            "sha256": "5017754f56b93494770358371ec7b22fca51d5bb0d9b18908d0fd9b0c844f608",
            "bytes": 45
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 5610,
          "body": "assert not dest.exists()",
          "span": {
            "blob": "14ad6305ef36c70b0110e3dc4ed93a1d3d1ad367",
            "sha256": "bc004e3882ae0b3da7ff1d5e94e2e4a39028d1a902e2f268677982f186c1ed27",
            "bytes": 24
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 5827,
          "body": "assert not os.path.samefile(original,dest) and dest.stat().st_nlink==1",
          "span": {
            "blob": "537048691355f590f6892b02f1f94bb67997bdd6",
            "sha256": "4e174318d806f4502796b679dc676301c01b9f221dc6f4c5fffa981f071ffa3e",
            "bytes": 70
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 5914,
          "body": "assert original.stat().st_mode==dest.stat().st_mode==mode",
          "span": {
            "blob": "35919f23e92bbd2817476c6289623934d11be2da",
            "sha256": "97cbd5533045ce46ff859a7bc386ada728d1d8264f7313021a5344cab3e6f83b",
            "bytes": 57
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 5988,
          "body": "assert sha(original)==sha(dest)==binding[kind+'_sha256']",
          "span": {
            "blob": "d41f33e1ebeca6a1f31a15abdc35cc8741fbe9ce",
            "sha256": "642c294920e96b64a0ed88c0da1d6d287dd9cbc0dfe4526e803aa85b88b740a7",
            "bytes": 56
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 6195,
          "body": "assert imports(data)==binding['imports']",
          "span": {
            "blob": "a4852ed6dbb8604b98cfdd2d8a9870207683d9e7",
            "sha256": "e45073602316b04859ca293128e94c74889d619d6bf31912158440a9343ed157",
            "bytes": 40
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 6248,
          "body": "assert all(i in plan['modules'] for i in binding['imports'] if i.startswith('P196.'))",
          "span": {
            "blob": "34a3c951ca1314f502da1908b98bcb54ce27688b",
            "sha256": "12fd8d781a94616ad66adb88e5ef0cbc4d9d7fcf2a3bbb05f5280b2b3d82c820",
            "bytes": 85
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 6491,
          "body": "assert binding['source']=='sources/'+rel+'.lean' and binding['object']=='lib/'+rel+'.olean'",
          "span": {
            "blob": "15db394f0d03067dfb292b5df18be1e521b9391a",
            "sha256": "6ec3cd715871dfd0c716445d0b6df0151447008c34c1c3faf683e967b061150d",
            "bytes": 91
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 6687,
          "body": "assert digest(data)==binding['source_sha256'] and imports(data)==binding['imports']",
          "span": {
            "blob": "fc0ddb31db52aebad6e1e9eb0c6dc9b5aa6843d3",
            "sha256": "d7a89865efb1bb127e9de05894ef53c99b113e5726a63bae1db06e943b888c3e",
            "bytes": 83
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 6783,
          "body": "assert all(i in ready for i in binding['imports'] if i.startswith('P196.'))",
          "span": {
            "blob": "32279fea2e00e25a38edbf2943f7e59fcb3d31f5",
            "sha256": "c37f4d3a34f0a927684c992febaeceb4555a62f1a0ea2c58b6237bdb426b0d15",
            "bytes": 75
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 6871,
          "body": "assert not re.search(r'\\b(sorry|admit|native_decide|unsafe)\\b|^\\s*axiom\\s',data.decode(),re.M)",
          "span": {
            "blob": "5861920f47181075f4a2e7b60147302a4065aa63",
            "sha256": "7884ac0106b07e7a6cf8362b0c4f6dfdf76df5dc54c93cc62d6ec632bc82ef36",
            "bytes": 94
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 7170,
          "body": "assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\\.[A-Za-z_][A-Za-z0-9_]*)*',namespace)",
          "span": {
            "blob": "8cab98f625972015645b9b088b33c863e24e062f",
            "sha256": "a8b3232ee89fc8b2fd3408ed21ad8d16ab695e5987cb820476caf8cb5bbd8413",
            "bytes": 85
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 7337,
          "body": "assert isinstance(namespace_declarations,list) and namespace_declarations",
          "span": {
            "blob": "0d4863eaabb47349086df5708842ec7379f9df03",
            "sha256": "aa23d3dffbf415125a120a13b2cd235d67435e9a7e909c2feca38153227bf821",
            "bytes": 73
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 7423,
          "body": "assert namespace_declarations[0]==namespace",
          "span": {
            "blob": "1fb68d24ef0dfe30e8568bfb6e1e818859989057",
            "sha256": "274d8841a7ae65299cd1b65d5a860873bc1eabf4d21e5abd22b16d8e60a0c5fc",
            "bytes": 43
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 7479,
          "body": "assert all(isinstance(n,str) and re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\\.[A-Za-z_][A-Za-z0-9_]*)*',n)",
          "span": {
            "blob": "74e3598aa62c32684088864d81f81c6c418a8f6e",
            "sha256": "c063661ac9194541383000ab13830eae03673d3701f52a7a52a1271e7dc8b0fd",
            "bytes": 103
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 7651,
          "body": "assert [line[10:] for line in data.decode().splitlines() if line.startswith('namespace ')]==namespace_declarations",
          "span": {
            "blob": "1a104d17bb751e1ab0285bec4d60637a934ea95a",
            "sha256": "de0193aaef022128f7a592621c9e9bfbdb00deaa9393883ed06a9f7ba2d06f6e",
            "bytes": 114
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 7814,
          "body": "assert [n if n.startswith(namespace) else namespace+n for n in declared]==binding['endpoints']",
          "span": {
            "blob": "a880b1b89d74257be70dc99225b3f1802a7757d5",
            "sha256": "818b5754b777fe4b257a55ea1bde9f3d9b7f411da367304fa55cb94dcb3beba2",
            "bytes": 94
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 7921,
          "body": "assert binding['source_reviews']",
          "span": {
            "blob": "348fe2e15ed3a041b7d930ca27810871a25c2539",
            "sha256": "003e62e642c2ff1bfb5165449d2fa3b37c0c858f3bc6f83e648fc6223bc72029",
            "bytes": 32
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 8023,
          "body": "assert sha(ROOT/safe(review['control_path']))==review['sha256']",
          "span": {
            "blob": "45ce5eb0c299d6a4ff87de784f3eef9b6d6f7440",
            "sha256": "7ce22572ef07b6afcfbb9597d400716a5a9770bcd0c1a5ad05e54913027f994c",
            "bytes": 63
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 8103,
          "body": "assert review['status']=='SOURCE_REVIEWED_STRICT_PENDING'",
          "span": {
            "blob": "8c47a41f195cb21c8ab1dfef92b2c1f79cf2cf01",
            "sha256": "e3c51b637174e712ae2e97b286bcda0752d8f89a74304f2b2a87df9de91b235b",
            "bytes": 57
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 8266,
          "body": "assert not target.exists() and not (payload/binding['object']).exists()",
          "span": {
            "blob": "c679948cb4a4c133b62707b483188557a8a3e008",
            "sha256": "f3c077281b746c3621c4748e0c46f08a1514567fcdabfac2afef24052a99e4d2",
            "bytes": 71
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 8562,
          "body": "assert sha(compiler)==CS and sha(checker)==KS and plan['checker_commit']==CHECKER_COMMIT",
          "span": {
            "blob": "ef06ca6e9df37facb04651358578f2298397553d",
            "sha256": "642780ebd79d9b910e8c9bfd14956c88102a9d14191d38ef3c9245cff67f9d02",
            "bytes": 88
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 9164,
          "body": "assert shutil.disk_usage(out).free>=MIN_FREE_BYTES",
          "span": {
            "blob": "34f67ff54391e92ea7310c2bc54299f1576a7149",
            "sha256": "dd9575ea5f52d8164defb2fd30a95dbf6b95852ac7825be6dbb11afb40a51c07",
            "bytes": 50
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 9227,
          "body": "assert sha(plan_path)==os.environ['PINS_SHA256'] and sha(__file__)==plan['controller_sha256']",
          "span": {
            "blob": "0d39327a2550da8ba5165a984b6f1b1089159b24",
            "sha256": "6d66aaa1332adfe6b90d172b70f435fda56a3ad82d387639d710a8d40848b501",
            "bytes": 93
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 9333,
          "body": "assert sha(ROOT/'utility.py')==US and sha(registry_path)==plan['registry_sha256']",
          "span": {
            "blob": "62e2261a3a557bd2066d383f6ef0d1042893ee11",
            "sha256": "cf6148f89c6fcc6e7095366c1a7f2f5dfe4dc06f0d41827d2f13b0cb0ecd3c09",
            "bytes": 81
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 9427,
          "body": "assert sha(compiler)==CS and sha(checker)==KS",
          "span": {
            "blob": "4b861d8eace6bcf5ceb5f1e04d501f6ed3486521",
            "sha256": "67adf63eb162622c744b4c88f8c7b60d5dad66109d2eda4a2313ac6370a2f941",
            "bytes": 45
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 9485,
          "body": "assert len(os.sched_getaffinity(0))==1",
          "span": {
            "blob": "6510d0df1f20289997540518e49b9d597c77f2ce",
            "sha256": "f7edcfc0b87605ffbe1e88d6e4dd1ef34185a4e2ca8bebdca13ab50b0cfddeba",
            "bytes": 38
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 9627,
          "body": "assert sha(ROOT/rel)==wanted",
          "span": {
            "blob": "d2964997e06e04cf4c70a72274d8df466ca59f4f",
            "sha256": "82ac42035700b37c2ecf414d8a0966e00df73f987716dd4f979ddc6f08bbcb7e",
            "bytes": 28
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 9762,
          "body": "assert sha(ROOT/rel)==wanted",
          "span": {
            "blob": "d2964997e06e04cf4c70a72274d8df466ca59f4f",
            "sha256": "82ac42035700b37c2ecf414d8a0966e00df73f987716dd4f979ddc6f08bbcb7e",
            "bytes": 28
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 9940,
          "body": "assert not os.path.samefile(p,original) and p.stat().st_nlink==1",
          "span": {
            "blob": "2c3ec924579f0efd4b2f659e70ba3b4b923110f8",
            "sha256": "bdc38961c611372565ae1e953ad0f1e4dac465527bebeaddf1f61894a5d2c957",
            "bytes": 64
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 10021,
          "body": "assert original.stat().st_mode==p.stat().st_mode==mode",
          "span": {
            "blob": "5982ea2f4f7d34491e7a6e772e16a668ac3e0cf1",
            "sha256": "a4d6072557fa06f71df586df3e64288522d9ab66f837eca6dcbed35a7a6ec41a",
            "bytes": 54
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 10092,
          "body": "assert sha(p)==wanted and sha(original)==wanted",
          "span": {
            "blob": "d33a658cea7a2ae0cb0e97ed86fc9235f8499dd2",
            "sha256": "62947d1daf2ddd3c8f076182ee8493cb5016fa0e339e7200d34c2c2f9356ff89",
            "bytes": 47
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 10275,
          "body": "assert sha(path)==binding['source_sha256']==sha(source_controls[name])",
          "span": {
            "blob": "1e109b6effcd0011be02ede93e148b7663bd4d40",
            "sha256": "1ce192873428f03cdef1bf97385b272ec041a54521d959664f3c7a6dc7d0c66c",
            "bytes": 70
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 10464,
          "body": "assert sha(obj)==generated[name]",
          "span": {
            "blob": "7167a620b9f87ae6d2cd84ff5accd76a4eb175ea",
            "sha256": "83329cf0f08d5e8cc45e8b8c9dd452125224fa3f4c70db82440f68eaa6ee9756",
            "bytes": 32
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 10518,
          "body": "assert not obj.exists()",
          "span": {
            "blob": "c2b56fb9db0e3210156116c7e0fca8845b206349",
            "sha256": "0bbd9a0e5f571eb8d9598b70a9515d57050ad2316421668248ed9e66c8920c7d",
            "bytes": 23
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 10774,
          "body": "assert object_paths==wanted",
          "span": {
            "blob": "bbffbec2428efcd08bf422d25b2c9d7bbdcdf53a",
            "sha256": "1686a720aff0416b3a62a74cc61183d52e6f057c0ce19f0598640f5d8785bdab",
            "bytes": 27
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 11439,
          "body": "assert record['completed_targets']==plan['target_order']",
          "span": {
            "blob": "ea0a9112b725b266b81fdf568c16242a2854e48b",
            "sha256": "d7a0fef71370a97ba4ac224dd0b49329bedef7258ad12c5b47960b2d81a07a74",
            "bytes": 56
          }
        },
        {
          "role": "controller",
          "function": "main",
          "start_offset": 11504,
          "body": "assert all(record['targets'][n]['status']=='passed' for n in plan['target_order'])",
          "span": {
            "blob": "db73f2e134a1b090a21a92f9a7cbcdd7195a90e4",
            "sha256": "f25d1ed8aae8f9c9ce6661dcca15c1d5b62065837c993372d2de99011227711f",
            "bytes": 82
          }
        },
        {
          "role": "collector",
          "function": "safe",
          "start_offset": 1241,
          "body": "assert value and p.parts and not p.is_absolute() and \"..\" not in p.parts",
          "span": {
            "blob": "93c63b1a7c5cd9431e79b6703021b970246840b6",
            "sha256": "24bff7b22ecea05e927a9000363067835990731ab9c86aff4d0ec1279b2e7119",
            "bytes": 72
          }
        },
        {
          "role": "collector",
          "function": "safe",
          "start_offset": 1318,
          "body": "assert \"\\\\\" not in value and p.as_posix() == value",
          "span": {
            "blob": "1d5ec52e65bdc47afd03dbebe3cec850be5973b5",
            "sha256": "e9e8cec7e86959a3f1d934c6ceff44d44dc171d79532462d81a1108dccb3cdb4",
            "bytes": 50
          }
        },
        {
          "role": "collector",
          "function": "regular",
          "start_offset": 1450,
          "body": "assert stat.S_ISREG(s.st_mode) and not path.is_symlink(), str(path)",
          "span": {
            "blob": "635438dc33a3e049b0e3468d16c43f54f985da03",
            "sha256": "8b7d8f217c9ca7071f1fcc815db5dadc8260c6b3370c4df3b534178968a40f93",
            "bytes": 67
          }
        },
        {
          "role": "collector",
          "function": "read",
          "start_offset": 1791,
          "body": "assert signature(before) == signature(after) and len(data) == after.st_size",
          "span": {
            "blob": "de04d8a23cf3add6ed31bbf42eedd473db51f786",
            "sha256": "0e6d4095524d3b8df2a1aa87d8c1f693c4a5937e55a2ed2ebe465f741c93dffb",
            "bytes": 75
          }
        },
        {
          "role": "collector",
          "function": "hash_file",
          "start_offset": 2459,
          "body": "assert signature(before) == signature(after)",
          "span": {
            "blob": "55223bab9e6f40c3c5fec203540685c1638e3c14",
            "sha256": "9251564a1cb1afdb6d83481392e7c7da789fb2a21a8e39a438470f5daeafc0a7",
            "bytes": 44
          }
        },
        {
          "role": "collector",
          "function": "put",
          "start_offset": 2765,
          "body": "assert not path.exists() and not path.is_symlink()",
          "span": {
            "blob": "1c9efd46d29a93a07690f090bd70b95779504f44",
            "sha256": "549bcc5eeecfe3c0508f98a14142f1b95a33c057a7735aeaf8121964d96f8390",
            "bytes": 50
          }
        },
        {
          "role": "collector",
          "function": "put",
          "start_offset": 2934,
          "body": "assert path.read_bytes() == data",
          "span": {
            "blob": "7239fd5177401cf82ce05f969c038e7b66ef2af5",
            "sha256": "c44c1750e57e9b05bbd735e55e8a8ff577db9dda2a35c1cafbfdecfb61b07a48",
            "bytes": 32
          }
        },
        {
          "role": "collector",
          "function": "export_bytes",
          "start_offset": 4898,
          "body": "assert gzip.decompress(packed) == data",
          "span": {
            "blob": "fa41c4b685cdeb36eb623dbdaafa9b255a9a9177",
            "sha256": "3ef893377b2f3c7f9ecca802b3ae3d913f88675062848ef2a5eaeafea487dd02",
            "bytes": 38
          }
        },
        {
          "role": "collector",
          "function": "export_bytes",
          "start_offset": 5014,
          "body": "assert not destination.exists() and not chunk_dir.exists()",
          "span": {
            "blob": "b5400dcb296a97d9b179e60f53aec4ff29fc10fe",
            "sha256": "a1b8484f192aa2761c7e48c6276231424545d1a16a3c990156890024958ee939",
            "bytes": 58
          }
        },
        {
          "role": "collector",
          "function": "export_bytes",
          "start_offset": 5720,
          "body": "assert joined == packed and gzip.decompress(joined) == data",
          "span": {
            "blob": "b55cf1461b4da96704dba46825722010ee1f506e",
            "sha256": "e40ab777e11ce7e074a3c46216e0af8a68beee8998d5b2b74c6cd81e6959dd27",
            "bytes": 59
          }
        },
        {
          "role": "collector",
          "function": "export_bytes",
          "start_offset": 6505,
          "body": "assert recovery.read_bytes() == RECOVERY_SOURCE.encode()",
          "span": {
            "blob": "893042826ff252de8fc32fdad0457aefca7ecb43",
            "sha256": "9afa1408408c798080ca1d96408b6723d5e4ee7a2e169fa897e1da2b531ee9ad",
            "bytes": 56
          }
        },
        {
          "role": "collector",
          "function": "axioms",
          "start_offset": 7092,
          "body": "assert name not in found",
          "span": {
            "blob": "edd360bd5f243ea7c57d825b5d2534bc382b249d",
            "sha256": "c7a32652eb7c6697170053fd9df1df0f697f5ca75a074125348eba726255ed4e",
            "bytes": 24
          }
        },
        {
          "role": "collector",
          "function": "axioms",
          "start_offset": 7313,
          "body": "assert name not in found",
          "span": {
            "blob": "edd360bd5f243ea7c57d825b5d2534bc382b249d",
            "sha256": "c7a32652eb7c6697170053fd9df1df0f697f5ca75a074125348eba726255ed4e",
            "bytes": 24
          }
        },
        {
          "role": "collector",
          "function": "axioms",
          "start_offset": 7371,
          "body": "assert set(found) == set(endpoints)",
          "span": {
            "blob": "bb8a3d579f416706624544bd6f125fea289c762c",
            "sha256": "2bde4110e298248b26f1a409fb44e6519780da184ee7647586c8e6782a2bbe6b",
            "bytes": 35
          }
        },
        {
          "role": "collector",
          "function": "axioms",
          "start_offset": 7411,
          "body": "assert all(set(v) <= ALLOWED_AXIOMS for v in found.values())",
          "span": {
            "blob": "2f1a179a60fb9be7a498105d9609e0f41ae174f7",
            "sha256": "b2d945d30422a766a045309eac290278eac336c34cc00e8065ece15d22fcfaab",
            "bytes": 60
          }
        },
        {
          "role": "collector",
          "function": "encoded",
          "start_offset": 7550,
          "body": "assert zlib.decompress(packed) == data",
          "span": {
            "blob": "6ddc7791cff12746e8e8d715b891ed84ba2557dd",
            "sha256": "f19f7b33df8fa6f6c495a02164c64efe1e0f69ab9da76779a4be620dba524abc",
            "bytes": 38
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 7842,
          "body": "assert plan[\"group\"] == group and len(plan[\"modules\"]) == 189",
          "span": {
            "blob": "6309542b3a511eeb0ddc955477d37501e1d992ff",
            "sha256": "cffc787e166f315e30551c8629e425bfedf2b632036d202231ea7993911249e1",
            "bytes": 61
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 7908,
          "body": "assert len(plan[\"targets\"]) == len(plan[\"target_order\"]) == count",
          "span": {
            "blob": "317375ad0a892be276792a66010aa2d11d9f8f31",
            "sha256": "92cbbfb82448f316811763f0730ef3001d95ef1e811848cbd93daa1265f34ff4",
            "bytes": 65
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 7978,
          "body": "assert sum(len(v[\"endpoints\"]) for v in plan[\"targets\"].values()) == endpoint_count",
          "span": {
            "blob": "aea1c8614e0f7c5469dc77a2c7b6e2fa6acc50e9",
            "sha256": "d0c38b699f3a008fa46a9abf649c265f84393ffbc5f7e2cd72cf43f41644b510",
            "bytes": 83
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 8066,
          "body": "assert set(plan[\"targets\"]) == set(plan[\"target_order\"])",
          "span": {
            "blob": "12c4175fbe96a7cdab81dd24817acfbc1083dd3a",
            "sha256": "6499e58bab3241bc3eb4115af1cb9620939664611c6f6affab20718d7661eae7",
            "bytes": 56
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 8127,
          "body": "assert not set(plan[\"modules\"]) & set(plan[\"targets\"])",
          "span": {
            "blob": "c2c3d7815d1cbb118572eba130614a324f1425e9",
            "sha256": "01c703389d4ff7ae6ee56ae23ab4f8f8d57dc218012c796ef058ae375841a606",
            "bytes": 54
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 8186,
          "body": "assert plan[\"strict_limits\"] == LIMITS",
          "span": {
            "blob": "fcf3947d0d0ef7d6c338f9bab0c42fb98cf60c36",
            "sha256": "777276ac69998a665b46421d7e841eb8417cab45bf739a91acb89f064235e129",
            "bytes": 38
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 8229,
          "body": "assert host / safe(plan[\"output_path\"]) == gate",
          "span": {
            "blob": "bb4dcad6c8b0e9075908a6bd03fd0a9ee60130b5",
            "sha256": "11bfe86560c3d66791ab5a9b1aa978b281c270987c14382f60136a0935470c15",
            "bytes": 47
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 8281,
          "body": "assert plan[\"utility_sha256\"] == UTILITY_SHA256",
          "span": {
            "blob": "445b645c72f034928064c044c22f907206234c0e",
            "sha256": "c03914733c671078f6eb642c428b5685f4d4cf4539d5effa29a2222d9f9456ce",
            "bytes": 47
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 8333,
          "body": "assert plan[\"checker_commit\"] == CHECKER_COMMIT",
          "span": {
            "blob": "4951217b52194aed50def8f001884a53b21567d5",
            "sha256": "6f98db4af416e151b3d54cbe84b687de0d953973489b1d90b28824f77c70c358",
            "bytes": 47
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 8451,
          "body": "assert digest(registry_raw) == plan[\"registry_sha256\"]",
          "span": {
            "blob": "486cd6378b89838123df31cfb97d9302d60a8b39",
            "sha256": "57cfc544bed4930396e2f7735dc04e72d035ac0cb3b3a7d2d74cb4f98a953954",
            "bytes": 54
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 8775,
          "body": "assert registry[\"count\"] == 189 and len(expected) == 189 and expected == current",
          "span": {
            "blob": "ffaee8eff1e2bbe4c16fee24f9c4d4f3ab38ca33",
            "sha256": "29b570a42072df25a50af7bece9bf8a22e7bba3a90945b425c215abb8147e4f6",
            "bytes": 80
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 9033,
          "body": "assert required[rel] == wanted",
          "span": {
            "blob": "2180afef2392aae91cd96870866725dc6c242e48",
            "sha256": "c2befa96ffe2b6565ac2ac047f44b90abd4b462116d11849e89b9ef3681ac23d",
            "bytes": 30
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 9338,
          "body": "assert required[rel] == wanted",
          "span": {
            "blob": "2180afef2392aae91cd96870866725dc6c242e48",
            "sha256": "c2befa96ffe2b6565ac2ac047f44b90abd4b462116d11849e89b9ef3681ac23d",
            "bytes": 30
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 9511,
          "body": "assert digest(data) == wanted and not regular(path).st_mode & 0o222",
          "span": {
            "blob": "2e53e8514591720b3fad73f3f36f9173acd2b5e1",
            "sha256": "bf37c09cd9ae840fb4d98e7302cc90e77b5fd9cc68b17e4cedde135433c6623b",
            "bytes": 67
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 9773,
          "body": "assert binding[\"source\"] == \"sources/\" + rel + \".lean\"",
          "span": {
            "blob": "1e50f9887ee7f07f86309940cbe76ca4be093b7d",
            "sha256": "1b9752b3b384e4f6302e017944e44afc0bfea13463466badd1e4fc261136ae11",
            "bytes": 54
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 9836,
          "body": "assert binding[\"object\"] == \"lib/\" + rel + \".olean\"",
          "span": {
            "blob": "f2573277f0ab3b1c635f55b96183fc562a315c36",
            "sha256": "27e694e8db8da73deb956309540914f6dd8a5c4fe8eb18e0d62e7b7278e089d7",
            "bytes": 51
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 10020,
          "body": "assert input_rel.parts[0] == \"accepted_inputs\"",
          "span": {
            "blob": "c04eddde52316fdba31bb1e8d830cacda1e9abbc",
            "sha256": "6769ffdd9b88e1f7f4dbe4ea39eff746572c5e962c66b9f517e115760db007e9",
            "bytes": 46
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 10237,
          "body": "assert a[\"sha256\"] == b[\"sha256\"] == binding[kind + \"_sha256\"]",
          "span": {
            "blob": "82b7668f03640978aa86a62f8d65a26c830cae11",
            "sha256": "da3c1f466110cf64df64b6bd49583166191feb2e35fa7e1e81761bb57e803c97",
            "bytes": 62
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 10312,
          "body": "assert a[\"bytes\"] == b[\"bytes\"] and a[\"mode\"] == b[\"mode\"]",
          "span": {
            "blob": "a9ba99beb49dfd1decc531febcdd1965dff66ce8",
            "sha256": "324a5966555d4b047ddd1e875deba99f2722c58cf660da123e731e24623ba9a5",
            "bytes": 58
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 10383,
          "body": "assert not a[\"mode\"] & 0o222",
          "span": {
            "blob": "2949c76bbd11ce8d1a14f1812f6d2ea1f4ed3a9b",
            "sha256": "c918307963640558816922feccafcc1bbfdada89fd08855b1cf0349e0bec4999",
            "bytes": 28
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 10424,
          "body": "assert not os.path.samefile(original, copied) and copied.stat().st_nlink == 1",
          "span": {
            "blob": "a4b49fb02d7e43ed7b8fcdc0e228c2f501eb072d",
            "sha256": "cefffe71dafc9e55be5faeb07305b1655a8ed10673c5e3c1868f3f234c8cf54e",
            "bytes": 77
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 10914,
          "body": "assert binding[\"source\"] == \"sources/\" + rel + \".lean\"",
          "span": {
            "blob": "1e50f9887ee7f07f86309940cbe76ca4be093b7d",
            "sha256": "1b9752b3b384e4f6302e017944e44afc0bfea13463466badd1e4fc261136ae11",
            "bytes": 54
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 10977,
          "body": "assert binding[\"object\"] == \"lib/\" + rel + \".olean\"",
          "span": {
            "blob": "f2573277f0ab3b1c635f55b96183fc562a315c36",
            "sha256": "27e694e8db8da73deb956309540914f6dd8a5c4fe8eb18e0d62e7b7278e089d7",
            "bytes": 51
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 11037,
          "body": "assert all(i in ready for i in binding[\"imports\"] if i.startswith(\"P196.\"))",
          "span": {
            "blob": "92cf85d9834e92c79c67f147064892c8243034f9",
            "sha256": "cb1a8de5e98f164724c9538ad65b10451f6182dce15bbed8761171ba2810f0ef",
            "bytes": 75
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 11181,
          "body": "assert digest(read(source)) == binding[\"source_sha256\"]",
          "span": {
            "blob": "94c4dfe5fe3a93ffad833971e75171725cc950ef",
            "sha256": "567aabefdf29db7942fe77630b1dc4a1ccd18cae882aa28cd04db432c0450191",
            "bytes": 55
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 11245,
          "body": "assert binding[\"source_reviews\"]",
          "span": {
            "blob": "d97a8c203ad4d7ef686c6dee37d9ea371ee96328",
            "sha256": "a4226ed14f22b07e507ff445a009ad5d0a37ccbae150add4ebc2fa222172dfca",
            "bytes": 32
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 11337,
          "body": "assert item[\"status\"] == \"SOURCE_REVIEWED_STRICT_PENDING\"",
          "span": {
            "blob": "d61c71fa96bcb5ff7971834167ec92f1f022eb7c",
            "sha256": "846f41585d800ed7824ec6bd4adfd1187211236a63246ca436365f15db5e71a9",
            "bytes": 57
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 11407,
          "body": "assert digest(read(controls / safe(item[\"control_path\"]))) == item[\"sha256\"]",
          "span": {
            "blob": "dadb3f6d3443059496f77d6a2a9d0118ccf73416",
            "sha256": "4d1a78fdfc3f721ba11c5974c84cba7cb6fec1ab772389a8321be97cb76e7299",
            "bytes": 76
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 11701,
          "body": "assert observed[\"runtime\"][\"compiler\"][\"sha256\"] == COMPILER_SHA256",
          "span": {
            "blob": "8734cecfd05743d91fcdc2af8bdf1d2d96b95f13",
            "sha256": "80d526d41b0575b7288d1adfa7e0621a4ab9d17d1038319ef15bbe5d31819a0a",
            "bytes": 67
          }
        },
        {
          "role": "collector",
          "function": "validate_context",
          "start_offset": 11773,
          "body": "assert observed[\"runtime\"][\"checker\"][\"sha256\"] == CHECKER_SHA256",
          "span": {
            "blob": "fffcc1eaee64e6e584f6a0a23f3afd9b701a37e1",
            "sha256": "c130141de7f103187974258b664769de74dc7112de65fe5a5bbdb02030f608e4",
            "bytes": 65
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 12168,
          "body": "assert master[\"targets\"][name] == target",
          "span": {
            "blob": "a5d0a3ac1dddd6f96869ee13c90f6767df686342",
            "sha256": "b3fbf759981fd536b3bedf1f3f36e6e488a127fe742c5e452843649f7d1670f8",
            "bytes": 40
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 12213,
          "body": "assert target[\"module\"] == name and target[\"status\"] == \"passed\"",
          "span": {
            "blob": "4675b07554eda0c5f1bc6ae970a8386fb5292448",
            "sha256": "2898b087f5e58e401728c08dfb73b244237b56a5bfb93cd211ade3f55a0bd739",
            "bytes": 64
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 12282,
          "body": "assert target[\"stage\"] == \"complete\"",
          "span": {
            "blob": "83465ea2234d9c5bd4eb04c39d8926a71d62d3eb",
            "sha256": "824808cf7ca38ff15fc83e6550785b9dac26205d24e83f4c66e88fdaecc5fe00",
            "bytes": 36
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 12323,
          "body": "assert target[\"completed_predecessors\"] == plan[\"target_order\"][:index]",
          "span": {
            "blob": "ed0de952c796be6a9b00ef36d4ba861625403939",
            "sha256": "d4b40d7f7ee93d0f051177b646208e8342a7f5aa2ddf8e20a767ee5460a73463",
            "bytes": 71
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 12399,
          "body": "assert target[\"predecessor_objects\"] == preceding",
          "span": {
            "blob": "ca0c8d9af36a298bffa2ec495af1ac23bb1e5f4a",
            "sha256": "ceb2c5d51c7f1d7750509786b582915dbde0e69d0ef0713d5c02ea79674984b7",
            "bytes": 49
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 12453,
          "body": "assert target[\"endpoints\"] == binding[\"endpoints\"]",
          "span": {
            "blob": "0799a003eb72f609406bf9d28178bf2573aa384d",
            "sha256": "a9544c52ede5c4ae7700718dbf0ab2da2326da1ea8057d7890e5e7f984174054",
            "bytes": 50
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 12681,
          "body": "assert target[key] is True",
          "span": {
            "blob": "c2cb29258a95e6be03461cbb1445feafae219d16",
            "sha256": "fe4aaeb973abdac90838244ff61e73e95f13dfb6b7f95d62bdf7a4b394009501",
            "bytes": 26
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 12821,
          "body": "assert target[\"source\"] == str(source) and target[\"object\"] == str(obj)",
          "span": {
            "blob": "9c3a268f9648f0989615a62b52c9987539afe73d",
            "sha256": "4e783dc4e8603747abf8fbfaab814f4c299e9c47f255386c51885de67491c698",
            "bytes": 71
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 12950,
          "body": "assert object_raw and not regular(obj).st_mode & 0o222",
          "span": {
            "blob": "66d8601ede92163f1da13ceb69fed6632a2a1db2",
            "sha256": "28eab02639527dc59a317ce44c3f6f8c4107996e92a37e84fee919f5299754f7",
            "bytes": 54
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 13009,
          "body": "assert digest(source_raw) == binding[\"source_sha256\"] == target[\"source_sha256\"]",
          "span": {
            "blob": "297a1e3abce1148b72b68bda679988cd28aaf89d",
            "sha256": "84b54f7c1d7ba76165e5c6328a55d2ebc68e92edd0cb456a18df2836946d6712",
            "bytes": 80
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 13094,
          "body": "assert source_raw == read(controls / safe(binding[\"control_source\"]))",
          "span": {
            "blob": "2023f4ed29041fee1b862c77513c3b293ca846a7",
            "sha256": "8335158576a471193a987e32b3cfdd60bc621d503a221308ba524492b4f6f28d",
            "bytes": 69
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 13168,
          "body": "assert digest(object_raw) == target[\"object_sha256\"]",
          "span": {
            "blob": "097562048259b064b37a018daeb49d0b74cd7ad3",
            "sha256": "64b94ffc3e57c1ff879626f30361e602276b86d7be88f6b8b8cb44d5c8a3c9ca",
            "bytes": 52
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 13458,
          "body": "assert audit_raw == expected_audit and digest(audit_raw) == target[\"audit_source_sha256\"]",
          "span": {
            "blob": "fa3bd95e31802bbac6fc4648d7f2e39a17f48810",
            "sha256": "7c379cfc1a6efa4255ba2b616b5a5bcad107c374b4c754d78470a18dc7dc5944",
            "bytes": 89
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 14421,
          "body": "assert action == target[field] and master[\"actions\"].count(action) == 1",
          "span": {
            "blob": "a6a9600530f6580488d9ecb28306fc9c1054b906",
            "sha256": "0bc76dcdd83299fb0de52d48b8150495213e62df8b628540d14f06ccad9d27a6",
            "bytes": 71
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 14501,
          "body": "assert action[\"name\"] == stem and action[\"command\"] == command",
          "span": {
            "blob": "c6325fb9c68645ab6099350017d63d8e020a55cc",
            "sha256": "09dcdc8244e540eddc7edec6952df4f268c4a947b0a5316f6c42cce4b47da02b",
            "bytes": 62
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 14572,
          "body": "assert action[\"cwd\"] == str(gate / \"payload\" / \"sources\")",
          "span": {
            "blob": "8ac802628d67239105eafb5513a0dd9eabba64c4",
            "sha256": "7b581c7f07c1e59835da9daa2f7f95d18bae4cd50a40000fb82170876478ff8d",
            "bytes": 57
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 14638,
          "body": "assert action[\"status\"] == \"passed\" and action[\"exit_code\"] == 0",
          "span": {
            "blob": "52686eff7a7bd4a2e5fcbd43d6b4a0d215da5772",
            "sha256": "58ef5ea196a08206333f15b54b07b80b9a8333c06f1cdbb8271c8bded6745146",
            "bytes": 64
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 14711,
          "body": "assert action[\"wall_timeout\"] is False",
          "span": {
            "blob": "e1e60c75ed3d3fb36c9cd6dbc529c7205778664f",
            "sha256": "ee9be8f634590fea1a09a3073d908b6e32f218c6aa734a41229c57eb00e9d630",
            "bytes": 38
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 14758,
          "body": "assert action[\"cpu_limit_seconds\"] == 1200 and action[\"wall_limit_seconds\"] == 1210",
          "span": {
            "blob": "3e92cfa9a27bc8bb837e8aa615852b1d5dedc9c0",
            "sha256": "51eaa9cefa86740a72f967e4629d545dc07d46f8efff3498b816896fca9eed19",
            "bytes": 83
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 14850,
          "body": "assert action[\"address_space_limit_bytes\"] == 8589934592",
          "span": {
            "blob": "5fdac3ffdfb859cd09ad54d8c5b68c9b7db01714",
            "sha256": "e54c385d0cb90bd79ab575ca2cfe7411f5b5d39ee7212a6fdce6793aae588d6e",
            "bytes": 56
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 14915,
          "body": "assert action[\"LEAN_NUM_THREADS\"] == \"1\" and len(action[\"cpu_affinity\"]) == 1",
          "span": {
            "blob": "f99dd37f47a79cffd14e71aba0242cc8d9dd00fc",
            "sha256": "177e82faf22d8d37865d18f3c2449e3073981aea43d53c63e4b21a2049d356bd",
            "bytes": 77
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 15001,
          "body": "assert action[\"cpu_affinity\"] == master[\"preflight_cpu_affinity\"]",
          "span": {
            "blob": "737766267b6a01e86a277a241c69b3aeeba7b893",
            "sha256": "65077f24f9682b7b8bf0506058b70294203f51f0a89d1815194d873168319466",
            "bytes": 65
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 15075,
          "body": "assert action[\"LEAN_PATH\"] == str(gate / \"payload\" / \"lib\")",
          "span": {
            "blob": "6e5948032299f43e2a9a9007c8a83f6b406e76aa",
            "sha256": "f5226851e74044ae3a725c4c1ae9ed11eb37544543cc32944db463a0c408635c",
            "bytes": 59
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 15143,
          "body": "assert action[\"log\"] == str(log) and action[\"log_sha256\"] == digest(log_raw)",
          "span": {
            "blob": "6c5cb5620a4bd4a1913b31ae4cda66dba7f45e54",
            "sha256": "9f25ab88c12a73b23ccf70d5929a76cfcdde98eb1d3455e4fc2f6d43aba897a9",
            "bytes": 76
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 15598,
          "body": "assert found_axioms[\"build\"] == found_axioms[\"endpoint_audit\"]",
          "span": {
            "blob": "fbc96b420026f7873ee931a692945bcbf6c9ae53",
            "sha256": "f35851544b44d4071e7e9d62044f2adce86ca4826ff601732d89a7aee0b504ef",
            "bytes": 62
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 15665,
          "body": "assert target[\"build_axioms\"] == target[\"axioms\"] == found_axioms[\"build\"]",
          "span": {
            "blob": "07d821e4fc63abdf70729c0a38432c9e4c75cd41",
            "sha256": "f7ea6265a93f3dba7248248585f4c4743765612b19bafb82015eb4d23d18239e",
            "bytes": 74
          }
        },
        {
          "role": "collector",
          "function": "validate_complete",
          "start_offset": 15791,
          "body": "assert key not in files",
          "span": {
            "blob": "025f9b35c96e6660405cd80f958c32312029ac10",
            "sha256": "cb42de3c427f0c1fb9de8d11e9787d72dc8e1717606beab915ca6d95a5d7c587",
            "bytes": 23
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 16396,
          "body": "assert len(sys.argv) == 2 and sys.argv[1] in GROUPS",
          "span": {
            "blob": "abfb933ad9d2c297b9aa40f141c8082c5b09c1c3",
            "sha256": "1543c0df99bb3b06ebe84370f04fadc78dfec401facca428e65c98d4408005e2",
            "bytes": 51
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 16476,
          "body": "assert digest(read(Path(__file__))) == os.environ[\"COLLECTOR_SHA256\"]",
          "span": {
            "blob": "d7461af603093a7bb226851144e2226cade0b336",
            "sha256": "239182c06a504b1d7d3149665cc93a3b02b828face88be7a5e3671a5c243a533",
            "bytes": 69
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 16591,
          "body": "assert re.fullmatch(r\"[0-9a-f]{64}\", plan_pin)",
          "span": {
            "blob": "43ff282a094423278145551a50bdaf8380fef566",
            "sha256": "d884467d1aacb627e6dd729aea6735e902d319026f5b2a55a875784f4621cd9a",
            "bytes": 46
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 16726,
          "body": "assert run_id.isdigit() and attempt.isdigit()",
          "span": {
            "blob": "29fc44b018425a036c77e7f04229b6b14537879b",
            "sha256": "2e08ffef9619af75c2b9acb70fa94e8711a98eea7465646862a8c336a22498ea",
            "bytes": 45
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 17049,
          "body": "assert ROOT == repo / \"research/ci/2fda_actual196_eleven_core27\"",
          "span": {
            "blob": "6758de2fa542dc935b719086c8ae53321a885816",
            "sha256": "b27bbe4c73774bfacca4bacbe11d4fea0416f32730634bbb01d52cc3945edec6",
            "bytes": 64
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 17168,
          "body": "assert digest(wrapper_raw) == os.environ[\"HOSTED_PINS_SHA256\"]",
          "span": {
            "blob": "7c3d6479746279cdafb0d6a380669eea8ddaaf9f",
            "sha256": "fa264b97b5a3620e21b32918fee42cd5992b9ae59f10060f4229ad1da0bf4d45",
            "bytes": 62
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 17273,
          "body": "assert wrapper[\"branch\"] == os.environ[\"GITHUB_REF_NAME\"]",
          "span": {
            "blob": "6d7e1d3213b4147f757c3015c5d40ca3b3c8ce0a",
            "sha256": "154d7ead6b96f2e508cb16c6e1e40e8998beccd56450e81a9b3df38e2a982354",
            "bytes": 57
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 17335,
          "body": "assert wrapper[\"collector_sha256\"] == os.environ[\"COLLECTOR_SHA256\"]",
          "span": {
            "blob": "be00bf576d6b20b38275a6f7af85b1166d0441c5",
            "sha256": "dae10b72e1bd652ceab8dfde7f3c6d21413fc00ba75958c82aa659a5a2a29518",
            "bytes": 68
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 17408,
          "body": "assert wrapper[\"groups\"] == {k: list(v) for k, v in GROUPS.items()}",
          "span": {
            "blob": "55e3c1ca59dad58719d096fa70c2c7fed9942320",
            "sha256": "fc9cd6ac42832366fe7044221049e5fb0f9052fd2b179655953cc9a36a8c549b",
            "bytes": 67
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 17524,
          "body": "assert prefix.parts[:2] == (\"reports\", \"research\")",
          "span": {
            "blob": "fc4efcb0b9d33e5fa4081cee2fb1e883a962c21c",
            "sha256": "4c3c91d58a700a45be2836c0eb11fa583a94e0cd0ad597d1bcec3a99da36ff0a",
            "bytes": 50
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 17656,
          "body": "assert os.environ[\"REPORT_RELATIVE_PATH\"] == report_relative",
          "span": {
            "blob": "2e78bc3ec98da9267fe5046752ea66e54cdf78a1",
            "sha256": "9aa9d582e3944971c5df9e3940577e08887d95175c7f10d93073d73d0171aed9",
            "bytes": 60
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 17768,
          "body": "assert not destination.exists() and not destination.is_symlink()",
          "span": {
            "blob": "00dd99bac74a6d1005a52efc0d2751ce11bce9af",
            "sha256": "9857e73aca8e5896ca4566d7be162aabe3315850245909752821e755ce36ced4",
            "bytes": 64
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 17837,
          "body": "assert not destination.is_relative_to(host)",
          "span": {
            "blob": "b9e0084f763d1633dde519e0adb2a16a9fe14489",
            "sha256": "ce8962c8deac886e8766410eae33f6ba2885586b009a0c10a5bc4f80196ffb4e",
            "bytes": 43
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 22038,
          "body": "assert len(plan[\"modules\"]) == 189",
          "span": {
            "blob": "845361479d486108935be062b135f5863cb57503",
            "sha256": "52ba966d016730890252347cc82a3d12f245ac239a8ed95535eca52ef78733f3",
            "bytes": 34
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 22280,
          "body": "assert len(accepted_payload_paths) == 378",
          "span": {
            "blob": "779efd5e9aad322cd7c6298a207605a29b4716ce",
            "sha256": "081c45e533a6cd93ec4a9c3bec972638805f13a1b02665930f54c965768c78f7",
            "bytes": 41
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 22613,
          "body": "assert gate.is_dir() and not gate.is_symlink()",
          "span": {
            "blob": "e097b6db0456b5e053255f91d32d0370822c4190",
            "sha256": "cbf494f4a9eca1d6b93f1e406feb8deb408725056787db59d7e5180594567b65",
            "bytes": 46
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 24419,
          "body": "assert gate_inventory[rel][\"sha256\"] == wanted",
          "span": {
            "blob": "06b8eee44a38ec93f34ac5afb26c7afcc97a3258",
            "sha256": "50aaec700fcf5aece8a9770e8ec58d2317c5261b4e3c4885e05780c2ebc35643",
            "bytes": 46
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26254,
          "body": "assert master[\"group\"] == group and master[\"source_plan_sha256\"] == plan_pin",
          "span": {
            "blob": "de3462d1b6bda178dea7ca06fc0999a588646570",
            "sha256": "1d202b32f450fb48f14705743d3e7be7b1ace0e3f5960160666987ebfd20433c",
            "bytes": 76
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26343,
          "body": "assert master[\"controller_sha256\"] == plan[\"controller_sha256\"]",
          "span": {
            "blob": "2e684ca055a34e135a309e135f89844c87ed4ec5",
            "sha256": "c6fa40b2f3c83353f7b983206e5f6752d08acf95efb8e7ebb25e4535d1eea405",
            "bytes": 63
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26419,
          "body": "assert master[\"strict_utility_sha256\"] == UTILITY_SHA256",
          "span": {
            "blob": "3d344d2b599e50db8b400b04b040f3388ef41572",
            "sha256": "5e68262f5b0d7d8ccd761d01084c51f6df02e545d66fed48a7611d786b6b5908",
            "bytes": 56
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26488,
          "body": "assert master[\"registry_sha256\"] == plan[\"registry_sha256\"]",
          "span": {
            "blob": "604d2ab796cd339fdc2b02dd471b1a8ea393fa90",
            "sha256": "a07d0a7b6efefb579b02e0f984307ddb3c0ca36fe05c8b3df252702bba97c90b",
            "bytes": 59
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26560,
          "body": "assert master[\"compiler_sha256\"] == COMPILER_SHA256",
          "span": {
            "blob": "03f748ba7a1754a0b93ed3f353de0dad14407382",
            "sha256": "b7b4bf0110ebb4b00f524872adb5c75769973d8af111deff465e17946d712d6a",
            "bytes": 51
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26624,
          "body": "assert master[\"checker_sha256\"] == CHECKER_SHA256",
          "span": {
            "blob": "0e25c6ec966a71f8c0a0e2a1c3400251aff11f88",
            "sha256": "fda999dca6111b869d0abb7792cd10975bc0479d0e85e35fffe4924ca66df0bd",
            "bytes": 49
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26686,
          "body": "assert master[\"checker_commit\"] == CHECKER_COMMIT",
          "span": {
            "blob": "ba1efdcdf6f48644e7d8e581ca00478ac1475903",
            "sha256": "f8b79e029dc3d1466fa5794ce27422cf2f973a28b87ed42a4fa3f791e573a7f6",
            "bytes": 49
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26748,
          "body": "assert master[\"strict_limits\"] == LIMITS and master[\"accepted_input_count\"] == 189",
          "span": {
            "blob": "85d024187df6cb1b712c76a6561d1005bae6944f",
            "sha256": "afa22babf9911a0edf10830f525e59a5c7a1218f9e30b2312b7dee5b3c4a72ce",
            "bytes": 82
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26843,
          "body": "assert master[\"existing_modules_recompiled\"] is False",
          "span": {
            "blob": "43ec0227ffae5cdb066ef269409ef9b09b0f5605",
            "sha256": "59b9b0cb72526946419f68ea2fcbca83c698206b0858acf3b08fbd46e8a0ee00",
            "bytes": 53
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26909,
          "body": "assert master[\"existing_modules_replayed\"] is False",
          "span": {
            "blob": "b854ff3d853d43c3f2409aa1e80b563e565ac9ae",
            "sha256": "c5701d0701d501851f2af8f05809992262e68c9687793c3bfb3cb0198407d524",
            "bytes": 51
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 26973,
          "body": "assert master[\"census_or_solver_invocations\"] == 0",
          "span": {
            "blob": "41db8d9fc5f6fcd6e07949cfb98b89e35269bef2",
            "sha256": "b012a78c16c185bdc5cd4a6c77e1b7b7a11b0f1bfff3c56c0482f7aba362e676",
            "bytes": 50
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 27036,
          "body": "assert master[\"all189_inputs_bound_to_root_registry\"] is True",
          "span": {
            "blob": "5cc054ea80127cb441030f0b4ed58af5fd012594",
            "sha256": "b4e8b18981c5e55ddd55d70ed2f382e29115bc80d515eee1bbbba2e4cb22974b",
            "bytes": 61
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 27110,
          "body": "assert master[\"all378_readonly_inputs_verified\"] is True",
          "span": {
            "blob": "6463fc38e3daed5e43b18bfcf0e373f137732521",
            "sha256": "0ed3e8dd69a8dede021aa17cbab754f52d501263e7462b6be8726f2ed5580c73",
            "bytes": 56
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 27179,
          "body": "assert master[\"target_order\"] == plan[\"target_order\"]",
          "span": {
            "blob": "81c581bcfe63d6410f1ae74a556be99bdbf6e2b6",
            "sha256": "b9939ad78a3609865d7862fc38b1bc49d76a08d1f3dd344975ab0c3de8ca1f96",
            "bytes": 53
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 27245,
          "body": "assert len(master[\"preflight_cpu_affinity\"]) == 1",
          "span": {
            "blob": "8c0252ca6b1a726589fffb98e441956aa3914e89",
            "sha256": "c295dfe4b8e6d2f5f9c910b586af755bd777cb4ffa9365cb7ed5f9f0f065c195",
            "bytes": 49
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 27511,
          "body": "assert gate_inventory[rel][\"sha256\"] == pair[kind][\"payload\"][\"sha256\"]",
          "span": {
            "blob": "0e5d5aa313be1c2408d105e0fbe68e1c9e4cccfc",
            "sha256": "d21874f18dc5e6cbd78ecc2250cd8cf18f839b9b7875620ce51ad7ea7bf750c6",
            "bytes": 71
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 27644,
          "body": "assert isinstance(listed, list) and listed == plan[\"target_order\"][:len(listed)]",
          "span": {
            "blob": "5f1647a9bd73e42517d48246e05b4489add32dda",
            "sha256": "4cd6f1767e288cb8b238dd652bea2ecb82918ce0e0118730f8bbf4cb399504b9",
            "bytes": 80
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 28838,
          "body": "assert hash_file(path)[\"sha256\"] == digest(data)",
          "span": {
            "blob": "0c4c564245bf46876dce3e1396ea0ee16de3bd7a",
            "sha256": "a7fde22ae49427892d66e715e3a3980b83e8fd4f66ad10e66314ee4ac0bbc56b",
            "bytes": 48
          }
        },
        {
          "role": "collector",
          "function": "main",
          "start_offset": 30063,
          "body": "assert label in context_files",
          "span": {
            "blob": "1d107aadea3f56e7aed2c1e6e0c567926566fb2f",
            "sha256": "ebe8722a7012bf42be8f899e2112508b589c15b78ebed74a643f52d1c86f8d5d",
            "bytes": 29
          }
        },
        {
          "role": "bootstrap",
          "function": "safe",
          "start_offset": 1039,
          "body": "assert value and not p.is_absolute() and \"..\" not in p.parts and \"\\\\\" not in value",
          "span": {
            "blob": "3bc2d821d87a5244bdb534a95cddd95740d83ea8",
            "sha256": "4d5e926429d4e763bfc1e29d7c6dcb604c55f21ff7cd04a2a2e49d1e81fc603e",
            "bytes": 82
          }
        },
        {
          "role": "bootstrap",
          "function": "safe",
          "start_offset": 1126,
          "body": "assert p.as_posix()==value",
          "span": {
            "blob": "2d93697cbe138de4c1ea0dbee27ddf1cfe285a33",
            "sha256": "8f59306556e75400756e5daa650dd032b0b8fdc4c0b7b6ddfea693577d7eee96",
            "bytes": 26
          }
        },
        {
          "role": "bootstrap",
          "function": "import_pinned",
          "start_offset": 1455,
          "body": "assert sha(path)==wanted",
          "span": {
            "blob": "8401eec1f9b29d986257c67224351b8bd2658d18",
            "sha256": "316f85bbf9cf53c8d32b4d2661de3e9ead44db1fefc32fbdff843e63b3c11076",
            "bytes": 24
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 2002,
          "body": "assert manifest_name not in pins[\"controls\"]",
          "span": {
            "blob": "090bf9d7378c3a662a79143a0274b7ec2c06a0d9",
            "sha256": "bc489aea5eed92b495ec4cb526b74a4f808c7f131dda4f7c2abb57c0886178ab",
            "bytes": 44
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 2051,
          "body": "assert wanted[\"bytes\"]==3288581 and len(wanted[\"sha256\"])==64",
          "span": {
            "blob": "de6900f2c6de0218e25ec7caa1f469682ecd155a",
            "sha256": "94b589a22fbc46dca2d2eaebf398e00098a91d038766100c1d696f38dcc49f9f",
            "bytes": 61
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 2117,
          "body": "assert transport_pin=={k:pins[\"controls\"][transport_name][k] for k in (\"blob\",\"sha256\",\"bytes\")}",
          "span": {
            "blob": "830dc8dbd835ffdef5b97bd3d2ba76040517ca93",
            "sha256": "f7e4467d72149da4d88979adc00f7d1121487365231444586a9cfd623bcdaf00",
            "bytes": 96
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 2290,
          "body": "assert name in pins[\"controls\"]",
          "span": {
            "blob": "8c3a976c831ae04754a6ac45c805d196e4b52de7",
            "sha256": "23b3ffcfbb1a8b760ac5133d74dc7c1ee1bc48503d90fec9ae53cc534f96e7d2",
            "bytes": 31
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 2330,
          "body": "assert pin=={k:pins[\"controls\"][name][k] for k in (\"blob\",\"sha256\",\"bytes\")}",
          "span": {
            "blob": "4ac31d104acb200fec71a9d3d2192e3f0bfccccb",
            "sha256": "3dc32d90ac6a492e9b02a3b057da6fda0fbc68cdd528ab8efa2149b4bd88c3ce",
            "bytes": 76
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 2443,
          "body": "assert stat.S_ISREG(before.st_mode) and not path.is_symlink()",
          "span": {
            "blob": "3bfc02be65b8812cc6698513383f0cc01d715d53",
            "sha256": "3ee30c093214596b64c12c714ec84171dec814487846dac0dfa05e26b9dd3836",
            "bytes": 61
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 2513,
          "body": "assert stat.S_IMODE(before.st_mode)==0o444 and before.st_nlink==1",
          "span": {
            "blob": "9923ba18c0a57ba5d6f6a32dff24a4002f54c9b6",
            "sha256": "3dddbe26b9fd12f0d9c7a5afae61512ba4491a33f6fa5aa3b8603cc2551d4990",
            "bytes": 65
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 2637,
          "body": "assert (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_mode)==(",
          "span": {
            "blob": "df8fda05283b02dded6c648fc0eb36db9cd088ee",
            "sha256": "20afde33e73776a38c1821fb1b5a484c2e4bf3bf0308b403d32b948ee8157c2e",
            "bytes": 88
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 2819,
          "body": "assert len(data)==pin[\"bytes\"] and hashlib.sha256(data).hexdigest()==pin[\"sha256\"]",
          "span": {
            "blob": "966f92d2a63cfe814818795d8a79b90d46b80890",
            "sha256": "35ee68a832bb47655af1fa39583ee67b9af170ed25f082c5b18d50cd91c0a638",
            "bytes": 82
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 2910,
          "body": "assert hashlib.sha1(b\"blob \"+str(len(data)).encode()+b\"\\0\"+data).hexdigest()==pin[\"blob\"]",
          "span": {
            "blob": "9c45e207ea37a112c851ab285a20fa3c8674504a",
            "sha256": "7c5e3c8b22d98ec5b5ef0d0bc4e11c7bad05068cca46ad471cb8b86a13b9c001",
            "bytes": 89
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 3008,
          "body": "assert plan[\"control_hashes\"][name]==pin[\"sha256\"]",
          "span": {
            "blob": "d27b1cc764375e06e86c1087ad33b286545f222c",
            "sha256": "187e701c879c8a0308dc26678abeafca14158fb33e3fa096b968c23a906b34cd",
            "bytes": 50
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 3187,
          "body": "assert transport[\"schema\"]==\"p196.fixed189.bounded-complete-UTF8-control-transport.v1\"",
          "span": {
            "blob": "5d0c9e6d520c0ff69a18d47224ffeab350a6a0fd",
            "sha256": "65f61d07d653b7e1faf35bc33fe962d03dcb6f0d3554586844b09f66b15710c5",
            "bytes": 86
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 3278,
          "body": "assert transport[\"role\"]==\"current189_complete_manifest\" and transport[\"logical\"]==wanted",
          "span": {
            "blob": "3f2ae77a3b351e2fe04a90a6fe18391a2c6cf18d",
            "sha256": "23f240800665d3175723f1f4cc7bc59b6aeb7b394ffc036f4ba75534b632c566",
            "bytes": 89
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 3372,
          "body": "assert transport[\"storage\"]==\"TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB\"",
          "span": {
            "blob": "379cafc9db619efe390f83818642be78d866bf66",
            "sha256": "16daf4b22de2b0c7bff0d2ba15bd90671e71dacf619ae5c7ded3d1bd888ce1c2",
            "bytes": 71
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 3448,
          "body": "assert transport[\"encoding\"]==\"UTF8_LITERAL_TEXT\" and transport[\"no_member_decodes\"] is True",
          "span": {
            "blob": "0f36b7df1350916bc4514826f0521e8340b63960",
            "sha256": "06ab6f59a22a8d26d511206b35dd8725fd6cf19d9fa2411aadee0db0853dba93",
            "bytes": 92
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 3545,
          "body": "assert type(transport[\"parts\"]) is list and len(transport[\"parts\"])==3",
          "span": {
            "blob": "f1f03096c7e21002a2a8d6fd48eb639197ede46c",
            "sha256": "8d76daec2b708d8a68daf2f80209e513f7e1af341a78dc3e04b234977b0902f2",
            "bytes": 70
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 3736,
          "body": "assert type(item[\"index\"]) is int and item[\"index\"]==index",
          "span": {
            "blob": "22a4330ab4ca6ccca18f5c812e0f5ec7a6c02396",
            "sha256": "052b080a52d08a05660b3e24530473a6bbe90c809a70ad881b332baa4395cfdd",
            "bytes": 58
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 3803,
          "body": "assert item[\"start_utf16\"]==end_utf16 and item[\"end_utf16\"]>end_utf16",
          "span": {
            "blob": "004acd68f25b365fce115937d45db91b6ca1626d",
            "sha256": "399a23a5f9a595940cfeb3ea6532e88bc36910bf6451698b440b0908b5d6d5cc",
            "bytes": 69
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 4010,
          "body": "assert 0<len(data)<=transport[\"maximum_part_bytes\"]==1200000",
          "span": {
            "blob": "515b2f93cd36c5ca7c147843f90170426714920e",
            "sha256": "048c6db6dec1a306087fc71e81e85c14e07edad1e56638999bb670d9964df261",
            "bytes": 60
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 4079,
          "body": "assert len(data.decode(\"utf-8\").encode(\"utf-16-le\"))//2==item[\"end_utf16\"]-end_utf16",
          "span": {
            "blob": "5b7418ff04f57c8a1e9104368d597542fbc8fdbf",
            "sha256": "69012982603e1f427b2c6ac601c39b85e8854da627f1f633a2dcccf5b5f8f08a",
            "bytes": 84
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 4278,
          "body": "assert len(raw)==wanted[\"bytes\"] and hashlib.sha256(raw).hexdigest()==wanted[\"sha256\"]",
          "span": {
            "blob": "f88e0ab87cd4fec1dfbdfa32cf1bb58d961e0ec5",
            "sha256": "47fa379ac59e0c1d513cb02316d63144f4a6a20c721232292781908a1a89c3f7",
            "bytes": 86
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 4369,
          "body": "assert hashlib.sha1(b\"blob \"+str(len(raw)).encode()+b\"\\0\"+raw).hexdigest()==wanted[\"blob\"]",
          "span": {
            "blob": "c7b19fcc001eaf982779c10529be787ef1252cbb",
            "sha256": "120332577fc185eeff90b22401fb07ab1df324fe66e845f56c1117992bc533e4",
            "bytes": 90
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 4493,
          "body": "assert type(manifest) is dict",
          "span": {
            "blob": "90ce985384e37d9148781969976665006465c3f7",
            "sha256": "a35d13afac0ac443899d658df7f2484e0c078a2db6e64fded18f9a8c077f25d7",
            "bytes": 29
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 4527,
          "body": "assert manifest[\"schema\"]==\"p196.actual196-eleven-core189.restoration-manifest.v1\"",
          "span": {
            "blob": "7698f457693397210ff4143058c4d305958f586d",
            "sha256": "3c905a1d5b810e260a5e303c7fe43200b6eccafea15b91817295ac1d128adde5",
            "bytes": 82
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 4614,
          "body": "assert manifest[\"input_pairs\"]==189 and manifest[\"input_members\"]==378",
          "span": {
            "blob": "96aa4bc3b70956374fcdccb17a72e1c728eacc26",
            "sha256": "3def55e1a112962d12ef9351529639a3abe2e3762c685b0ce62797aa3048985d",
            "bytes": 70
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 4689,
          "body": "assert manifest[\"input_raw_bytes\"]==143888946",
          "span": {
            "blob": "c38804d9efe7a5a31b76706ac483f7f6db8c17e4",
            "sha256": "b465fb59ef5851bf6d4c04b8b1aaa0f60e6acc20f94d22d0352b7aee62f553d4",
            "bytes": 45
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 4739,
          "body": "assert plan[\"control_hashes\"][manifest_name]==wanted[\"sha256\"]",
          "span": {
            "blob": "1a14858999af900e0c188284e6a000d6e3896a78",
            "sha256": "0dbc707affc697543cc133aa659db3224737debdea2eec6846e3b5a3a7f25dbc",
            "bytes": 62
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 4840,
          "body": "assert not target.exists() and not target.is_symlink()",
          "span": {
            "blob": "8982755593b22357a873d7b10927b8942650a4d4",
            "sha256": "de84a5aed1bdf3477a3b80649d2c16c79d0c26399880d01d159470bb56d0c38a",
            "bytes": 54
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 5001,
          "body": "assert stat.S_ISREG(current.st_mode) and not target.is_symlink()",
          "span": {
            "blob": "90d9e36dd27c5bd59196cbbd6cb1302dc0f55fd5",
            "sha256": "bcd271ec7dec4309106d8a5bed3bfae127b6963572824da5a28c28ea9c5e6ed7",
            "bytes": 64
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 5070,
          "body": "assert stat.S_IMODE(current.st_mode)==0o444 and current.st_nlink==1",
          "span": {
            "blob": "478adb2cf0ab6bbf87520463032755cbfee4ee21",
            "sha256": "c98bc1c9d6f5bcbff93a2b9884f7d39d81869365bb2d1cbd4c806ebe8f5111d3",
            "bytes": 67
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 5142,
          "body": "assert target.read_bytes()==raw and sha(target)==wanted[\"sha256\"]",
          "span": {
            "blob": "03eb586a0843fcf724e0447d86a38bb0f714a53b",
            "sha256": "9b2e05adb7fbad9e05c3d100a6b08613cbac41d238cb9a8edaea95eb4d893dc8",
            "bytes": 65
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 5212,
          "body": "assert checked_control(transport_name,transport_pin)==transport_raw",
          "span": {
            "blob": "bb0818686350ecab3f68dbee49bde6d16f63027a",
            "sha256": "60a30b1d35a9a2b0e938c48e23554fef92a701eacf1a2e9e157810c988be41cb",
            "bytes": 67
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 5341,
          "body": "assert checked_control(source_controls[index+1],item[\"pin\"])==chunks[index]",
          "span": {
            "blob": "f4540592a477684dc69c8776b3b1ca288ff47c87",
            "sha256": "aa968ce59515421c4e949b8e1dc2408c2afb88fb529d414e09dc6b95b154959f",
            "bytes": 75
          }
        },
        {
          "role": "bootstrap",
          "function": "assemble_restoration_manifest",
          "start_offset": 5513,
          "body": "assert actual==set(pins[\"controls\"])|{manifest_name}",
          "span": {
            "blob": "9de1456d8d18e4f770574f9b15d40c4bcb912931",
            "sha256": "f54185048f81d1044c28dd422d24091cbd4319854cf6cc7bba4b8d7a871fed2f",
            "bytes": 52
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 5881,
          "body": "assert len(sys.argv)==2 and sys.argv[1] in GROUPS",
          "span": {
            "blob": "2e00d1bdb3b04ba4138ec2b9e564fcbcf85cd246",
            "sha256": "46d342b23d944602d6cabfbf044e5b1fb37a79f30c559effa85cd09d5d8cb7f7",
            "bytes": 49
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 5957,
          "body": "assert os.environ[\"GITHUB_REF_NAME\"]==BRANCH and os.environ[\"GITHUB_RUN_ATTEMPT\"]==\"1\"",
          "span": {
            "blob": "29ff50e92df532014b71310f56b85788ac000f21",
            "sha256": "0d6355433782b0d3b8cce54a8ae15c88d29fbef6c75c949b2fe2b6e281e4fb65",
            "bytes": 86
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6048,
          "body": "assert os.environ[\"GITHUB_REPOSITORY\"]==\"taco-jpg/p196-algorithm\"",
          "span": {
            "blob": "86256d1e93f8a7589a929a378dc155214e0af817",
            "sha256": "8bda97fb64c09659e5b5d731198e338cdd3a3b32f0391c31f90473d0df42c428",
            "bytes": 65
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6174,
          "body": "assert ROOT==repo/\"research/ci/2fda_actual196_eleven_core27\"",
          "span": {
            "blob": "3fa3cf2c758d7389d51e6149e94a835a6694b9ad",
            "sha256": "f511ccc2621af413e937ef66257c859360663cedfb012360e8a045dbe02a9e38",
            "bytes": 60
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6277,
          "body": "assert sha(pins_path)==os.environ[\"HOSTED_PINS_SHA256\"]",
          "span": {
            "blob": "7cc8e02faab796347494957d51896f68a9abeca9",
            "sha256": "d9536545fac2c607c79fcfc6ce20866e71c36d34c7fb1ffe0a96d793a001505d",
            "bytes": 55
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6381,
          "body": "assert pins[\"schema\"]==\"p196.hosted-actual196-eleven-core27.wrapper-pins.v1\"",
          "span": {
            "blob": "00eb1754b56376a4f5da03d09bb2dc1358e8a172",
            "sha256": "a2984791592a81d2f33a551a2a35789e8994a11c6576a09ffb3533564dae7441",
            "bytes": 76
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6462,
          "body": "assert pins[\"branch\"]==BRANCH and pins[\"dependency_pairs\"]==189",
          "span": {
            "blob": "61abf612036bc600accca296487a436de96e9c97",
            "sha256": "ceac270b0a34930c9d4f8cbdd5066083673fab508be329805e6b74a7189c9123",
            "bytes": 63
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6530,
          "body": "assert pins[\"groups\"]=={k:list(v) for k,v in GROUPS.items()}",
          "span": {
            "blob": "ab163b773fc6f9e8597ac4276e69b3cf10693600",
            "sha256": "cea6a5578c46ea98956ebedbbd42c1a83cfb09aa9a6eb3436f7e44c1ba46c90d",
            "bytes": 60
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6595,
          "body": "assert pins[\"new_targets\"]==20 and pins[\"endpoint_symbols\"]==200",
          "span": {
            "blob": "78c00672b21ec7fb676813ebfd9ca6e449f29af9",
            "sha256": "a26e512bd54df2a4837d103fe90a642758e72bdff49f56d4b535e67e487b2d77",
            "bytes": 64
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6664,
          "body": "assert pins[\"controller_sha256\"]==CONTROLLER and pins[\"utility_sha256\"]==US",
          "span": {
            "blob": "cef3fb04e0eb77c8ef58f793726abaf2bdc83590",
            "sha256": "a34eff5fff5e57ed6b4497260fe96e4a8ee27ef817cbb9fc293c1f33fe777397",
            "bytes": 75
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6744,
          "body": "assert pins[\"registry_sha256\"]==REGISTRY",
          "span": {
            "blob": "500560d15a308bdfea043f83601159cf86b9cf32",
            "sha256": "9940e15bbcf0266f72942b48ab77e9cfeba5c5f3274e94e0a0c0b042fdda9286",
            "bytes": 40
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6789,
          "body": "assert sha(__file__)==pins[\"bootstrap_sha256\"]",
          "span": {
            "blob": "0f474fff59604ce161d97429f9147300b03d645a",
            "sha256": "5c859c715534ac191f4abf828fb4d92c120a733b3111857a1cc0874e157f2fa7",
            "bytes": 46
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6840,
          "body": "assert sha(ROOT/\"hydrate_actual196_history189.py\")==pins[\"hydrator_sha256\"]",
          "span": {
            "blob": "2f8898c6c55809b742197a709cafaf2d5a24c581",
            "sha256": "07674b594073ef5bed22d1f96e28406a0b2c25bd8d124fa88f6800b9916b7076",
            "bytes": 75
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6920,
          "body": "assert sha(ROOT/\"collect.py\")==pins[\"collector_sha256\"]",
          "span": {
            "blob": "f1b67b6fb93b9f9537d69b60a41c7d06a9874356",
            "sha256": "b38f880f0a841dd077b08d90b6bc7daadd6e80f76909b6921956c48c5338b5a2",
            "bytes": 55
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 6980,
          "body": "assert os.environ[\"PINS_SHA256\"]==pins[\"plans\"][group][\"sha256\"]",
          "span": {
            "blob": "ec45a535765b5e1ebd4669be0d9217be7da110ec",
            "sha256": "91dbb77d15b4e63666bc25b19fe46f54587193dfc91d03a6ba9704e279847e07",
            "bytes": 64
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 7095,
          "body": "assert report_prefix.parts[:2]==(\"reports\",\"research\")",
          "span": {
            "blob": "ebfc421bbaa4e620f4f2f2bba9935babbe048653",
            "sha256": "563f566736c2ae619b0bb31591ef217e1fa8622db64dd3e5fd41ca045d74750f",
            "bytes": 54
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 7274,
          "body": "assert os.environ[\"REPORT_RELATIVE_PATH\"]==report_relative",
          "span": {
            "blob": "5634f0be61cf472f1a6bbeaf6c7228c406c3e612",
            "sha256": "0ce114c4ba12f4748582ec1d5dbf55d61ce92c12a407dbb19fdcac92d8915f90",
            "bytes": 58
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 7426,
          "body": "assert not host.is_relative_to(Path(\"/dev/shm\"))",
          "span": {
            "blob": "f05eda5d0c0996288d990f94e84e93e117ff7b15",
            "sha256": "766764198c6be1c97c550585599cb9a088160dcb8ab4f011ae69d40a2e156664",
            "bytes": 48
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 7479,
          "body": "assert not host.exists() and not host.is_symlink()",
          "span": {
            "blob": "1a00fdd773270803a9be7ebd6b09183a2d66689c",
            "sha256": "3941b966b0c584bcdc68f6b23c3d23edea0a5747c7a4560e4dca44c657a5fdc4",
            "bytes": 50
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 7534,
          "body": "assert shutil.disk_usage(host.parent).free>=MIN_INITIAL_FREE",
          "span": {
            "blob": "fcac403f5781d083ec0aecae2b6040e4f6c5a10a",
            "sha256": "76c50b4c356928085ba7c3b75cd19a1ac09c7321a9da482e52404400462a91b4",
            "bytes": 60
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 8662,
          "body": "assert actual==set(pins[\"controls\"])",
          "span": {
            "blob": "284f7409f1f1a85e2bd3c602ad59ae337af3dd39",
            "sha256": "77498924d1b544b2a452fa4432d25ec4ef73c514c41048bc41d376449c3d04e0",
            "bytes": 36
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 8826,
          "body": "assert original.is_file() and not original.is_symlink()",
          "span": {
            "blob": "c2d0f3cc889789f47b256e8eb224720d1cfca274",
            "sha256": "a1b25bb4d1c6d5fb9588639795741d3013532d8a95e5cd3746890c0303d01e0e",
            "bytes": 55
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 8933,
          "body": "assert len(data)==binding[\"bytes\"] and hashlib.sha256(data).hexdigest()==binding[\"sha256\"]",
          "span": {
            "blob": "d76e98c0a56482ac8f9895449b06aa2ba874d1c4",
            "sha256": "75c8f177f60c8b9658809eb958ffd55bf3f4476899b3a98ca4a7ab89126215f9",
            "bytes": 90
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 9116,
          "body": "assert not target.exists() and not target.is_symlink()",
          "span": {
            "blob": "8982755593b22357a873d7b10927b8942650a4d4",
            "sha256": "de84a5aed1bdf3477a3b80649d2c16c79d0c26399880d01d159470bb56d0c38a",
            "bytes": 54
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 9269,
          "body": "assert target.stat().st_nlink==1 and stat.S_IMODE(target.stat().st_mode)==0o444",
          "span": {
            "blob": "51384d56997831f2c00eabeb3fd1d71d7fe24af3",
            "sha256": "a060a9859739911e31d19c7e9eb3ae6e048e0945fd259d76b0b2225aa9e55058",
            "bytes": 79
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 9361,
          "body": "assert sha(target)==binding[\"sha256\"]",
          "span": {
            "blob": "7465d48a724ec5591be757234f293bd037db26c3",
            "sha256": "96f579c9a8622563b38d574da0f6f01844ae3763151c26e02c24c3a7176f8126",
            "bytes": 37
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 9407,
          "body": "assert sha(controls/\"strict_registry_gate.py\")==CONTROLLER",
          "span": {
            "blob": "d81faed5251a28e4c4ca93c7784bd58784069968",
            "sha256": "8cdde46e1856de209ec7d82927645af418b2f4f0ae89cb20303c508a1bdd3405",
            "bytes": 58
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 9474,
          "body": "assert sha(controls/\"utility.py\")==US",
          "span": {
            "blob": "d330db4d159ab1155c65fc5295b300c8bc5aa32a",
            "sha256": "117d43db55b8d6572ee2513b4a4e9b82750434ffd8b5aa23140afff4d324d0b0",
            "bytes": 37
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 9520,
          "body": "assert sha(controls/\"ACCEPTED_PAIR_REGISTRY.json\")==REGISTRY",
          "span": {
            "blob": "974c343809a2e7fa596deedc8f42d1e4b4e7f93b",
            "sha256": "f199b4d83b381530e37d4e0a946fa05dc66f2287a98785fce547de878d747a81",
            "bytes": 60
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 9700,
          "body": "assert sha(pp)==pins[\"plans\"][key][\"sha256\"]",
          "span": {
            "blob": "93f04d82f1388653f1e31ad293406e76f962a266",
            "sha256": "ebc886d505f2f5e31cd694c708cad0fb5b341d270abe1ea49c4084907b17c18c",
            "bytes": 44
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 9799,
          "body": "assert p[\"group\"]==key and len(p[\"modules\"])==189",
          "span": {
            "blob": "1277da386ce66e93930a869c49863da39661be00",
            "sha256": "f14b70cab43971a325e691683a958630e9aaf187d6549c0813cadcbb7e9994a3",
            "bytes": 49
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 9861,
          "body": "assert len(p[\"target_order\"])==len(p[\"targets\"])==count[0]",
          "span": {
            "blob": "e86f428119fbdfa7822a538abc7e3fabc5108a7d",
            "sha256": "e89248acc251839bb7b00a77e8f2c7c110da3bc3a0dd619f90b5c7ec4ad44a45",
            "bytes": 58
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 9932,
          "body": "assert sum(len(t[\"endpoints\"]) for t in p[\"targets\"].values())==count[1]",
          "span": {
            "blob": "92047b95c3be7b089e08de603166638898abcc5f",
            "sha256": "0e127ae19dfa1d3f3acc71a0d31f5582f18a7ad5cb0748adf65c3f889171780b",
            "bytes": 72
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 10017,
          "body": "assert not names.intersection(p[\"targets\"]);names.update(p[\"targets\"])",
          "span": {
            "blob": "631e6a888fae6107872647591c6a86d44f7e2afc",
            "sha256": "591570762fbab3a1d61514414231780dd1bb10ed43392996a0bc24573d5808c8",
            "bytes": 70
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 10096,
          "body": "assert len(names)==20",
          "span": {
            "blob": "98d693d19705c49a34e17c824e8724dd6bda91cb",
            "sha256": "a488dc37ebc1ec07934a77d999647f22e6cb4ab19c876fe2499089765ce2a1eb",
            "bytes": 21
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 10590,
          "body": "assert mock_binding=={k:pins[\"controls\"][mock_name][k] for k in (\"blob\",\"sha256\",\"bytes\")}",
          "span": {
            "blob": "275b0bc9443b44e8c67c9257c948daf4bca514fa",
            "sha256": "1033314bb0b23456360979a2490810537e810e2079b6e157ca5ae448f8ea587d",
            "bytes": 90
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 10689,
          "body": "assert plan[\"control_hashes\"][mock_name]==mock_binding[\"sha256\"]",
          "span": {
            "blob": "d85d31f8279de71399847d85b3354fb4ebd7dcac",
            "sha256": "430e05da9118bff64bf5a239c28c5d41540bb66239acafa3fbab27660786348e",
            "bytes": 64
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 10864,
          "body": "assert pins[\"restoration_helper\"]=={k:pins[\"controls\"][\"hydrate_actual196_history189.py\"][k]",
          "span": {
            "blob": "9204178d88ba686ed1eea9b1cb81512b1eb6a818",
            "sha256": "0704d21cbccbf494345c9cd274862181f15502193a8db489f069f36ec71dd019",
            "bytes": 92
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 11045,
          "body": "assert sha(mock_hydrator)==pins[\"hydrator_sha256\"]",
          "span": {
            "blob": "03baa58fd879bcc5db07f95b8e48bf1c0389241c",
            "sha256": "48c675406125e9d33bfc471c72b0b36afabaf180f54c4713b3006de6138dd0ab",
            "bytes": 50
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 11455,
          "body": "assert mock_result==pins[\"downloader_mock_contract\"][\"required_result\"]",
          "span": {
            "blob": "2572151773c55852be8fe2b6766e353769943af4",
            "sha256": "a4b5d292a99a8892a4ed9ab04bd1f80c2caa2d999a8a0fcea4443d2e582274cd",
            "bytes": 71
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 11535,
          "body": "assert mock_result[\"actual_helper\"]==pins[\"restoration_helper\"]",
          "span": {
            "blob": "ce4da41834ba5911c03dacec88481e7e04170309",
            "sha256": "7fd632e7ffa85f08d59d17ef20fd15ccf26fbe1b785fd895568926aa6012de5c",
            "bytes": 63
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 11695,
          "body": "assert sha(mock_path)==mock_binding[\"sha256\"]",
          "span": {
            "blob": "05ba11ff8cd971bf720521f931f42b0bf18dcb40",
            "sha256": "da7a256bbe9a864a87903cb31057587b07491bd9530370b6c8fe1fcb7e969cc4",
            "bytes": 45
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 11749,
          "body": "assert sha(mock_hydrator)==pins[\"hydrator_sha256\"]",
          "span": {
            "blob": "03baa58fd879bcc5db07f95b8e48bf1c0389241c",
            "sha256": "48c675406125e9d33bfc471c72b0b36afabaf180f54c4713b3006de6138dd0ab",
            "bytes": 50
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 11808,
          "body": "assert sha(ROOT/\"hydrate_actual196_history189.py\")==pins[\"hydrator_sha256\"]",
          "span": {
            "blob": "2f8898c6c55809b742197a709cafaf2d5a24c581",
            "sha256": "07674b594073ef5bed22d1f96e28406a0b2c25bd8d124fa88f6800b9916b7076",
            "bytes": 75
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 11892,
          "body": "assert sha(controls/\"actual196_history189_manifest.json\")==pins[\"restoration_manifest\"][\"sha256\"]",
          "span": {
            "blob": "2fc37817383cdb0c135d449ab4facdc4807492fe",
            "sha256": "358544063f8fe44f87d85f3beac100d94b55e5d66e35d7aebe687ec40cf1543d",
            "bytes": 97
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 12235,
          "body": "assert result[\"dependency_pairs\"]==189",
          "span": {
            "blob": "367b6364bb1e3ef3b5a2d30cad9a8108205aab97",
            "sha256": "6c0bc7a0f28348aec2e3b475d4234472b2c89fa4b00ed0e34be732d230441557",
            "bytes": 38
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 12282,
          "body": "assert len(result[\"members\"])==result[\"member_count\"]==378",
          "span": {
            "blob": "11005cf727411d8c3f920ba3e3be038de17d5f3c",
            "sha256": "c943723152d550159b8bc732d13eb996a197d1a194abf4a1e9be415d2bb6befe",
            "bytes": 58
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 12349,
          "body": "assert result[\"raw_member_bytes\"]==143888946",
          "span": {
            "blob": "e96a0d1f025e990b3f5c235be9db3d9011f0865f",
            "sha256": "735064b2002cba280f9e708bbaf4df143074f0e7c92ee0f5f7d032936df0bed5",
            "bytes": 44
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 12402,
          "body": "assert result[\"manifest_sha256\"]==pins[\"restoration_manifest\"][\"sha256\"]",
          "span": {
            "blob": "11554fa752bd0d10ceee902e3948bf52e015dc29",
            "sha256": "81d25d785c93c795a772cbe8ac01ef8f436192b2b74d9e5c85ea5cd0e0334ce2",
            "bytes": 72
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 12483,
          "body": "assert result[\"registry_sha256\"]==REGISTRY",
          "span": {
            "blob": "c419106c047db745d3af21244e8fec37a2dd682e",
            "sha256": "e754e1e2298232323c72bdfa411ceb88ae39ca3256d37d7e7980c7d9d3199fed",
            "bytes": 42
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 12534,
          "body": "assert result[\"proof_invocations\"]==result[\"accepted_proof_rebuilds\"]==0",
          "span": {
            "blob": "576ff1dd883cc46129e939608d5c1de318402562",
            "sha256": "33342abb5fd4bcb7c7624c8d7fdf71fb6c24e9031276422bed8821b6824b454d",
            "bytes": 72
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 12615,
          "body": "assert result[\"transport_policy\"]==\"SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_OR_MALFORMED_SUCCESSFUL_ENVELOPE\"",
          "span": {
            "blob": "fc2e685b410ac4653efc7b74986806410ac2295c",
            "sha256": "3ce66ba37f2cfd96d95e7e1cf84793975d49ec2b54201353483c87d601026b81",
            "bytes": 114
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 12738,
          "body": "assert result[\"transport_retry_elapsed_budget_seconds\"]==300 and result[\"transport_maximum_retries\"]==3",
          "span": {
            "blob": "1f96d647c400b805a9f117d5048ac876866d1cb6",
            "sha256": "9eb1b97fe539992766b7bf7a10d038bafe963fcd4bdc7add83377cb11c9fda7a",
            "bytes": 103
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 12850,
          "body": "assert type(result[\"transport_retries_started\"]) is int and 0<=result[\"transport_retries_started\"]<=3",
          "span": {
            "blob": "e67ac4775261f68c0b6ac443190080efb3a925fb",
            "sha256": "267dc2135697f71545e90bce8460d39eb06a6d2b1441cbb700ce6e59eae26824",
            "bytes": 101
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 12960,
          "body": "assert type(result[\"transport_diagnostics\"]) is list and len(result[\"transport_diagnostics\"])<=4",
          "span": {
            "blob": "c34dc2fc8e3c103333eeb1c850cb5dffa7514fee",
            "sha256": "4829427da59db2e746e51c7bc4c895a202089a8c987ddc60abd6b462cbf8a4f7",
            "bytes": 96
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 14073,
          "body": "assert sha(compiler)==CS",
          "span": {
            "blob": "5b100a72dcb74de584f8dadb772192dac278e7c7",
            "sha256": "0a7026b20b965bc2fac8eb799c91bca1ebd39657823873da4ef815bd258f9afe",
            "bytes": 24
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 14209,
          "body": "assert not checker_root.exists()",
          "span": {
            "blob": "07c2f4cbbd5617bb8b4d28b5eabc91c04caf0b7a",
            "sha256": "21f442cd3693281ed36db22931fb17a63094f1b2be3d1f1f82704a04551372e8",
            "bytes": 32
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 14608,
          "body": "assert action[\"status\"]==\"passed\"",
          "span": {
            "blob": "8c30db7e90e998930a420446c59169419bf64c8b",
            "sha256": "0197718c922068f69205051898c07fbb4011335001e6449d50ffb6d9443908d5",
            "bytes": 33
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 14650,
          "body": "assert query([\"git\",\"rev-parse\",\"HEAD\"],checker_root)==KC",
          "span": {
            "blob": "6048f335b65c0609302ddab0e989b586ba11a8b4",
            "sha256": "8fdab01fe505bad86a984554f280d585a9c102a09954dd524ae8be4930a2d2f1",
            "bytes": 57
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 14716,
          "body": "assert query([\"git\",\"remote\",\"get-url\",\"origin\"],checker_root).removesuffix(\".git\")==(",
          "span": {
            "blob": "67687f910fb1166f118b92fbf7e05e9c32e0bbd9",
            "sha256": "50ce8cdd94ed59bbc90c5c4adf53a39bf43030f54755d1cd035ad6cbae1b2d54",
            "bytes": 86
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 15275,
          "body": "assert action[\"status\"]==\"passed\"",
          "span": {
            "blob": "8c30db7e90e998930a420446c59169419bf64c8b",
            "sha256": "0197718c922068f69205051898c07fbb4011335001e6449d50ffb6d9443908d5",
            "bytes": 33
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 15317,
          "body": "assert sha(checker)==KS",
          "span": {
            "blob": "b3461cfca7ffeb8cb66c49a74b1b4be9c0c58ddd",
            "sha256": "78ffd9e7e253491d3c732ad56866849ce4c5a829653ecd6e4ad9bd27cb5041b5",
            "bytes": 23
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 15577,
          "body": "assert sha(host/safe(plan[\"compiler_path\"]))==CS",
          "span": {
            "blob": "787a08bad56bec87ab7355bdd3db6590314ee49b",
            "sha256": "d63d034f0ec17472113991848aa99fdb7c4ee7f5797e9037b15dcfac1eb0440c",
            "bytes": 48
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 15634,
          "body": "assert sha(host/safe(plan[\"checker_path\"]))==KS",
          "span": {
            "blob": "abf309f1b7779841a3a85c8fd043e7b5ceb62d47",
            "sha256": "08834509ab96ad5637bc3d81c2222818169a7e412396e26b3f81705a46e6983c",
            "bytes": 47
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 15741,
          "body": "assert gate_output.parent==host/\"outputs\" and not gate_output.exists()",
          "span": {
            "blob": "461e21d896f99af2a4d7d223be05dadca3113e9a",
            "sha256": "54ae5361bd450fe0dc52867a5c88c8c1b4fa83d1d1b231012bbf2f8f512237d4",
            "bytes": 70
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 15820,
          "body": "assert shutil.disk_usage(host).free>=4*143888946+64*1024**2",
          "span": {
            "blob": "3fe592605d4787b44e41b4d738db6a2db77e9907",
            "sha256": "e1944725f0c731dbabb285eb8315ae78026d85cc22327b8813027dd44760baa9",
            "bytes": 59
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 17947,
          "body": "assert process.returncode==0,\"The fresh group did not pass; preserve its original evidence.\"",
          "span": {
            "blob": "536ed84c4c1cd0e6b30d7f1dd90c916db66200db",
            "sha256": "131cfdd9c81e8a6c60be64c1f85041ee9437e8ad8d8122197752f1ed7c76ec41",
            "bytes": 92
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 18048,
          "body": "assert master.is_file() and json.loads(master.read_bytes())[\"status\"]==\"passed\"",
          "span": {
            "blob": "578a3dd0c0a0610d3eaa6043e74759192a10ce11",
            "sha256": "2607ab1c98d8ff1bc1a9a8bf4287b3a2437617b67a61d29b7ba4cc66ac1fee11",
            "bytes": 79
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 18136,
          "body": "assert sha(__file__)==pins[\"bootstrap_sha256\"] and sha(pins_path)==os.environ[\"HOSTED_PINS_SHA256\"]",
          "span": {
            "blob": "0491bb1118f5b1bd6e56140556a2a4d046d3c8bc",
            "sha256": "755f54dad39408135a8b57048f696b9e25e43eb503b53d1daf1dcdcf9121e338",
            "bytes": 99
          }
        },
        {
          "role": "bootstrap",
          "function": "main",
          "start_offset": 18244,
          "body": "assert sha(controls/\"strict_registry_gate.py\")==CONTROLLER and sha(controls/\"utility.py\")==US",
          "span": {
            "blob": "363749d75a11c1d9021edb7d8f69ecf1355a7c0d",
            "sha256": "a127f58fadb01d5b9d5fe25c44fe145122c1661bb768d4899d2b084a83513b33",
            "bytes": 93
          }
        }
      ]
    },
    {
      "path": [
        "complete_baseline_runtime_API"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "5a2cb335014d3493e2cd0fca501dc46815f44df1",
        "sha256": "5cb69d1227385aef122fc9bb94f893f95d5dc45c49c7a0c7c7832c662726cc14",
        "bytes": 1144316
      }
    },
    {
      "path": [
        "complete_baseline_runtime_consumer"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "11e0ca1a823f6db6311e1ab0b2f5194748f79c09",
        "sha256": "e94c7d8d0c40681f57c3a82c9cc45cf01adc413f95584a8aed045a0010eb61b9",
        "bytes": 246055
      }
    },
    {
      "path": [
        "actual_closed_Core26_current_INNER_peer"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "efd9691387ad19397c35f77610c1fc66941dc9ac",
        "sha256": "7038b3042892b883b67147aae9783e0299a401584c62f2054876c97c2db89752",
        "bytes": 156811
      }
    },
    {
      "path": [
        "current_sourcecut_index"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "5e9a9d40c6b547a7f3e1eee5b60f97516ff229a7",
        "sha256": "6250beca44597c4d2745da03fc9fa7a3dff23a785ce848230aa727b42f02fd74",
        "bytes": 15692
      }
    },
    {
      "path": [
        "complete_current_cut"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "8aa7ce2e70e93fba75c3e0640b03aaf29ed9ddb1",
        "sha256": "5924d9103f87aa65023731025985563da1f2fc119c1f2dcdb9b808238c85bd9a",
        "bytes": 1940698
      }
    },
    {
      "path": [
        "complete_current_selection"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "c0a380e1b5ae80e202063593eb404722bc18ff03",
        "sha256": "d6dc34002cc3395c5dc09e4f8d0a337d6294163e520c99302382968c7c7fd761",
        "bytes": 800697
      }
    },
    {
      "path": [
        "complete_current_sourcecut_author_contract"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "sole_source_parent": "01d0af122348e0050fa785a0341275687aecaed6",
        "placement": {
          "branch": "research/2fda-hosted-actual196-eleven-core27",
          "application": "research/ci/2fda_actual196_eleven_core27",
          "workflow": ".github/workflows/2fda-hosted-actual196-eleven-core27.yml",
          "report_prefix": "reports/research/TwoFdaActual196ElevenCore27",
          "plan_schema": "p196.hosted-actual196-eleven-core27.plan.v1",
          "wrapper_schema": "p196.hosted-actual196-eleven-core27.wrapper-pins.v1",
          "runtime_root": "p196-hosted-actual196-eleven-core27",
          "output_path": "outputs/hosted_actual196_eleven_core27_core_attempt01"
        },
        "counts": {
          "targets": 20,
          "prints": 200,
          "source_bytes": 485042,
          "input_pairs": 189,
          "input_members": 378,
          "input_raw_bytes": 143888946,
          "consumed_accepted_modules": 95,
          "restored_unused_accepted_modules": 94,
          "pending_history_dependencies": 0,
          "closure_nodes": 115,
          "project_edges": 183,
          "external_edges": 3,
          "direct_target_imports": 25,
          "direct_target_to_target_edges": 19,
          "direct_target_to_accepted_edges": 6
        },
        "ordered_target_modules": [
          "P196.Actual196NineNineSixteenIncomingModes",
          "P196.Actual196TenNineSixExclusion",
          "P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch",
          "P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion",
          "P196.Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch",
          "P196.Actual196BSecondNongrowingRootOneLowSixthTen",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenTransport",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroBitRestriction",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation",
          "P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNineSeventeen"
        ],
        "full_target_contract_dictionary": {
          "document": {
            "blob": "8aa7ce2e70e93fba75c3e0640b03aaf29ed9ddb1",
            "sha256": "5924d9103f87aa65023731025985563da1f2fc119c1f2dcdb9b808238c85bd9a",
            "bytes": 1940698
          },
          "path": "targets",
          "must_read_complete_object": true
        },
        "complete_source_body_dictionary": {
          "document": {
            "blob": "5c666fc57b496ce3f4fff57aaf06e0b81501d44d",
            "sha256": "729d09494eb18721c4bf09a48db90c77a5084ac020356be2200db1d143689814",
            "bytes": 552364
          },
          "path": "sources",
          "must_read_all20_complete_bodies": true
        },
        "complete_node_dictionary": {
          "document": {
            "blob": "65dfc451fa92273251e6ca2463496e5be694d302",
            "sha256": "4d3bfc610484ab3235f05571970651a4787e4eb92d8bdffff0acb6e41db3b42d",
            "bytes": 1963063
          },
          "path": "nodes",
          "must_read_all115_complete_nodes": true
        },
        "sourcecut_dictionary_required": true,
        "complete_current_restoration": {
          "status": "COMPLETE_FIXED189_AUTHOR2809_ROOT_PEER815_SEPARATE_ROOT_ADOPTION",
          "hydrator": {
            "blob": "588cdf231f5d1a40d09224c5d64fa790b183ac43",
            "sha256": "3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af",
            "bytes": 577736
          },
          "manifest": {
            "blob": "0c291ef3c3870d3f772a2a4b198b15b29e36b1be",
            "sha256": "34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805",
            "bytes": 3288581
          },
          "manifest_storage": "TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB",
          "manifest_transport": {
            "logical": {
              "blob": "0c291ef3c3870d3f772a2a4b198b15b29e36b1be",
              "sha256": "34596c033b000301a49e60bb2aabb893df7a50dca6308a91f5af07d3534ba805",
              "bytes": 3288581
            },
            "storage": "TRANSPORT_ONLY_DO_NOT_FETCH_LOGICAL_BLOB",
            "transport": {
              "blob": "8dcaffd63a1674253cd794b68c8affa9173b40df",
              "sha256": "217ed1c7df0f3809f33a19dfc143d930372173f9be1b1174766824075fcbf437",
              "bytes": 1707
            },
            "parts": [
              {
                "index": 0,
                "start_utf16": 0,
                "end_utf16": 1199939,
                "pin": {
                  "blob": "1c2910748210adaa2e9356541f3303cc2122746a",
                  "sha256": "1a639fafaa15246b00edca594c8f8edc5727cec3664b5d505bdfe64f7f05de73",
                  "bytes": 1200000
                }
              },
              {
                "index": 1,
                "start_utf16": 1199939,
                "end_utf16": 2398855,
                "pin": {
                  "blob": "ea0734baf1828ccbf6e6855650fc40c8835eb32f",
                  "sha256": "c28f8b544a84cc3ecd4c0c358990fe63de9cf0b71b0115903bf891fa1440da14",
                  "bytes": 1200000
                }
              },
              {
                "index": 2,
                "start_utf16": 2398855,
                "end_utf16": 3286448,
                "pin": {
                  "blob": "3e3e2b11ea20682cbbf8465de9fdef13194e5029",
                  "sha256": "891e5d2653baac595e4c89d3e8bf4941371bb418ed6a17e8a8f187d6d76f5ead",
                  "bytes": 888581
                }
              }
            ]
          },
          "author_intake": {
            "blob": "5b72799a83db6ba1a862db2555c2adb85bb6229b",
            "sha256": "3cf902e6c404b846110f143cd599d9245a921e38de734327035f61f820de9fc6",
            "bytes": 55633
          },
          "author_index": {
            "blob": "d22d350c815233420b7ed34a725d65ead971abb3",
            "sha256": "7c5a7d91540a5f533656ea696366e63482d8fe70ad77cf4349222f0f7d09cd74",
            "bytes": 36594
          },
          "complete_independent_review": {
            "blob": "b276835cf6fbe642f2bb707947c4c3d948ada694",
            "sha256": "79de0b3cd13fbced0295961efbdf499f4ec9934204fa6742d987f68bd9eef385",
            "bytes": 27294
          },
          "actual_independent_reviewer": "/root",
          "complete_API": {
            "blob": "93499a3fb6a378c5b0e490db1f4be9488f23848f",
            "sha256": "bc8428491dee6f34e7391b4ff19241a9c27d8d93feab048aa524c36084f72a80",
            "bytes": 1933788
          },
          "current_contract": {
            "blob": "cc1b68092cef746ce0734d1f644ea2359434922a",
            "sha256": "1ae5fdffb59c717de6042394dfe58f2f5616cd970bea7c451643bcbf616b6d86",
            "bytes": 28311
          },
          "accepted_pairs": 189,
          "members": 378,
          "raw_bytes": 143888946,
          "public_API": "hydrate(manifest_path,registry_path,destination,receipt_path)",
          "helper_filename": "hydrate_actual196_history189.py",
          "manifest_filename": "actual196_history189_manifest.json",
          "result_schema": "p196.actual196-eleven-core189.data-hydration-result.v1",
          "complete_manifest_dictionary_required": true,
          "no_accepted_proof_rebuild": true,
          "pending_binding_is_not_execution_authorization": true,
          "complete_independent_intake": null,
          "complete_independent_index": {
            "blob": "adea2be0ec82f817eb23e4a43ff1fee600087121",
            "sha256": "c0e7db36bc34268fe8badbafb3551c0d8c9f53f2bdde99792dd18dbff1d7ac3f",
            "bytes": 4285
          },
          "separate_Root_restoration_adoption": {
            "blob": "437d31ba0297c66b3180739c8db95b8cdfde2581",
            "sha256": "8af538e5cd4d04291b011f2009420a5fa254517ed10d7c7c3ae8a12b4405ecc2",
            "bytes": 7419
          },
          "actual_peer_has_no_separate_intake": true,
          "complete_current_consumer_contract": {
            "blob": "cc1b68092cef746ce0734d1f644ea2359434922a",
            "sha256": "1ae5fdffb59c717de6042394dfe58f2f5616cd970bea7c451643bcbf616b6d86",
            "bytes": 28311
          },
          "independent_peer_status": "CLOSED_COMPLETE_INDEPENDENT_RESTORATION_PASS815",
          "baseline_complete_restoration_review": {
            "blob": "6eb3468f20ed480488c4c1604993fc7d535705b7",
            "sha256": "3b1ab1421c824ebe1cb07e96ff23bc349bc5cae6465f0ff93ddc022f1d5d584e",
            "bytes": 54969
          },
          "baseline_successful_transport_peer": {
            "blob": "3a849afa8422867fbc6da565beb5ce826c10f559",
            "sha256": "fb116998b98d80e694ce911a401373044a70e789f1d6b4b0c42e36a42bb35265",
            "bytes": 6781
          },
          "returned_transport_policy": "SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_OR_MALFORMED_SUCCESSFUL_ENVELOPE",
          "historical_manifest_transport_policy_dictionaries_unchanged": true,
          "actual_python_fixture_requirement": {
            "baseline_fixture": {
              "blob": "48441d5ae78483119cc0bda87e04b905f249bba3",
              "sha256": "547db0c5c73856d5ab5c2432633099244e342b8d75e8bc9d8b2386e200ed9455",
              "bytes": 14587
            },
            "baseline_twelve_functional_cases_unchanged": true,
            "current_helper_pin": {
              "blob": "588cdf231f5d1a40d09224c5d64fa790b183ac43",
              "sha256": "3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af",
              "bytes": 577736
            },
            "fixture_hash_derivative_pending_runtime_package": true,
            "must_run_before_fresh_hydration": true
          },
          "actual_python_execution": "NOT_INVOKED_BY_SOURCECUT_AUTHOR_REQUIRED_IN_NEW_ORIGINAL_RUN"
        },
        "complete_current_input_authority": {
          "registry": {
            "blob": "1dd5d1a0990e5843ee896f7f3817b4762c66815b",
            "sha256": "3fa757243145a3f8a50a4c951320270af8d2ca1f84998a61261a0ba474589a76",
            "bytes": 75518
          },
          "metadata": {
            "blob": "a136d213c759cb554c2d6ecd493b92d4c1f94a75",
            "sha256": "9c969ae975a0bdea9d00d8000858d8619be5b3d3660c0271bd944590bf1ab493",
            "bytes": 1947262
          },
          "complete_current_API": {
            "blob": "374c271652ffbbf111777cbe6341ce342ff678cc",
            "sha256": "dc4d892cdcd93df4efcc9525159938141ef922b0c7325ab52fdf6854f2e180c4",
            "bytes": 2060409
          },
          "complete_current_dependency_closure": {
            "blob": "eb42a243977cf2bb3a79f7957614fc08e1260bee",
            "sha256": "a433a475b090e869680a7501c1ad24c8079cdebf742a95a5703ba0466e3c7eec",
            "bytes": 530607
          },
          "author_intake": {
            "blob": "8dc541c650556a160a641230a65c8203e35170ae",
            "sha256": "2941e38f334f2f5348b1fa70b45476df6c36967d02436fb8a95d4967e4e9daa6",
            "bytes": 20969
          },
          "actual_complete_independent_review": {
            "blob": "99d4f9066a034423fc64bc1240b8184f21b0a9f7",
            "sha256": "4e8c4e0141782e8fd029f98a317d251041138d248d74037f350b86c00de1cb3c",
            "bytes": 94037
          },
          "actual_reviewer": "/root",
          "separate_Root_adoption": {
            "blob": "97fd00d293fc09b31a376aee4266ef7cc6dfecd0",
            "sha256": "a696f4bec8d7d9516d108e499c6d4baccb1931e6ce1eb11a4f9f76e4b7be094a",
            "bytes": 2634
          },
          "canonical_original_GrowingMode": {
            "blob": "12bc6084efc9a6123bc024b1e95ab6cce7b9483e",
            "sha256": "6ab5a8d6d15c6cfb21d548a64a8a63c5bd30899e792f33d74742953e65157f76",
            "bytes": 16232
          },
          "original_closed_raw_seal": {
            "blob": "085180469541f7dee75eaa2ac535df320c77629d",
            "sha256": "ae3f7056e5e56665365856ddfb322a52a8e8ad084d94bc538802da035ecf1ff4",
            "bytes": 3116
          },
          "prior188_whole_records_preserved": true,
          "accepted_rebuilds": 0,
          "accepted_replays": 0,
          "base188_authority_location": {
            "document": {
              "blob": "cc27d08d1a891eac4d0babb9553e7cc1d9354be4",
              "sha256": "572801f7b5bc302b90aeac234d3f688a3be8db8eeae0d9f64426d15b75f8e76d",
              "bytes": 1298268
            },
            "path": "input_authority"
          },
          "creation_time_pending_labels_are_historical": true
        },
        "toolchain_and_limits": {
          "utility": {
            "blob": "deed45c8ca9bcf6ae7815250c20e8e7b1945c673",
            "sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
            "bytes": 20996,
            "mode": 292
          },
          "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
          "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
          "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
          "compiler_path": "runtime/lean-4.19.0-linux/bin/lean",
          "checker_path": "runtime/lean4checker/.lake/build/bin/lean4checker",
          "strict_limits": {
            "cpu_seconds": 1200,
            "wall_seconds": 1210,
            "address_space_bytes": 8589934592,
            "threads": 1,
            "min_free_output_bytes": 67108864
          },
          "allowed_endpoint_axioms": [
            "propext",
            "Classical.choice",
            "Quot.sound"
          ],
          "resource_label_corrigendum": {
            "blob": "699c2e7807017ed13dee571a6af2c194eeb99a00",
            "sha256": "16abaa8926197541b0c3d480fc9a3bfde2bbc1f9574f9c80bced89ede6cbec72",
            "bytes": 1180,
            "mode": 292
          }
        },
        "current_source_options_exact": true,
        "preserved_prior_whole_control_paths_required": true,
        "logical_manifest_must_be_reconstructed_before_hydrate": true,
        "actual_Python_fixture12_before_hydration": true,
        "current_helper": {
          "blob": "588cdf231f5d1a40d09224c5d64fa790b183ac43",
          "sha256": "3662ffc2308d544d478f3fabe3692dda03fb276e6a0be949f6931a944d0e23af",
          "bytes": 577736
        },
        "source_execution_status": "STRICT_PENDING_NOT_INVOKED",
        "Root_final_INNER_OUTER_activation_separate": true,
        "current_complete_selection": {
          "blob": "c0a380e1b5ae80e202063593eb404722bc18ff03",
          "sha256": "d6dc34002cc3395c5dc09e4f8d0a337d6294163e520c99302382968c7c7fd761",
          "bytes": 800697
        },
        "current_complete_sourcecut": {
          "blob": "8aa7ce2e70e93fba75c3e0640b03aaf29ed9ddb1",
          "sha256": "5924d9103f87aa65023731025985563da1f2fc119c1f2dcdb9b808238c85bd9a",
          "bytes": 1940698
        },
        "current_complete_source_metadata": {
          "blob": "b5373ff46fd1cbc0c1c0667325f667dd0d87acee",
          "sha256": "57bf476cb3561d5a45a1f2eb36ea8aca7bf1a359389975fd95d07c14b56ad35d",
          "bytes": 14252
        }
      }
    },
    {
      "path": [
        "separate_Root_restoration_adoption"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "437d31ba0297c66b3180739c8db95b8cdfde2581",
        "sha256": "8af538e5cd4d04291b011f2009420a5fa254517ed10d7c7c3ae8a12b4405ecc2",
        "bytes": 7419
      }
    },
    {
      "path": [
        "consumed_wrapper_fields"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": [
        "restoration_manifest",
        "restoration_manifest_transport",
        "controls",
        "schema",
        "branch",
        "dependency_pairs",
        "groups",
        "new_targets",
        "endpoint_symbols",
        "controller_sha256",
        "utility_sha256",
        "registry_sha256",
        "bootstrap_sha256",
        "hydrator_sha256",
        "collector_sha256",
        "plans",
        "report_prefix",
        "downloader_mock_tests",
        "restoration_helper",
        "downloader_mock_contract"
      ]
    },
    {
      "path": [
        "sole_source_parent"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": "01d0af122348e0050fa785a0341275687aecaed6"
    },
    {
      "path": [
        "original_Core26_complete_metadata"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "a3929cf945dc4083b988a482a48d38ed8a92deb6",
        "sha256": "0cfb5e531b212f9702dcb95808a668ed1ec940d400d035373232db21adeefb64",
        "bytes": 450165
      }
    },
    {
      "path": [
        "original_Core26_canonical_admission"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "12bc6084efc9a6123bc024b1e95ab6cce7b9483e",
        "sha256": "6ab5a8d6d15c6cfb21d548a64a8a63c5bd30899e792f33d74742953e65157f76",
        "bytes": 16232
      }
    },
    {
      "path": [
        "original_closed_raw_seal"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "blob": "085180469541f7dee75eaa2ac535df320c77629d",
        "sha256": "ae3f7056e5e56665365856ddfb322a52a8e8ad084d94bc538802da035ecf1ff4",
        "bytes": 3116
      }
    },
    {
      "path": [
        "original_Core26_outcome"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": {
        "complete": 1,
        "failed": 1,
        "blocked": 19,
        "fixture12_and_restoration_succeeded": true
      }
    },
    {
      "path": [
        "closed_parent_source_reviews_and_reproductions_not_repeated"
      ],
      "before_exists": false,
      "after_exists": true,
      "after": true
    }
  ],
  "array_splices": [
    {
      "path": [
        "required_final_integration_gates"
      ],
      "index": 0,
      "before_length": 3,
      "after_length": 4,
      "before": [
        "CURRENT_COMBINED_RUNTIME_PLAN_CONTROL_INNER_REVIEW_BY_ROOT",
        "FINAL_COMPLETE_OUTER_REVIEW_BY_ROOT",
        "EXACT_PYTHON_MOCK_PASS_BEFORE_REAL_HYDRATE_IN_FRESH_WORKFLOW"
      ],
      "after": [
        "CURRENT_SOURCECUT_ROOT_PEER",
        "CURRENT_RUNTIME_ROOT_PEER",
        "COMPLETE_CURRENT_PLAN_AND_CONTROL_DICTIONARIES",
        "FINAL_ROOT_OUTER_REVIEW_AND_ACTIVATION"
      ],
      "preserved_prefix": 0,
      "preserved_suffix": 0
    },
    {
      "path": [
        "complete_execution_review_carriers"
      ],
      "index": 0,
      "before_length": 25,
      "after_length": 24,
      "before": [
        {
          "blob": "b9786a20ce23baf9b9a6751106ff8a2e075818e9",
          "sha256": "501f470b58bad3861d6e40145530f2b3a698c116f3d1c23c54e4b92e64d7d95d",
          "bytes": 5202,
          "mode": 292,
          "control_path": "provenance/core21/source_reviews/b9786a20ce23baf9b9a6751106ff8a2e075818e9.json",
          "reviewer": "/root/cap_analysis",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_PASS_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "b9786a20ce23baf9b9a6751106ff8a2e075818e9",
            "sha256": "501f470b58bad3861d6e40145530f2b3a698c116f3d1c23c54e4b92e64d7d95d",
            "bytes": 5202,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
          },
          "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
          "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
          "bytes": 12293,
          "mode": 292,
          "control_path": "provenance/core22/source_reviews/c6044b5322dc67273a943a2ef69fe50cbf29cbdf.json",
          "reviewer": "/root/orbit_route",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_PASS9346_STATIC_COMPATIBILITY_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
            "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
            "bytes": 12293,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
          },
          "scope_qualification": "Complete actual independent peer for this exact static preventive successor; no later original compiler failure is claimed.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "85d4896d8300e54b8781be654a981ea6e90b5d45",
          "sha256": "00373c1f8300cfdebdea05eda6110fc218e71cfc189052074631f219f1d70452",
          "bytes": 10616,
          "mode": 292,
          "control_path": "provenance/core25/source_reviews/85d4896d8300e54b8781be654a981ea6e90b5d45.json",
          "reviewer": "/root",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_PASS632_CURRENT_SOURCE_API_MATHEMATICS_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "85d4896d8300e54b8781be654a981ea6e90b5d45",
            "sha256": "00373c1f8300cfdebdea05eda6110fc218e71cfc189052074631f219f1d70452",
            "bytes": 10616,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
          },
          "scope_qualification": "Complete current Root632 review of the original Core24 GrowingMode repair: one mathematical proof and one orphan-comment marker; all31 headers,20 prints and other proof bodies retained. Earlier mathematical and static peers remain immutable history. Current source is strict pending.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "bfe4feb1de80e6517f0103bce7bc673676a0f15a",
          "sha256": "78a1db43619a5e000eaf8374c2469d309b9aad3fa2f3a56a6f68c1ac74fe6739",
          "bytes": 2933,
          "mode": 292,
          "control_path": "provenance/core21/source_reviews/bfe4feb1de80e6517f0103bce7bc673676a0f15a.json",
          "reviewer": "/root",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "CLOSED_SOURCE_API_CLOSURE_MATHEMATICS_PEER_REVIEW_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "bfe4feb1de80e6517f0103bce7bc673676a0f15a",
            "sha256": "78a1db43619a5e000eaf8374c2469d309b9aad3fa2f3a56a6f68c1ac74fe6739",
            "bytes": 2933,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
          },
          "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "cf1c870e6e229d1fcb15c3d4a02884738304cb15",
          "sha256": "9f405f9b084044efa304a65a6a385e688cbc952a49145ebe86c2d4493d3bd84b",
          "bytes": 4176,
          "mode": 292,
          "control_path": "provenance/core21/source_reviews/cf1c870e6e229d1fcb15c3d4a02884738304cb15.json",
          "reviewer": "/root/cap_analysis",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_PASS_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "cf1c870e6e229d1fcb15c3d4a02884738304cb15",
            "sha256": "9f405f9b084044efa304a65a6a385e688cbc952a49145ebe86c2d4493d3bd84b",
            "bytes": 4176,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
          },
          "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "e89ec6e8e9e47b453151fe47dc70163c20b3ee03",
          "sha256": "ee0abc88c1d01fa1b473cb02b6e037df1a1346b4b06aadb3dbe7bd92a40396ec",
          "bytes": 9762,
          "mode": 292,
          "control_path": "provenance/core13/source_reviews/e89ec6e8e9e47b453151fe47dc70163c20b3ee03.json",
          "reviewer": "/root",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_PASS833_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "e89ec6e8e9e47b453151fe47dc70163c20b3ee03",
            "sha256": "ee0abc88c1d01fa1b473cb02b6e037df1a1346b4b06aadb3dbe7bd92a40396ec",
            "bytes": 9762,
            "checks": 833,
            "publication": "PUBLISHED_HISTORICAL_FULL_REVIEW"
          },
          "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "342b24216f96c0889b59907460687b350013d122",
          "sha256": "75a2e345769e7915cefa90703b5f0c5b22e9ba915fe8bf9c9289cf35edca406a",
          "bytes": 2216,
          "mode": 292,
          "control_path": "provenance/core13/source_reviews/342b24216f96c0889b59907460687b350013d122.json",
          "reviewer": "/root",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_EXACT_SOURCE_SCAN_CORRECTION_PASS_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "342b24216f96c0889b59907460687b350013d122",
            "sha256": "75a2e345769e7915cefa90703b5f0c5b22e9ba915fe8bf9c9289cf35edca406a",
            "bytes": 2216,
            "publication": "PUBLISHED_CURRENT_ALIAS_REVIEW"
          },
          "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "46f41052a8108009921e972a53854d939d29e308",
          "sha256": "7dd2c19e8eb14e06caf58d9751b37b7e455ce6e2a3933a3bd4465ea7e4a87128",
          "bytes": 8875,
          "mode": 292,
          "control_path": "provenance/core21/source_reviews/46f41052a8108009921e972a53854d939d29e308.json",
          "reviewer": "/root/cap_analysis",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_PASS2016_SOURCE_API_MATHEMATICS_REPAIR_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "46f41052a8108009921e972a53854d939d29e308",
            "sha256": "7dd2c19e8eb14e06caf58d9751b37b7e455ce6e2a3933a3bd4465ea7e4a87128",
            "bytes": 8875,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
          },
          "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "40893853cc75d0f83ac7d48de1ed3da515c1c7ca",
          "sha256": "8883c30e7583b0ccc26ffa7f58253ac5f26f51e5928c9dd2a7391879dc9f668d",
          "bytes": 7641,
          "mode": 292,
          "control_path": "provenance/core13/source_reviews/40893853cc75d0f83ac7d48de1ed3da515c1c7ca.json",
          "reviewer": "/root",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_PASS936_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "40893853cc75d0f83ac7d48de1ed3da515c1c7ca",
            "sha256": "8883c30e7583b0ccc26ffa7f58253ac5f26f51e5928c9dd2a7391879dc9f668d",
            "bytes": 7641,
            "checks": 936,
            "publication": "PUBLISHED_COMPLETE_REVIEW"
          },
          "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "b5847fc73d06a64fb292b2188f27d3ad2344265c",
          "sha256": "b0b386f2753a2895485273b5b871bc03f7e161660239a6cee75bae89a4a21489",
          "bytes": 13502,
          "mode": 292,
          "control_path": "provenance/core13/source_reviews/b5847fc73d06a64fb292b2188f27d3ad2344265c.json",
          "reviewer": "/root/construction",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "PASS1467_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT174_CLOSURE_176_BINDING_PENDING_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "b5847fc73d06a64fb292b2188f27d3ad2344265c",
            "sha256": "b0b386f2753a2895485273b5b871bc03f7e161660239a6cee75bae89a4a21489",
            "bytes": 13502,
            "checks": 1467,
            "publication": "COMPUTED_ONLY_NOT_PUBLISHED"
          },
          "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "ec6b0aabc642f95803ff9759ca2a7aea5e8bf973",
          "sha256": "510f9008b1dd9f23f156ff8bf4c2601249d5b7168757fb1cc953fed3f86ff841",
          "bytes": 12341,
          "mode": 292,
          "control_path": "provenance/core13/source_reviews/ec6b0aabc642f95803ff9759ca2a7aea5e8bf973.json",
          "reviewer": "/root/construction",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "PASS1638_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT174_CLOSURE_176_BINDING_PENDING_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "ec6b0aabc642f95803ff9759ca2a7aea5e8bf973",
            "sha256": "510f9008b1dd9f23f156ff8bf4c2601249d5b7168757fb1cc953fed3f86ff841",
            "bytes": 12341,
            "checks": 1638,
            "publication": "COMPUTED_ONLY_NOT_PUBLISHED"
          },
          "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "e81efc2e134218bb54c9b8906cf9fccabbec5f68",
          "sha256": "ec6fd81c74c838559b652aad7cb90d982727e4195d0e1a1950b65a79acc77f4a",
          "bytes": 10224,
          "reviewer": "/root/construction",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/e81efc2e134218bb54c9b8906cf9fccabbec5f68.json",
          "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICAL_REVIEW_PASS_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "e81efc2e134218bb54c9b8906cf9fccabbec5f68",
            "sha256": "ec6fd81c74c838559b652aad7cb90d982727e4195d0e1a1950b65a79acc77f4a",
            "bytes": 10224,
            "reviewer": "/root/construction",
            "status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICAL_REVIEW_PASS_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/e81efc2e134218bb54c9b8906cf9fccabbec5f68.json"
          },
          "scope_qualification": "Only the runtime carrier status label is normalized. The exact complete peer-review body, reviewer, source/API scope and strict-pending boundary are preserved."
        },
        {
          "blob": "626ad5fa11a82c29ce8c73c7c2584f2f2af248d6",
          "sha256": "35677355a7ce21f49201461cb98bb0206ca7c64892bcd358fd7fd04bb956d68d",
          "bytes": 8554,
          "reviewer": "/root/construction",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/626ad5fa11a82c29ce8c73c7c2584f2f2af248d6.json",
          "original_review_status": "PASS_COMPLETE_SOURCE_API_MATHEMATICS_CLOSURE_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "626ad5fa11a82c29ce8c73c7c2584f2f2af248d6",
            "sha256": "35677355a7ce21f49201461cb98bb0206ca7c64892bcd358fd7fd04bb956d68d",
            "bytes": 8554,
            "reviewer": "/root/construction",
            "status": "PASS_COMPLETE_SOURCE_API_MATHEMATICS_CLOSURE_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/626ad5fa11a82c29ce8c73c7c2584f2f2af248d6.json"
          },
          "scope_qualification": "Only the runtime carrier status label is normalized. The exact complete peer-review body, reviewer, source/API scope and strict-pending boundary are preserved."
        },
        {
          "blob": "8c473a75c02b15e66a1138d9bfce88b9251db2e4",
          "sha256": "80966bd1747abcb5cf784ff72f87ae4c2f730fde347abe534c9718fd281acaa1",
          "bytes": 8326,
          "reviewer": "/root/cap_analysis",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/8c473a75c02b15e66a1138d9bfce88b9251db2e4.json",
          "original_review_status": "PASS_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT176_CLOSURE_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "8c473a75c02b15e66a1138d9bfce88b9251db2e4",
            "sha256": "80966bd1747abcb5cf784ff72f87ae4c2f730fde347abe534c9718fd281acaa1",
            "bytes": 8326,
            "reviewer": "/root/cap_analysis",
            "status": "PASS_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT176_CLOSURE_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/8c473a75c02b15e66a1138d9bfce88b9251db2e4.json"
          },
          "scope_qualification": "Only the runtime carrier status label is normalized. The exact complete peer-review body, reviewer, source/API scope and strict-pending boundary are preserved."
        },
        {
          "blob": "ef60059aff4c799391a0f817564fb31ba0b76b79",
          "sha256": "b1861696fdbf262fc28676f1222f54b34cdb2359215fd58a89412eadec7decaf",
          "bytes": 7810,
          "reviewer": "/root/orbit_route",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/ef60059aff4c799391a0f817564fb31ba0b76b79.json",
          "original_review_status": "PASS2032_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT176_CLOSURE_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "ef60059aff4c799391a0f817564fb31ba0b76b79",
            "sha256": "b1861696fdbf262fc28676f1222f54b34cdb2359215fd58a89412eadec7decaf",
            "bytes": 7810,
            "reviewer": "/root/orbit_route",
            "status": "PASS2032_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT176_CLOSURE_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/ef60059aff4c799391a0f817564fb31ba0b76b79.json"
          },
          "scope_qualification": "Only the runtime carrier status label is normalized. The exact complete peer-review body, reviewer, source/API scope and strict-pending boundary are preserved."
        },
        {
          "blob": "a4f1647666b1853ebc69f6691c703852303cfe51",
          "sha256": "3ada1241c56530d19224306b867f055accb5e4bdbf85e73c9880c617b7ae7e0f",
          "bytes": 13348,
          "reviewer": "/root/cap_analysis",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/a4f1647666b1853ebc69f6691c703852303cfe51.json",
          "original_review_status": "PASS2069_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT179_CLOSURE_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "a4f1647666b1853ebc69f6691c703852303cfe51",
            "sha256": "3ada1241c56530d19224306b867f055accb5e4bdbf85e73c9880c617b7ae7e0f",
            "bytes": 13348,
            "reviewer": "/root/cap_analysis",
            "status": "PASS2069_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT179_CLOSURE_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/a4f1647666b1853ebc69f6691c703852303cfe51.json"
          },
          "scope_qualification": "Only the runtime carrier status label is normalized. The exact complete peer-review body, reviewer, source/API scope and strict-pending boundary are preserved."
        },
        {
          "blob": "658eddb37d9a84ed0bee05ee08c1286313259ae2",
          "sha256": "f98d4b9c78dc54e2e15aef5e889cdab59ffbcfa8993f23c345164cfa8d120a75",
          "bytes": 21464,
          "reviewer": "/root/cap_analysis",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/658eddb37d9a84ed0bee05ee08c1286313259ae2.json",
          "original_review_status": "COMPLETE_INDEPENDENT_PASS2997_CURRENT_PARENT_BINDING_QUALIFIED_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "658eddb37d9a84ed0bee05ee08c1286313259ae2",
            "sha256": "f98d4b9c78dc54e2e15aef5e889cdab59ffbcfa8993f23c345164cfa8d120a75",
            "bytes": 21464,
            "reviewer": "/root/cap_analysis",
            "status": "COMPLETE_INDEPENDENT_PASS2997_CURRENT_PARENT_BINDING_QUALIFIED_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/658eddb37d9a84ed0bee05ee08c1286313259ae2.json"
          },
          "scope_qualification": "Only the runtime carrier status label is normalized. The exact complete peer-review body, reviewer, source/API scope and strict-pending boundary are preserved."
        },
        {
          "blob": "d49678e0917bd5dc87c83f63a89f0a045d98c65e",
          "sha256": "66dc3101ab15b7f4de2a13981ad7305686b6f867f104910495814b8e0c828883",
          "bytes": 5500,
          "reviewer": "/root",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/d49678e0917bd5dc87c83f63a89f0a045d98c65e.json",
          "original_review_status": "COMPLETE_INDEPENDENT_PASS2759_SOURCE_REVIEW_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "d49678e0917bd5dc87c83f63a89f0a045d98c65e",
            "sha256": "66dc3101ab15b7f4de2a13981ad7305686b6f867f104910495814b8e0c828883",
            "bytes": 5500,
            "reviewer": "/root",
            "status": "COMPLETE_INDEPENDENT_PASS2759_SOURCE_REVIEW_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/d49678e0917bd5dc87c83f63a89f0a045d98c65e.json"
          },
          "scope_qualification": "Only the runtime carrier status label is normalized. The exact complete peer-review body, reviewer, source/API scope and strict-pending boundary are preserved."
        },
        {
          "blob": "2bc42ff392acc5b178b6ee6222d87a103ebdfef3",
          "sha256": "9c87ddd642fffcad71ac52c72b67ef9ee533ea120254477c8a21efdc9693494b",
          "bytes": 10364,
          "reviewer": "/root/construction",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/2bc42ff392acc5b178b6ee6222d87a103ebdfef3.json",
          "original_review_status": "COMPLETE_INDEPENDENT_PASS2137_SOURCE_API_MATHEMATICS_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "2bc42ff392acc5b178b6ee6222d87a103ebdfef3",
            "sha256": "9c87ddd642fffcad71ac52c72b67ef9ee533ea120254477c8a21efdc9693494b",
            "bytes": 10364,
            "reviewer": "/root/construction",
            "status": "COMPLETE_INDEPENDENT_PASS2137_SOURCE_API_MATHEMATICS_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/2bc42ff392acc5b178b6ee6222d87a103ebdfef3.json"
          },
          "scope_qualification": "Only the runtime carrier status label is normalized. The exact complete peer-review body, reviewer, source/API scope and strict-pending boundary are preserved."
        },
        {
          "blob": "43df324cc576f4296754cc26469218e54f752ecb",
          "sha256": "2ecd388da7c9ee0853bc68d8cdc66561b7ef4b88f4888e98fac0648f13f5503d",
          "bytes": 48968,
          "reviewer": "/root/cap_analysis",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/43df324cc576f4296754cc26469218e54f752ecb.json",
          "original_review_status": "COMPLETE_PASS_NO_SOURCE_API_MATHEMATICAL_FINDINGS_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "43df324cc576f4296754cc26469218e54f752ecb",
            "sha256": "2ecd388da7c9ee0853bc68d8cdc66561b7ef4b88f4888e98fac0648f13f5503d",
            "bytes": 48968,
            "reviewer": "/root/cap_analysis",
            "status": "COMPLETE_PASS_NO_SOURCE_API_MATHEMATICAL_FINDINGS_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/43df324cc576f4296754cc26469218e54f752ecb.json"
          },
          "scope_qualification": "Only the runtime carrier status label is normalized. The exact complete peer-review body, reviewer, source/API scope and strict-pending boundary are preserved."
        },
        {
          "blob": "c6b2241ef6ef9f0ab3ffe2f0586c44e4a4f64b22",
          "sha256": "5f5fdbe4c94c0797a39354ace59db11652b42a2adf18dd98eea6e49a7d86af53",
          "bytes": 42450,
          "reviewer": "/root/construction",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/c6b2241ef6ef9f0ab3ffe2f0586c44e4a4f64b22.json",
          "original_review_status": "COMPLETE_SOURCE_API_MATHEMATICS_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "c6b2241ef6ef9f0ab3ffe2f0586c44e4a4f64b22",
            "sha256": "5f5fdbe4c94c0797a39354ace59db11652b42a2adf18dd98eea6e49a7d86af53",
            "bytes": 42450,
            "reviewer": "/root/construction",
            "status": "COMPLETE_SOURCE_API_MATHEMATICS_STRICT_PENDING",
            "control_path": "provenance/core18/source_reviews/c6b2241ef6ef9f0ab3ffe2f0586c44e4a4f64b22.json"
          },
          "scope_qualification": "Only the runtime carrier status label is normalized. The exact complete peer-review body, reviewer, source/API scope and strict-pending boundary are preserved."
        }
      ],
      "after": [
        {
          "blob": "bfe4feb1de80e6517f0103bce7bc673676a0f15a",
          "sha256": "78a1db43619a5e000eaf8374c2469d309b9aad3fa2f3a56a6f68c1ac74fe6739",
          "bytes": 2933,
          "mode": 292,
          "control_path": "provenance/core21/source_reviews/bfe4feb1de80e6517f0103bce7bc673676a0f15a.json",
          "reviewer": "/root",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "CLOSED_SOURCE_API_CLOSURE_MATHEMATICS_PEER_REVIEW_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "bfe4feb1de80e6517f0103bce7bc673676a0f15a",
            "sha256": "78a1db43619a5e000eaf8374c2469d309b9aad3fa2f3a56a6f68c1ac74fe6739",
            "bytes": 2933,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
          },
          "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "2dffe6c9e4efa3c80b31947ce889e8055982a805",
          "sha256": "4ad59ba3ed8601f2bfb60087a0ad4aaccbb37e37191992bedd77ad9c3a5f020e",
          "bytes": 7253,
          "mode": 292,
          "control_path": "provenance/core27/source_reviews/2dffe6c9e4efa3c80b31947ce889e8055982a805.json",
          "reviewer": "/root/construction",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "CLOSED_COMPACT_SOURCE_DEFINITIONAL_INTERFACE_REVIEW_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "2dffe6c9e4efa3c80b31947ce889e8055982a805",
            "sha256": "4ad59ba3ed8601f2bfb60087a0ad4aaccbb37e37191992bedd77ad9c3a5f020e",
            "bytes": 7253,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_DEFINITIONAL_INTERFACE_PEER"
          },
          "scope_qualification": "Actual immutable Construction peer reviews exactly three definitional-interface sites. Existing source mathematics and public contracts are reused; strict execution remains pending.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "cf1c870e6e229d1fcb15c3d4a02884738304cb15",
          "sha256": "9f405f9b084044efa304a65a6a385e688cbc952a49145ebe86c2d4493d3bd84b",
          "bytes": 4176,
          "mode": 292,
          "control_path": "provenance/core21/source_reviews/cf1c870e6e229d1fcb15c3d4a02884738304cb15.json",
          "reviewer": "/root/cap_analysis",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_PASS_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "cf1c870e6e229d1fcb15c3d4a02884738304cb15",
            "sha256": "9f405f9b084044efa304a65a6a385e688cbc952a49145ebe86c2d4493d3bd84b",
            "bytes": 4176,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
          },
          "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "e89ec6e8e9e47b453151fe47dc70163c20b3ee03",
          "sha256": "ee0abc88c1d01fa1b473cb02b6e037df1a1346b4b06aadb3dbe7bd92a40396ec",
          "bytes": 9762,
          "mode": 292,
          "control_path": "provenance/core13/source_reviews/e89ec6e8e9e47b453151fe47dc70163c20b3ee03.json",
          "reviewer": "/root",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_PASS833_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "e89ec6e8e9e47b453151fe47dc70163c20b3ee03",
            "sha256": "ee0abc88c1d01fa1b473cb02b6e037df1a1346b4b06aadb3dbe7bd92a40396ec",
            "bytes": 9762,
            "checks": 833,
            "publication": "PUBLISHED_HISTORICAL_FULL_REVIEW"
          },
          "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "342b24216f96c0889b59907460687b350013d122",
          "sha256": "75a2e345769e7915cefa90703b5f0c5b22e9ba915fe8bf9c9289cf35edca406a",
          "bytes": 2216,
          "mode": 292,
          "control_path": "provenance/core13/source_reviews/342b24216f96c0889b59907460687b350013d122.json",
          "reviewer": "/root",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_EXACT_SOURCE_SCAN_CORRECTION_PASS_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "342b24216f96c0889b59907460687b350013d122",
            "sha256": "75a2e345769e7915cefa90703b5f0c5b22e9ba915fe8bf9c9289cf35edca406a",
            "bytes": 2216,
            "publication": "PUBLISHED_CURRENT_ALIAS_REVIEW"
          },
          "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "46f41052a8108009921e972a53854d939d29e308",
          "sha256": "7dd2c19e8eb14e06caf58d9751b37b7e455ce6e2a3933a3bd4465ea7e4a87128",
          "bytes": 8875,
          "mode": 292,
          "control_path": "provenance/core21/source_reviews/46f41052a8108009921e972a53854d939d29e308.json",
          "reviewer": "/root/cap_analysis",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_PASS2016_SOURCE_API_MATHEMATICS_REPAIR_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "46f41052a8108009921e972a53854d939d29e308",
            "sha256": "7dd2c19e8eb14e06caf58d9751b37b7e455ce6e2a3933a3bd4465ea7e4a87128",
            "bytes": 8875,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
          },
          "scope_qualification": "Complete immutable peer authority is reused. Only the existing strict controller status/path convention is supplied; no review scope or strict acceptance is enlarged.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "40893853cc75d0f83ac7d48de1ed3da515c1c7ca",
          "sha256": "8883c30e7583b0ccc26ffa7f58253ac5f26f51e5928c9dd2a7391879dc9f668d",
          "bytes": 7641,
          "mode": 292,
          "control_path": "provenance/core13/source_reviews/40893853cc75d0f83ac7d48de1ed3da515c1c7ca.json",
          "reviewer": "/root",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICS_PASS936_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "40893853cc75d0f83ac7d48de1ed3da515c1c7ca",
            "sha256": "8883c30e7583b0ccc26ffa7f58253ac5f26f51e5928c9dd2a7391879dc9f668d",
            "bytes": 7641,
            "checks": 936,
            "publication": "PUBLISHED_COMPLETE_REVIEW"
          },
          "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
          "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
          "bytes": 12293,
          "mode": 292,
          "control_path": "provenance/core22/source_reviews/c6044b5322dc67273a943a2ef69fe50cbf29cbdf.json",
          "reviewer": "/root/orbit_route",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "COMPLETE_INDEPENDENT_PASS9346_STATIC_COMPATIBILITY_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "c6044b5322dc67273a943a2ef69fe50cbf29cbdf",
            "sha256": "b15e501a1d52236524badabfff944a68ae65b0c0ac160d025bd6b1f99f83b47f",
            "bytes": 12293,
            "publication": "PUBLISHED_EXACT_READBACK_COMPLETE_SOURCE_API_MATHEMATICS_PEER"
          },
          "scope_qualification": "Complete actual independent peer for this exact static preventive successor; no later original compiler failure is claimed.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "b5847fc73d06a64fb292b2188f27d3ad2344265c",
          "sha256": "b0b386f2753a2895485273b5b871bc03f7e161660239a6cee75bae89a4a21489",
          "bytes": 13502,
          "mode": 292,
          "control_path": "provenance/core13/source_reviews/b5847fc73d06a64fb292b2188f27d3ad2344265c.json",
          "reviewer": "/root/construction",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "PASS1467_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT174_CLOSURE_176_BINDING_PENDING_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "b5847fc73d06a64fb292b2188f27d3ad2344265c",
            "sha256": "b0b386f2753a2895485273b5b871bc03f7e161660239a6cee75bae89a4a21489",
            "bytes": 13502,
            "checks": 1467,
            "publication": "COMPUTED_ONLY_NOT_PUBLISHED"
          },
          "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "ec6b0aabc642f95803ff9759ca2a7aea5e8bf973",
          "sha256": "510f9008b1dd9f23f156ff8bf4c2601249d5b7168757fb1cc953fed3f86ff841",
          "bytes": 12341,
          "mode": 292,
          "control_path": "provenance/core13/source_reviews/ec6b0aabc642f95803ff9759ca2a7aea5e8bf973.json",
          "reviewer": "/root/construction",
          "status": "SOURCE_REVIEWED_STRICT_PENDING",
          "original_review_status": "PASS1638_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT174_CLOSURE_176_BINDING_PENDING_STRICT_PENDING",
          "immutable_sourcecut_review_binding": {
            "blob": "ec6b0aabc642f95803ff9759ca2a7aea5e8bf973",
            "sha256": "510f9008b1dd9f23f156ff8bf4c2601249d5b7168757fb1cc953fed3f86ff841",
            "bytes": 12341,
            "checks": 1638,
            "publication": "COMPUTED_ONLY_NOT_PUBLISHED"
          },
          "scope_qualification": "The complete original independent review scope remains authoritative; this entry supplies only the strict controller's existing status/path convention.",
          "current_whole_review_text_identity_verified": true,
          "creation_time_status_labels_are_historical": true
        },
        {
          "blob": "e81efc2e134218bb54c9b8906cf9fccabbec5f68",
          "sha256": "ec6fd81c74c838559b652aad7cb90d982727e4195d0e1a1950b65a79acc77f4a",
          "bytes": 10224,
          "reviewer": "/root/construction",
          "status": "COMPLETE_INDEPENDENT_SOURCE_API_MATHEMATICAL_REVIEW_PASS_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/e81efc2e134218bb54c9b8906cf9fccabbec5f68.json"
        },
        {
          "blob": "626ad5fa11a82c29ce8c73c7c2584f2f2af248d6",
          "sha256": "35677355a7ce21f49201461cb98bb0206ca7c64892bcd358fd7fd04bb956d68d",
          "bytes": 8554,
          "reviewer": "/root/construction",
          "status": "PASS_COMPLETE_SOURCE_API_MATHEMATICS_CLOSURE_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/626ad5fa11a82c29ce8c73c7c2584f2f2af248d6.json"
        },
        {
          "blob": "8c473a75c02b15e66a1138d9bfce88b9251db2e4",
          "sha256": "80966bd1747abcb5cf784ff72f87ae4c2f730fde347abe534c9718fd281acaa1",
          "bytes": 8326,
          "reviewer": "/root/cap_analysis",
          "status": "PASS_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT176_CLOSURE_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/8c473a75c02b15e66a1138d9bfce88b9251db2e4.json"
        },
        {
          "blob": "ef60059aff4c799391a0f817564fb31ba0b76b79",
          "sha256": "b1861696fdbf262fc28676f1222f54b34cdb2359215fd58a89412eadec7decaf",
          "bytes": 7810,
          "reviewer": "/root/orbit_route",
          "status": "PASS2032_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT176_CLOSURE_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/ef60059aff4c799391a0f817564fb31ba0b76b79.json"
        },
        {
          "blob": "a4f1647666b1853ebc69f6691c703852303cfe51",
          "sha256": "3ada1241c56530d19224306b867f055accb5e4bdbf85e73c9880c617b7ae7e0f",
          "bytes": 13348,
          "reviewer": "/root/cap_analysis",
          "status": "PASS2069_COMPLETE_SOURCE_API_MATHEMATICS_CURRENT179_CLOSURE_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/a4f1647666b1853ebc69f6691c703852303cfe51.json"
        },
        {
          "blob": "658eddb37d9a84ed0bee05ee08c1286313259ae2",
          "sha256": "f98d4b9c78dc54e2e15aef5e889cdab59ffbcfa8993f23c345164cfa8d120a75",
          "bytes": 21464,
          "reviewer": "/root/cap_analysis",
          "status": "COMPLETE_INDEPENDENT_PASS2997_CURRENT_PARENT_BINDING_QUALIFIED_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/658eddb37d9a84ed0bee05ee08c1286313259ae2.json"
        },
        {
          "blob": "d49678e0917bd5dc87c83f63a89f0a045d98c65e",
          "sha256": "66dc3101ab15b7f4de2a13981ad7305686b6f867f104910495814b8e0c828883",
          "bytes": 5500,
          "reviewer": "/root",
          "status": "COMPLETE_INDEPENDENT_PASS2759_SOURCE_REVIEW_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/d49678e0917bd5dc87c83f63a89f0a045d98c65e.json"
        },
        {
          "blob": "2bc42ff392acc5b178b6ee6222d87a103ebdfef3",
          "sha256": "9c87ddd642fffcad71ac52c72b67ef9ee533ea120254477c8a21efdc9693494b",
          "bytes": 10364,
          "reviewer": "/root/construction",
          "status": "COMPLETE_INDEPENDENT_PASS2137_SOURCE_API_MATHEMATICS_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/2bc42ff392acc5b178b6ee6222d87a103ebdfef3.json"
        },
        {
          "blob": "43df324cc576f4296754cc26469218e54f752ecb",
          "sha256": "2ecd388da7c9ee0853bc68d8cdc66561b7ef4b88f4888e98fac0648f13f5503d",
          "bytes": 48968,
          "reviewer": "/root/cap_analysis",
          "status": "COMPLETE_PASS_NO_SOURCE_API_MATHEMATICAL_FINDINGS_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/43df324cc576f4296754cc26469218e54f752ecb.json"
        },
        {
          "blob": "c6b2241ef6ef9f0ab3ffe2f0586c44e4a4f64b22",
          "sha256": "5f5fdbe4c94c0797a39354ace59db11652b42a2adf18dd98eea6e49a7d86af53",
          "bytes": 42450,
          "reviewer": "/root/construction",
          "status": "COMPLETE_SOURCE_API_MATHEMATICS_STRICT_PENDING",
          "control_path": "provenance/core18/source_reviews/c6b2241ef6ef9f0ab3ffe2f0586c44e4a4f64b22.json"
        }
      ],
      "preserved_prefix": 0,
      "preserved_suffix": 4
    },
    {
      "path": [
        "complete_physical_source_review_controls"
      ],
      "index": 29,
      "before_length": 29,
      "after_length": 30,
      "before": [],
      "after": [
        {
          "path": "provenance/core27/source_reviews/2dffe6c9e4efa3c80b31947ce889e8055982a805.json",
          "mode": 292,
          "blob": "2dffe6c9e4efa3c80b31947ce889e8055982a805",
          "sha256": "4ad59ba3ed8601f2bfb60087a0ad4aaccbb37e37191992bedd77ad9c3a5f020e",
          "bytes": 7253
        }
      ],
      "preserved_prefix": 29,
      "preserved_suffix": 0
    }
  ],
  "object_orders": [
    {
      "path": [],
      "before": [
        "schema",
        "author",
        "requested_independent_reviewer",
        "status",
        "sources",
        "complete_defining_texts",
        "complete_function_change_map",
        "baseline_complete_runtime_review",
        "baseline_complete_runtime_API",
        "baseline_source_pins",
        "complete_source_delta",
        "current_sourcecut_intake",
        "current_sourcecut_consumer_contract",
        "current_sourcecut_independent_peer",
        "current_sourcecut_peer_status",
        "current_input_registry",
        "current_input_metadata",
        "current_input_union_peer",
        "separate_current_input_union_Root_adoption",
        "current_restoration_complete_API",
        "current_restoration_complete_peer",
        "current_restoration_caller_contract",
        "exposed_hydrator",
        "required_wrapper_fields",
        "required_complete_outer_contract",
        "derived_control_contract",
        "counts",
        "placement",
        "original_strict_run_parent",
        "strict_components",
        "derivative_scope",
        "original_Core20_outcome_preserved",
        "source_targets_and_reviews_are_separately_closed_or_pending_as_recorded",
        "required_final_integration_gates",
        "proof_invocations",
        "raw_decodes",
        "hydration_invocations",
        "runtime_invocations",
        "ref_mutations",
        "activation",
        "actual196_resolved",
        "original_Core21_complete_metadata",
        "original_Core21_outcome_preserved",
        "historical_Core21_sourcecut_authority",
        "actual_current_observed_repair_peer",
        "current_sourcecut_peer_binding_qualification",
        "immutable_previous_Core22_runtime",
        "complete_nonfunction_regions",
        "baseline_complete_runtime_metadata_review",
        "current_sourcecut_author_consumer_contract",
        "original_Core22_complete_metadata",
        "original_Core22_outcome_preserved",
        "current_runtime_baseline_authority",
        "exact_execution_review_adapter",
        "complete_execution_review_carriers",
        "complete_physical_source_review_controls",
        "historical_Core22_current_runtime_derivative_peer",
        "historical_Core22_actual_current_sourcecut_peer_intake",
        "historical_Core22_actual_current_sourcecut_peer_index",
        "historical_Core22_complete_current_cut_review_contract",
        "original_Core23_complete_metadata",
        "original_Core23_outcome_preserved",
        "historical_Core23_current_runtime_derivative_peer",
        "historical_Core23_actual_current_sourcecut_peer_intake",
        "historical_Core23_actual_current_sourcecut_peer_index",
        "historical_Core23_complete_current_cut_review_contract",
        "current_plan_serialization_contract",
        "historical_Core24_current_runtime_derivative_peer",
        "historical_Core24_actual_current_sourcecut_peer_intake",
        "historical_Core24_actual_current_sourcecut_peer_index",
        "historical_Core24_complete_current_cut_review_contract",
        "historical_Core24_current_cut_metadata_correction",
        "historical_Core24_actual_current_static_source_peer",
        "complete_source_stage_author_intake",
        "complete_source_stage_author_helpers",
        "complete_source_stage_author_audit",
        "complete_current_restoration_caller_contract",
        "required_collector_wrapper_fields",
        "current_runtime_derivative_peer",
        "original_Core24_complete_metadata",
        "original_Core24_identity",
        "original_Core24_outcome",
        "original_Core24_outcome_preserved",
        "current_canonical_IncomingModes_admission",
        "current_closed_original_raw_seal",
        "operations",
        "actual_current_sourcecut_peer_intake",
        "actual_current_sourcecut_peer_index",
        "complete_current_cut_review_contract",
        "historical_Core25_complete_current_cut_review_contract",
        "complete_new_functional_fixture",
        "current_transport_authority",
        "original_Core25_complete_metadata",
        "original_Core25_identity",
        "original_Core25_outcome",
        "original_Core25_outcome_preserved"
      ],
      "after": [
        "schema",
        "author",
        "requested_independent_reviewer",
        "status",
        "sources",
        "complete_defining_texts",
        "complete_function_change_map",
        "complete_nonfunction_regions",
        "complete_assertion_inventory",
        "complete_source_delta",
        "complete_baseline_runtime_API",
        "complete_baseline_runtime_consumer",
        "actual_closed_Core26_current_INNER_peer",
        "complete_new_functional_fixture",
        "current_sourcecut_intake",
        "current_sourcecut_index",
        "complete_current_cut",
        "complete_current_selection",
        "complete_current_sourcecut_author_contract",
        "current_sourcecut_independent_peer",
        "current_sourcecut_peer_status",
        "current_input_registry",
        "current_input_metadata",
        "current_input_union_peer",
        "separate_current_input_union_Root_adoption",
        "current_restoration_complete_API",
        "current_restoration_complete_peer",
        "separate_Root_restoration_adoption",
        "current_restoration_caller_contract",
        "complete_current_restoration_caller_contract",
        "exposed_hydrator",
        "required_wrapper_fields",
        "consumed_wrapper_fields",
        "required_collector_wrapper_fields",
        "required_complete_outer_contract",
        "derived_control_contract",
        "exact_execution_review_adapter",
        "complete_execution_review_carriers",
        "complete_physical_source_review_controls",
        "counts",
        "placement",
        "sole_source_parent",
        "strict_components",
        "current_plan_serialization_contract",
        "original_Core26_complete_metadata",
        "original_Core26_canonical_admission",
        "original_closed_raw_seal",
        "original_Core26_outcome",
        "closed_parent_source_reviews_and_reproductions_not_repeated",
        "derivative_scope",
        "required_final_integration_gates",
        "operations",
        "actual196_resolved"
      ]
    },
    {
      "path": [
        "sources"
      ],
      "before": [
        "controller",
        "collector",
        "bootstrap"
      ],
      "after": [
        "controller",
        "collector",
        "bootstrap",
        "fixture"
      ]
    },
    {
      "path": [
        "exposed_hydrator"
      ],
      "before": [
        "source",
        "complete_defining_source",
        "manifest",
        "arguments",
        "current_source_file",
        "current_manifest_file",
        "complete_public_hydrate_span",
        "result_schema",
        "manifest_schema",
        "complete_return_order",
        "returned_fields_consumed",
        "receipt",
        "actual_current_independent_reviewer",
        "actual_current_independent_peer",
        "source_changed",
        "source_change_scope",
        "axiom_policy",
        "baseline_complete_independent_peer"
      ],
      "after": [
        "source",
        "raw",
        "complete_API",
        "actual_peer",
        "separate_Root_adoption",
        "API"
      ]
    },
    {
      "path": [
        "required_complete_outer_contract",
        "downloader_mock_contract"
      ],
      "before": [
        "source",
        "execution_status",
        "required_command_arguments",
        "required_before",
        "required_result",
        "child_process_timeout_seconds",
        "child_token_variables_removed",
        "helper_and_fixture_hashes_rechecked_after_child"
      ],
      "after": [
        "source",
        "execution_status",
        "required_command_arguments",
        "required_before",
        "required_result",
        "child_process_timeout_seconds",
        "child_token_variables_removed",
        "helper_and_fixture_hashes_rechecked_after_child",
        "original_fixture_schema_and_benign_labels_are_preserved",
        "baseline_twelve_case_bodies_unchanged",
        "baseline_fixture"
      ]
    },
    {
      "path": [
        "required_complete_outer_contract",
        "restoration_contract"
      ],
      "before": [
        "api",
        "arguments",
        "manifest_schema",
        "receipt_schema",
        "dependency_pairs",
        "members_type",
        "member_count",
        "raw_member_bytes",
        "raw_source_bytes",
        "raw_object_bytes",
        "preserved_pairs",
        "preserved_members",
        "preserved_raw_bytes",
        "added_original_admitted_pairs",
        "added_members",
        "added_raw_bytes",
        "exact_fetch_identities",
        "total_exact_fetch_bytes",
        "preserved_fetch_identities",
        "added_fetch_identities",
        "exact_original_pair_bindings",
        "per_fetch_byte_limit",
        "maximum_record_bytes",
        "maximum_decoded_bytes",
        "inherited179_collector_maximum_decoded_bytes",
        "all_raw_and_record_fingerprint_checks_required",
        "fresh_distinct_readonly_input_files",
        "returned_fetch_fields",
        "derived_unique_fetch_count",
        "derived_unique_fetch_count_is_returned_field",
        "ordered_receipt_keys",
        "transport_policy",
        "elapsed_retry_budget_seconds",
        "maximum_retries",
        "diagnostics_maximum",
        "proof_invocations",
        "accepted_proof_rebuilds",
        "restoration_acceptance_delta",
        "inherited181_collector_maximum_decoded_bytes",
        "inherited185_collector_maximum_decoded_bytes",
        "manifest_storage",
        "full_manifest_dictionary_required",
        "canonical_axiom_policy",
        "publication_qualifications",
        "inherited187_collector_maximum_decoded_bytes"
      ],
      "after": [
        "api",
        "arguments",
        "manifest_schema",
        "receipt_schema",
        "dependency_pairs",
        "members_type",
        "member_count",
        "raw_member_bytes",
        "raw_source_bytes",
        "raw_object_bytes",
        "preserved_pairs",
        "preserved_members",
        "preserved_raw_bytes",
        "added_original_admitted_pairs",
        "added_members",
        "added_raw_bytes",
        "exact_fetch_identities",
        "total_exact_fetch_bytes",
        "preserved_fetch_identities",
        "added_fetch_identities",
        "exact_original_pair_bindings",
        "per_fetch_byte_limit",
        "maximum_record_bytes",
        "maximum_decoded_bytes",
        "inherited179_collector_maximum_decoded_bytes",
        "all_raw_and_record_fingerprint_checks_required",
        "fresh_distinct_readonly_input_files",
        "returned_fetch_fields",
        "derived_unique_fetch_count",
        "derived_unique_fetch_count_is_returned_field",
        "ordered_receipt_keys",
        "transport_policy",
        "elapsed_retry_budget_seconds",
        "maximum_retries",
        "diagnostics_maximum",
        "proof_invocations",
        "accepted_proof_rebuilds",
        "restoration_acceptance_delta",
        "inherited181_collector_maximum_decoded_bytes",
        "inherited185_collector_maximum_decoded_bytes",
        "manifest_storage",
        "full_manifest_dictionary_required",
        "canonical_axiom_policy",
        "publication_qualifications",
        "inherited187_collector_maximum_decoded_bytes",
        "inherited188_collector_maximum_decoded_bytes"
      ]
    },
    {
      "path": [
        "derived_control_contract"
      ],
      "before": [
        "physical_control_leaves",
        "logical_full_control",
        "logical_standalone_Git_publication_claimed",
        "never_fetch_logical_manifest_blob",
        "wrapper_controls_contains_only_physical_leaves",
        "plan_control_hashes_contains_physical_leaves_and_logical_full_manifest",
        "runtime_controls_exact_inventory",
        "new_complete_assembler_function",
        "stage",
        "output_mode",
        "output_fresh_regular_nonsymlink_single_link",
        "collector_scope",
        "full_manifest_object_required",
        "transport_descriptor_cannot_substitute_for_full_dictionary",
        "control_UTF8_concatenation_only",
        "raw_payload_decode_during_authoring",
        "transport_role",
        "transport_schema",
        "physical_part_count",
        "full_logical_dictionary_key_count"
      ],
      "after": [
        "physical_control_leaves",
        "logical_full_control",
        "logical_standalone_Git_publication_claimed",
        "never_fetch_logical_manifest_blob",
        "wrapper_controls_contains_only_physical_leaves",
        "plan_control_hashes_contains_physical_leaves_and_logical_full_manifest",
        "runtime_controls_exact_inventory",
        "new_complete_assembler_function",
        "stage",
        "output_mode",
        "output_fresh_regular_nonsymlink_single_link",
        "collector_scope",
        "full_manifest_object_required",
        "transport_descriptor_cannot_substitute_for_full_dictionary",
        "control_UTF8_concatenation_only",
        "raw_payload_decode_during_authoring",
        "transport_role",
        "transport_schema",
        "physical_part_count",
        "full_logical_dictionary_key_count",
        "existing_assembler_full_body_bound"
      ]
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        0
      ],
      "before": [
        "path",
        "blob",
        "sha256",
        "bytes"
      ],
      "after": [
        "path",
        "pin"
      ]
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        1
      ],
      "before": [
        "path",
        "blob",
        "sha256",
        "bytes"
      ],
      "after": [
        "path",
        "pin"
      ]
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        2
      ],
      "before": [
        "path",
        "blob",
        "sha256",
        "bytes"
      ],
      "after": [
        "path",
        "pin"
      ]
    },
    {
      "path": [
        "derived_control_contract",
        "physical_control_leaves",
        3
      ],
      "before": [
        "path",
        "blob",
        "sha256",
        "bytes"
      ],
      "after": [
        "path",
        "pin"
      ]
    },
    {
      "path": [
        "derived_control_contract",
        "logical_full_control"
      ],
      "before": [
        "path",
        "blob",
        "sha256",
        "bytes"
      ],
      "after": [
        "path",
        "pin"
      ]
    },
    {
      "path": [
        "counts"
      ],
      "before": [
        "input_pairs",
        "input_members",
        "input_raw_bytes",
        "targets",
        "prints",
        "source_bytes",
        "accepted_project_edges",
        "manifest_bytes",
        "physical_manifest_parts"
      ],
      "after": [
        "input_pairs",
        "input_members",
        "input_raw_bytes",
        "targets",
        "prints",
        "source_bytes",
        "accepted_project_edges",
        "manifest_bytes",
        "physical_manifest_parts",
        "source_edit_groups",
        "source_literal_substitutions",
        "whole_runtime_functions",
        "unchanged_runtime_functions",
        "changed_runtime_functions",
        "nonfunction_regions",
        "assertion_occurrences_in_top_level_function_bodies",
        "Python_fixture_cases"
      ]
    },
    {
      "path": [
        "current_plan_serialization_contract"
      ],
      "before": [
        "status",
        "preferred_format",
        "complete_key_order_and_values_preserved",
        "all_history_fields_retained",
        "maximum_physical_UTF8_bytes",
        "exact_pretty_compact_text_mapping_required",
        "all_plan_hash_mirrors_recomputed",
        "unchanged_runtime_JSON_parser_and_guards",
        "plan_transport_required_only_if_complete_compact_text_exceeds_limit",
        "current188_manifest_requires_three_physical_literal_parts",
        "staged_size_preparation"
      ],
      "after": [
        "status",
        "preferred_format",
        "complete_key_order_and_values_preserved",
        "all_history_fields_retained",
        "maximum_physical_UTF8_bytes",
        "exact_pretty_compact_text_mapping_required",
        "all_plan_hash_mirrors_recomputed",
        "unchanged_runtime_JSON_parser_and_guards",
        "plan_transport_required_only_if_complete_compact_text_exceeds_limit",
        "current189_manifest_requires_three_physical_literal_parts",
        "baseline_complete_plan_and_serialization_closed_in",
        "full_current_plan_identity_pending_INNER"
      ]
    },
    {
      "path": [
        "complete_current_restoration_caller_contract"
      ],
      "before": [
        "blob",
        "sha256",
        "bytes"
      ],
      "after": [
        "schema",
        "author",
        "status",
        "current_helper",
        "current_manifest",
        "current_registry",
        "current_metadata",
        "current_union_peer",
        "actual_union_reviewer",
        "separate_Root_union_adoption",
        "baseline_complete_restoration_peer",
        "baseline_successful_transport_peer",
        "baseline_complete_current_API",
        "baseline_complete_current_caller",
        "baseline_original_source_before_transport_repair",
        "current_restoration_independent_peer",
        "current_restoration_independent_review_status",
        "public_API",
        "counts",
        "transport_policy",
        "axiom_policy",
        "publication_qualifications",
        "complete_current_union_authority_assertions",
        "complete_required_restoration_input_contract",
        "new_original_pair",
        "original_source_parent_boundary",
        "creation_time_pending_labels_preserved_in_registry_metadata_source_peer_raw_seal_and_baseline_caller",
        "current_final_union_adoption_supplied_separately",
        "no_proof_or_object_operations_during_authoring",
        "sourcecut_runtime_inner_outer_and_activation_separate",
        "complete_readonly_output_expected",
        "accepted_proof_rebuilds",
        "actual196_resolved",
        "required_fresh_integration"
      ]
    },
    {
      "path": [
        "operations"
      ],
      "before": [
        "proof_invocations",
        "hydration_invocations",
        "raw_member_decodes",
        "accepted_rebuilds",
        "inverse_queries",
        "native_probes",
        "source_commit_mutations",
        "ref_mutations",
        "activation"
      ],
      "after": [
        "runtime_invocations",
        "Python_fixture_invocations",
        "hydration_invocations",
        "proof_invocations",
        "raw_decodes",
        "original_log_recaptures",
        "ref_mutations",
        "activation"
      ]
    },
    {
      "path": [
        "complete_new_functional_fixture"
      ],
      "before": [
        "source",
        "raw",
        "contract",
        "execution_during_authoring",
        "source_model_is_not_actual_Python_execution"
      ],
      "after": [
        "source",
        "raw",
        "contract",
        "execution_during_authoring",
        "all_twelve_case_bodies_unchanged"
      ]
    },
    {
      "path": [
        "complete_new_functional_fixture",
        "contract"
      ],
      "before": [
        "source",
        "execution_status",
        "required_command_arguments",
        "required_before",
        "required_result",
        "child_process_timeout_seconds",
        "child_token_variables_removed",
        "helper_and_fixture_hashes_rechecked_after_child"
      ],
      "after": [
        "source",
        "execution_status",
        "required_command_arguments",
        "required_before",
        "required_result",
        "child_process_timeout_seconds",
        "child_token_variables_removed",
        "helper_and_fixture_hashes_rechecked_after_child",
        "original_fixture_schema_and_benign_labels_are_preserved",
        "baseline_twelve_case_bodies_unchanged",
        "baseline_fixture"
      ]
    }
  ],
  "counts": {
    "atomic_records": 407,
    "array_splices": 3,
    "object_orders": 17
  },
  "serialization_by_direction": {
    "before": "pretty2_LF",
    "after": "pretty2_LF"
  }
}
