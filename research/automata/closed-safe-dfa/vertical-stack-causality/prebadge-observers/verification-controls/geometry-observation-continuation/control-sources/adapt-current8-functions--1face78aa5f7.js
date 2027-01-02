function adaptCurrent8Functions(basis, continuation) {
function rep(s,a,b){const n=s.split(a).length-1;if(n!==1)throw Error("replacement count "+n+": "+a.slice(0,120));return s.replace(a,b);}
function get(name){const m=new RegExp("^def "+name+"\\(","m").exec(basis);if(!m)throw Error(name);const e=basis.indexOf("\ndef ",m.index+1);return basis.slice(m.index,e<0?basis.length:e).trimEnd()+"\n";}
const f={};
let s=get("validate_legacy_copy_catalog");
s=rep(s,"ORIGINAL196_PREBADGE_FIXED_CORRELATION_SEVEN_COPY_CATALOG_V1","ORIGINAL196_PREBADGE_GEOMETRY_OBSERVATION_EIGHT_COPY_CATALOG_V1");
s=rep(s,'PROVIDERS["count"] != 7','PROVIDERS["count"] != 8');
s=rep(s,'PROVIDERS["compiled_proof_providers"] != [CORE_PROVIDER_SPEC]','PROVIDERS["compiled_proof_providers"] != [CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC]');
s=rep(s,'PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS] + [CORE_PROVIDER_SPEC["module"]]','PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS] + [CORE_PROVIDER_SPEC["module"], SUPPORT_PROVIDER_SPEC["module"]]');
s=rep(s,'PROVIDERS["required_union"] != 7','PROVIDERS["required_union"] != 8');
s=rep(s,"Only six exact canonical indices1,2,3,5,6,7 and the separately qualified Core may be copied","Only six exact canonical indices1,2,3,5,6,7 and the separately qualified Core and CausalSupport may be copied");
s=rep(s,'PROVIDERS["project_edges"] != edges + [{"module": CORE_PROVIDER_SPEC["module"], "dependency": m} for m in CORE_PROVIDER_SPEC["imports"]]', 'PROVIDERS["project_edges"] != edges + [{"module": p["module"], "dependency": m} for p in (CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC) for m in p["imports"]]');
s=rep(s,"Exact six-legacy plus one-Core provider topology differs","Exact six-legacy plus Core and CausalSupport provider topology differs");f.validate_legacy_copy_catalog=s;
s=get("validate_literal_core_original_pass");s=rep(s,'PROVIDERS["compiled_proof_providers"] == [p], "unique current accepted Core row"','PROVIDERS["compiled_proof_providers"] == [p, SUPPORT_PROVIDER_SPEC], "literal current Core prefix and appended Support row"');f.validate_literal_core_original_pass=s;
s=get("hydrate_providers");
s=rep(s,'    core_physical = validate_literal_core_physical_copy(original_core)\n','    core_physical = validate_literal_core_physical_copy(original_core)\n    available.add(CORE_PROVIDER_SPEC["module"])\n    original_support = validate_causal_support_original_pass(available)\n    support_physical = validate_causal_support_physical_copy(original_support)\n');
const addSupport='    provider = SUPPORT_PROVIDER_SPEC\n'
+'    source = blob(provider["source"]["git_blob"])\n'
+'    checked(source, provider["source"], "Accepted CausalSupport copied source")\n'
+'    payload = blob(provider["transport"]["payload"]["git_blob"])\n'
+'    checked(payload, provider["transport"]["payload"], "Accepted CausalSupport exact compressed payload")\n'
+'    decoder = zlib.decompressobj()\n'
+'    obj = decoder.decompress(payload, provider["transport"]["maximum_decoded_bytes"])\n'
+'    if (len(obj) != provider["object"]["bytes"] or not decoder.eof\n'
+'            or decoder.unused_data or decoder.unconsumed_tail):\n'
+'        raise RuntimeError("CausalSupport compressed stream is truncated, oversized or has trailing data")\n'
+'    checked(obj, provider["object"], "Accepted CausalSupport exact original object")\n'
+'    restoration.append(install_provider(\n'
+'        provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],\n'
+'        {"kind": "EXACT_ORIGINAL_CAUSAL_SUPPORT_THREE_GATE_PASS_COPY",\n'
+'         "original_receipt": SUPPORT_EVIDENCE_PINS["original_receipt"],\n'
+'         "Root_adoption": SUPPORT_EVIDENCE_PINS["Root_adoption"],\n'
+'         "physical_evidence": SUPPORT_PHYSICAL_PINS, "retained_transport": provider["transport"],\n'
+'         "original_native_run": str(original_support["Root_adoption"]["run"]),\n'
+'         "original_native_invocations": 1, "current_source_compiler_invocations": 0,\n'
+'         "current_checker_invocations": 0, "new_official_checker_credit": False,\n'
+'         "no_compile": True, "no_replay": True}))\n';
s=rep(s,'    if len(PROVIDER_PINS) != 7 or len(INITIAL_PROVIDER_MODULES) != 7:',addSupport+'    if len(PROVIDER_PINS) != 8 or len(INITIAL_PROVIDER_MODULES) != 8:');
s=rep(s,"Exact six legacy and one accepted Core providers are incomplete","Exact six legacy, accepted Core and accepted CausalSupport providers are incomplete");
s=rep(s,"ORIGINAL196_PREBADGE_FIXED_CORRELATION_SEVEN_CONTEXT_V1","ORIGINAL196_PREBADGE_GEOMETRY_OBSERVATION_EIGHT_CONTEXT_V1");
s=rep(s,'"accepted": 7, "owned_actual_PASS": 1','"accepted": 8, "owned_actual_PASS": 2');f.hydrate_providers=s;
s=get("preflight");
s=rep(s,'            or M["prior_source_current_disposition"] != "THREE_FRESH_PREBADGE_FIXED_CORRELATION_SEVEN_COPIES_NO_REPLAY"):',
'            or M["global_continuation_entry_prefix"] != CONTINUATION_PREFIX\n'
+'            or M["zero_entry_continuation_policy"] != ZERO_ENTRY_POLICY\n'
+'            or M["prior_source_current_disposition"] != "FRESH_GEOMETRY_AND_ORIGINAL_OBSERVATION_ZERO_ENTRY_CONTINUATION_EIGHT_COPIES"):');
s=rep(s,"Exact three-source prebadge fixed-correlation catalog","Exact fresh Geometry and unchanged Observation continuation catalog");
s=rep(s,"Exact six legacy and one accepted LiteralCore copied providers","Exact six legacy, accepted LiteralCore and accepted CausalSupport copies");
s=rep(s,"if len(TARGETS) != 3 or len(TARGET_SPECS) != 3:","if len(TARGETS) != 2 or len(TARGET_SPECS) != 2:");
s=rep(s,"Exactly three fresh prebadge fixed-correlation sources are selected","Exactly one fresh Geometry and one unchanged Observation continuation are selected");
s=rep(s,'    available.add(CORE_PROVIDER_SPEC["module"])\n',
'    available.add(CORE_PROVIDER_SPEC["module"])\n'
+'    original_support = validate_causal_support_original_pass(available)\n'
+'    validate_causal_support_physical_copy(original_support)\n'
+'    available.add(SUPPORT_PROVIDER_SPEC["module"])\n');
s=rep(s,'or target["predecessor"] != specification["predecessor"] or target["original_catalog_sequence"] is not None',
'or target["predecessor"] != specification["predecessor"]\n'
+'                or target["original_catalog_sequence"] != specification["original_catalog_sequence"]\n'
+'                or target["entry_kind"] != specification["entry_kind"]\n'
+'                or type(target["native_entries_at_preparation"]) is not int or target["native_entries_at_preparation"] != 0');
s=rep(s,'        module_path(module, ".lean")\n',
'        continued = source["git_blob"] in CONTINUED_SOURCES\n'
+'        if continued:\n'
+'            contract = ZERO_ENTRY_POLICY["source_contracts"][0]\n'
+'            if (index != 2 or contract["original_target_index"] != 3 or contract["current_target_index"] != 2\n'
+'                    or contract["source"] != source or contract["module"] != module\n'
+'                    or target["entry_kind"] != "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"\n'
+'                    or target["predecessor"]["original_status"] != contract["original_status"]\n'
+'                    or target["predecessor"]["original_source_native_entries"] != 0\n'
+'                    or target["predecessor"]["original_entry"] is not None\n'
+'                    or target["predecessor"]["original_binding_identity"] != contract["original_binding_identity"]):\n'
+'                raise RuntimeError("Original Observation status, source, index or held binding differs")\n'
+'        elif index != 1 or target["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION":\n'
+'            raise RuntimeError("Only the reviewed fresh Geometry source may use a new original path")\n'
+'        module_path(module, ".lean")\n');
s=rep(s,'or CATALOG["audit_vector"] != [17, 11, 9]','or CATALOG["audit_vector"] != [11, 9]');
s=rep(s,"Exact two selected edges or ordered audit vector differs","Exact single selected edge or ordered audit vector differs");
s=rep(s,'    configure_deadline()\n',
'    validate_zero_entry_evidence()\n'
+'    for target in TARGETS:\n'
+'        if target["source"]["git_blob"] in CONTINUED_SOURCES:\n'
+'            read_original_zero_entry_authority(target)\n'
+'    assert_continuation_paths_absent()\n'
+'    configure_deadline()\n'
+'    SUMMARY["continued_source_ids"] = list(CONTINUED_SOURCES)\n'
+'    SUMMARY["original_global_source_files_preserved"] = True\n'
+'    SUMMARY["recursive_continuation"] = False\n');
s=rep(s,'"source_commit": HEAD, "targets": 3, "inline_audits": 37, "imported_audits": 37,\n        "accepted": 7, "owned_PASS": 1','"source_commit": HEAD, "targets": 2, "inline_audits": 20, "imported_audits": 20,\n        "accepted": 8, "owned_PASS": 2');f.preflight=s;
f.configure_deadline=continuation.configure_deadline;
s=get("preserve_initial_context");s=rep(s,"EXACT_PREBADGE_FIXED_CORRELATION_SEVEN_COPY_REFERENCE","EXACT_PREBADGE_GEOMETRY_OBSERVATION_EIGHT_COPY_REFERENCE");s=rep(s,'"accepted_providers": 7, "original_FULL_PASS_providers": 1','"accepted_providers": 8, "original_FULL_PASS_providers": 2');f.preserve_initial_context=s;
for(const n of["root_binding_expected","read_root_binding","reserve_original","check_target"])f[n]=continuation[n];
s=continuation.root_file_creation_authority;
s=rep(s,"FFBA_ROOT_LITERAL_INITIALIZATION4_ZERO_ENTRY_CONTINUATION01_ADMISSIONS_V1","FFBA_ROOT_PREBADGE_GEOMETRY_OBSERVATION_CURRENT8_ADMISSIONS_V1");f.root_file_creation_authority=s;
s=get("await_root_bindings");s=rep(s,'len(INITIAL_PROVIDER_MODULES) != 7','len(INITIAL_PROVIDER_MODULES) != 8');f.await_root_bindings=s;
s=get("api");s=rep(s,'        or path == "/issues/comments/" + str(OWNER_ANCHOR)',
'        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71.json?ref=main"\n'
+'        or path == "/issues/comments/" + str(OWNER_ANCHOR)');f.api=s;
s=get("main");s=rep(s,"EXACT_FOUR_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_EIGHT_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION");s=rep(s,"ORIGINAL_TWO_FRESH_LITERAL_INITIALIZATION_CHECK","ORIGINAL_FRESH_GEOMETRY_AND_HELD_OBSERVATION_CONTINUATION_CHECK");f.main=s;
return f;
}