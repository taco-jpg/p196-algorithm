(function validateCopy371SourceContracts(ctx){
const {source,old_source,spec,old_spec,consumer,old_consumer,manifest,files,functions,inverses,plan,old_wrapper}=ctx;
const rows=[],ok=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),same=(a,b)=>{const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;return JSON.stringify(sort(a))===JSON.stringify(sort(b));},count=(s,t)=>s.split(t).length-1;
ok("twelve_complete_functions",functions.length===12);
for(const f of functions)ok("function_"+f.current_name+"_present",source.includes(f.current_text)&&old_source.includes(f.old_text));
const helpers=["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"];
for(const n of helpers){const f=functions.find(f=>f.current_name===n);ok("function_"+n+"_literal",f.literal&&f.old_text===f.current_text);}
const streaming=functions.find(f=>f.current_name==="copy_selected_member"),main=functions.find(f=>f.current_name==="main");
ok("streaming_single_count_delta",streaming.current_text===streaming.old_text.replace("<= 741","<= 743"));
ok("main_single_dispatch_delta",main.current_text===main.old_text.replace("return copy656(","return copy657("));
for(const [name,d]of Object.keys(inverses).sort().map(k=>[k,inverses[k]])){ok(name+"_forward_inverse",d.forward_exact&&d.inverse_exact);ok(name+"_nonempty_delta",d.hunks.length>0);}
const constants={ARTIFACT_ID:"18013788981",ARTIFACT_BYTES:"1376035465",ARTIFACT_SHA:JSON.stringify(spec.artifact.sha256),CORE_SHA:JSON.stringify(spec.authority.core_sha256),SPEC_SHA:JSON.stringify(consumer.specification_identity.sha256),DOWNLOADER_SHA:JSON.stringify("904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"),RUNTIME_BYTES:"560416578",RUNTIME_SHA:JSON.stringify(spec.auxiliary_runtime_archive.sha256),PAIR_BYTES:"307040533",MAX_TOTAL:"867457111",MAIN_ROOT:JSON.stringify("p196_native657_middle_fifteen/lean"),PRIOR_ROOT:JSON.stringify("p196_native657_original656_copy370/lean"),RUNTIME_SUFFIX:JSON.stringify(spec.auxiliary_runtime_archive.archive_suffix),ORIGINAL_HEAD:JSON.stringify(spec.original.head)};
for(const[k,v]of Object.entries(constants))ok("constant_"+k,count(source,k+" = "+v+"\n")===1);
const immutableGuards=Object.keys(old_spec.guards).filter(k=>!["max_archive_expanded_bytes","transport_disk_free_minimum_bytes"].includes(k));
for(const k of immutableGuards)ok("guard_literal_"+k,same(spec.guards[k],old_spec.guards[k]));
ok("exact_transport_envelope",spec.guards.max_archive_expanded_bytes===1376035465&&spec.guards.transport_disk_free_minimum_bytes===1376035465+867457111+67108864);
ok("resource_dictionary_literal",same(spec.explicit_transport_bound_delta.proof_guards,old_spec.explicit_transport_bound_delta.proof_guards)&&plan.resources.max_heartbeats===4000000&&plan.resources.rlimit_as_bytes===8589934592&&plan.resources.rlimit_cpu_seconds===1200&&plan.resources.subprocess_wall_timeout_seconds===1200&&plan.resources.cpu_affinity_slots===1);
ok("future_receipt_nested_shapes_literal",same(consumer.emitted_member_shape,old_consumer.emitted_member_shape)&&same({...consumer.emitted_pair_shape,provenance:old_consumer.emitted_pair_shape.provenance},old_consumer.emitted_pair_shape));
ok("future_failure_contract_literal",same({...consumer.failure,partial_manifest:old_consumer.failure.partial_manifest},old_consumer.failure));
ok("future_zero_counters_literal",same(consumer.zero_counters,old_consumer.zero_counters));
for(const key of consumer.zero_counters)ok("counter_"+key+"_source_zero",source.includes('"'+key+'": 0'));
ok("no_acceptance_claim",source.includes('"new_acceptance_claim": False')&&source.includes('"ready_for_new_proof_gate": False')&&consumer.receipt_expected.new_acceptance_claim===false&&consumer.receipt_expected.ready_for_new_proof_gate===false);
ok("single_downloader_call",count(source,"module.download_artifact(")===1);
ok("downloader_exact_historical_pin",spec.input_pins["historical_inventory_downloader.py"].sha256==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb");
ok("no_compiler_or_extractall_call",!source.includes("subprocess.")&&!source.includes("os.system(")&&!source.includes(".extractall(")&&!source.includes(".extract("));
ok("only_selected_body_open",count(source,"archive.open(info, \"r\")")===1);
ok("exclusive_output_write",source.includes('destination.open("xb")')&&source.includes('work.mkdir(mode=0o700)'));
ok("saved_bytes_rechecked",source.includes('require(file_sha(destination) == expected["sha256"], "Written bytes differ")')&&source.includes('require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")'));
ok("whole_directory_checks_literal",source.includes('require(len(infos) <= 10000')&&source.includes('expanded += info.file_size')&&source.includes('require(expanded <= MAX_ARCHIVE_EXPANDED')&&source.includes('require(info.filename not in names')&&source.includes('kind in (0, stat.S_IFREG, stat.S_IFDIR)'));
ok("unique_common_prefix_literal",source.includes('require(len(matches) == 1')&&source.includes('require(current_prefix == prefix')&&source.includes('require(len(resolved) == 743'));
ok("runtime_exception_exact",source.includes('cap = RUNTIME_BYTES if runtime else MAX_MEMBER')&&source.includes('expected["archive_suffix"] == RUNTIME_SUFFIX')&&source.includes('expected["bytes"] == RUNTIME_BYTES and expected["sha256"] == RUNTIME_SHA'));
ok("partial_evidence_behavior",source.includes('except BaseException as error:')&&source.includes('"selected371_members.partial.json"')&&source.includes('finally:\n        (work / "copy657_receipt.json")')&&source.includes('return_code = 2'));
ok("unobserved_archive_prefix_and_modes",spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false&&spec.member_identity.archive_modes_observed===false&&consumer.receipt_expected.archive_prefix_previously_observed===false);
ok("39_spec_inputs",Object.keys(spec.input_pins).length===39);
ok("42_operational_inputs",Object.keys(manifest.files).length===42&&Object.keys(files).length===42&&manifest.self_excluded===true);
ok("input_manifest_preserved_schema",!Array.isArray(manifest.files)&&manifest.status==="FROZEN_EXECUTABLE_INPUT_BYTES_PROVIDER_UNEXECUTED"&&same(manifest.frozen_base,spec.authority));
ok("wrapper_separate_schema",Array.isArray(old_wrapper.files)&&old_wrapper.files.length===40&&same(old_wrapper.python_asts,["copy_original656_selected370.py","historical_inventory_downloader.py"]));
for(const[p,pin]of Object.entries(spec.input_pins))ok("spec_manifest_"+p,same(pin,(({mode,...v})=>v)(manifest.files[p])));
for(const[p,pin]of Object.entries(manifest.files)){ok("input_canonical_"+p,p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>["",".",".."].includes(x))&&pin.mode==="100644"&&typeof files[p]==="string");ok("input_no_original_payload_"+p,!/raw.*console|decoded.*log|original.*job.*log/i.test(p));}
const apiFrag=[
'root_intake["status"] == "PASS_VERIFIED_PREFIX_ONLY_ACCEPTED"',
'root_intake["checks_count"] == root_intake["passed"] == 180',
'original_closure["intake"] == "PENDING_CORRECTED_VALIDATOR"',
'original_closure["accepted_core"] ==\n            spec["input_pins"]["history/core707.json"]',
'original_closure["acquisition_intent"] == root_authority["intent"] ==',
'root_intake["first_failure"]["original_builder_result"]',
'list(range(5, 25))',
'current_catalog["providers"] == {"original657": selected}',
'excluded_prior_modules = {core["pairs"][705]["module"]}',
'excluded_admitted_modules = {core["pairs"][707]["module"]}',
'selected_new_modules = {row["module"] for row in core["pairs"][708:710]}',
'acceptance["selected_prior_input_count"] == 369',
'selected_modules.isdisjoint(excluded_prior_modules | excluded_admitted_modules)',
'saved_runtime["transport_artifact_id"] ==',
'saved_runtime["transport_artifact_sha256"] ==',
'len(actual_staged) == 740,'
];
for(let i=0;i<apiFrag.length;i++)ok("direct_schema_route_"+(i+1),source.includes(apiFrag[i]),apiFrag[i]);
ok("absent_obsolete_root_schema_fields",!source.includes('["original_compile_log_sha256"]')&&!source.includes('original_closure["accepted_positions"]')&&!source.includes('original_closure["decoded_log"]'));
return rows;
})
