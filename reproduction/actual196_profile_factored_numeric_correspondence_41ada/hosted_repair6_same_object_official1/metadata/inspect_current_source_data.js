
function inspectOfficialPreparation(input){
 const {files:fs,donor:d,original:o,strict:s,cfg:c,derivations:ds,strictSelectors:sel,hash:h}=input;
 const out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,ok,details){out.push({id,pass:!!ok,...(details?{details}:{} )});}
 function same(id,a,b){check(id,eq(a,b),eq(a,b)?undefined:{actual:a,expected:b});}
 const parse=p=>JSON.parse(fs[p].raw),plan=parse("plan.json"),r=parse("official_restoration_requirements.json"),old=JSON.parse(o["requirements.json"].raw),idx=parse("official_checkout_payload_index.json"),shape=parse("expected_official_protection_shape.json");
 const cr=JSON.parse(s.compiler_stage_receipt.raw),report=JSON.parse(s.compiled_only_report.raw),inventory=JSON.parse(s.original_import_inventory.raw),ep=JSON.parse(s.original_endpoint_plan.raw),root=parse("original_compile_acceptance/Root_strict_acceptance.json"),peer=parse("original_compile_acceptance/independent_review.json"),binding=parse("actual_compile_binding.json");
 for(const [path,der]of Object.entries(ds)){let text=d[path].raw;
  same("derivative/"+path+"/parent",h.pinText(text),der.parent);
  for(let i=0;i<der.edits.length;i++){const e=der.edits[i];same("derivative/"+path+"/forward/"+i+"/before",h.pinText(text).sha256,e.before_sha256);same("derivative/"+path+"/forward/"+i+"/occurrences",text.split(e.before).length-1,e.count);text=text.split(e.before).join(e.after);same("derivative/"+path+"/forward/"+i+"/after",h.pinText(text).sha256,e.after_sha256);}
  same("derivative/"+path+"/current",text,fs[path].raw);
  for(let i=der.edits.length-1;i>=0;i--){const e=der.edits[i];let offset=0;const positions=e.positions.map(p=>{const x=p+offset;offset+=e.after.length-e.before.length;return x;});for(const p of positions.slice().reverse()){check("derivative/"+path+"/inverse/"+i+"/"+p,text.slice(p,p+e.after.length)===e.after);text=text.slice(0,p)+e.before+text.slice(p+e.after.length);}}
  same("derivative/"+path+"/inverse-parent",h.pinText(text),d[path].pin);
 }
 same("unchanged/generic-helper",fs["official/replay_owned_module.py"].pin,d["official/replay_owned_module.py"].pin);
 const byPath=Object.fromEntries(r.destinations.map(x=>[x.path,x]));
 for(const row of old.destinations)same("restoration/original-destination/"+row.path,byPath[row.path],row);
 for(const [key,value]of Object.entries(old.contents))same("restoration/original-content/"+key,r.contents[key],value);
 same("restoration/original-artifacts",r.artifacts,old.artifacts);same("restoration/runtime",r.runtime,old.runtime);
 check("restoration/closed-factored-archive-excluded",r.artifacts.every(x=>x.artifact_id!==17957670566));
 same("restoration/path-count",r.destinations.length,2490);same("restoration/unique-path-count",Object.keys(byPath).length,2490);same("restoration/content-count",Object.keys(r.contents).length,1510);
 same("restoration/required-bytes",r.required_bytes,r.destinations.reduce((n,x)=>n+x.bytes,0));same("restoration/unique-bytes",r.unique_bytes,Object.values(r.contents).reduce((n,x)=>n+x.bytes,0));
 for(const row of r.destinations){const x=r.contents[row.content_key];check("restoration/current-binding/"+row.path,!!x&&row.sha256===row.content_key&&x.sha256===row.sha256&&x.bytes===row.bytes);}
 const payloads={};for(const x of Object.values(r.contents)){const y=x.kind==="git_blob"?x:["gzip_decode","zip_member","base64_zip_member"].includes(x.kind)?x.carrier:null;if(y)payloads[y.sha256]={sha256:y.sha256,git_blob:y.blob,bytes:y.bytes};}
 same("checkout/list",idx.entries,Object.values(payloads).sort((a,b)=>a.sha256.localeCompare(b.sha256)));same("checkout/count",idx.entry_count,1397);same("checkout/total",idx.total_payload_bytes,109293016);same("checkout/max",idx.maximum_payload_bytes,5361593);same("checkout/tree",idx.git_tree,h.treeId(idx.entries));same("checkout/origin",idx.origin_requirements,fs["official_restoration_requirements.json"].pin);
 for(const x of idx.entries)same("checkout/alias/"+x.sha256,fs["official_checkout_payloads/"+x.sha256].pin,{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 for(const row of JSON.parse(o["checkout_payload_index.json"].raw).entries)same("checkout/original-preserved/"+row.sha256,payloads[row.sha256],row);
 const stage=parse("original_stage_materialization.json");same("stage/count",stage.files.length,6);same("stage/fixed-names",stage.files.map(x=>x.destination.split("/").at(-1)),["compiler.log","started.json","receipt.json","mirrors.json","module.olean","source.lean.snapshot"]);
 for(const x of stage.files){same("stage/source/"+x.role,byPath[x.source]?.sha256,x.sha256);same("stage/size/"+x.role,byPath[x.source]?.bytes,x.bytes);same("stage/destination/"+x.role,x.destination,c.STAGE+"/"+x.source.split("/").at(-1));}
 same("stage/original-tuple",stage.original_tuple,c.original_tuple);same("stage/compiler-zero",stage.new_compiler_calls,0);
 same("protection/original-rows",shape.original_fixed_files,JSON.parse(s.original_execution_inputs.raw).protected_files);same("protection/additions",shape.newly_bound_paths.length,35);same("protection/union-count",new Set([...shape.original_fixed_files,...shape.newly_bound_paths].map(x=>x.path)).size,2506);same("protection/declared",shape.expected_complete_count,plan.prospective_official_protection_entries);
 const co=fs["run_first_official.py"].raw,wr=fs["official/run_same_object.py"].raw,re=fs["restore_inputs.py"].raw;
 for(const [path,text]of [["coordinator",co],["wrapper",wr],["restorer",re]])for(const match of text.matchAll(/plan\['([^']+)'\]/g))check("consumed-plan-key/"+path+"/"+match[1],Object.hasOwn(plan,match[1]));
 for(const key of new Set([...co.matchAll(/inventory\['([^']+)'\]/g),...wr.matchAll(/inventory\['([^']+)'\]/g)].map(x=>x[1])))check("consumed-inventory-key/"+key,Object.hasOwn(inventory,key));
 for(const key of new Set([...wr.matchAll(/endpoint\['([^']+)'\]/g)].map(x=>x[1])))check("consumed-endpoint-key/"+key,Object.hasOwn(ep,key));
 for(const key of new Set([...co.matchAll(/report\['([^']+)'\]/g),...wr.matchAll(/report\['([^']+)'\]/g)].map(x=>x[1])))check("consumed-compile-report-key/"+key,Object.hasOwn(report,key));
 for(const key of new Set([...wr.matchAll(/cr\['([^']+)'\]/g)].map(x=>x[1])))check("consumed-compile-receipt-key/"+key,Object.hasOwn(cr,key));
 for(const [label,fields]of Object.entries(sel))for(const [key,val]of Object.entries(fields))same("strict-selector/"+label+"/"+key,(label==="root"?root:peer)[key],val);
 same("strict/link-peer",root.independent.record.sha256,fs["original_compile_acceptance/independent_review.json"].pin.sha256);
 same("strict/receipt",root.compile_receipt.sha256,peer.compile_receipt.sha256);same("strict/report",binding.compiled_only_report.sha256,peer.compiled_only_report.sha256);
 same("strict/source",binding.source,root.source);same("strict/object",binding.object,root.object);
 same("actual/original",binding.original_compile_tuple,c.original_tuple);check("actual/new-null",Object.values(binding.new_official_tuple).every(x=>x===null));same("actual/no-full",binding.full_kernel_acceptance,false);
 const codeCases=[
 ["coordinator/plan-pin",co.includes("PLAN_SHA = '"+fs["plan.json"].pin.sha256+"'")],
 ["coordinator/direct-imports",co.includes(JSON.stringify(c.direct_imports))],
 ["coordinator/current-counts",co.includes("PROTECTED_COUNT = int('2471')")&&co.includes("len(closure) == 88")&&co.includes("plan['restored_paths'] == 2490")],
 ["coordinator/parent-files",co.includes("len(parent_inventory['files']) == 5")],
 ["coordinator/strict-types",co.includes("type(observed) is type(wanted) and observed == wanted")],
 ["coordinator/no-import-build",co.includes("plan['old_import_compiles'] == plan['old_proof_replays'] == 0")],
 ["coordinator/new-zero-compile",co.includes("plan['hosted_target_compile_limit'] == plan['planned_new_target_compiles'] == 0")],
 ["coordinator/new-four-receipts",co.includes("official['fresh_endpoint_audits'] == 4")&&co.includes("'fresh_endpoint_audits': 4")],
 ["wrapper/new-four-receipts",wr.includes("fresh_endpoint_audits=4")&&wr.includes("'fresh_endpoint_audits': 4")&&wr.includes("endpoint['endpoint_count'] == 4")],
 ["wrapper/exact-source-prints-retained",plan.target_axiom_print_commands===4&&plan.target_source_modified_for_audit===false],
 ["wrapper/helper-namespace",wr.includes("helper.NS = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.'")&&wr.includes(c.NAMESPACE.slice("Agent104.DFASafety.".length))],
 ["wrapper/separate-two-stages",wr.includes("['official_kernel_replay', 'imported_axiom_audit'][ordinal]")&&wr.includes("len(steps) == 2")],
 ["wrapper/strict-command",wr.includes("'-j1', '-s262144', '-DwarningAsError=true'")&&wr.includes("cr['virtual_memory_limit_bytes'] == 8589934592")&&wr.includes("cr['timeout_seconds'] == 60")],
 ["wrapper/status-agreement",wr.includes("'"+plan.required_review_status+"'")&&co.includes("review['status'] == plan['required_review_status']")],
 ["wrapper/protection-count",wr.includes("len(before) == 2506")&&wr.includes("len(original) == 2472")&&wr.includes("== 2471, 'Exact additive original inputs'")],
 ["restorer/current-boundaries",re.includes("int('2490')")&&re.includes("len(contents) == int('1510')")&&re.includes("== 1397")&&re.includes("== 109293016")&&re.includes("== 5361593")],
 ["restorer/current-artifact-status",re.includes("'THREE_DECLARED_ARTIFACTS_MATCH'")&&r.artifacts.length===3],
 ["all/resource-limits",plan.official_timeout_per_step===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&plan.warning_as_error===true]
 ];for(const [id,ok]of codeCases)check(id,ok);
 const digestPaths={restorer_sha256:"restore_inputs.py",requirements_sha256:"official_restoration_requirements.json",actual_compile_binding_sha256:"actual_compile_binding.json",original_compile_Root_acceptance_sha256:"original_compile_acceptance/Root_strict_acceptance.json",original_compile_peer_sha256:"original_compile_acceptance/independent_review.json",original_stage_materialization_sha256:"original_stage_materialization.json",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",compile_contract_sha256:"compile_source/first_compile_contract.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"official_checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",source_Root_API_adoption_sha256:"reference/root_source_API_adoption.json",original_custody_manifest_sha256:"original_compile_evidence/raw_exports/compact_manifest.json.raw",original_compact_parser_receipt_sha256:"original_compile_evidence/raw_exports/parser_receipt.json.raw",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",original_compile_plan_sha256:"history/original_compile_plan.json",restoration_additions_sha256:"official_restoration_additions.json"};
 for(const [key,p]of Object.entries(digestPaths))same("plan-digest/"+key,plan[key],fs[p].pin.sha256);
 const dec=fs["owned_decoder/decode_owned_original.js"].raw,pr=fs["print_retained_diagnostics.py"].raw,dc=parse("owned_decoder/binding_contract.json"),ex=parse("stdout_export_contract.json"),it=parse("original_intake_contract.json");
 same("decoder/role-order",dc.roles.map(x=>x.role),ex.roles.map(x=>x.role));same("decoder/role-count",dc.roles.length,29);same("decoder/source-pin",dc.decoder.sha256,fs["owned_decoder/decode_owned_original.js"].pin.sha256);same("decoder/producer-pin",dc.producer.sha256,fs["print_retained_diagnostics.py"].pin.sha256);same("decoder/intake-pin",it.decoder.sha256,dc.decoder.sha256);
 check("decoder/function",dec.includes("function "+c.decoder_function+"(log)"));check("decoder/whole-cap",dec.includes("const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864;"));check("decoder/protocol",dec.includes(dc.protocol)&&pr.includes(dc.protocol));
 for(const key of ["maximum_file_bytes","maximum_total_bytes","chunk_bytes","maximum_original_utf8_bytes"])same("decoder/limits/"+key,dc[key==="maximum_original_utf8_bytes"?"maximum_original_utf8_bytes":key],it[key]);
 same("decoder/original-tuple",dc.original_compile_tuple,c.original_tuple);for(const key of ["actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_provider_workspace"])same("decoder/unbound/"+key,dc[key],null);
 const producerSpan=raw=>raw.slice(raw.indexOf("def exact_regular_bytes"),raw.indexOf("\ndef main"));
 same("producer/exact-byte-reader-unchanged",producerSpan(pr),producerSpan(d["print_retained_diagnostics.py"].raw));
 const pre=raw=>raw.slice(0,raw.indexOf("function decode"));same("decoder/hash-helper-unchanged",pre(dec),pre(d["owned_decoder/decode_owned_original.js"].raw));
 const full=raw=>raw.slice(raw.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES"),raw.indexOf("  const alphabet"));
 same("decoder/full-UTF8-gate-unchanged",full(dec),full(d["owned_decoder/decode_owned_original.js"].raw));
 const after=raw=>raw.slice(raw.indexOf("  const absentStatuses"));
 same("decoder/framing-machine-unchanged-except-protocol",after(dec).split(dc.protocol).join("__PROTOCOL__"),after(d["owned_decoder/decode_owned_original.js"].raw).split(JSON.parse(d["owned_decoder/binding_contract.json"].raw).protocol).join("__PROTOCOL__"));
 return {schema:"p196-factored6-official-current-source-data-checks-v1",status:out.every(x=>x.pass)?"PASS_NEW_PREPARATION_SOURCE_DATA":"RETAINED_NEW_PREPARATION_FINDINGS",checks:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,subject_calls:0,decoder_invocations:0,old_validator_replays:0,compiler_calls:0,original_requests:0};
}